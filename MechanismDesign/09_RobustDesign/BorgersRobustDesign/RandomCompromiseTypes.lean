/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.FiniteTypes
import BorgersRobustDesign.RandomCompromiseEquilibrium

/-!
# Compromise at special types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11: the types used in the
proofs of Propositions 10.13 and 10.15.

* `TypeSpace.ContainsFiniteSpaces`: the type space contains an image of every finite type space with
  the same payoff types and beliefs. The space of finite types has this property
  (`finiteTypes_containsFiniteSpaces`), and so has the universal type space, by definition of the
  hierarchies of beliefs.
* `exists_two_types`: two types `X i`, `Y i` of every agent, with given payoff types. The types `Y`
  are common certainty among themselves. `X i` is certain either of the types `Y` or of the
  types `X` of the others.
* `exists_two_type_equilibrium`: an equilibrium of random dictatorship with compromise in which the
  sets of acceptable candidates of the types `X i` are prescribed.
* `exists_medal_utility`: utility functions with a given best, second best and worst candidate.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

/-! ## Utility functions -/

/-- Different numbers between zero and one for the elements of a finite set. -/
theorem exists_unit_numbering (C : Type*) [Finite C] :
    ∃ e : C → ℝ, Function.Injective e ∧ ∀ x, 0 < e x ∧ e x < 1 := by
  have := Fintype.ofFinite C
  let k := Fintype.equivFin C
  have hn : (0 : ℝ) < Fintype.card C + 1 := by positivity
  refine ⟨fun x => ((k x : ℕ) + 1) / (Fintype.card C + 1), fun x y h => ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 : ((k x : ℕ) : ℝ) + 1 = (k y : ℕ) + 1 := (div_left_inj' hn.ne').1 h
    have h2 : (k x : ℕ) = k y := by exact_mod_cast add_right_cancel h1
    exact k.injective (Fin.ext h2)
  · positivity
  · rw [div_lt_one hn]
    have : ((k x : ℕ) : ℝ) < Fintype.card C := by exact_mod_cast (k x).2
    linarith

/-- A utility function with the value 1 for the best candidate `a`, the value `η` for the second
best candidate `b`, and the value 0 for the worst candidate `c`. With three candidates it is
the only one, and it is used in the proof of Proposition 10.13 (Börgers, p. 199). -/
theorem exists_medal_utility {C : Type*} [Finite C] {a b c : C} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ v : StrictUtility C, v.1 a = 1 ∧ v.1 b = η ∧ v.1 c = 0 ∧
      ∀ x, x ≠ a → 0 ≤ v.1 x ∧ v.1 x ≤ η := by
  classical
  obtain ⟨e, he, he1⟩ := exists_unit_numbering C
  let f : C → ℝ := fun x => if x = a then 1 else if x = b then η else if x = c then 0 else η * e x
  have hfa : f a = 1 := by simp [f]
  have hfb : f b = η := by simp [f, hab.symm]
  have hfc : f c = 0 := by simp [f, hac.symm, hbc.symm]
  have hfx : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = η * e x := by
    intro x h1 h2 h3
    simp [f, h1, h2, h3]
  have hpos : ∀ x, 0 < η * e x := fun x => mul_pos h0 (he1 x).1
  have hlt : ∀ x, η * e x < η := fun x => mul_lt_of_lt_one_right h0 (he1 x).2
  have hcl : ∀ x, (x = a ∧ f x = 1) ∨ (x = b ∧ f x = η) ∨ (x = c ∧ f x = 0) ∨
      (f x = η * e x ∧ 0 < f x ∧ f x < η) := by
    intro x
    by_cases h1 : x = a
    · exact Or.inl ⟨h1, h1 ▸ hfa⟩
    by_cases h2 : x = b
    · exact Or.inr (Or.inl ⟨h2, h2 ▸ hfb⟩)
    by_cases h3 : x = c
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h3 ▸ hfc⟩))
    · rw [hfx x h1 h2 h3]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hpos x, hlt x⟩))
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ <;>
      rcases hcl y with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k', k''⟩ <;>
      first
      | exact h.trans k.symm
      | (exfalso; linarith)
      | exact he (mul_left_cancel₀ h0.ne' (h.symm.trans (hxy.trans k)))
  refine ⟨⟨f, hinj⟩, hfa, hfb, hfc, fun x hx => ?_⟩
  change 0 ≤ f x ∧ f x ≤ η
  by_cases hb : x = b
  · rw [hb, hfb]; exact ⟨h0.le, le_rfl⟩
  by_cases hc : x = c
  · rw [hc, hfc]; exact ⟨le_rfl, h0.le⟩
  · rw [hfx x hx hb hc]; exact ⟨(hpos x).le, (hlt x).le⟩

/-! ## Finite type spaces in a large type space -/

variable {ι : Type*} {Θ T : ι → Type*} {C : Type*}

/-- The type space contains an image of every finite type space: types with the same payoff types
and the image of the beliefs. -/
def TypeSpace.ContainsFiniteSpaces (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ (n : ι → ℕ) (𝒮 : TypeSpace Θ fun j => Fin (n j)), ∃ f : (j : ι) → Fin (n j) → T j,
    (∀ j x, 𝒯.payoffType j (f j x) = 𝒮.payoffType j x) ∧
      ∀ j x, 𝒯.belief j (f j x) = (𝒮.belief j x).map (mapOthers f j)

/-- The space of finite types contains every finite type space (Börgers, p. 177). -/
theorem finiteTypes_containsFiniteSpaces {ι : Type*} {Θ : ι → Type*}
    {hΘ : ∀ i, Nonempty (Θ i)} : (finiteTypes hΘ).ContainsFiniteSpaces :=
  fun _ 𝒮 => ⟨toFiniteType 𝒮, fun _ _ => rfl, finiteTypes_belief 𝒮⟩

/-- Two types of every agent with the payoff types `θ i` and `θ' i`. The second types `Y` are
certain of each other. `X i` is certain of the types `Y` of the others if `r i`, otherwise of the
types `X` of the others. -/
theorem exists_two_types {𝒯 : TypeSpace Θ T} (h : 𝒯.ContainsFiniteSpaces)
    (θ θ' : (i : ι) → Θ i) (r : ι → Prop) :
    ∃ X Y : (i : ι) → T i, (∀ i, 𝒯.payoffType i (X i) = θ i) ∧ (∀ i, 𝒯.payoffType i (Y i) = θ' i) ∧
      (∀ i, 𝒯.belief i (Y i) = dirac (others i Y)) ∧
      (∀ i, r i → 𝒯.belief i (X i) = dirac (others i Y)) ∧
      ∀ i, ¬ r i → 𝒯.belief i (X i) = dirac (others i X) := by
  classical
  let 𝒮 : TypeSpace Θ fun _ => Fin 2 :=
    { nonempty := fun _ => ⟨0⟩
      payoffType := fun i k => if k = 0 then θ i else θ' i
      belief := fun i k => dirac fun _ => if k = 0 ∧ ¬ r i then 0 else 1 }
  obtain ⟨f, h1, h2⟩ := h (fun _ => 2) 𝒮
  have h3 : ∀ i (k l : Fin 2), 𝒮.belief i k = dirac (fun _ => l) →
      𝒯.belief i (f i k) = dirac (others i fun j => f j l) := by
    intro i k l hk
    rw [h2, hk, map_dirac]
    rfl
  refine ⟨fun i => f i 0, fun i => f i 1, fun i => ?_, fun i => ?_, fun i => h3 i 1 1 ?_,
    fun i hi => h3 i 0 1 ?_, fun i hi => h3 i 0 0 ?_⟩
  · rw [h1]; simp [𝒮]
  · rw [h1]; simp [𝒮]
  · simp [𝒮]
  · simp [𝒮, hi]
  · simp [𝒮, hi]

/-! ## Equilibria with prescribed strategies at the special types -/

variable [Fintype ι] [DecidableEq ι] [Fintype C] [Nonempty C]
  {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T} {P : Lottery ι}

/-- Expected utility in random dictatorship with compromise of a type who is certain of the types
`Z` of the others, if these play the pure strategies `t`. -/
theorem interimUtility_certain {σ : StrategyProfile T fun _ => CompromiseStrategy C} {i : ι}
    {x : T i} {Z : (j : ι) → T j} (hx : 𝒯.belief i x = dirac (others i Z))
    {t : ι → CompromiseStrategy C} (ht : ∀ j, j ≠ i → σ j (Z j) = dirac (t j))
    (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) =
      expect P fun j => typeUtility U 𝒯 i x (pick (Function.update t i s) j) := by
  rw [interimUtility_compromise, hx, expect_dirac]
  have h1 : independent (σ.atOthers i (others i Z)) =
      dirac (others (Θ := fun _ => CompromiseStrategy C) i t) := by
    have h2 : σ.atOthers i (others i Z) = fun j : {j // j ≠ i} => dirac (t j) :=
      funext fun j => ht j j.2
    rw [h2]
    exact independent_dirac (S := fun _ : {j // j ≠ i} => CompromiseStrategy C) fun j => t j
  rw [h1, expect_dirac, combine_others]

/-- **Equilibria with prescribed strategies.** `X` and `Y` are types as in `exists_two_types`. The
type `X i` lists the set `E i` of acceptable candidates and his true ranking.
* If `r i`, the type `X i` believes that the others are the types `Y`, who accept only their best
  candidates, and the best candidate of one of them is not in `E i`. So he does not expect an
  agreement.
* Otherwise the prescribed strategy has to be a best reply to the prescribed strategies (`hopt`).
Then there is an equilibrium in which the types `X i` play in this way, and all other types use
truthful strategies which do not list the worst candidate. -/
theorem exists_two_type_equilibrium [Nontrivial C] (h𝒯 : 𝒯.IsLocallyFinite)
    (U : (i : ι) → Θ i → StrictUtility C) (P : Lottery ι) {X Y : (i : ι) → T i} {r : ι → Prop}
    (hXY : ∀ i, X i ≠ Y i) (hY : ∀ i, 𝒯.belief i (Y i) = dirac (others i Y))
    (hr : ∀ i, r i → 𝒯.belief i (X i) = dirac (others i Y))
    (hnr : ∀ i, ¬ r i → 𝒯.belief i (X i) = dirac (others i X))
    (E : ι → {D : Finset C // D.Nonempty})
    (hE : ∀ i, r i → ∃ j, j ≠ i ∧ bestOf (typeUtility U 𝒯 j (Y j)) ∉ (E i).1)
    (hopt : ∀ i, ¬ r i → ∀ s,
      expect P (fun j => typeUtility U 𝒯 i (X i) (pick (Function.update
        (fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))) i s) j)) ≤
      expect P fun j => typeUtility U 𝒯 i (X i) (pick
        (fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))) j)) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      (∀ i, σ i (X i) = dirac (E i, rankingOf _ (typeUtility_injective U 𝒯 i (X i)))) ∧
      ∀ i x, x ≠ X i → ∀ s ∈ (σ i x).weights.support,
        IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
  classical
  let D : ι → CompromiseStrategy C :=
    fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))
  let t : ι → CompromiseStrategy C :=
    fun k => singletonStrategy (typeUtility_injective U 𝒯 k (Y k))
  let pre : (i : ι) → T i → Option (CompromiseStrategy C) := fun i x =>
    if x = Y i then some (t i) else if x = X i then some (D i) else none
  have hpreY : ∀ i, pre i (Y i) = some (t i) := fun i => by simp only [pre, ↓reduceIte]
  have hpreX : ∀ i, pre i (X i) = some (D i) := fun i => by simp only [pre, hXY i, ↓reduceIte]
  -- against the types `Y` nobody expects more than random dictatorship
  have hdev : ∀ i (u : C → ℝ), Function.Injective u → ∀ s j,
      u (pick (Function.update t i s) j) ≤ u (bestOf (if j = i then u else
        typeUtility U 𝒯 j (Y j))) := by
    intro i u hu s j
    have h := pick_le_of_singletons (i := i) (s := Function.update t i s)
      (v := fun j => if j = i then u else typeUtility U 𝒯 j (Y j)) (fun j => by
        by_cases hj : j = i
        · simpa only [hj, ↓reduceIte] using hu
        · simpa only [hj, ↓reduceIte] using typeUtility_injective U 𝒯 j (Y j)) (fun j hj => by
        rw [Function.update_of_ne hj]
        simp only [hj, ↓reduceIte, t]) j
    simpa only [↓reduceIte] using h
  obtain ⟨σ, h1, h2, h3⟩ := exists_truthful_equilibrium h𝒯 U P pre (by
    intro i x s hs σ hσ s'
    have hσY : ∀ j, σ j (Y j) = dirac (t j) := fun j => hσ j _ _ (hpreY j)
    have hσX : ∀ j, σ j (X j) = dirac (D j) := fun j => hσ j _ _ (hpreX j)
    by_cases hxY : x = Y i
    · subst hxY
      rw [hpreY, Option.some.injEq] at hs
      subst hs
      rw [interimUtility_certain (hY i) fun j _ => hσY j,
        interimUtility_certain (hY i) fun j _ => hσY j]
      refine expect_mono fun j _ => (hdev i _ (typeUtility_injective U 𝒯 i (Y i)) s' j).trans ?_
      have h4 := pick_singleton_ge (i := i) (s := t) (v := fun j => typeUtility U 𝒯 j (Y j))
        (fun j => typeUtility_injective U 𝒯 j (Y j)) (fun j => rfl) rfl j
      rw [Function.update_eq_self]
      by_cases hj : j = i
      · subst hj; simpa only [↓reduceIte] using h4
      · simpa only [hj, ↓reduceIte] using h4
    · by_cases hxX : x = X i
      · subst hxX
        rw [hpreX, Option.some.injEq] at hs
        subst hs
        by_cases hri : r i
        · rw [interimUtility_certain (hr i hri) fun j _ => hσY j,
            interimUtility_certain (hr i hri) fun j _ => hσY j]
          refine expect_mono fun j _ =>
            (hdev i _ (typeUtility_injective U 𝒯 i (X i)) s' j).trans (le_of_eq ?_)
          -- there is no agreement
          have hempty : ¬ (agreed (Function.update t i (D i))).Nonempty := by
            rintro ⟨z, hz⟩
            rw [mem_agreed] at hz
            obtain ⟨k, hk, hkE⟩ := hE i hri
            have hz1 := hz k
            have hz2 := hz i
            rw [Function.update_of_ne hk] at hz1
            rw [Function.update_self] at hz2
            exact hkE (Finset.mem_singleton.1 hz1 ▸ hz2)
          refine congrArg _ ?_
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte]
            refine (pick_of_empty (typeUtility_injective U 𝒯 j (X j)) ?_ hempty).symm
            rw [Function.update_self]
          · simp only [hj, ↓reduceIte]
            refine (pick_of_empty (typeUtility_injective U 𝒯 j (Y j)) ?_ hempty).symm
            rw [Function.update_of_ne hj]; rfl
        · rw [interimUtility_certain (hnr i hri) fun j _ => hσX j,
            interimUtility_certain (hnr i hri) fun j _ => hσX j, Function.update_eq_self]
          exact hopt i hri s'
      · simp only [pre, hxY, hxX, ↓reduceIte, reduceCtorEq] at hs)
  refine ⟨σ, h1, fun i => h2 i _ _ (hpreX i), fun i x hx s hs => ?_⟩
  by_cases hxY : x = Y i
  · subst hxY
    rw [h2 i _ _ (hpreY i), mem_support_dirac] at hs
    subst hs
    exact ⟨singletonStrategy_truthful _, singletonStrategy_avoids _⟩
  · exact h3 i x (by simp only [pre, hxY, hx, ↓reduceIte]) s hs

omit [Fintype ι] [DecidableEq ι] in
/-- A bound for deviations from an agreement. Agent `k` reports his true ranking, and accepts only
candidates with a utility of at most `η` for the agent with the utility function `u`, whose worst
candidate is the best candidate of `k`. Then this agent expects at most the larger of `η` and the
total weight of the agents other than `k`. -/
theorem expect_pick_le {s : ι → CompromiseStrategy C} {u v : C → ℝ}
    (hv : Function.Injective v) {k : ι} (hk : (s k).2 = rankingOf v hv) {η : ℝ}
    (h1 : ∀ x ∈ (s k).1.1, u x ≤ η) (h2 : u (bestOf v) = 0) (h3 : ∀ x, u x ≤ 1)
    (h4 : 1 - P.weights k ≤ η) : expect P (fun j => u (pick s j)) ≤ η := by
  classical
  by_cases hne : (agreed s).Nonempty
  · exact (expect_mono fun j _ => h1 _ (mem_agreed.1 (pick_mem_agreed hne j) k)).trans_eq
      (expect_const _ _)
  · calc expect P (fun j => u (pick s j)) ≤ expect P fun j => 1 - if j = k then 1 else 0 := by
          refine expect_mono fun j _ => ?_
          by_cases hj : j = k
          · rw [hj, pick_of_empty hv hk hne, h2]; simp
          · simpa only [hj, ↓reduceIte, sub_zero] using h3 _
      _ = 1 - P.weights k := by rw [expect_sub, expect_const, expect_single]
      _ ≤ η := h4

end Borgers.RobustDesign
