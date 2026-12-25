/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.FiniteTypes
import BorgersRobustDesign.VotingWelfare

/-!
# Random dictatorship is not dominated ex post

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.14 (pp. 199-200).

* `proposition_10_14_general`: no mechanism with a Bayesian equilibrium ex post Pareto dominates
  random dictatorship. Any number of agents, any finite number of candidates (at least two), any
  weights, any mechanism (also with infinitely many strategies). The type space has to contain, for
  every payoff type of an agent and all types `η` of the others, a type with this payoff type who
  is certain of `η` (`TypeSpace.CertainOfTypes`). The space of finite types and the universal type
  space have this property.
* `proposition_10_14`: the book's case.

The proof is the one of the book. With more than two agents, the agents who do not like the
candidate `a` best are replaced one after the other by types who are certain of the types which the
others have at this step.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

universe w

/-- Every payoff type of agent `i` is held together with certainty about every vector of types of
the other agents. -/
def TypeSpace.CertainOfTypes {ι : Type*} {Θ T : ι → Type*} (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i (x : Θ i) (η : Others T i), ∃ y : T i, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = dirac η

theorem TypeSpace.IsBeliefComplete.certainOfTypes {ι : Type*} {Θ T : ι → Type*}
    {𝒯 : TypeSpace Θ T} (h : 𝒯.IsBeliefComplete) : 𝒯.CertainOfTypes :=
  fun i x η => h i x (dirac η)

/-- The utility function of the types which the proof of Proposition 10.14 uses (Börgers, p. 199):
the value 1 for `b`, 0 for `a`, and more than `1 - ε` for all other candidates. -/
theorem exists_blocking_utility {C : Type*} [Finite C] {a b : C} (hab : a ≠ b) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ v : StrictUtility C, v.1 a = 0 ∧ v.1 b = 1 ∧ ∀ x, x ≠ a → 1 - ε ≤ v.1 x ∧ v.1 x ≤ 1 := by
  classical
  have := Fintype.ofFinite C
  let k := Fintype.equivFin C
  have hn : (0 : ℝ) < Fintype.card C + 1 := by positivity
  let e : C → ℝ := fun x => ((k x : ℕ) + 1) / (Fintype.card C + 1)
  have he : ∀ x, 0 < e x ∧ e x < 1 := by
    intro x
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn]
    have : ((k x : ℕ) : ℝ) < Fintype.card C := by exact_mod_cast (k x).2
    linarith
  have hinj : Function.Injective e := by
    intro x y h
    have h1 : ((k x : ℕ) : ℝ) + 1 = (k y : ℕ) + 1 := (div_left_inj' hn.ne').1 h
    have h2 : (k x : ℕ) = k y := by exact_mod_cast add_right_cancel h1
    exact k.injective (Fin.ext h2)
  let f : C → ℝ := fun x => if x = a then 0 else if x = b then 1 else 1 - ε * e x
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f, hab.symm]
  have hpos : ∀ x, 0 < ε * e x := fun x => mul_pos h0 (he x).1
  have hlt : ∀ x, ε * e x < ε := fun x => mul_lt_of_lt_one_right h0 (he x).2
  have hcl : ∀ x, (x = a ∧ f x = 0) ∨ (x = b ∧ f x = 1) ∨
      (f x = 1 - ε * e x ∧ 1 - ε < f x ∧ f x < 1) := by
    intro x
    by_cases h1 : x = a
    · exact Or.inl ⟨h1, h1 ▸ hfa⟩
    by_cases h2 : x = b
    · exact Or.inr (Or.inl ⟨h2, h2 ▸ hfb⟩)
    · have h3 : f x = 1 - ε * e x := by simp [f, h1, h2]
      have := hpos x
      have := hlt x
      exact Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩)
  refine ⟨⟨f, fun x y hxy => ?_⟩, hfa, hfb, fun x hx => ?_⟩
  · rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ <;>
      rcases hcl y with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k', k''⟩ <;>
      first
      | exact h.trans k.symm
      | (exfalso; linarith)
      | exact hinj (mul_left_cancel₀ h0.ne' (by linarith))
  · change 1 - ε ≤ f x ∧ f x ≤ 1
    rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
    · exact absurd h hx
    · rw [h']; exact ⟨by linarith, le_rfl⟩
    · exact ⟨h'.le, h''.le⟩

/-- A lottery whose probabilities are all at least as large as those of another one is the same
lottery. -/
theorem lottery_eq_of_le {X : Type*} [Finite X] {μ ν : Lottery X}
    (h : ∀ x, ν.weights x ≤ μ.weights x) : μ = ν := by
  have := Fintype.ofFinite X
  have h1 : ∀ κ : Lottery X, ∑ x, κ.weights x = 1 := fun κ => by
    have := expect_eq_sum κ fun _ => 1
    rw [expect_const] at this
    simp only [mul_one] at this
    exact this.symm
  have h2 := (Finset.sum_eq_sum_iff_of_le fun x _ => h x).1 ((h1 ν).trans (h1 μ).symm)
  exact Convexity.StdSimplex.ext (Finsupp.ext fun x => (h2 x (Finset.mem_univ x)).symm)

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {S : ι → Type*} {C : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A type who is certain of the types of the others does not gain by the strategy of another type
(the deviation in the proof of Proposition 10.14, Börgers, p. 199-200). -/
theorem outcome_ge_of_certain {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S C} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) (τ : (i : ι) → T i) {i : ι} {y : T i}
    (hy : 𝒯.belief i y = dirac (others i τ)) :
    expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i y) ≤
      expect (M.outcomeAt σ (Function.update τ i y)) (typeUtility U 𝒯 i y) := by
  have h1 : ∀ z : T i, interimUtility (votingUtility U) 𝒯 M σ i y (σ i z) =
      expect (M.outcomeAt σ (Function.update τ i z)) (typeUtility U 𝒯 i y) := by
    intro z
    unfold interimUtility
    rw [hy, expect_dirac, ← combine_others, funext (votingUtility_combine i y _),
      Mechanism.outcomeAt, StrategyProfile.at_combine]
  have h2 := hσ i y (σ i (τ i))
  rwa [h1, h1, Function.update_eq_self] at h2

/-- **Proposition 10.14** (Börgers, pp. 199-200) for any number of agents, any finite number of
candidates (at least two), any weights `P` and any mechanism, on every type space in which each
payoff type is held with certainty about any types of the others. No mechanism with a Bayesian
equilibrium ex post Pareto dominates random dictatorship. -/
theorem proposition_10_14_general [Finite C] [Nontrivial C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.CertainOfTypes) {U : (i : ι) → Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) (M : Mechanism S C)
    {σ : StrategyProfile T S} (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) :
    ¬ RanksAbove (exPostParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship P) (dictatorStrategy U 𝒯) := by
  classical
  rw [ranksAbove_expost_iff]
  rintro ⟨hdom, τ, i, hτ⟩
  -- some candidate `a` has a smaller probability than in random dictatorship
  obtain ⟨a, ha⟩ : ∃ a, (M.outcomeAt σ τ).weights a <
      ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a := by
    by_contra! h
    rw [lottery_eq_of_le h] at hτ
    exact lt_irrefl _ hτ
  have hqa : ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a =
      expect P fun j => if bestOf (typeUtility U 𝒯 j (τ j)) = a then 1 else 0 := by
    rw [← expect_single, expect_dictatorship]
  set q := ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a with hq
  have hq1 : q ≤ 1 := by
    rw [hqa]
    exact (expect_mono fun j _ => by split_ifs <;> norm_num).trans_eq (expect_const P 1)
  have hnn : ∀ τ', 0 ≤ (M.outcomeAt σ τ').weights a :=
    fun τ' => Convexity.StdSimplex.weights_nonneg a
  -- `a` is the best candidate of some agent `g`, and `b` is his second best
  obtain ⟨g, hg⟩ : ∃ g, bestOf (typeUtility U 𝒯 g (τ g)) = a := by
    by_contra! h
    have : q = 0 := by
      rw [hqa]
      exact (expect_congr fun j _ => by simp only [h j, ↓reduceIte]).trans (expect_const P 0)
    linarith [hnn τ]
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧
      ∀ x, x ≠ a → typeUtility U 𝒯 g (τ g) x ≤ typeUtility U 𝒯 g (τ g) b := by
    obtain ⟨z, hz⟩ := exists_ne a
    have : Nonempty {x // x ≠ a} := ⟨⟨z, hz⟩⟩
    exact ⟨_, (bestOf fun x : {x // x ≠ a} => typeUtility U 𝒯 g (τ g) x).2, fun x hx =>
      bestOf_spec (fun x : {x // x ≠ a} => typeUtility U 𝒯 g (τ g) x) ⟨x, hx⟩⟩
  -- replace the agents who do not like `a` best
  have key : ∀ K : Finset ι, ∃ τ' : (i : ι) → T i,
      (∀ j, j ∉ K ∨ bestOf (typeUtility U 𝒯 j (τ j)) = a → τ' j = τ j) ∧
      (∀ j ∈ K, bestOf (typeUtility U 𝒯 j (τ j)) ≠ a →
        bestOf (typeUtility U 𝒯 j (τ' j)) = b) ∧
      (M.outcomeAt σ τ').weights a < q := by
    intro K
    induction K using Finset.induction_on with
    | empty => exact ⟨τ, fun _ _ => rfl, fun j hj => absurd hj (Finset.notMem_empty j), ha⟩
    | insert k K hk ih =>
      obtain ⟨τ', h1, h2, h3⟩ := ih
      by_cases hka : bestOf (typeUtility U 𝒯 k (τ k)) = a
      · refine ⟨τ', fun j hj => h1 j (hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h')),
          fun j hj hja => h2 j ?_ hja, h3⟩
        exact (Finset.mem_insert.1 hj).resolve_left fun h => hja (h ▸ hka)
      · set ε := (q - (M.outcomeAt σ τ').weights a) / 2 with hε
        have hε0 : 0 < ε := by linarith
        have hε1 : ε < 1 := by linarith [hnn τ']
        obtain ⟨v, hva, hvb, hv⟩ := exists_blocking_utility hba.symm hε0 hε1
        obtain ⟨θ, hθ⟩ := hU k v
        obtain ⟨y, hy, hyb⟩ := h𝒯 k θ (others k τ')
        have huy : typeUtility U 𝒯 k y = v.1 := by rw [typeUtility, hy, hθ]
        refine ⟨Function.update τ' k y, fun j hj => ?_, fun j hj hja => ?_, ?_⟩
        · have hjk : j ≠ k := by
            rintro rfl
            exact hj.elim (fun h => h (Finset.mem_insert_self _ _)) hka
          rw [Function.update_of_ne hjk]
          exact h1 j (hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h'))
        · by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self, huy]
            refine (eq_bestOf v.2 fun x => ?_).symm
            rw [hvb]
            by_cases hx : x = a
            · rw [hx, hva]; exact zero_le_one
            · exact (hv x hx).2
          · rw [Function.update_of_ne hjk]
            exact h2 j ((Finset.mem_insert.1 hj).resolve_left hjk) hja
        · have h4 := outcome_ge_of_certain hσ τ' hyb
          rw [huy] at h4
          have h5 : (1 - ε) * (1 - (M.outcomeAt σ τ').weights a) ≤
              expect (M.outcomeAt σ τ') v.1 := by
            rw [← expect_single, ← expect_const (M.outcomeAt σ τ') 1, ← expect_sub,
              ← expect_const_mul, expect_const]
            refine expect_mono fun x _ => ?_
            by_cases hx : x = a
            · rw [hx, hva]; simp
            · simpa only [hx, ↓reduceIte, sub_zero, mul_one] using (hv x hx).1
          have h6 : expect (M.outcomeAt σ (Function.update τ' k y)) v.1 ≤
              1 - (M.outcomeAt σ (Function.update τ' k y)).weights a := by
            rw [← expect_single, ← expect_const (M.outcomeAt σ (Function.update τ' k y)) 1,
              ← expect_sub, expect_const]
            refine expect_mono fun x _ => ?_
            by_cases hx : x = a
            · rw [hx, hva]; simp
            · simpa only [hx, ↓reduceIte, sub_zero] using (hv x hx).2
          have h7 : 0 ≤ ε * (M.outcomeAt σ τ').weights a := mul_nonneg hε0.le (hnn τ')
          nlinarith
  obtain ⟨τ', h1, h2, h3⟩ := key Finset.univ
  -- at `τ'` agent `g` prefers random dictatorship
  have h4 := hdom τ' g
  rw [h1 g (Or.inr hg), expect_dictatorship] at h4
  have hlt : typeUtility U 𝒯 g (τ g) b < typeUtility U 𝒯 g (τ g) a := by
    refine lt_of_le_of_ne ?_ fun h => hba (typeUtility_injective U 𝒯 g (τ g) h)
    rw [← hg]
    exact bestOf_spec _ b
  set u := typeUtility U 𝒯 g (τ g)
  have h5 : expect P (fun j => u (bestOf (typeUtility U 𝒯 j (τ' j)))) =
      u b + (u a - u b) * q := by
    rw [hqa, ← expect_const_mul, ← expect_const P (u b), ← expect_add, expect_const]
    refine expect_congr fun j _ => ?_
    by_cases hj : bestOf (typeUtility U 𝒯 j (τ j)) = a
    · rw [h1 j (Or.inr hj), hj]; simp
    · rw [h2 j (Finset.mem_univ j) hj]; simp [hj]
  have h6 : expect (M.outcomeAt σ τ') u ≤ u b + (u a - u b) * (M.outcomeAt σ τ').weights a := by
    rw [← expect_single, ← expect_const_mul, ← expect_const (M.outcomeAt σ τ') (u b),
      ← expect_add, expect_const]
    refine expect_mono fun x _ => ?_
    by_cases hx : x = a
    · rw [hx]; simp
    · simpa [hx] using hb x hx
  rw [h5] at h4
  have h7 := mul_lt_mul_of_pos_left h3 (sub_pos.2 hlt)
  linarith

/-- **Proposition 10.14** (Börgers, p. 199). Two agents, three candidates, the space of finite
types, and `p ∈ [0, 1]`: there is no mechanism with a Bayesian equilibrium which ex post Pareto
dominates `p`-random dictatorship. -/
theorem proposition_10_14 {Θ S : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ¬ ∃ (M : Mechanism S (Fin 3)) (σ : StrategyProfile (FiniteType Θ) S),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) M σ ∧
      RanksAbove (exPostParetoWelfare (votingUtility U)) (finiteTypes hΘ) M σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) := by
  rintro ⟨M, σ, hσ, h⟩
  exact proposition_10_14_general finiteTypes_isBeliefComplete.certainOfTypes hU _ M hσ h

end Borgers.RobustDesign
