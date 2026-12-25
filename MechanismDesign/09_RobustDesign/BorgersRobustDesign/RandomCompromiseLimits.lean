/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.RandomCompromiseDominates

/-!
# Two steps of the book which need a correction

Börgers, *An Introduction to the Theory of Mechanism Design*, the proofs of Propositions 10.13 and
10.15 (pp. 199-201) and endnote 8 (p. 197).

* `exists_truthful_equilibrium_worst`: random dictatorship with compromise has a Bayesian
  equilibrium in truthful strategies in which, for some types, the candidate whom all agents like
  least is chosen for sure. Such an equilibrium violates negative unanimity and does not dominate
  random dictatorship in terms of ex post equity (`proposition_10_13_proof_printed_false`,
  `proposition_10_15_proof_printed_false`). So the equilibrium outside the special types must not be
  arbitrary, as the proofs in the book say.
* `endnote_8_printed_false`: also a deterministic dictatorship is dominated in terms of interim
  Pareto welfare, on the space of finite types. `endnote_8_common_prior`: it is not dominated on
  type spaces with a common prior.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {C : Type*} [Fintype ι] [DecidableEq ι]

/-! ## An equilibrium which elects the worst candidate -/

/-- A Bayesian equilibrium in truthful strategies which elects, for some types, the candidate whom
all agents like least. Agent `i₀` likes `a` best and accepts `a` and `c`; the others like `b` best
and accept `b` and `c`; all like `c` least. Everybody wrongly believes that the others accept only
their best candidates, so nobody expects an agreement on `c`. -/
theorem exists_truthful_equilibrium_worst [Fintype C] [Nontrivial ι] [Nonempty C]
    {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces)
    (hC : 3 ≤ Fintype.card C) {U : (i : ι) → Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      ∃ (τ : (i : ι) → T i) (c : C), (∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) c) ∧
        (∃ i j, bestOf (typeUtility U 𝒯 i (τ i)) ≠ bestOf (typeUtility U 𝒯 j (τ j))) ∧
        (compromise P).outcomeAt σ τ = dirac c := by
  classical
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
  obtain ⟨i₀, -⟩ := P.support_weights_nonempty
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  -- a utility function with the best candidate `x`, the worst candidate `c` and the parameter `η`
  have hmed : ∀ x y, x ≠ y → x ≠ c → y ≠ c → ∀ η : ℝ, 0 < η → η < 1 → ∃ v : StrictUtility C,
      v.1 y = η ∧ bestOf v.1 = x ∧ IsWorstCandidate v.1 c := by
    intro x y hxy hxc hyc η h0 h1
    obtain ⟨v, hvx, hvy, hvc, hv⟩ := exists_medal_utility hxy hxc hyc h0 h1
    refine ⟨v, hvy, (eq_bestOf v.2 fun z => ?_).symm, fun z => ?_⟩
    · by_cases hz : z = x
      · rw [hz]
      · rw [hvx]; linarith [(hv z hz).2]
    · rw [hvc]
      by_cases hz : z = x
      · rw [hz, hvx]; exact zero_le_one
      · exact (hv z hz).1
  obtain ⟨v, hv1, hv2, hv3⟩ := hmed a b hab hac hbc (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨v', hv1', hv2', hv3'⟩ := hmed a b hab hac hbc (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨w, hw1, hw2, hw3⟩ := hmed b a hab.symm hbc hac (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨w', hw1', hw2', hw3'⟩ := hmed b a hab.symm hbc hac (1 / 3) (by norm_num) (by norm_num)
  choose θ hθ using fun i => hU i (if i = i₀ then v else w)
  choose θ' hθ' using fun i => hU i (if i = i₀ then v' else w')
  obtain ⟨X, Y, hXθ, hYθ, hY, hr, hnr⟩ := exists_two_types hfin θ θ' fun _ => True
  have hX0 : typeUtility U 𝒯 i₀ (X i₀) = v.1 :=
    typeUtility_eq (hXθ i₀) (by rw [hθ]; simp only [↓reduceIte])
  have hX : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (X i) = w.1 := fun i hi =>
    typeUtility_eq (hXθ i) (by rw [hθ]; simp only [hi, ↓reduceIte])
  have hY0 : typeUtility U 𝒯 i₀ (Y i₀) = v'.1 :=
    typeUtility_eq (hYθ i₀) (by rw [hθ']; simp only [↓reduceIte])
  have hY1 : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (Y i) = w'.1 := fun i hi =>
    typeUtility_eq (hYθ i) (by rw [hθ']; simp only [hi, ↓reduceIte])
  have hXY : ∀ i, X i ≠ Y i := by
    intro i h
    have h1 : θ i = θ' i := by rw [← hXθ, ← hYθ, h]
    have h2 : (if i = i₀ then v else w) = if i = i₀ then v' else w' := by rw [← hθ, ← hθ', h1]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hv1'] at hv1; norm_num at hv1
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hw1'] at hw1; norm_num at hw1
  let E : ι → {D : Finset C // D.Nonempty} := fun i =>
    if i = i₀ then ⟨{a, c}, Finset.insert_nonempty _ _⟩ else ⟨{b, c}, Finset.insert_nonempty _ _⟩
  have hE0 : ∀ x, x ∈ (E i₀).1 ↔ x = a ∨ x = c := fun x => by simp [E]
  have hE1 : ∀ i, i ≠ i₀ → ∀ x, x ∈ (E i).1 ↔ x = b ∨ x = c := fun i hi x => by simp [E, hi]
  obtain ⟨σ, hσ, hσX, hσo⟩ := exists_two_type_equilibrium (P := P) (r := fun _ => True) h𝒯 U hXY hY
    hr hnr E (by
      intro i _
      by_cases hi : i = i₀
      · subst hi
        refine ⟨j₀, hj₀, ?_⟩
        rw [hY1 j₀ hj₀, hw2', hE0]
        rintro (h | h)
        · exact hab h.symm
        · exact hbc h
      · refine ⟨i₀, Ne.symm hi, ?_⟩
        rw [hY0, hv2', hE1 i hi]
        rintro (h | h)
        · exact hab h
        · exact hac h) (fun i hi => absurd trivial hi)
  refine ⟨σ, hσ, fun i x s hs => ?_, X, c, fun i => ?_, ⟨i₀, j₀, ?_⟩, ?_⟩
  · by_cases hx : x = X i
    · subst hx
      rw [hσX, mem_support_dirac] at hs
      subst hs
      refine ⟨?_, rfl⟩
      change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
      by_cases hi : i = i₀
      · subst hi
        rw [hX0, hv2]; exact (hE0 a).2 (Or.inl rfl)
      · rw [hX i hi, hw2]; exact (hE1 i hi b).2 (Or.inl rfl)
    · exact (hσo i x hx s hs).1
  · by_cases hi : i = i₀
    · subst hi
      rw [hX0]; exact hv3
    · rw [hX i hi]; exact hw3
  · rw [hX0, hv2, hX j₀ hj₀, hw2]
    exact hab
  · rw [outcomeAt_of_dirac hσX]
    refine lottery_ext_expect fun f => ?_
    rw [expect_compromise, expect_dirac]
    refine (expect_congr fun j _ => ?_).trans (expect_const _ _)
    set D : ι → CompromiseStrategy C :=
      fun i => (E i, rankingOf _ (typeUtility_injective U 𝒯 i (X i)))
    have hag : ∀ x, x ∈ agreed D ↔ x = c := by
      intro x
      rw [mem_agreed]
      constructor
      · intro h
        rcases (hE0 x).1 (h i₀) with hx | hx
        · rcases (hE1 j₀ hj₀ x).1 (h j₀) with hx' | hx'
          · exact absurd (hx.symm.trans hx') hab
          · exact hx'
        · exact hx
      · rintro rfl i
        by_cases hi : i = i₀
        · rw [hi]; exact (hE0 x).2 (Or.inr rfl)
        · exact (hE1 i hi x).2 (Or.inr rfl)
    rw [(hag _).1 (pick_mem_agreed ⟨c, (hag c).2 rfl⟩ j)]

/-- **A step of the proof of Proposition 10.13 is false** (Börgers, p. 199): the proof lets the
players play any Bayesian equilibrium in truthful strategies outside the special types. On the
space of finite types there is an equilibrium in truthful strategies which violates negative
unanimity. -/
theorem proposition_10_13_proof_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      ¬ NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ := by
  classical
  obtain ⟨σ, h2, h3, τ, c, h4, -, h5⟩ := exists_truthful_equilibrium_worst
    (finiteTypes_isLocallyFinite (hΘ := hΘ)) finiteTypes_containsFiniteSpaces (by simp) hU
    (bookWeights p h0 h1)
  refine ⟨σ, h2, h3, fun h => ?_⟩
  have h6 := h τ c h4
  rw [h5, ← expect_single, expect_dirac] at h6
  simp at h6

/-- **A step of the proof of Proposition 10.15 is false** (Börgers, p. 200): the proof claims that
all truthful strategies give at least the ex post equity of random dictatorship at every type
vector. On the space of finite types there is an equilibrium in truthful strategies which gives
strictly less at some type vector, so it does not dominate random dictatorship. -/
theorem proposition_10_15_proof_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      (∃ τ, expect ((compromise (bookWeights p h0 h1)).outcomeAt σ τ)
          (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 0 ∧
        expect ((dictatorship (bookWeights p h0 h1)).outcomeAt
          (dictatorStrategy U (finiteTypes hΘ)) τ)
          (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 1 / 2) ∧
      ¬ RanksAbove (equityWelfare U) (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) := by
  obtain ⟨σ, h2, h3, τ, c, h4, ⟨i, j, hij⟩, h5⟩ := exists_truthful_equilibrium_worst
    (finiteTypes_isLocallyFinite (hΘ := hΘ)) finiteTypes_containsFiniteSpaces (by simp) hU
    (bookWeights p h0 h1)
  have hinj := fun i => typeUtility_injective U (finiteTypes hΘ) i (τ i)
  have h6 : expect ((compromise (bookWeights p h0 h1)).outcomeAt σ τ)
      (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 0 := by
    rw [h5, expect_dirac]
    exact equityOf_eq_zero hinj (h4 0)
  have h7 : expect ((dictatorship (bookWeights p h0 h1)).outcomeAt
      (dictatorStrategy U (finiteTypes hΘ)) τ)
      (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 1 / 2 := by
    rw [expect_dictatorship]
    refine (expect_congr fun k _ => ?_).trans (expect_const _ _)
    have h8 : ∃ l, ¬ IsBestCandidate (typeUtility U (finiteTypes hΘ) l (τ l))
        (bestOf (typeUtility U (finiteTypes hΘ) k (τ k))) := by
      by_contra! h
      exact hij ((eq_bestOf (hinj i) (h i)).symm.trans (eq_bestOf (hinj j) (h j)))
    obtain ⟨l, hl⟩ := h8
    refine equityOf_eq_half hl fun m hm => ?_
    refine worst_ne_best (hinj k) (h4 k) (bestOf_spec _) ?_
    rw [eq_worstOf (hinj m) (h4 m), ← eq_worstOf (hinj m) hm]
  refine ⟨σ, h2, h3, ⟨τ, h6, h7⟩, fun h => ?_⟩
  have h8 := (ranksAbove_equity_iff.1 h).1 τ
  rw [h6, h7] at h8
  norm_num at h8

/-! ## Endnote 8: deterministic dictatorship -/

/-- **Endnote 8 is false** (Börgers, p. 197). The note says that no mechanism is ranked above a
deterministic dictatorship (`p = 1`) by a designer with interim Pareto welfare. On the space of
finite types the mechanism of Definition 10.20 with `p = 1` has a Bayesian equilibrium which is
ranked above it: agent 1 may accept a compromise because he wrongly believes that agent 2 will
refuse it. -/
theorem endnote_8_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i)) :
    ∃ (M : Mechanism (fun _ : Fin 2 => CompromiseStrategy (Fin 3)) (Fin 3))
      (σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3)),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) M σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ) M σ
        (dictatorship (bookWeights 1 zero_le_one le_rfl)) (dictatorStrategy U (finiteTypes hΘ)) :=
  let ⟨σ, h⟩ := proposition_10_13_all_weights hΘ hU zero_le_one le_rfl
  ⟨_, σ, h.1, h.2.2.1⟩

theorem expect_eq_of_ge {X : Type*} {μ : Lottery X} {f : X → ℝ} {m : ℝ} (h : ∀ x, f x ≤ m)
    (hm : m ≤ expect μ f) : ∀ x ∈ μ.weights.support, f x = m := by
  intro x hx
  by_contra hne
  have := expect_lt (g := fun _ => m) (fun y _ => h y) hx (lt_of_le_of_ne (h x) hne)
  rw [expect_const] at this
  exact absurd hm (not_le.2 this)

/-- **Endnote 8, corrected** (Börgers, p. 197). On a type space with a common prior no mechanism
with any strategies interim Pareto dominates the dictatorship of an agent `i₀`: types who consider
each other possible agree about this, so whenever another agent expects to gain, the dictator
loses. -/
theorem endnote_8_common_prior [Finite C] [Nonempty C] {S : ι → Type*} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.HasCommonPrior) (U : (i : ι) → Θ i → StrictUtility C) (i₀ : ι) (M : Mechanism S C)
    (σ : StrategyProfile T S) :
    ¬ RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship (dirac i₀)) (dictatorStrategy U 𝒯) := by
  rw [ranksAbove_interim_iff]
  rintro ⟨hall, j, x, hlt⟩
  obtain ⟨μ, hμ, hμb⟩ := h𝒯
  refine hlt.ne ?_
  have hRD : ∀ τ, (dictatorship (dirac i₀)).outcomeAt (dictatorStrategy U 𝒯) τ =
      dirac (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := by
    intro τ
    refine lottery_ext_expect fun f => ?_
    rw [expect_dictatorship, expect_dirac, expect_dirac]
  -- the outcomes which type `y` of the dictator considers possible
  have h1 : ∀ τ : (i : ι) → T i, μ.weights τ ≠ 0 →
      M.outcomeAt σ τ = dirac (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := by
    intro τ hτ
    have h2 := hall i₀ (τ i₀)
    rw [interimUtility_voting_self, interimUtility_voting_self] at h2
    simp only [hRD, combine_same, expect_dirac, expect_const] at h2
    have hle : ∀ η, expect (M.outcomeAt σ (combine i₀ (τ i₀) η)) (typeUtility U 𝒯 i₀ (τ i₀)) ≤
        typeUtility U 𝒯 i₀ (τ i₀) (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := fun η =>
      (expect_mono fun y _ => bestOf_spec _ y).trans_eq (expect_const _ _)
    have hs : others i₀ τ ∈ (𝒯.belief i₀ (τ i₀)).weights.support := by
      rw [Finsupp.mem_support_iff, hμb]
      exact div_ne_zero hτ (hμ _ _).ne'
    have h3 := expect_eq_of_ge hle h2 _ hs
    rw [combine_self] at h3
    refine eq_dirac_of_support fun y hy => typeUtility_injective U 𝒯 i₀ (τ i₀) ?_
    exact expect_eq_of_ge (fun z => bestOf_spec _ z) h3.ge y hy
  rw [interimUtility_voting_self, interimUtility_voting_self]
  refine expect_congr fun η hη => ?_
  rw [hRD, h1]
  have h2 := hμb j (combine j x η)
  rw [combine_same, others_combine] at h2
  intro h
  rw [h, zero_div] at h2
  exact Finsupp.mem_support_iff.1 hη h2

end Borgers.RobustDesign
