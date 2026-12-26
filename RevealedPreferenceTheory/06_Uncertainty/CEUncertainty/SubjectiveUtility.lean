/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.EpsteinTest
import CEUncertainty.ObjectiveSAREU
import CEUncertainty.RationalCertificate

/-!
# Subjective expected utility

Chambers and Echenique, *Revealed Preference Theory*, Section 8.2.2 (pp. 122-123): Theorem 8.6, the
equivalence of subjective expected utility rationalization, Afriat inequalities with an unknown
probability measure, and the axiom SARSEU of Echenique and Saito.

The book prints SARSEU for all sequences of pairs, although it has just defined doubly balanced
sequences. The printed axiom is not necessary (`theorem_8_6_printed_false`), nor is the axiom for
balanced sequences. Theorem 8.6 is proved for doubly balanced sequences. The book gives no proof.
Here SARSEU gives the multipliers by the theorem of the alternative: in logarithms the system is
linear, its matrix is rational, and `integer_real_affine` turns a certificate of infeasibility into
a doubly balanced sequence that violates SARSEU, without an approximation of the prices.

Also: subjective expected utility as a special case of additive separability (p. 122), which holds
for utility functions that depend on the state and fails for the definition of Section 4.2.2.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*} {D : StateDataset κ Ω}

/-- The cast of a rational indicator. -/
theorem ratCast_indicator (P : Prop) [Decidable P] :
    ((if P then (1 : ℚ) else 0 : ℚ) : ℝ) = if P then 1 else 0 := by
  split_ifs <;> simp

/-- (I) implies (III) in Theorem 8.6. States of probability zero are never bought, so they do not
occur in a doubly balanced sequence. -/
theorem sarseu_of_seu [Fintype Ω] [Finite κ] (h : SEURationalizable D) : SARSEU D := by
  obtain ⟨μ, hμ, u, hu⟩ := h
  obtain ⟨lam, hl, hm⟩ := first_multipliers hμ hu
  intro n s hb hd
  rw [prod_div_le_one_iff (fun i => D.price_pos _ _) fun i => D.price_pos _ _]
  have hleft : ∀ i, 0 < μ (s i).1.2 := fun i =>
    first_null_state hμ hu (lt_of_le_of_lt (D.mem (s i).2.1 (s i).2.2) (hd i))
  have hright : ∀ i, 0 < μ (s i).2.2 := by
    intro i
    have h1 : 0 < Nat.card {j // (s j).2.2 = (s i).2.2} :=
      Nat.card_pos_iff.2 ⟨⟨⟨i, rfl⟩⟩, inferInstance⟩
    rw [← hb.2] at h1
    obtain ⟨⟨⟨j, hj⟩⟩, -⟩ := Nat.card_pos_iff.1 h1
    exact hj ▸ hleft j
  have key : ∀ i, Real.log (lam (s i).1.1) + Real.log (D.p (s i).1.1 (s i).1.2) -
      Real.log (μ (s i).1.2) ≤ Real.log (lam (s i).2.1) + Real.log (D.p (s i).2.1 (s i).2.2) -
        Real.log (μ (s i).2.2) := by
    intro i
    have hp := D.price_pos
    have h1 := Real.log_le_log (mul_pos (mul_pos (hl _) (hp _ _)) (hright i))
      (hm _ _ _ _ (hd i))
    rw [Real.log_mul (mul_pos (hl _) (hp _ _)).ne' (hright i).ne',
      Real.log_mul (mul_pos (hl _) (hp _ _)).ne' (hleft i).ne',
      Real.log_mul (hl _).ne' (hp _ _).ne', Real.log_mul (hl _).ne' (hp _ _).ne'] at h1
    linarith
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
  have h2 := sum_eq_of_card_eq hb.1 fun k => Real.log (lam k)
  have h3 := sum_eq_of_card_eq hb.2 fun ω => Real.log (μ ω)
  linarith

/-- (III) implies (II) in Theorem 8.6: SARSEU gives a probability measure with full support and
multipliers with monotone marginal utilities. -/
theorem multipliers_of_sarseu [Fintype Ω] [Nonempty Ω] [Finite κ] (h : SARSEU D) :
    ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ ∃ lam v, ExpectedMultipliers μ D lam v := by
  classical
  cases nonempty_fintype κ
  let J := {j : (κ × Ω) × (κ × Ω) // D.x j.2.1 j.2.2 < D.x j.1.1 j.1.2}
  let B : J → κ ⊕ Ω → ℚ := fun j => Sum.elim
    (fun k => (if j.1.2.1 = k then 1 else 0) - if j.1.1.1 = k then 1 else 0)
    fun ω => (if j.1.2.2 = ω then 1 else 0) - if j.1.1.2 = ω then 1 else 0
  let c : J → ℝ := fun j =>
    Real.log (D.p j.1.1.1 j.1.1.2) - Real.log (D.p j.1.2.1 j.1.2.2)
  have hsol : ∃ θ : κ ⊕ Ω → ℝ, ∀ j, c j ≤ (fun k => (B j k : ℝ)) ⬝ᵥ θ := by
    rw [integer_real_affine]
    rintro ⟨z, hz, hc⟩
    obtain ⟨n, s, hs⟩ := exists_seq_of_weights z
    have hbal : DoublyBalanced fun i => (s i).1 := by
      constructor
      · intro k
        have h1 := congrArg (Rat.cast : ℚ → ℝ) (hz (Sum.inl k))
        simp only [B, Sum.elim_inl] at h1
        push_cast at h1
        simp only [ratCast_indicator] at h1
        rw [← hs fun j => (if j.1.2.1 = k then (1 : ℝ) else 0) - if j.1.1.1 = k then 1 else 0,
          Finset.sum_sub_distrib, ← card_eq_sum_indicator (fun i => (s i).1.2.1),
          ← card_eq_sum_indicator (fun i => (s i).1.1.1), sub_eq_zero] at h1
        exact_mod_cast h1.symm
      · intro ω
        have h1 := congrArg (Rat.cast : ℚ → ℝ) (hz (Sum.inr ω))
        simp only [B, Sum.elim_inr] at h1
        push_cast at h1
        simp only [ratCast_indicator] at h1
        rw [← hs fun j => (if j.1.2.2 = ω then (1 : ℝ) else 0) - if j.1.1.2 = ω then 1 else 0,
          Finset.sum_sub_distrib, ← card_eq_sum_indicator (fun i => (s i).1.2.2),
          ← card_eq_sum_indicator (fun i => (s i).1.1.2), sub_eq_zero] at h1
        exact_mod_cast h1.symm
    have h2 := h n _ hbal fun i => (s i).2
    rw [prod_div_le_one_iff (fun i => D.price_pos _ _) fun i => D.price_pos _ _] at h2
    rw [← hs c, Finset.sum_sub_distrib] at hc
    linarith
  obtain ⟨θ, hθ⟩ := hsol
  have hθ' : ∀ k ω k' ω', D.x k' ω' < D.x k ω →
      θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω) ≤
        θ (Sum.inl k') + Real.log (D.p k' ω') + θ (Sum.inr ω') := by
    intro k ω k' ω' hlt
    have h1 := hθ ⟨((k, ω), (k', ω')), hlt⟩
    simp only [B, c, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h1
    push_cast at h1
    simp only [ratCast_indicator, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    linarith
  let S := ∑ ω, Real.exp (-θ (Sum.inr ω))
  have hS : 0 < S := Finset.sum_pos (fun ω _ => Real.exp_pos _) Finset.univ_nonempty
  have hμ : ∀ ω, 0 < Real.exp (-θ (Sum.inr ω)) / S := fun ω => div_pos (Real.exp_pos _) hS
  refine ⟨fun ω => Real.exp (-θ (Sum.inr ω)) / S, ⟨fun ω => (hμ ω).le, ?_⟩, hμ,
    fun k => Real.exp (θ (Sum.inl k)) / S,
    fun k ω => Real.exp (θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω)),
    fun k => div_pos (Real.exp_pos _) hS, fun k ω => Real.exp_pos _, fun k ω => ?_,
    fun k ω k' ω' hlt => Real.exp_le_exp.2 (hθ' k ω k' ω' hlt)⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · change Real.exp (-θ (Sum.inr ω)) / S *
      Real.exp (θ (Sum.inl k) + Real.log (D.p k ω) + θ (Sum.inr ω)) =
        Real.exp (θ (Sum.inl k)) / S * D.p k ω
    rw [Real.exp_add, Real.exp_add, Real.exp_log (D.price_pos k ω), Real.exp_neg]
    have := (Real.exp_pos (θ (Sum.inr ω))).ne'
    field_simp

/-- **Theorem 8.6** (Chambers-Echenique, p. 123; Echenique and Saito), with SARSEU for doubly
balanced sequences. The following are equivalent: (I) the dataset is weakly SEU rationalizable;
(II) there are a probability measure `μ` with full support, multipliers `lam k > 0` and numbers
`U k ω` such that `U k ω' ≤ U l ω + lam l * (p l ω / μ ω) * (x k ω' - x l ω)`; (III) the dataset
satisfies SARSEU. -/
theorem theorem_8_6 [Fintype Ω] [Nonempty Ω] [Finite κ] :
    [SEURationalizable D,
      ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ ∃ lam U, StateAfriat μ D lam U,
      SARSEU D].TFAE := by
  tfae_have 1 → 3 := sarseu_of_seu
  tfae_have 3 → 2 := fun h =>
    let ⟨μ, hμ, hpos, h'⟩ := multipliers_of_sarseu h
    ⟨μ, hμ, hpos, (remark_8_4 hpos).1 h'⟩
  tfae_have 2 → 1 := fun ⟨μ, hμ, hpos, h⟩ =>
    ⟨μ, hμ, (eu_iff_multipliers hμ hpos).2 ((remark_8_4 hpos).2 h)⟩
  tfae_finish

/-- The printed axiom implies SARSEU. -/
theorem SARSEUPrinted.sarseu (h : SARSEUPrinted D) : SARSEU D := fun n s _ hd => h n s hd

/-- One observation: the bundle `(2, 1)` at prices `(2, 1)`. -/
def singleData : StateDataset (Fin 1) (Fin 2) where
  x := ![![2, 1]]
  p := ![![2, 1]]
  mem := by
    intro k ω
    fin_cases k
    fin_cases ω <;> norm_num
  price_pos := by
    intro k ω
    fin_cases k
    fin_cases ω <;> norm_num

/-- With probabilities `(2/3, 1/3)`, proportional to the prices, a risk neutral agent is indifferent
between all bundles of the same cost. -/
theorem singleData_seu : SEURationalizable singleData := by
  refine ⟨![2 / 3, 1 / 3], ⟨fun ω => ?_, ?_⟩, fun z => z, isRiskAverseUtility_id,
    fun k y _ h => ?_⟩
  · fin_cases ω <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · fin_cases k
    simp only [singleData, dotProduct, Fin.sum_univ_two, expectedUtility] at h ⊢
    norm_num at h ⊢
    linarith

/-- **Theorem 8.6 is false as printed** (pp. 122-123): one observation that is SEU rationalizable
violates the axiom that is printed as SARSEU. The sequence with the single pair `(2, 1)` has the
price ratio `2`. It is balanced, so the axiom for balanced sequences is not necessary either. -/
theorem theorem_8_6_printed_false :
    ∃ D : StateDataset (Fin 1) (Fin 2), SEURationalizable D ∧ ¬ SARSEUPrinted D ∧
      ¬ ∀ (n : ℕ) (s : Fin n → (Fin 1 × Fin 2) × (Fin 1 × Fin 2)), Balanced s → Descending D s →
        ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1 := by
  have hd : Descending singleData fun _ : Fin 1 => (((0 : Fin 1), (0 : Fin 2)), ((0 : Fin 1),
      (1 : Fin 2))) := fun i => by norm_num [singleData]
  refine ⟨singleData, singleData_seu, fun h => ?_, fun h => ?_⟩
  · have := h 1 _ hd
    norm_num [singleData] at this
  · have := h 1 _ (fun k => rfl) hd
    norm_num [singleData] at this

/-- Theorem 8.6 at work: the dataset `topData` satisfies all three statements, and the dataset
`epsteinData`, which satisfies GARP, violates all three. -/
theorem theorem_8_6_instance : SARSEU topData ∧ ¬ SARSEU epsteinData := by
  have hp : ∀ ω : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) ω := fun _ => by norm_num
  have hμ : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ probSimplex (Fin 2) :=
    ⟨fun ω => (hp ω).le, by norm_num⟩
  refine ⟨sarseu_of_seu ⟨_, hμ, (eu_iff_multipliers hμ hp).2 ⟨_, _, topData_multipliers⟩⟩,
    fun h => theorem_8_5_instance.2 (claim_8_2_seu_sophisticated_data ?_)⟩
  exact (theorem_8_6.out 1 3).2 h

/-- **Claim** (p. 127): Theorem 8.6 is Theorem 8.3 with an existential quantifier over the
probability measure, which can be taken with full support. -/
theorem claim_8_5_exists_known [Fintype Ω] [Nonempty Ω] [Finite κ] :
    SEURationalizable D ↔ ∃ μ ∈ probSimplex Ω, (∀ ω, 0 < μ ω) ∧ SAREU μ D := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hpos, lam, v, h'⟩ := multipliers_of_sarseu (sarseu_of_seu h)
    exact ⟨μ, hμ, hpos, h'.sareu hpos⟩
  · rintro ⟨μ, hμ, hpos, h⟩
    exact ⟨μ, hμ, ((theorem_8_3 hμ hpos).out 1 3).2 h⟩

/-! ### Additive separability -/

/-- A preference on `ℝ₊^Ω` is additively separable in the sense of Section 4.2.2 (p. 64): it is
represented by `∑ u(x_ω)` with one function `u` for all components. -/
def CommonAdditive [Fintype Ω] (R : BundleRelation Ω) : Prop :=
  ∃ u : ℝ → ℝ, ∀ x y : {x : Ω → ℝ | 0 ≤ x}, R x y ↔ ∑ ω, u (y.1 ω) ≤ ∑ ω, u (x.1 ω)

/-- Additive separability across states: a representation `∑ w_ω(x_ω)`. -/
def StateAdditive [Fintype Ω] (R : BundleRelation Ω) : Prop :=
  ∃ w : Ω → ℝ → ℝ, ∀ x y : {x : Ω → ℝ | 0 ≤ x}, R x y ↔ ∑ ω, w ω (y.1 ω) ≤ ∑ ω, w ω (x.1 ω)

/-- **Claim** (p. 122), corrected: subjective expected utility is a special case of additive
separability with functions that depend on the state. If all states are equally probable, it is a
special case of the model of Section 4.2.2. -/
theorem claim_8_2_seu_additive [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) :
    StateAdditive (fun x y : {x : Ω → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x) ∧
      ((∀ ω ω', μ ω = μ ω') → CommonAdditive fun x y : {x : Ω → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x) := by
  refine ⟨⟨fun ω z => μ ω * u z, fun x y => Iff.rfl⟩, fun h => ?_⟩
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨u, fun x y => by simp [expectedUtility]⟩
  · refine ⟨fun z => μ ω₀ * u z, fun x y => ?_⟩
    simp only [expectedUtility, fun ω => h ω ω₀]

/-- The claim of p. 122 is **false as printed**, for the definition of additive separability in
Section 4.2.2, where the utility function is the same for all components: risk neutrality with
probabilities `(2/3, 1/3)` is not additively separable in that sense. -/
theorem claim_8_2_additive_printed_false :
    ∃ μ ∈ probSimplex (Fin 2), ∃ u, IsRiskAverseUtility u ∧
      ¬ CommonAdditive fun x y : {x : Fin 2 → ℝ | 0 ≤ x} =>
        expectedUtility μ u y ≤ expectedUtility μ u x := by
  refine ⟨![2 / 3, 1 / 3], ⟨fun ω => ?_, by norm_num [Fin.sum_univ_two]⟩, fun z => z,
    isRiskAverseUtility_id, ?_⟩
  · fin_cases ω <;> norm_num
  · rintro ⟨u, hu⟩
    have h1 := (hu ⟨![0, 1], fun ω => by fin_cases ω <;> norm_num⟩
      ⟨![1, 0], fun ω => by fin_cases ω <;> norm_num⟩).2
      (by simp [Fin.sum_univ_two, add_comm])
    norm_num [expectedUtility, Fin.sum_univ_two] at h1

end CE.Uncertainty
