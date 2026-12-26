/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.EquilibriumSupport

/-!
# Excess demand prescribed at all strictly positive prices

The strengthening of the Sonnenschein-Mantel-Debreu theorem behind the theorem of Mas-Colell (1977)
cited by Chambers and Echenique, *Revealed Preference Theory*, pp. 132 and 141 ("the strengthening
follows from a strengthening of the SMD Theorem").

`excess_demand_everywhere`: let `α ≫ 0` have sum one and let `E` be a `C²` function with
`p · E(p) = 0` on `int Δ`. Then for some `c > 0` there is an economy of `n` consumers with
continuous, strictly convex, monotonic preferences and strictly positive endowments whose aggregate
excess demand is, at **every** `p ∈ int Δ`,

`Zⱼ(p) = c (αⱼ / pⱼ - 1 + Eⱼ(p))`.

So a `C²` perturbation of the excess demand function of a Cobb-Douglas economy is, up to a scale
factor, an excess demand function up to the boundary of the simplex. The statement and the proof are
our own; the proof combines the consumers of Mantel's theorem (Theorem 9.4), who have endowments
`1 + 1ᵢ` and at whose base demands every price is an equilibrium price, with a small Cobb-Douglas
component.
-/

namespace CE.CitedResults

open CE.Foundations CE.GeneralEquilibrium MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- The matrix with rows `1 + 1ᵢ`: consumer `i` owns two units of good `i` and one unit of every
other good. -/
noncomputable def ownMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) + 1) • mantelMatrix n

theorem ownMatrix_apply (i j : Fin n) : ownMatrix n i j = (if i = j then 1 else 0) + 1 := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [ownMatrix, mantelMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  field_simp

theorem dot_ownMatrix (p : Fin n → ℝ) (i : Fin n) : p ⬝ᵥ ownMatrix n i = p i + ∑ l, p l := by
  simp only [dotProduct, ownMatrix_apply, mul_add, mul_one, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem sum_ownMatrix (z : Fin n → ℝ) (j : Fin n) :
    ∑ i, z i * ownMatrix n i j = z j + ∑ i, z i := by
  simp only [ownMatrix_apply, mul_add, mul_one, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **A strengthening of the Sonnenschein-Mantel-Debreu theorem** (compare Mas-Colell, 1977;
Chambers-Echenique, pp. 132 and 141). For `α ≫ 0` with sum one and a `C²` function `E` with
`p · E(p) = 0` on `int Δ` there are `c > 0` and an economy of `n` consumers with continuous,
strictly convex, monotonic preferences and strictly positive endowments whose excess demand is
`c (αⱼ / pⱼ - 1 + Eⱼ(p))` at every `p ∈ int Δ`. -/
theorem excess_demand_everywhere (hn : 0 < n) {α : Fin n → ℝ} (hα : StrictlyPositive α)
    (hα1 : ∑ l, α l = 1) {E : (Fin n → ℝ) → Fin n → ℝ} (hE : ContDiff ℝ 2 E)
    (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ E p = 0) :
    ∃ c > (0 : ℝ), ∃ Ec : Economy (Fin n) n, (∀ i, RegularPref (Ec.pref i)) ∧
      (∀ i, StrictlyPositive (Ec.endow i)) ∧
        ∀ p ∈ priceSimplexInt n, ∀ j, Ec.excess p j = c * (α j / p j - 1 + E p j) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨hA, hA1, hAi⟩ := mantelMatrix_spec n
  set A := mantelMatrix n with hAdef
  set W := ownMatrix n with hWdef
  have hW1 : ∀ i j, 1 ≤ W i j := fun i j => by
    rw [hWdef, ownMatrix_apply]
    split_ifs <;> norm_num
  have hB : ∀ l j, 0 < (A * W) l j := fun l j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ => mul_pos (hA l k) (one_pos.trans_le (hW1 k j)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hBi : ∀ v, (A * W).mulVec v = 0 → v = 0 := by
    intro v hv
    rw [← Matrix.mulVec_mulVec] at hv
    have h1 := hAi _ hv
    rw [hWdef, ownMatrix, Matrix.smul_mulVec] at h1
    exact hAi _ ((smul_eq_zero.1 h1).resolve_left hN.ne')
  -- the perturbations of the consumers
  set z : Fin n → (Fin n → ℝ) → ℝ :=
    fun i p => ((n : ℝ) + 1) * homExt E p i - ∑ l, homExt E p l with hz
  have hOo : IsOpen {p : Fin n → ℝ | 0 < ∑ l, p l} := isOpen_lt continuous_const (by fun_prop)
  have hext : ContDiffOn ℝ 2 (homExt E) {p | 0 < ∑ l, p l} := by
    have h1 : ContDiffOn ℝ 2 (fun p : Fin n → ℝ => ∑ l, p l) {p | 0 < ∑ l, p l} :=
      (ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l).contDiffOn
    exact hE.comp_contDiffOn ((h1.inv fun p hp => (ne_of_gt hp)).smul contDiffOn_id)
  have hzc : ∀ i, ContDiffOn ℝ 2 (z i) {p | 0 < ∑ l, p l} := fun i =>
    (contDiffOn_const.mul (contDiffOn_pi.1 hext i)).sub
      (ContDiffOn.sum fun l _ => contDiffOn_pi.1 hext l)
  have hzh : ∀ i p, StrictlyPositive p → ∀ t : ℝ, 0 < t → z i (t • p) = z i p := by
    intro i p _ t ht
    simp only [hz, homExt_smul E p ht]
  have hzs : ∀ p, ∑ i, z i p = ∑ l, homExt E p l := by
    intro p
    simp only [hz, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hzw : ∀ q, StrictlyPositive q → ∑ i, (q ⬝ᵥ W i) * z i q = 0 := by
    intro q hq
    have h1 := homExt_walras hn hW hq
    have h2 : ∀ i, (q ⬝ᵥ W i) * z i q = ((n : ℝ) + 1) * (q i * homExt E q i) -
        q i * ∑ l, homExt E q l + (∑ l, q l) * z i q := fun i => by
      rw [hWdef, dot_ownMatrix]
      simp only [hz]
      ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hzs]
    rw [show ∑ i, q i * homExt E q i = 0 from h1]
    ring
  have hpos : ∀ p : Fin n → ℝ, StrictlyPositive p → 0 < ∑ l, p l := fun p hp =>
    Finset.sum_pos (fun l _ => hp l) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hzd : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (z i) p := fun i p hp =>
    ((hzc i).differentiableOn two_ne_zero).differentiableAt (hOo.mem_nhds (hpos p hp))
  -- the consumers
  have hsupp := fun i => mantel_support_simplex hn hB hBi (fun l => hA l i) (hA1 i) (hzc i) (hzh i)
  choose m₁ hm₁ hsupp using hsupp
  set m := ∑ i, m₁ i with hmdef
  have hmi : ∀ i, m₁ i ≤ m := fun i =>
    Finset.single_le_sum (fun i _ => (hm₁ i).le) (Finset.mem_univ i)
  have hm0 : 0 < m := (hm₁ ⟨0, hn⟩).trans_le (hmi _)
  set τ := 1 / (m + 1) with hτdef
  have hτ : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    rw [hτdef, div_lt_one (by linarith)]
    linarith
  have hτm : (1 - τ) * (1 / m) = τ := by
    rw [hτdef]
    field_simp
    ring
  set G : Fin n → (Fin n → ℝ) → ℝ := fun i => mantelG (A * W) (fun l => A l i) (z i) m with hG
  set Y : Fin n → (Fin n → ℝ) → Fin n → ℝ :=
    fun i => mantelX (A * W) (fun l => A l i) (z i) m with hY
  set X : Fin n → (Fin n → ℝ) → Fin n → ℝ :=
    fun i p => (1 - τ) • Y i p + τ • cobbX α p with hX
  have hdual : ∀ i, DualConsumer (fun p => (1 - τ) * G i p + τ * cobbG α p) (X i) := by
    intro i
    have hs := hsupp i m (hmi i)
    refine mixed_dual hn (cobbDouglas_dual hn hα hα1) ?_ (fun p hp v _ => ?_)
      (fun p hp => (hs p hp).1) (fun p hp => (hs p hp).2.1) (fun p hp => (hs p hp).2.2) hτ hτ1.le
    · exact ((continuousOn_const.mul ((hzc i).continuousOn.mono fun p hp => hpos p hp)).add
        (mantelBase_continuousOn hn hB _)).mono fun q hq => hq.1
    · have h4 := ((hasDerivAt_line (hzd i p hp.1) v).const_mul (1 / m)).add
        (mantelBase_hasDerivAt hn hB (fun l => A l i) hp.1 v)
      have h5 : -(v ⬝ᵥ Y i p) = 1 / m * (v ⬝ᵥ gradVec (z i) p) +
          -(v ⬝ᵥ mantelBaseX (A * W) (fun l => A l i) p) := by
        simp only [hY, mantelX, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [h5]
      exact h4
  -- the shift
  obtain ⟨a, ha, haα⟩ := exists_pos_le_all hα
  have ha1 : a ≤ 1 := (haα ⟨0, hn⟩).trans (simplexInt_le_one ⟨hα, hα1⟩ _)
  set s : Fin n → ℝ := fun _ => τ * a with hs
  have hs0 : StrictlyPositive s := fun _ => mul_pos hτ ha
  have hs1 : ∀ l, s l < 1 := fun l =>
    (mul_le_of_le_one_right hτ.le ha1).trans_lt hτ1
  have hend : ∀ i, StrictlyPositive (W i - s) := fun i l =>
    sub_pos.2 ((hs1 l).trans_le (hW1 i l))
  refine ⟨τ * ((n : ℝ) + 1), mul_pos hτ hN,
    ⟨fun i => shiftedDual (fun p => (1 - τ) * G i p + τ * cobbG α p) s, fun i => W i - s,
      fun i l => (hend i l).le⟩, fun i => shiftedDual_regular hn (hdual i) hs0, hend,
    fun p hp j => ?_⟩
  have hind : ∀ i, indivExcess (shiftedDual (fun p => (1 - τ) * G i p + τ * cobbG α p) s)
      (W i - s) p = (p ⬝ᵥ W i) • X i p - W i := by
    intro i
    refine shiftedDual_excess hn (hdual i) hs0 (fun l => (hend i l).le) hp fun l => ?_
    have h1 : 1 ≤ p ⬝ᵥ W i := by
      rw [hWdef, dot_ownMatrix, hp.2]
      linarith [hp.1 i]
    have h2 : a ≤ α l / p l := by
      rw [le_div_iff₀ (hp.1 l)]
      exact (mul_le_of_le_one_right ha.le (simplexInt_le_one hp l)).trans (haα l)
    have h3 : s l ≤ X i p l := by
      have h4 := mul_nonneg (sub_nonneg.2 hτ1.le) ((hsupp i m (hmi i) p hp).1 l)
      have h5 := mul_le_mul_of_nonneg_left h2 hτ.le
      simp only [hX, hY, hs, cobbX, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact h3.trans (le_mul_of_one_le_left ((hs0 l).le.trans h3) h1)
  -- aggregation
  have h1 : ∀ i, ((p ⬝ᵥ W i) • X i p - W i) j =
      (1 - τ) * ((p ⬝ᵥ W i) * mantelBaseX (A * W) (fun l => A l i) p j) -
        τ * ((p ⬝ᵥ W i) * gradVec (z i) p j) + (p ⬝ᵥ W i) * (τ * (α j / p j)) - W i j := by
    intro i
    simp only [hX, hY, mantelX, cobbX, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(p ⬝ᵥ W i) * gradVec (z i) p j) * hτm
  have h2 : ∑ i, W i j = (n : ℝ) + 1 := by
    have := sum_ownMatrix (n := n) (fun _ => 1) j
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    rw [hWdef, this]
    ring
  have h3 : ∑ i, p ⬝ᵥ W i = (n : ℝ) + 1 := by
    simp only [hWdef, dot_ownMatrix, hp.2, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have h4 : ∑ i, (p ⬝ᵥ W i) * gradVec (z i) p j = -(((n : ℝ) + 1) * E p j) := by
    rw [sum_income_grad hzw hp.1 (fun i => hzd i p hp.1) j, hWdef,
      sum_ownMatrix (fun i => z i p) j, hzs]
    simp only [hz, homExt_eq E hp.2]
    ring
  rw [Economy.excess, Finset.sum_apply]
  simp only [hind, h1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_income_base hn hB hA1 hp.1 j, h2, h3, h4]
  ring

/-- An instance of the hypotheses of `excess_demand_everywhere` with a nonzero `E`: two goods,
`α = (1/2, 1/2)` and `E(p) = (p₂, -p₁)`. -/
theorem excess_demand_everywhere_instance :
    StrictlyPositive (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧ ∑ l, (![1 / 2, 1 / 2] : Fin 2 → ℝ) l = 1 ∧
      ContDiff ℝ 2 (fun p : Fin 2 → ℝ => ![p 1, -p 0]) ∧
        (∀ p ∈ priceSimplexInt 2, p ⬝ᵥ (![p 1, -p 0] : Fin 2 → ℝ) = 0) ∧
          ∃ p ∈ priceSimplexInt 2, (![p 1, -p 0] : Fin 2 → ℝ) ≠ 0 := by
  have h : StrictlyPositive (![1 / 2, 1 / 2] : Fin 2 → ℝ) := fun i => by
    fin_cases i <;> norm_num
  have h1 : ∑ l, (![1 / 2, 1 / 2] : Fin 2 → ℝ) l = 1 := by norm_num [Fin.sum_univ_two]
  refine ⟨h, h1, contDiff_pi.2 fun i => ?_, fun p _ => ?_, _, ⟨h, h1⟩, fun h0 => ?_⟩
  · fin_cases i
    · exact contDiff_apply ℝ ℝ (1 : Fin 2)
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).neg
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have := congrFun h0 0
    norm_num at this

end CE.CitedResults
