/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.HomotheticEstimates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Mantel's theorem: excess demand with homothetic preferences

Chambers and Echenique, *Revealed Preference Theory*, Section 9.2 (pp. 134-136) and the references
on p. 141.

* `mantel_homothetic`: a `C²` function `Z` on `int Δ` with Walras' law is on every compact
  `K ⊆ int Δ` the excess demand function of an economy with `n` homothetic consumers whose
  endowments are `m ω¹, …, m ωⁿ`, for any linearly independent `ωⁱ ≥ 0` and all large `m`. This is
  the extension of Theorem 9.4 mentioned on p. 141.
* `theorem_9_4`: the theorem as printed, with the endowments `m 1ᵢ` of the proof.
* `claim_9_2_aggregate`: the computation of aggregate excess demand (p. 135) and
  `claim_9_2_derivative_walras`: `Z(p) + ∑ᵢ pᵢ ∇Zᵢ(p) = 0`.
* `claim_9_2_positive_entries_needed`: the conditions of the book on the matrix `A` are not enough
  for the proof. With `A` the identity matrix `gⁱ` need not be convex for any `m`, and with negative
  entries `log (A p)` need not be defined. We take the entries of `A` strictly positive
  (`mantelMatrix`).
* `remark_9_5`: in the unperturbed economy every price is an equilibrium price. The book says that
  "all prices are zero", which is a misprint.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-! ### Homogeneous extension -/

/-- The extension of `Z` from normalized prices to all prices `p ≫ 0`: `Z(p / ∑ pₗ)`. -/
noncomputable def homExt (Z : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  Z ((∑ l, p l)⁻¹ • p)

theorem homExt_eq (Z : (Fin n → ℝ) → Fin n → ℝ) {p : Fin n → ℝ} (hp : ∑ l, p l = 1) :
    homExt Z p = Z p := by
  rw [homExt, hp, inv_one, one_smul]

theorem homExt_smul (Z : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    homExt Z (t • p) = homExt Z p := by
  have h : ∑ l, (t • p) l = t * ∑ l, p l := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [homExt, homExt, h, smul_smul, mul_inv, mul_assoc, mul_comm _ t, ← mul_assoc,
    inv_mul_cancel₀ ht.ne', one_mul]

theorem homExt_contDiffOn (hn : 0 < n) {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ContDiffOn ℝ 2 Z (priceSimplexInt n)) :
    ContDiffOn ℝ 2 (homExt Z) {p | StrictlyPositive p} := by
  have h1 : ContDiffOn ℝ 2 (fun p : Fin n → ℝ => ∑ l, p l) {p | StrictlyPositive p} :=
    (ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l).contDiffOn
  exact hZ.comp ((h1.inv fun p hp => (inv_pos.1 (normalize_simplex hn hp).1).ne').smul
    contDiffOn_id) fun p hp => (normalize_simplex hn hp).2

theorem homExt_walras (hn : 0 < n) {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Z p = 0) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    p ⬝ᵥ homExt Z p = 0 := by
  obtain ⟨h1, h2⟩ := normalize_simplex hn hp
  have h3 := hW _ h2
  rw [smul_dotProduct, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left h1.ne'

/-! ### Aggregation -/

/-- Derivative along a line in terms of the gradient. -/
theorem hasDerivAt_line {z : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} (hz : DifferentiableAt ℝ z p)
    (v : Fin n → ℝ) : HasDerivAt (fun t : ℝ => z (p + t • v)) (v ⬝ᵥ gradVec z p) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h3 : HasFDerivAt z (fderiv ℝ z p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hz.hasFDerivAt
  rw [dot_gradVec]
  exact h3.comp_hasDerivAt 0 h1

/-- If `∑ᵢ (q · ωⁱ) zᵢ(q) = 0` for all `q ≫ 0`, then `∑ᵢ (p · ωⁱ) ∇zᵢ(p) = -∑ᵢ zᵢ(p) ωⁱ`. -/
theorem sum_income_grad {z : Fin n → (Fin n → ℝ) → ℝ} {W : Fin n → Fin n → ℝ}
    (hw : ∀ q, StrictlyPositive q → ∑ i, (q ⬝ᵥ W i) * z i q = 0) {p : Fin n → ℝ}
    (hp : StrictlyPositive p) (hz : ∀ i, DifferentiableAt ℝ (z i) p) (j : Fin n) :
    ∑ i, (p ⬝ᵥ W i) * gradVec (z i) p j = -∑ i, z i p * W i j := by
  have h1 : ∀ i, HasDerivAt (fun t : ℝ => ((p + t • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ W i) *
      z i (p + t • (Pi.single j 1 : Fin n → ℝ)))
      (W i j * z i p + (p ⬝ᵥ W i) * gradVec (z i) p j) 0 := by
    intro i
    have h2 : HasDerivAt (fun t : ℝ => (p + t • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ W i)
        (W i j) 0 := by
      have h3 := (hasDerivAt_mul_const (x := (0 : ℝ)) (W i j)).const_add (p ⬝ᵥ W i)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [add_dotProduct, smul_dotProduct]
    have h4 := h2.fun_mul (hasDerivAt_line (hz i) (Pi.single j 1))
    simpa using h4
  have h5 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have h6 : HasDerivAt (fun t : ℝ => ∑ i, ((p + t • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ W i) *
      z i (p + t • (Pi.single j 1 : Fin n → ℝ))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    have hc : Continuous fun t : ℝ => p + t • (Pi.single j 1 : Fin n → ℝ) := by fun_prop
    have h7 : ∀ᶠ t in 𝓝 (0 : ℝ), StrictlyPositive (p + t • (Pi.single j 1 : Fin n → ℝ)) :=
      (isOpen_strictlyPositive.preimage hc).mem_nhds (by
        rw [Set.mem_preimage, zero_smul, add_zero]
        exact hp)
    filter_upwards [h7] with t ht
    exact hw _ ht
  have h8 := h5.unique h6
  rw [Finset.sum_add_distrib] at h8
  have h9 : ∑ i, W i j * z i p = ∑ i, z i p * W i j :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-- The base demands exhaust the endowments at all prices: `∑ᵢ (p · ωⁱ) A L(p)⁻¹ aᵢ = ∑ᵢ ωⁱ`. For
`ωⁱ = 1ᵢ` this is the last step of the computation on p. 135. -/
theorem sum_income_base (hn : 0 < n) {A W : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ l j, 0 < (A * W) l j) (hA1 : ∀ i, ∑ l, A l i = 1) {p : Fin n → ℝ}
    (hp : StrictlyPositive p) (j : Fin n) :
    ∑ i, (p ⬝ᵥ W i) * mantelBaseX (A * W) (fun l => A l i) p j = ∑ i, W i j := by
  have h1 : ∀ l, (A * W).mulVec p l = ∑ i, A l i * (p ⬝ᵥ W i) := fun l => by
    rw [← Matrix.mulVec_mulVec]
    change ∑ i, A l i * (W i ⬝ᵥ p) = _
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm]
  calc ∑ i, (p ⬝ᵥ W i) * mantelBaseX (A * W) (fun l => A l i) p j
      = ∑ i, ∑ l, A l i * (p ⬝ᵥ W i) * ((A * W) l j / (A * W).mulVec p l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mantelBaseX, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l, (A * W) l j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, ← h1 l, mul_div_cancel₀ _ (mulVec_pos hB hn hp l).ne']
    _ = ∑ i, W i j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hA1 i, one_mul]

/-! ### The theorem -/

/-- **Mantel's theorem with general endowments** (Chambers-Echenique, p. 141: "the endowments in the
construction can be chosen arbitrarily, as long as they are linearly independent"). Let `Z` be a
`C²` function on `int Δ` with Walras' law, `K ⊆ int Δ` compact and `ω¹, …, ωⁿ ∈ ℝⁿ₊` linearly
independent. For all large `m` there is an economy with endowments `m ωⁱ` and with continuous,
convex, homothetic, monotonic and strictly monotonic preferences, in which every consumer has
exactly one best bundle at the prices in `K` and whose excess demand is `Z` on `K`. -/
theorem mantel_homothetic {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ContDiffOn ℝ 2 Z (priceSimplexInt n)) (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Z p = 0)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKS : K ⊆ priceSimplexInt n)
    {ω : Fin n → Fin n → ℝ} (hω : ∀ i, ω i ∈ nonnegOrthant n) (hli : LinearIndependent ℝ ω)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ l i, 0 < A l i) (hA1 : ∀ i, ∑ l, A l i = 1)
    (hAi : ∀ v, A.mulVec v = 0 → v = 0) :
    ∃ m₀ > (0 : ℝ), ∀ m ≥ m₀, ∃ E : Economy (Fin n) n,
      (∀ i, HomotheticRegular (E.pref i) ∧ StrictlyMonotonicPref (E.pref i)) ∧
        (∀ i, E.endow i = m • ω i) ∧ ∀ p ∈ K, E.SingleValuedAt p ∧ E.excess p = Z p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun m _ => ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, fun p hp => ?_⟩⟩
    have := (hKS hp).2
    simp at this
  -- the matrix of endowments
  set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of ω with hWdef
  have hWu : IsUnit W := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hWd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hWu
  have hω0 : ∀ i, ω i ≠ 0 := hli.ne_zero
  have hcol : ∀ j, ∃ i, 0 < W i j := by
    intro j
    by_contra hcon
    push Not at hcon
    have h1 : W.mulVec (Pi.single j 1) = 0 := by
      funext i
      rw [Matrix.mulVec_single_one]
      exact le_antisymm (hcon i) (hω i j)
    have h2 := congrArg W⁻¹.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hWd, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    have h3 := congrFun h2 j
    simp at h3
  have hB : ∀ l j, 0 < (A * W) l j := by
    intro l j
    obtain ⟨i, hi⟩ := hcol j
    rw [Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hA l k).le (hω k j))
      ⟨i, Finset.mem_univ i, mul_pos (hA l i) hi⟩
  have hBi : ∀ v, (A * W).mulVec v = 0 → v = 0 := by
    intro v hv
    rw [← Matrix.mulVec_mulVec] at hv
    have h1 := congrArg W⁻¹.mulVec (hAi _ hv)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hWd, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  -- the coordinates of `Z` in the basis of the endowments
  set z : Fin n → (Fin n → ℝ) → ℝ := fun i p => ∑ j, homExt Z p j * W⁻¹ j i with hz
  have hzc : ∀ i, ContDiffOn ℝ 2 (z i) {p | StrictlyPositive p} := fun i =>
    ContDiffOn.sum fun j _ => (contDiffOn_pi.1 (homExt_contDiffOn hn hZ) j).mul contDiffOn_const
  have hzh : ∀ i p, StrictlyPositive p → ∀ t : ℝ, 0 < t → z i (t • p) = z i p := by
    intro i p _ t ht
    simp only [hz, homExt_smul Z p ht]
  have hrec : ∀ q j, ∑ i, z i q * W i j = homExt Z q j := by
    intro q j
    have h1 : Matrix.vecMul (Matrix.vecMul (homExt Z q) W⁻¹) W = homExt Z q := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul W hWd, Matrix.vecMul_one]
    exact congrFun h1 j
  have hzw : ∀ q, StrictlyPositive q → ∑ i, (q ⬝ᵥ W i) * z i q = 0 := by
    intro q hq
    rw [← homExt_walras hn hW hq]
    simp only [dotProduct, ← hrec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hzd : ∀ i p, StrictlyPositive p → DifferentiableAt ℝ (z i) p := fun i p hp =>
    ((hzc i).differentiableOn two_ne_zero).differentiableAt (isOpen_strictlyPositive.mem_nhds hp)
  -- the normalized prices of the construction
  have hones : StrictlyPositive (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  set b := (∑ _l : Fin n, (1 : ℝ))⁻¹ • (fun _ : Fin n => (1 : ℝ)) with hb
  have hbS : b ∈ priceSimplexInt n := (normalize_simplex hn hones).2
  obtain ⟨η, hη, hle⟩ := exists_coord_lower_bound (hK.insert b) (by
    rintro p (rfl | hp)
    · exact hbS.1
    · exact (hKS hp).1)
  have hε : 0 < η / 2 := half_pos hη
  set Q := simplexAtLeast n (η / 2) with hQ
  have hQc : IsCompact Q := simplexAtLeast_isCompact hε
  have hQS : Q ⊆ priceSimplexInt n := simplexAtLeast_subset hε
  have hbQ : b ∈ Q :=
    ⟨fun l => (half_le_self hη.le).trans (hle b (Set.mem_insert _ _) l), hbS.2⟩
  have hKQ : K ⊆ Q := fun p hp =>
    ⟨fun l => (half_le_self hη.le).trans (hle p (Set.mem_insert_of_mem _ hp) l), (hKS hp).2⟩
  have hsupp := fun i => mantel_support hn hB hBi (fun l => hA l i) (hA1 i) (hzc i) (hzh i) hε
  choose m₁ hm₁ hsupp using hsupp
  refine ⟨∑ i, m₁ i, Finset.sum_pos (fun i _ => hm₁ i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩,
    fun m hm => ?_⟩
  have hmi : ∀ i, m₁ i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => (hm₁ i).le) (Finset.mem_univ i)).trans hm
  have hm0 : 0 < m := (hm₁ ⟨0, hn⟩).trans_le (hmi _)
  set g : Fin n → (Fin n → ℝ) → ℝ := fun i => mantelG (A * W) (fun l => A l i) (z i) m with hg
  set X : Fin n → (Fin n → ℝ) → Fin n → ℝ :=
    fun i => mantelX (A * W) (fun l => A l i) (z i) m with hX
  have hgc : ∀ i, ContinuousOn (g i) Q := fun i =>
    ((continuousOn_const.mul (hzc i).continuousOn).add
      (mantelBase_continuousOn hn hB _)).mono fun q hq => (hQS hq).1
  have hendow : ∀ i, m • ω i ∈ nonnegOrthant n := fun i l => mul_nonneg hm0.le (hω i l)
  refine ⟨⟨fun i x y => dualUtility Q (g i) y ≤ dualUtility Q (g i) x, fun i => m • ω i, hendow⟩,
    fun i => ⟨dualUtility_regular hQc ⟨b, hbQ⟩ (hQS.trans priceSimplexInt_subset) (hgc i),
      dualUtility_strictlyMonotonic hQc ⟨b, hbQ⟩ (fun q hq => (hQS hq).1) (hgc i)⟩,
    fun i => rfl, fun p hp => ?_⟩
  have hpp : StrictlyPositive p := (hKS hp).1
  -- individual demand
  have hdem : ∀ i, demandSet
      (fun x y : nonnegOrthant n => dualUtility Q (g i) y ≤ dualUtility Q (g i) x) p
      (p ⬝ᵥ m • ω i) = {(m * (p ⬝ᵥ ω i)) • X i p} := by
    intro i
    have hinc : 0 < p ⬝ᵥ ω i := by
      refine lt_of_le_of_ne (dot_nonneg_of_nonneg (fun l => (hpp l).le) (hω i)) fun h => hω0 i ?_
      exact eq_zero_of_dot_nonpos hpp (hω i) h.symm.le
    obtain ⟨h1, h2, h3⟩ := hsupp i m (hmi i) p (hKQ hp)
    rw [dotProduct_smul, smul_eq_mul]
    refine dualUtility_demand hQc (hgc i) (hKQ hp) (hKS hp).2 (fun l => (h1 l).le) h2
      (fun q hq => (h3 q hq).2) ?_ ?_ (mul_pos hm0 hinc)
    · intro v hv
      have hc : ∀ l, ∀ᶠ t in 𝓝 (0 : ℝ), η / 2 < (p + t • v) l := by
        intro l
        have hc' : Continuous fun t : ℝ => (p + t • v) l := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
        refine continuousAt_const.eventually_lt hc'.continuousAt ?_
        have := hle p (Set.mem_insert_of_mem _ hp) l
        simp only [zero_smul, add_zero]
        linarith
      filter_upwards [eventually_all.2 hc] with t ht
      refine ⟨fun l => (ht l).le, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hv, mul_zero, add_zero, (hKS hp).2]
    · intro v _
      have h4 := ((hasDerivAt_line (hzd i p hpp) v).const_mul (1 / m)).add
        (mantelBase_hasDerivAt hn hB (fun l => A l i) hpp v)
      have h5 : -(v ⬝ᵥ X i p) = 1 / m * (v ⬝ᵥ gradVec (z i) p) +
          -(v ⬝ᵥ mantelBaseX (A * W) (fun l => A l i) p) := by
        simp only [hX, mantelX, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [h5]
      exact h4
  refine ⟨fun i => ⟨_, hdem i⟩, ?_⟩
  -- aggregation
  funext j
  have h1 : ∀ i, indivExcess
      (fun x y : nonnegOrthant n => dualUtility Q (g i) y ≤ dualUtility Q (g i) x) (m • ω i) p j =
        m * ((p ⬝ᵥ W i) * mantelBaseX (A * W) (fun l => A l i) p j) - m * W i j -
          (p ⬝ᵥ W i) * gradVec (z i) p j := by
    intro i
    have h2 : (m * (p ⬝ᵥ ω i)) • X i p = m • ω i + ((m * (p ⬝ᵥ ω i)) • X i p - m • ω i) := by
      rw [add_sub_cancel]
    rw [indivExcess_of_eq ((hdem i).trans (congrArg _ h2))]
    simp only [hX, mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change _ = m * ((p ⬝ᵥ ω i) * _) - m * ω i j - (p ⬝ᵥ ω i) * _
    field_simp
    ring
  rw [Economy.excess, Finset.sum_apply]
  simp only [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_income_base hn hB hA1 hpp j, sub_self, zero_sub,
    sum_income_grad hzw hpp (fun i => hzd i p hpp) j, neg_neg, hrec p j, homExt_eq Z (hKS hp).2]

/-- A matrix with the properties needed in the proof of Theorem 9.4: `(δₗᵢ + 1) / (n + 1)`. -/
noncomputable def mantelMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l i => ((if l = i then 1 else 0) + 1) / ((n : ℝ) + 1)

theorem mantelMatrix_spec (n : ℕ) : (∀ l i, 0 < mantelMatrix n l i) ∧
    (∀ i, ∑ l, mantelMatrix n l i = 1) ∧ ∀ v, (mantelMatrix n).mulVec v = 0 → v = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun l i => ?_, fun i => ?_, fun v hv => ?_⟩
  · simp only [mantelMatrix, Matrix.of_apply]
    split_ifs <;> positivity
  · simp only [mantelMatrix, Matrix.of_apply]
    rw [← Finset.sum_div, div_eq_one_iff_eq hn.ne', Finset.sum_add_distrib]
    simp [add_comm]
  · have h1 : ∀ l, v l + ∑ i, v i = 0 := by
      intro l
      have h2 : (mantelMatrix n).mulVec v l = (v l + ∑ i, v i) / (n + 1) := by
        simp only [Matrix.mulVec, dotProduct, mantelMatrix, Matrix.of_apply]
        rw [add_div, Finset.sum_div]
        have h3 : ∀ i, ((if l = i then (1 : ℝ) else 0) + 1) / ((n : ℝ) + 1) * v i =
            (if l = i then v i / (n + 1) else 0) + v i / (n + 1) := fun i => by
          split_ifs <;> ring
        simp only [h3, Finset.sum_add_distrib]
        simp
      have h4 := congrFun hv l
      rw [h2, Pi.zero_apply, div_eq_zero_iff] at h4
      exact h4.resolve_right hn.ne'
    have h5 : (∑ i, v i) + n * ∑ i, v i = 0 := by
      have := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
        fun l _ => h1 l
      rw [Finset.sum_add_distrib] at this
      simpa using this
    have h6 : ∑ i, v i = 0 := by
      have : ((n : ℝ) + 1) * ∑ i, v i = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    funext l
    have := h1 l
    rw [h6, add_zero] at this
    exact this

/-- **Theorem 9.4** (Mantel, 1976; Chambers-Echenique, p. 134). Suppose that `Z` is a `C²` function
on the interior of the simplex satisfying Walras' law, and let `K ⊆ int Δ` be compact. Then there is
an exchange economy with `n` consumers whose preferences are continuous, convex, homothetic and
monotonic, such that the sum of the individual excess demand functions coincides with `Z` on `K`.
Demand is single-valued at the prices in `K`, preferences are strictly monotonic as well, and, as in
the proof, consumer `i` owns `m` units of good `i` only, where `m` is any large enough number. -/
theorem theorem_9_4 {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ContDiffOn ℝ 2 Z (priceSimplexInt n)) (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Z p = 0)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKS : K ⊆ priceSimplexInt n) :
    ∃ m₀ > (0 : ℝ), ∀ m ≥ m₀, ∃ E : Economy (Fin n) n,
      (∀ i, HomotheticRegular (E.pref i) ∧ StrictlyMonotonicPref (E.pref i)) ∧
        (∀ i, E.endow i = m • (Pi.single i 1 : Fin n → ℝ)) ∧
          ∀ p ∈ K, E.SingleValuedAt p ∧ E.excess p = Z p := by
  obtain ⟨h1, h2, h3⟩ := mantelMatrix_spec n
  refine mantel_homothetic hZ hW hK hKS (ω := fun i => Pi.single i 1) (fun i l => ?_) ?_ h1 h2 h3
  · by_cases h : l = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · exact Pi.linearIndependent_single_one (Fin n) ℝ

/-- **An instance of Theorem 9.4** with a nonzero `Z`: two goods, `Z(p) = (p₂, -p₁)` and
`K = {(1/2, 1/2)}`. -/
theorem claim_9_2_instance :
    ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ => ![p 1, -p 0]) (priceSimplexInt 2) ∧
      (∀ p ∈ priceSimplexInt 2, p ⬝ᵥ (![p 1, -p 0] : Fin 2 → ℝ) = 0) ∧
        IsCompact ({![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ)) ∧
          ({![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ)) ⊆ priceSimplexInt 2 ∧
            (![(![1 / 2, 1 / 2] : Fin 2 → ℝ) 1, -(![1 / 2, 1 / 2] : Fin 2 → ℝ) 0] :
              Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, fun p _ => ?_, isCompact_singleton, ?_, fun h => ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).neg.contDiffOn
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro p rfl
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · have := congrFun h 0
    norm_num at this

/-! ### The computations of page 135 -/

/-- **Differentiated Walras' law** (Chambers-Echenique, p. 135): `Z(p) + ∑ᵢ pᵢ ∇Zᵢ(p) = 0`, where
`Z` is extended to be homogeneous of degree zero. -/
theorem claim_9_2_derivative_walras (hn : 0 < n) {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ContDiffOn ℝ 2 Z (priceSimplexInt n)) (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Z p = 0)
    {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    homExt Z p + ∑ i, p i • gradVec (fun q => homExt Z q i) p = 0 := by
  have h1 := fun j => sum_income_grad (z := fun i q => homExt Z q i)
    (W := fun i => Pi.single i 1) (fun q hq => by
      simp only [dotProduct_single_one]
      exact homExt_walras hn hW hq) hp
    (fun i => ((contDiffOn_pi.1 (homExt_contDiffOn hn hZ) i).differentiableOn
      two_ne_zero).differentiableAt (isOpen_strictlyPositive.mem_nhds hp)) j
  funext j
  have h2 := h1 j
  have h3 : ∑ i, homExt Z p i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = homExt Z p j := by
    simp [Pi.single_apply]
  simp only [dotProduct_single_one, h3] at h2
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply]
  ring

/-- **Aggregate excess demand** (Chambers-Echenique, p. 135): with `dⁱ(p) = -(m pᵢ) ∇gⁱ(p)` the sum
of the demands minus `m 1` is `Z(p)`, for every `m > 0` and `p ≫ 0`. -/
theorem claim_9_2_aggregate (hn : 0 < n) {Z : (Fin n → ℝ) → Fin n → ℝ}
    (hZ : ContDiffOn ℝ 2 Z (priceSimplexInt n)) (hW : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Z p = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ l i, 0 < A l i) (hA1 : ∀ i, ∑ l, A l i = 1)
    {m : ℝ} (hm : 0 < m) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    ∑ i, (m * p i) • mantelX A (fun l => A l i) (fun q => homExt Z q i) m p -
      m • (fun _ => (1 : ℝ)) = homExt Z p := by
  have h1 := claim_9_2_derivative_walras hn hZ hW hp
  have h2 := fun j => sum_income_base hn (A := A) (W := 1) (by simpa using hA) hA1 hp j
  funext j
  have h3 := congrFun h1 j
  have h4 := h2 j
  have h5 : ∀ i, p ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) i = p i := fun i => by
    simp [dotProduct, Matrix.one_apply]
  have h6 : ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by simp [Matrix.one_apply]
  simp only [h5, h6, Matrix.mul_one] at h4
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
  have h7 : ∀ i, m * p i * mantelX A (fun l => A l i) (fun q => homExt Z q i) m p j =
      m * (p i * mantelBaseX A (fun l => A l i) p j) -
        p i * gradVec (fun q => homExt Z q i) p j := fun i => by
    simp only [mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h7,
    Finset.sum_sub_distrib, ← Finset.mul_sum, h4]
  linarith

/-- **The conditions on `A` are not enough for the proof** (Chambers-Echenique, p. 134). The book
asks that the columns of `A` be linearly independent with sum one. (i) The identity matrix has these
properties; for the `C²` function `Z(p) = (p₂, -p₁)` with Walras' law and the compact set
`K = {p ∈ Δ : pₗ ≥ 1/4}` the function `g¹` is then not convex on `K'` for any `m > 0`. (ii) The
matrix with rows `(2, -1)`, `(-1, 2)` has these properties, and `(A p)₁ < 0` at `p = (1/4, 3/4)`,
so that `log (A p)` is not defined. -/
theorem claim_9_2_positive_entries_needed :
    (∀ m : ℝ, 0 < m → ¬ ConvexOn ℝ
      {p : Fin 2 → ℝ | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ simplexAtLeast 2 (1 / 4)}
      (mantelG (1 : Matrix (Fin 2) (Fin 2) ℝ) (Pi.single 0 1)
        (fun p => homExt (fun q => ![q 1, -q 0]) p 0) m)) ∧
      ((!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
        (∀ i, ∑ l, (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) l i = 1) ∧
          (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∈ priceSimplexInt 2 ∧
            (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1 / 4, 3 / 4] 0 < 0) := by
  refine ⟨fun m hm hcon => ?_, ?_, ?_, ?_, ?_⟩
  · have hval : ∀ t : ℝ, mantelG (1 : Matrix (Fin 2) (Fin 2) ℝ) (Pi.single 0 1)
        (fun p => homExt (fun q => ![q 1, -q 0]) p 0) m ![1, t] = 1 / m * ((1 + t)⁻¹ * t) := by
      intro t
      simp [mantelG, mantelBase, homExt, Fin.sum_univ_two]
    have hmem : ∀ t : ℝ, 1 ≤ t → t ≤ 3 → (![1, t] : Fin 2 → ℝ) ∈
        {p : Fin 2 → ℝ | StrictlyPositive p ∧
          (∑ l, p l)⁻¹ • p ∈ simplexAtLeast 2 (1 / 4)} := by
      intro t h1 h3
      have h0 : 0 < 1 + t := by linarith
      refine ⟨fun l => ?_, fun l => ?_, ?_⟩
      · fin_cases l
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ← div_eq_inv_mul]
        rw [le_div_iff₀ h0]
        fin_cases l
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linarith
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [← mul_add, inv_mul_cancel₀ h0.ne']
    have h1 := hcon.2 (hmem 1 le_rfl (by norm_num)) (hmem 3 (by norm_num) le_rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 : (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1, 3] = ![1, 2] := by
      funext l
      fin_cases l <;> norm_num
    rw [h2, hval, hval, hval] at h1
    have h3 : 0 < m⁻¹ := inv_pos.2 hm
    simp only [smul_eq_mul] at h1
    norm_num at h1
    linarith
  · norm_num [Matrix.det_fin_two]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · refine ⟨fun l => ?_, ?_⟩
    · fin_cases l <;> norm_num
    · norm_num [Fin.sum_univ_two]
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Remark 9.5 -/

theorem simplexInt_line {p v : Fin n → ℝ} (hp : p ∈ priceSimplexInt n) (hv : ∑ l, v l = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ priceSimplexInt n := by
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have h7 : ∀ᶠ t in 𝓝 (0 : ℝ), StrictlyPositive (p + t • v) :=
    (isOpen_strictlyPositive.preimage hc).mem_nhds (by
      rw [Set.mem_preimage, zero_smul, add_zero]
      exact hp.1)
  filter_upwards [h7] with t ht
  refine ⟨ht, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hv, mul_zero, add_zero, hp.2]

theorem priceSimplex_isCompact : IsCompact (priceSimplex n) := by
  have e : priceSimplex n =
      Set.Icc (fun _ => 0) (fun _ => 1) ∩ {p : Fin n → ℝ | ∑ l, p l = 1} := by
    ext p
    refine ⟨fun hp => ⟨⟨hp.1, fun l => ?_⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    have := Finset.single_le_sum (f := p) (fun l _ => hp.1 l) (Finset.mem_univ l)
    rw [hp.2] at this
    exact this
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem mulVec_pos_of_simplex {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ l i, 0 < A l i)
    {q : Fin n → ℝ} (hq : q ∈ priceSimplex n) (l : Fin n) : 0 < A.mulVec q l := by
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < q k := Finset.exists_lt_of_sum_lt (f := fun _ => 0)
    (by rw [hq.2]; simp)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hA l j).le (hq.1 j))
    ⟨k, Finset.mem_univ k, mul_pos (hA l k) hk⟩

theorem mantelBase_continuousOn_simplex {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ l i, 0 < A l i)
    (a : Fin n → ℝ) : ContinuousOn (mantelBase A a) (priceSimplex n) :=
  (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
    ((mulVec_continuous A l).continuousOn.log
      fun _ hq => (mulVec_pos_of_simplex hA hq l).ne')).neg

/-- **Remark 9.5, corrected** (Chambers-Echenique, p. 136). Take `gⁱ(p) = -aᵢ · log (A p)` in the
construction and the endowments `m 1ᵢ`, `m > 0`. In the resulting economy preferences are
continuous, convex, homothetic and monotonic, and *every* price `p ≫ 0` is an equilibrium price.
(The book prints `gⁱ = aᵢ · log (A p)`, without the minus sign, and "all prices are zero".) The
preferences are those represented by the dual utilities over the whole simplex, so that they do not
depend on a compact set `K`. -/
theorem remark_9_5 (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ l i, 0 < A l i)
    (hA1 : ∀ i, ∑ l, A l i = 1) {m : ℝ} (hm : 0 < m) :
    ∃ E : Economy (Fin n) n,
      (∀ i x y, E.pref i x y ↔
        dualUtility (priceSimplex n) (mantelBase A fun l => A l i) y ≤
          dualUtility (priceSimplex n) (mantelBase A fun l => A l i) x) ∧
        (∀ i, HomotheticRegular (E.pref i)) ∧
          (∀ i, E.endow i = m • (Pi.single i 1 : Fin n → ℝ)) ∧
            ∀ p, StrictlyPositive p → E.SingleValuedAt p ∧ E.IsEquilibriumPrice p := by
  have hApos : ∀ q ∈ priceSimplex n, ∀ l, 0 < A.mulVec q l := fun q hq l =>
    mulVec_pos_of_simplex hA hq l
  have hgc : ∀ i, ContinuousOn (mantelBase A fun l => A l i) (priceSimplex n) := fun i =>
    mantelBase_continuousOn_simplex hA _
  have hones : StrictlyPositive (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  have hne : (priceSimplex n).Nonempty :=
    ⟨_, priceSimplexInt_subset (normalize_simplex hn hones).2⟩
  have hendow : ∀ i, m • (Pi.single i 1 : Fin n → ℝ) ∈ nonnegOrthant n := fun i l =>
    mul_nonneg hm.le (by
      by_cases h : l = i
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h])
  refine ⟨⟨fun i x y => dualUtility (priceSimplex n) (mantelBase A fun l => A l i) y ≤
      dualUtility (priceSimplex n) (mantelBase A fun l => A l i) x,
      fun i => m • Pi.single i 1, hendow⟩, fun i x y => Iff.rfl,
    fun i => dualUtility_regular priceSimplex_isCompact hne le_rfl (hgc i), fun i => rfl,
    fun p hp => ?_⟩
  obtain ⟨hs, hpS⟩ := normalize_simplex hn hp
  set s := (∑ l, p l)⁻¹
  -- demand at the normalized price
  have hdem : ∀ i, demandSet
      (fun x y : nonnegOrthant n => dualUtility (priceSimplex n) (mantelBase A fun l => A l i) y ≤
        dualUtility (priceSimplex n) (mantelBase A fun l => A l i) x) p
      (p ⬝ᵥ m • (Pi.single i 1 : Fin n → ℝ)) =
        {(m * (s * p i)) • mantelBaseX A (fun l => A l i) (s • p)} := by
    intro i
    have h1 : p ⬝ᵥ m • (Pi.single i 1 : Fin n → ℝ) = m * p i := by
      rw [dotProduct_smul, dotProduct_single_one, smul_eq_mul]
    rw [h1, ← demandSet_smul _ _ _ hs, show s * (m * p i) = m * (s * p i) by ring]
    refine dualUtility_demand priceSimplex_isCompact (hgc i) (priceSimplexInt_subset hpS) hpS.2
      (fun l => (mantelBaseX_pos hn hA (fun l => hA l i) hpS.1 l).le)
      (dot_mantelBaseX hn hA (hA1 i) hpS.1) (fun q hq => ?_) (fun v hv => ?_)
      (fun v _ => mantelBase_hasDerivAt hn hA _ hpS.1 v) (mul_pos hm (mul_pos hs (hp i)))
    · -- weighted arithmetic-geometric mean inequality
      have h2 : ∀ l, 0 < A.mulVec q l / A.mulVec (s • p) l := fun l =>
        div_pos (hApos q hq l) (mulVec_pos hA hn hpS.1 l)
      have h3 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun l => A l i)
        (fun l => A.mulVec q l / A.mulVec (s • p) l) (fun l _ => (hA l i).le) (hA1 i)
        fun l _ => (h2 l).le
      have h4 : Real.exp (mantelBase A (fun l => A l i) (s • p) -
          mantelBase A (fun l => A l i) q) =
            ∏ l, (A.mulVec q l / A.mulVec (s • p) l) ^ A l i := by
        simp only [Real.rpow_def_of_pos (h2 _), ← Real.exp_sum]
        congr 1
        simp only [mantelBase]
        rw [neg_sub_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Real.log_div (hApos q hq l).ne' (mulVec_pos hA hn hpS.1 l).ne']
        ring
      have h5 : q ⬝ᵥ mantelBaseX A (fun l => A l i) (s • p) =
          ∑ l, A l i * (A.mulVec q l / A.mulVec (s • p) l) := by
        simp only [dotProduct, mantelBaseX, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        generalize A.mulVec (s • p) l = d
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4, h5]
      exact h3
    · filter_upwards [simplexInt_line hpS hv] with t ht using priceSimplexInt_subset ht
  refine ⟨fun i => ⟨_, hdem i⟩, hp, ?_⟩
  funext j
  have h1 := sum_income_base hn (A := A) (W := 1) (by simpa using hA) hA1 hpS.1 j
  have h5 : ∀ i, (s • p) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) i = s * p i := fun i => by
    simp [dotProduct, Matrix.one_apply]
  have h6 : ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by simp [Matrix.one_apply]
  simp only [h5, h6, Matrix.mul_one] at h1
  have h7 : ∀ i, demandFn
      (fun x y : nonnegOrthant n => dualUtility (priceSimplex n) (mantelBase A fun l => A l i) y ≤
        dualUtility (priceSimplex n) (mantelBase A fun l => A l i) x) p
      (p ⬝ᵥ m • (Pi.single i 1 : Fin n → ℝ)) =
        (m * (s * p i)) • mantelBaseX A (fun l => A l i) (s • p) := fun i =>
    demandFn_of_eq (hdem i)
  simp only [Economy.excess, indivExcess, h7, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, mul_assoc m, ← Finset.mul_sum, Pi.zero_apply]
  simp only [mul_assoc] at h1 ⊢
  rw [h1]
  simp [Pi.single_apply]

end CE.GeneralEquilibrium
