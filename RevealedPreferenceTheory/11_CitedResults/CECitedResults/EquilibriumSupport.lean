/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.EquilibriumDual
import MWGPositiveEquilibriumTheory.Existence

/-!
# Dual consumers near a Cobb-Douglas consumer

An auxiliary module for the theorem of Mas-Colell (1977) cited by Chambers and Echenique,
*Revealed Preference Theory*, pp. 132 and 141.

* `cobbDouglas_dual`: the function `-∑ αₗ log pₗ` with the demand `αₗ / pₗ` is a dual consumer.
* `mantel_support_simplex`: the function `(1/m) z + g₀` of Mantel's proof (Theorem 9.4), for large
  `m`, on the whole of `int Δ`. In `07_GeneralEquilibrium` this is shown on compact subsets of
  `int Δ`; here `z` is `C²` up to the boundary of the simplex, and the estimates are uniform.
* `mixed_dual`: a convex combination of such a function and a Cobb-Douglas one is a dual consumer.
-/

namespace CE.CitedResults

open CE.Foundations CE.GeneralEquilibrium MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

theorem simplexInt_le_one {p : Fin n → ℝ} (hp : p ∈ priceSimplexInt n) (l : Fin n) : p l ≤ 1 := by
  have := Finset.single_le_sum (f := p) (fun l _ => (hp.1 l).le) (Finset.mem_univ l)
  rwa [hp.2] at this

/-! ### The Cobb-Douglas consumer -/

/-- The logarithm of the indirect utility of a Cobb-Douglas consumer at income one, up to a
constant. -/
noncomputable def cobbG (α p : Fin n → ℝ) : ℝ := -∑ l, α l * Real.log (p l)

/-- The Cobb-Douglas demand at income one. -/
noncomputable def cobbX (α p : Fin n → ℝ) : Fin n → ℝ := fun l => α l / p l

/-- **A concrete dual consumer**: the Cobb-Douglas consumer with weights `α ≫ 0` of sum one. -/
theorem cobbDouglas_dual (hn : 0 < n) {α : Fin n → ℝ} (hα : StrictlyPositive α)
    (hα1 : ∑ l, α l = 1) : DualConsumer (cobbG α) (cobbX α) := by
  have hterm : ∀ q ∈ priceSimplexInt n, ∀ l, 0 ≤ -(α l * Real.log (q l)) := fun q hq l => by
    have := mul_nonneg (hα l).le (neg_nonneg.2 (Real.log_nonpos (hq.1 l).le
      (simplexInt_le_one hq l)))
    linarith
  refine ⟨?_, fun M => ?_, fun p hp v _ => ?_, fun p hp => ?_, fun p hp q hq => ?_⟩
  · exact (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
      ((continuous_apply l).continuousOn.log fun p hp => (hp.1 l).ne')).neg
  · obtain ⟨a, ha, haα⟩ := exists_pos_le_all hα
    refine ⟨Real.exp (-(max M 0 / a)), Real.exp_pos _, ?_⟩
    rintro q hq ⟨l, hl⟩
    have h1 : Real.log (q l) < -(max M 0 / a) := (Real.log_lt_iff_lt_exp (hq.1 l)).2 hl
    have h2 : -(α l * Real.log (q l)) ≤ cobbG α q := by
      rw [cobbG, ← Finset.sum_neg_distrib]
      exact Finset.single_le_sum (f := fun l => -(α l * Real.log (q l)))
        (fun l _ => hterm q hq l) (Finset.mem_univ l)
    have h3 : 0 ≤ max M 0 / a := div_nonneg (le_max_right _ _) ha.le
    have h4 : max M 0 = a * (max M 0 / a) := by field_simp
    have h5 := mul_le_mul_of_nonneg_right (haα l) h3
    have h6 := mul_le_mul_of_nonneg_left h1.le (hα l).le
    linarith [le_max_left M 0]
  · have h1 : ∀ l, HasDerivAt (fun t : ℝ => α l * Real.log ((p + t • v) l))
        (α l * (v l / p l)) 0 := by
      intro l
      have h2 : HasDerivAt (fun t : ℝ => p l + t * v l) (v l) 0 := by
        simpa using (hasDerivAt_mul_const (x := (0 : ℝ)) (v l)).const_add (p l)
      have h3 := h2.log (by simpa using (hp.1 l).ne')
      simp only [zero_mul, add_zero] at h3
      exact h3.const_mul (α l)
    have h4 := (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h1 l).neg
    have h5 : ∑ l, α l * (v l / p l) = v ⬝ᵥ cobbX α p :=
      Finset.sum_congr rfl fun l _ => by simp only [cobbX]; ring
    rw [h5] at h4
    exact h4
  · rw [← hα1]
    exact Finset.sum_congr rfl fun l _ => mul_div_cancel₀ _ (hp.1 l).ne'
  · set T := q ⬝ᵥ cobbX α p with hT
    have hT0 : 0 < T := dot_pos_of_pos hn hq.1 fun l => div_pos (hα l) (hp.1 l)
    rw [← Real.le_log_iff_exp_le hT0]
    have h1 : ∀ l, α l * Real.log (q l) - α l * Real.log (p l) ≤
        α l * Real.log T + (q l * (α l / p l) / T - α l) := by
      intro l
      have h2 : 0 < q l / p l := div_pos (hq.1 l) (hp.1 l)
      have h3 := Real.log_le_sub_one_of_pos (div_pos h2 hT0)
      rw [Real.log_div h2.ne' hT0.ne', Real.log_div (hq.1 l).ne' (hp.1 l).ne'] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (hα l).le
      have h5 : q l * (α l / p l) / T = α l * (q l / p l / T) := by ring
      rw [h5]
      linarith
    have h6 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
    have h7 : ∑ l, q l * (α l / p l) = T := rfl
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, hα1, h7, div_self hT0.ne'] at h6
    simp only [cobbG]
    linarith

/-! ### Mantel's functions up to the boundary of the simplex -/

/-- **Mantel's estimate on all of `int Δ`.** Let `z` be homogeneous of degree zero and `C²` on the
half-space `∑ pₗ > 0`, which contains the closed simplex. For large `m` the function
`g = (1/m) z + g₀` and `X = -∇g` satisfy `X ≥ 0`, `p · X(p) = 1` and `exp (g(p) - g(q)) ≤ q · X(p)`
for all `p, q ∈ int Δ`. -/
theorem mantel_support_simplex (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ l j, 0 < B l j) (hinj : ∀ v, B.mulVec v = 0 → v = 0) {a : Fin n → ℝ}
    (ha : ∀ l, 0 < a l) (ha1 : ∑ l, a l = 1) {z : (Fin n → ℝ) → ℝ}
    (hz : ContDiffOn ℝ 2 z {p | 0 < ∑ l, p l})
    (hh : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → z (t • p) = z p) :
    ∃ m₀ > 0, ∀ m ≥ m₀, ∀ p ∈ priceSimplexInt n, (∀ j, 0 ≤ mantelX B a z m p j) ∧
      p ⬝ᵥ mantelX B a z m p = 1 ∧ ∀ q ∈ priceSimplexInt n,
        Real.exp (mantelG B a z m p - mantelG B a z m q) ≤ q ⬝ᵥ mantelX B a z m p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hOo : IsOpen {p : Fin n → ℝ | 0 < ∑ l, p l} :=
    isOpen_lt continuous_const (by fun_prop)
  -- bounds for the entries of the matrix
  obtain ⟨⟨l₀, j₀⟩, hb0⟩ := Finite.exists_min fun x : Fin n × Fin n => B x.1 x.2
  set b := B l₀ j₀ with hb
  have hb' : 0 < b := hB _ _
  have hbB : ∀ l j, b ≤ B l j := fun l j => hb0 (l, j)
  obtain ⟨⟨l₁, j₁⟩, hβ0⟩ := Finite.exists_max fun x : Fin n × Fin n => B x.1 x.2
  set β := B l₁ j₁ with hβ
  have hβ' : 0 < β := hB _ _
  have hBβ : ∀ l j, B l j ≤ β := fun l j => hβ0 (l, j)
  have hBp : ∀ p ∈ priceSimplexInt n, ∀ l, b ≤ B.mulVec p l ∧ B.mulVec p l ≤ β := by
    intro p hp l
    constructor
    · calc b = ∑ j, b * p j := by rw [← Finset.mul_sum, hp.2, mul_one]
        _ ≤ B.mulVec p l := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hbB l j) (hp.1 j).le
    · calc B.mulVec p l = ∑ j, B l j * p j := rfl
        _ ≤ ∑ j, β * p j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hBβ l j) (hp.1 j).le
        _ = β := by rw [← Finset.mul_sum, hp.2, mul_one]
  set xl := b / β with hxl'
  set xu := β / b with hxu'
  have hxl : 0 < xl := div_pos hb' hβ'
  have hxu0 : 0 < xu := div_pos hβ' hb'
  have hXl : ∀ p ∈ priceSimplexInt n, ∀ j, xl ≤ mantelBaseX B a p j := by
    intro p hp j
    calc xl = ∑ l, a l * xl := by rw [← Finset.sum_mul, ha1, one_mul]
      _ ≤ mantelBaseX B a p j := Finset.sum_le_sum fun l _ => by
        have h0 := hb'.trans_le (hBp p hp l).1
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div₀ (hB l j).le (hbB l j) h0 (hBp p hp l).2) (ha l).le
  have hXu : ∀ p ∈ priceSimplexInt n, ∀ j, mantelBaseX B a p j ≤ xu := by
    intro p hp j
    calc mantelBaseX B a p j ≤ ∑ l, a l * xu := Finset.sum_le_sum fun l _ => by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hβ'.le (hBβ l j) hb' (hBp p hp l).1) (ha l).le
      _ = xu := by rw [← Finset.sum_mul, ha1, one_mul]
  -- a bound for the gradient of `z` on the closed simplex
  have hΔO : priceSimplex n ⊆ {p : Fin n → ℝ | 0 < ∑ l, p l} := fun p hp => by
    change 0 < ∑ l, p l
    rw [hp.2]
    exact one_pos
  have hΔc : IsCompact (priceSimplex n) :=
    MWG.PositiveEquilibriumTheory.isCompact_priceSimplex n
  obtain ⟨G', hG'⟩ := hΔc.exists_bound_of_continuousOn ((gradVec_continuousOn hOo hz).mono hΔO)
  set G := |G'|
  have hG0 : 0 ≤ G := abs_nonneg _
  have hG : ∀ p ∈ priceSimplexInt n, ∀ j, |gradVec z p j| ≤ G := fun p hp j =>
    ((norm_le_pi_norm (gradVec z p) j).trans
      (hG' p (priceSimplexInt_subset hp))).trans (le_abs_self _)
  -- a compact convex set of prices that contains the rescaled prices
  set S := 2 / xl + 1 with hS
  set r₀ := 1 / (xu + G + 1) with hr₀
  have hr0 : 0 < r₀ := by positivity
  have hr1 : r₀ ≤ 1 := by
    rw [hr₀, div_le_one (by positivity)]
    linarith
  set C : Set (Fin n → ℝ) := {p | (∀ l, 0 ≤ p l) ∧ r₀ ≤ ∑ l, p l ∧ ∑ l, p l ≤ S} with hCdef
  have hCO : C ⊆ {p : Fin n → ℝ | 0 < ∑ l, p l} := fun p hp => hr0.trans_le hp.2.1
  have hCconv : Convex ℝ C := by
    intro p hp q hq s t hs ht hst
    have e : ∑ l, (s • p + t • q) l = s * ∑ l, p l + t * ∑ l, q l := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    refine ⟨fun l => add_nonneg (mul_nonneg hs (hp.1 l)) (mul_nonneg ht (hq.1 l)), ?_, ?_⟩
    · rw [e]
      have h1 := mul_le_mul_of_nonneg_left hp.2.1 hs
      have h2 := mul_le_mul_of_nonneg_left hq.2.1 ht
      have h3 : s * r₀ + t * r₀ = r₀ := by rw [← add_mul, hst, one_mul]
      linarith
    · rw [e]
      have h1 := mul_le_mul_of_nonneg_left hp.2.2 hs
      have h2 := mul_le_mul_of_nonneg_left hq.2.2 ht
      have h3 : s * S + t * S = S := by rw [← add_mul, hst, one_mul]
      linarith
  have hCc : IsCompact C := by
    refine (isCompact_Icc (a := fun _ : Fin n => (0 : ℝ)) (b := fun _ => S)).of_isClosed_subset
      ?_ ?_
    · have e : C = (⋂ l, {p : Fin n → ℝ | 0 ≤ p l}) ∩
          ({p | r₀ ≤ ∑ l, p l} ∩ {p | ∑ l, p l ≤ S}) := by
        ext p
        simp [hCdef]
      rw [e]
      exact (isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const))
    · intro p hp
      exact ⟨hp.1, fun l => (Finset.single_le_sum (f := p) (fun l _ => hp.1 l)
        (Finset.mem_univ l)).trans hp.2.2⟩
  have hS1 : 1 ≤ S := by
    have : 0 < 2 / xl := by positivity
    linarith
  have hQC : ∀ p ∈ priceSimplexInt n, p ∈ C := fun p hp =>
    ⟨fun l => (hp.1 l).le, by rw [hp.2]; exact hr1, by rw [hp.2]; exact hS1⟩
  obtain ⟨c, hc, hbase⟩ := mantelBase_quad hn hB hinj ha S
  obtain ⟨γ, hγ0, hsm⟩ := smooth_quad hOo hz hCc hCconv hCO
  refine ⟨max 1 (max (2 * G / xl) (γ / c)), lt_max_of_lt_left one_pos, fun m hm p hp => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hm2 : 2 * G / xl ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : γ / c ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hpp : StrictlyPositive p := hp.1
  -- bounds for `X`
  have hGm : ∀ j, |1 / m * gradVec z p j| ≤ G / m := fun j => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hG p hp j) hm0.le
  have hGm2 : G / m ≤ xl / 2 := by
    rw [div_le_iff₀ hxl] at hm2
    rw [div_le_iff₀ hm0]
    linarith
  have hGm1 : G / m ≤ G := div_le_self hG0 hm1
  have hXlo : ∀ j, xl / 2 ≤ mantelX B a z m p j := fun j => by
    have h1 := hXl p hp j
    have h2 := (abs_le.1 (hGm j)).2
    simp only [mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hXhi : ∀ j, mantelX B a z m p j ≤ xu + G := fun j => by
    have h1 := hXu p hp j
    have h2 := (abs_le.1 (hGm j)).1
    simp only [mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hpX : p ⬝ᵥ mantelX B a z m p = 1 := by
    rw [mantelX, dotProduct_sub, dotProduct_smul, dot_mantelBaseX hn hB ha1 hpp,
      dot_gradVec_of_homogeneous ((hz.differentiableOn two_ne_zero).differentiableAt
        (hOo.mem_nhds (hCO (hQC p hp)))) (hh p hpp), smul_zero, sub_zero]
  refine ⟨fun j => (half_pos hxl).le.trans (hXlo j), hpX, fun q hq => ?_⟩
  set X := mantelX B a z m p
  -- the inequality on `C`
  have hkey : ∀ r ∈ C, StrictlyPositive r →
      mantelG B a z m p + 1 - r ⬝ᵥ X ≤ mantelG B a z m r := by
    intro r hr hrp
    have h1 := hbase p r hpp hrp (hQC p hp).2.2 hr.2.2
    have h2 := (abs_le.1 (hsm p (hQC p hp) r hr)).1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / m)
    have h4 : 1 / m * γ ≤ c := by
      rw [div_le_iff₀ hc] at hm3
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖r - p‖)
    have h6 : (r - p) ⬝ᵥ X = r ⬝ᵥ X - 1 := by rw [sub_dotProduct, hpX]
    have h7 : (r - p) ⬝ᵥ X = (r - p) ⬝ᵥ mantelBaseX B a p -
        1 / m * ((r - p) ⬝ᵥ gradVec z p) := by
      simp only [X, mantelX, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [mantelG]
    nlinarith
  -- rescale `q` to cost one at `X`
  have hqX1 : xl / 2 ≤ q ⬝ᵥ X := by
    calc xl / 2 = ∑ l, q l * (xl / 2) := by rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ q ⬝ᵥ X := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hXlo l) (hq.1 l).le
  have hqX2 : q ⬝ᵥ X ≤ xu + G := by
    calc q ⬝ᵥ X ≤ ∑ l, q l * (xu + G) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hXhi l) (hq.1 l).le
      _ = xu + G := by rw [← Finset.sum_mul, hq.2, one_mul]
  have hqX0 : 0 < q ⬝ᵥ X := (half_pos hxl).trans_le hqX1
  have ht := inv_pos.2 hqX0
  have hrs : ∑ l, ((q ⬝ᵥ X)⁻¹ • q) l = (q ⬝ᵥ X)⁻¹ := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.2, mul_one]
  have hrC : (q ⬝ᵥ X)⁻¹ • q ∈ C := by
    refine ⟨fun l => mul_nonneg ht.le (hq.1 l).le, ?_, ?_⟩
    · rw [hrs, hr₀, one_div]
      exact inv_anti₀ hqX0 (by linarith)
    · rw [hrs]
      have h1 : (q ⬝ᵥ X)⁻¹ ≤ (xl / 2)⁻¹ := inv_anti₀ (half_pos hxl) hqX1
      have h2 : (xl / 2)⁻¹ = 2 / xl := by rw [inv_div]
      rw [hS]
      linarith
  have h1 := hkey _ hrC fun l => mul_pos ht (hq.1 l)
  have h2 : mantelG B a z m ((q ⬝ᵥ X)⁻¹ • q) =
      mantelG B a z m q - Real.log (q ⬝ᵥ X)⁻¹ := by
    simp only [mantelG]
    rw [hh q hq.1 _ ht, mantelBase_smul hn hB ha1 hq.1 ht]
    ring
  rw [h2, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hqX0.ne', Real.log_inv] at h1
  rw [← Real.le_log_iff_exp_le hqX0]
  linarith

/-- **Mixtures.** If `(G, Y)` has all the properties of a dual consumer except that `G` need not
tend to infinity at the boundary, then for `0 < τ ≤ 1` the mixture `(1 - τ) G + τ g` with a dual
consumer `(g, X)` is a dual consumer. -/
theorem mixed_dual (hn : 0 < n) {g G : (Fin n → ℝ) → ℝ} {X Y : (Fin n → ℝ) → Fin n → ℝ}
    (h : DualConsumer g X) (hc : ContinuousOn G (priceSimplexInt n))
    (hd : ∀ p ∈ priceSimplexInt n, ∀ v : Fin n → ℝ, ∑ l, v l = 0 →
      HasDerivAt (fun t : ℝ => G (p + t • v)) (-(v ⬝ᵥ Y p)) 0)
    (hY : ∀ p ∈ priceSimplexInt n, ∀ l, 0 ≤ Y p l)
    (h1 : ∀ p ∈ priceSimplexInt n, p ⬝ᵥ Y p = 1)
    (hs : ∀ p ∈ priceSimplexInt n, ∀ q ∈ priceSimplexInt n, Real.exp (G p - G q) ≤ q ⬝ᵥ Y p)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    DualConsumer (fun p => (1 - τ) * G p + τ * g p) (fun p => (1 - τ) • Y p + τ • X p) := by
  have hτ' : 0 ≤ 1 - τ := sub_nonneg.2 hτ1
  refine ⟨(continuousOn_const.mul hc).add (continuousOn_const.mul h.continuous), fun M => ?_,
    fun p hp v hv => ?_, fun p hp => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨b, hb⟩ := simplexInt_nonempty hn
    set L := G b + 1 - ∑ l, Y b l with hL
    have hlow : ∀ q ∈ priceSimplexInt n, L ≤ G q := by
      intro q hq
      have h2 := (Real.add_one_le_exp _).trans (hs b hb q hq)
      have h3 : q ⬝ᵥ Y b ≤ ∑ l, Y b l := Finset.sum_le_sum fun l _ =>
        mul_le_of_le_one_left (hY b hb l) (simplexInt_le_one hq l)
      linarith
    obtain ⟨ε, hε, hbl⟩ := h.blowsUp ((M - (1 - τ) * L) / τ)
    refine ⟨ε, hε, fun q hq hl => ?_⟩
    have h2 := hbl q hq hl
    rw [div_le_iff₀ hτ] at h2
    have h3 := mul_le_mul_of_nonneg_left (hlow q hq) hτ'
    linarith
  · have h2 := ((hd p hp v hv).const_mul (1 - τ)).add ((h.hasDeriv p hp v hv).const_mul τ)
    have e : -(v ⬝ᵥ ((1 - τ) • Y p + τ • X p)) =
        (1 - τ) * -(v ⬝ᵥ Y p) + τ * -(v ⬝ᵥ X p) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [e]
    exact h2
  · simp only [dotProduct_add, dotProduct_smul, h1 p hp, h.cost p hp, smul_eq_mul]
    ring
  · have h2 := convexOn_exp.2 (Set.mem_univ (G p - G q)) (Set.mem_univ (g p - g q)) hτ' hτ.le
      (sub_add_cancel 1 τ)
    simp only [smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hs p hp q hq) hτ'
    have h4 := mul_le_mul_of_nonneg_left (h.support p hp q hq) hτ.le
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have e : (1 - τ) * G p + τ * g p - ((1 - τ) * G q + τ * g q) =
        (1 - τ) * (G p - G q) + τ * (g p - g q) := by ring
    rw [e]
    linarith

end CE.CitedResults
