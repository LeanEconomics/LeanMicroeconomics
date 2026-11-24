/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.NonlinearContinuum
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The shape of the optimal nonlinear tariff, Exercise 3.7 and Ramsey prices

Tirole, Supplementary Section §3.5.1.2, pp. 156-158 (from "the price-cost margin decreases"),
Exercise 3.7 (p. 157, Answers and Hints p. 165), and §3.5.1.3, p. 158. The model is
`TIOPriceDiscrimination.NonlinearContinuum`.

* p. 156-157: the margin `(1 − F)/(θf)` decreases with the type and with output
  (`claim_3_5_1_2_j`); the marginal price decreases with the type and the tariff is concave
  (`claim_3_5_1_2_k_price`, `claim_3_5_1_2_k`); the average price `T(q)/q` decreases
  (Maskin-Riley, `claim_3_5_1_2_l`, from `footnote_3_54` and `ts_avg_strictAntiOn`); the tariff is
  the lower envelope of its tangents and the menu of tangent two-part tariffs implements it
  (`claim_3_5_1_2_m`); with two types no menu of two-part tariffs implements the optimum
  (`footnote_3_56`, `footnote_3_56_instance`; `TPImplements`,
  `tp_implements_instance`); (3.14') (`eq_3_14_prime`).
* Exercise 3.7: (i) `exercise_3_7_i`, `exercise_3_7_i_cdf`; (ii) `exercise_3_7_ii`;
  (iii) `exercise_3_7_iii` (the optimal tariff `T(q) = ((1 + αc)q − q²/2)/(1 + α)`, optimal among
  all feasible menus) and `exercise_3_7_iii_discount` (quantity discounts).
* p. 156, the hazard-rate list: the normal (`claim_3_5_1_2_h_normal`, any mean and variance,
  Mathlib's `gaussianReal`; via the Mills ratio `hrMills`), the logistic
  (`claim_3_5_1_2_h_logistic`) and the exponential (`claim_3_5_1_2_h_exponential`, constant
  hazard) have nondecreasing hazard rates; the Pareto does NOT (`claim_3_5_1_2_h_pareto`: hazard
  `α/x`, strictly decreasing); truncation to `[a, b]` preserves a nondecreasing hazard rate
  (`claim_3_5_1_2_h_truncation`).
* p. 157, general `V(q, θ)` ("the above theory holds"): under `GVRegular` (sorting condition in
  integrated form, `V` Lipschitz in `θ` on bounded quantity sets), IC menus have nondecreasing
  `q` (`claim_3_5_1_2_o_monotone`) and satisfy the envelope formula
  `U(θ) = U(θ̲) + ∫ ∂V/∂θ(q(u), u) du` (`claim_3_5_1_2_o`); profit equals expected virtual
  surplus less `U(θ̲)` (`claim_3_5_1_2_o_profit`); a nondecreasing pointwise maximiser of the
  virtual surplus gives an optimal feasible menu (`claim_3_5_1_2_p`), with an instance
  `V = [1 − (1 − q)²]/2 + θq`, uniform types on `[2, 3]` (`claim_3_5_1_2_p_instance`).
* p. 158: quantity premia (`claim_3_5_1_2_n`).
* §3.5.1.3: the demand for the `q`th unit and the inverse-elasticity rule give (3.15)
  (`claim_3_5_1_3_a`, `claim_3_5_1_3_b`, `claim_3_5_1_3_c`).

Departures: `T'' < 0` is proved as concavity of `T` (no second derivatives); the two-part-tariff
implementation needs the marginal prices to lie in `[θ̄V'(q(θ̄)), θ̲V'(q(θ̲))]`; Exercise 3.7 has
`θ = −t ≤ 0`, outside Tirole's `0 ≤ θ̲`, which MWG's model allows; (iii) assumes `0 ≤ c ≤ 1`.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory MWG.MechanismDesign

/-! ### Margins, prices and the concave tariff (pp. 156-157) -/

/-- **Claim** (Tirole, pp. 156-157). With a nondecreasing hazard rate and `θ̲ > 0`,
`(1 − F(θ))/(θf(θ))` decreases with `θ`, "and, therefore, decreases with output": along a
nondecreasing schedule `q`, `q(θ₁) < q(θ₂)` implies a weakly smaller margin at `θ₂`. -/
theorem claim_3_5_1_2_j (D : TypeDensity) (hlo : 0 < D.lo)
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi)) :
    AntitoneOn (fun θ => (1 - D.cdf θ) / (θ * D.dens θ)) (Set.Icc D.lo D.hi) ∧
      ∀ q : ℝ → ℝ, MonotoneOn q (Set.Icc D.lo D.hi) → ∀ a ∈ Set.Icc D.lo D.hi,
        ∀ b ∈ Set.Icc D.lo D.hi, q a < q b →
          (1 - D.cdf b) / (b * D.dens b) ≤ (1 - D.cdf a) / (a * D.dens a) := by
  have hr := (claim_3_5_1_2_g D hhaz).1
  have hanti : AntitoneOn (fun θ => (1 - D.cdf θ) / (θ * D.dens θ)) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    have ha0 : 0 < a := hlo.trans_le ha.1
    have hrab := hr ha hb hab
    have hrb : 0 ≤ (1 - D.cdf b) / D.dens b :=
      div_nonneg (oc_one_sub_cdf_nonneg D hb) (D.dens_pos b hb).le
    simp only at hrab ⊢
    rw [mul_comm a, mul_comm b, ← div_div, ← div_div]
    exact div_le_div₀ (hrb.trans hrab) hrab ha0 hab
  refine ⟨hanti, fun q hq a ha b hb hlt => hanti ha hb ?_⟩
  by_contra h
  exact absurd (hq hb ha (le_of_lt (not_le.1 h))) (not_le.2 hlt)

/-- **Claim** (Tirole, p. 157), "from equation 3.15, `dp/dθ < 0`": if the price-cost margin
`(p(θ) − c)/p(θ) = m(θ)` with `c > 0`, `p > 0` and `m` nonincreasing, the marginal price `p` is
nonincreasing in `θ`. -/
theorem claim_3_5_1_2_k_price {c : ℝ} {p m : ℝ → ℝ} {S : Set ℝ} (hc : 0 < c)
    (hp : ∀ θ ∈ S, 0 < p θ) (hm : ∀ θ ∈ S, (p θ - c) / p θ = m θ) (hanti : AntitoneOn m S) :
    AntitoneOn p S := by
  intro a ha b hb hab
  have ea := hm a ha
  have eb := hm b hb
  rw [div_eq_iff (hp a ha).ne'] at ea
  rw [div_eq_iff (hp b hb).ne'] at eb
  have hmab := hanti ha hb hab
  have hpa := hp a ha
  have hpb := hp b hb
  by_contra h
  rw [not_le] at h
  nlinarith [mul_le_mul_of_nonneg_left hmab hpb.le]

/-- **Claim** (Tirole, p. 157), "the payment function is concave": if `q` is continuous and
strictly increasing on `[θ̲, θ̄]`, the tariff `T(·)` has derivative `p(x)` on
`[q(θ̲), q(θ̄)]`, and the marginal price `p(q(θ)) = P(θ)` is nonincreasing in `θ`, then `T` is
concave on `[q(θ̲), q(θ̄)]`. -/
theorem claim_3_5_1_2_k {q Tf pf P : ℝ → ℝ} {lo hi : ℝ} (hlo : lo ≤ hi)
    (hqc : ContinuousOn q (Set.Icc lo hi)) (hqm : StrictMonoOn q (Set.Icc lo hi))
    (hT : ∀ x ∈ Set.Icc (q lo) (q hi), HasDerivAt Tf (pf x) x)
    (hP : ∀ θ ∈ Set.Icc lo hi, pf (q θ) = P θ) (hPa : AntitoneOn P (Set.Icc lo hi)) :
    ConcaveOn ℝ (Set.Icc (q lo) (q hi)) Tf := by
  have hsurj : ∀ x ∈ Set.Icc (q lo) (q hi), ∃ θ ∈ Set.Icc lo hi, q θ = x :=
    fun x hx => intermediate_value_Icc hlo hqc hx
  have hpf : AntitoneOn pf (Set.Icc (q lo) (q hi)) := by
    intro x hx y hy hxy
    obtain ⟨θx, hθx, rfl⟩ := hsurj x hx
    obtain ⟨θy, hθy, rfl⟩ := hsurj y hy
    rw [hP θx hθx, hP θy hθy]
    exact hPa hθx hθy ((hqm.le_iff_le hθx hθy).1 hxy)
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (hT x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hT x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hT x (Set.Ioo_subset_Icc_self hx)).deriv, (hT y (Set.Ioo_subset_Icc_self hy)).deriv]
    exact hpf (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy

/-- A concave function lies below its tangent: `f(x) ≤ f(y) + f'(y)(x − y)` on `S`. -/
theorem ts_tangent_le {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f) {x y d : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hd : HasDerivAt f d y) : f x ≤ f y + d * (x - y) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    nlinarith
  · subst h; simp
  · have := hf.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    nlinarith

/-- **Footnote 54** (Tirole, p. 157). With `V` strictly concave on `q ≥ 0`, `V(0) = 0`,
`q(θ̲) > 0` and `θ̲ > 0`, the slope of `T` at `q(θ̲)` is below the ray through the origin:
`θ̲V'(q(θ̲)) < θ̲V(q(θ̲))/q(θ̲)`. -/
theorem footnote_3_54 {V : ℝ → ℝ} {θl q v : ℝ} (hV : StrictConcaveOn ℝ (Set.Ici 0) V)
    (hV0 : V 0 = 0) (hθ : 0 < θl) (hq : 0 < q) (hv : HasDerivAt V v q) :
    θl * v < θl * (V q / q) := by
  have h := hV.neg.slope_lt_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq hv.neg
  rw [slope_def_field] at h
  simp only [Pi.neg_apply, hV0, neg_zero, sub_zero] at h
  have h' : v < V q / q := by rw [neg_div] at h; linarith
  exact mul_lt_mul_of_pos_left h' hθ

/-- The average of a concave function decreases: if `T` is concave on `[a, b]`, `a > 0`, and the
slope `T'(a)` is below the ray, `T'(a)a < T(a)`, then `T(x)/x` is strictly decreasing on
`[a, b]`. -/
theorem ts_avg_strictAntiOn {T : ℝ → ℝ} {a b τ : ℝ} (hT : ConcaveOn ℝ (Set.Icc a b) T)
    (ha : 0 < a) (hd : HasDerivAt T τ a) (hτ : τ * a < T a) :
    StrictAntiOn (fun x => T x / x) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := ha.trans_le hx.1
  have hy0 : 0 < y := hx0.trans hxy
  have haS : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  set s := slope T x y with hs
  have hsy : s * (y - x) = T y - T x := by
    rw [hs, slope_def_field, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']
  have key : s ≤ τ ∧ T a - s * a ≤ T x - s * x := by
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · subst hax
      exact ⟨hT.slope_le_of_hasDerivAt hx hy hxy hd, le_rfl⟩
    · have h1 : s ≤ slope T x a :=
        hT.slope_anti hx ⟨haS, (ne_of_lt hax)⟩ ⟨hy, (ne_of_gt hxy)⟩ (hax.le.trans hxy.le)
      rw [slope_comm] at h1
      have h2 := hT.slope_le_of_hasDerivAt haS hx hax hd
      refine ⟨h1.trans h2, ?_⟩
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hax)] at h1
      nlinarith
  have hpos : 0 < T x - s * x := by nlinarith [key.1, key.2]
  simp only
  rw [div_lt_div_iff₀ hy0 hx0]
  nlinarith [mul_pos hpos (sub_pos.2 hxy)]

/-- **Claim** (Tirole, p. 157), the Maskin-Riley quantity-discount result: if the optimal tariff
`T` is concave on `[q(θ̲), q̄]` with `q(θ̲) > 0`, the lowest type has no surplus
(`T(q(θ̲)) = θ̲V(q(θ̲))`) and (3.10) holds there (`T'(q(θ̲)) = θ̲V'(q(θ̲))`), with `V` strictly
concave and `V(0) = 0`, then the average price `T(q)/q` strictly decreases with `q`. -/
theorem claim_3_5_1_2_l {V T : ℝ → ℝ} {θl a b v : ℝ} (hV : StrictConcaveOn ℝ (Set.Ici 0) V)
    (hV0 : V 0 = 0) (hθ : 0 < θl) (ha : 0 < a) (hv : HasDerivAt V v a)
    (hT : ConcaveOn ℝ (Set.Icc a b) T) (hTa : T a = θl * V a) (hTd : HasDerivAt T (θl * v) a) :
    StrictAntiOn (fun x => T x / x) (Set.Icc a b) := by
  have h := footnote_3_54 hV hV0 hθ ha hv
  refine ts_avg_strictAntiOn hT ha hTd ?_
  rw [hTa]
  have e : θl * (V a / a) * a = θl * V a := by field_simp
  nlinarith [mul_lt_mul_of_pos_right h ha]

/-- **Claim** (Tirole, p. 157), "a concave function is the lower envelope of its tangents, [so]
the optimal nonlinear payment schedule can also be implemented by offering a menu of two-part
tariffs": the tariff `y` has fixed fee `T(y) − p(y)y` and marginal price `p(y) = T'(y)`.
(a) `T(x) = min_y [T(y) − p(y)y + p(y)x]` on `[a, b]`; (b) if `V` is concave and differentiable
on `q ≥ 0` with `V'(a), V'(b) ≥ 0`, the marginal prices lie in `[θ̄V'(b), θ̲V'(a)]`, `0 ≤ θ̲`,
and type `θ ∈ [θ̲, θ̄]` optimally buys `x₀` under `T` on `[a, b]`, then no two-part tariff of
the menu and no quantity `x ≥ 0` gives him more than `θV(x₀) − T(x₀)`; (c) the tangent tariff
at `x₀` gives exactly that. -/
theorem claim_3_5_1_2_m {V V' Tf pf : ℝ → ℝ} {a b lo hi θ x₀ : ℝ}
    (hV : ConcaveOn ℝ (Set.Ici 0) V) (hVd : ∀ x, 0 ≤ x → HasDerivAt V (V' x) x)
    (ha : 0 ≤ a) (hVa : 0 ≤ V' a) (hVb : 0 ≤ V' b)
    (hT : ConcaveOn ℝ (Set.Icc a b) Tf) (hTd : ∀ y ∈ Set.Icc a b, HasDerivAt Tf (pf y) y)
    (hp : ∀ y ∈ Set.Icc a b, hi * V' b ≤ pf y ∧ pf y ≤ lo * V' a) (hlo : 0 ≤ lo)
    (hθ : θ ∈ Set.Icc lo hi) (hx₀ : x₀ ∈ Set.Icc a b)
    (hIC : ∀ x ∈ Set.Icc a b, θ * V x - Tf x ≤ θ * V x₀ - Tf x₀) :
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, Tf x ≤ (Tf y - pf y * y) + pf y * x) ∧
      (∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x →
        θ * V x - ((Tf y - pf y * y) + pf y * x) ≤ θ * V x₀ - Tf x₀) ∧
      θ * V x₀ - ((Tf x₀ - pf x₀ * x₀) + pf x₀ * x₀) = θ * V x₀ - Tf x₀ := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have htan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, Tf x ≤ (Tf y - pf y * y) + pf y * x := by
    intro x hx y hy
    have := ts_tangent_le hT hx hy (hTd y hy)
    linarith
  have hθ0 : 0 ≤ θ := hlo.trans hθ.1
  refine ⟨htan, fun y hy x hx => ?_, by ring⟩
  obtain ⟨hp1, hp2⟩ := hp y hy
  rcases lt_or_ge x a with hxa | hxa
  · -- below the range: the net surplus increases up to `a`
    have h1 := ts_tangent_le hV (Set.mem_Ici.2 hx) (Set.mem_Ici.2 ha) (hVd a ha)
    have h2 : θ * V x ≤ θ * (V a + V' a * (x - a)) := mul_le_mul_of_nonneg_left h1 hθ0
    have h3 : lo * V' a ≤ θ * V' a := mul_le_mul_of_nonneg_right hθ.1 hVa
    have h4 : 0 ≤ (θ * V' a - pf y) * (a - x) := mul_nonneg (by linarith) (by linarith)
    have h5 := htan a ⟨le_rfl, hab⟩ y hy
    have h6 := hIC a ⟨le_rfl, hab⟩
    nlinarith
  rcases le_or_gt x b with hxb | hxb
  · have h5 := htan x ⟨hxa, hxb⟩ y hy
    have h6 := hIC x ⟨hxa, hxb⟩
    linarith
  · -- above the range: the net surplus decreases beyond `b`
    have hb0 : 0 ≤ b := ha.trans hab
    have h1 := ts_tangent_le hV (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hb0) (hVd b hb0)
    have h2 : θ * V x ≤ θ * (V b + V' b * (x - b)) := mul_le_mul_of_nonneg_left h1 hθ0
    have h3 : θ * V' b ≤ hi * V' b := mul_le_mul_of_nonneg_right hθ.2 hVb
    have h4 : (θ * V' b - pf y) * (x - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h5 := htan b ⟨hab, le_rfl⟩ y hy
    have h6 := hIC b ⟨hab, le_rfl⟩
    nlinarith

/-! ### Footnote 56: two types and two-part tariffs -/

/-- A menu of two-part tariffs `(A k, p k)`, `k ∈ ι` (fixed fee, marginal price) implements the
bundle `(q, T)` for type `θ` if `(q, T)` lies on one of the tariffs and no tariff and quantity
`x ≥ 0` gives type `θ` more (Tirole, p. 157, fn. 56). -/
def TPImplements {ι : Type*} (V : ℝ → ℝ) (A p : ι → ℝ) (θ q T : ℝ) : Prop :=
  (∃ k, T = A k + p k * q) ∧ ∀ k x, 0 ≤ x → θ * V x - (A k + p k * x) ≤ θ * V q - T

/-- `TPImplements` is satisfiable: the single two-part tariff with fee `0` and marginal price
`1/2` implements `(1/2, 1/4)` for type `θ = 1` with `V = quadV`. -/
theorem tp_implements_instance :
    TPImplements quadV (fun _ : Unit => (0 : ℝ)) (fun _ => 1 / 2) 1 (1 / 2) (1 / 4) := by
  refine ⟨⟨(), by norm_num⟩, fun _ x _ => ?_⟩
  unfold quadV
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Footnote 56** (Tirole, p. 157). "With two types of consumers, ... two two-part tariffs do
not allow for the implementation of the optimal nonlinear tariff": at an optimal two-type menu
with the low type served (`q₁ > 0`, `V'(q₁) > 0`, `θ₁ < θ₂`), no menu of two-part tariffs (of any
size) implements both bundles. The low type's tariff has marginal price `θ₁V'(q₁)`, at which
the high type, indifferent between his bundle and `q₁`, would buy more than `q₁`. -/
theorem footnote_3_56 {ι : Type*} {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ v : ℝ} (A p : ι → ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (h12 : θ₁ < θ₂) (hV1 : 0 ≤ V q₁) (hq₁ : 0 < q₁)
    (hv : HasDerivAt V v q₁) (hvpos : 0 < v) (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ¬ (TPImplements V A p θ₁ q₁ T₁ ∧ TPImplements V A p θ₂ q₂ T₂) := by
  rintro ⟨⟨⟨k, hk⟩, h1⟩, -, h2⟩
  obtain ⟨-, e2, e3⟩ := claim_3_5_1_1_c hl0 hl1 h12.le hV1 h
  unfold ntUtil at e2 e3
  have d1 : IsTypeDemand V θ₁ (p k) q₁ := ⟨hq₁.le, fun y hy => by
    have := h1 k y hy
    unfold typeNetSurplus
    rw [hk] at this
    linarith⟩
  have d2 : IsTypeDemand V θ₂ (p k) q₁ := ⟨hq₁.le, fun y hy => by
    have := h2 k y hy
    unfold typeNetSurplus
    rw [hk] at e2
    linarith⟩
  have f1 := nt_demand_foc hv hq₁ d1
  have f2 := nt_demand_foc hv hq₁ d2
  nlinarith [mul_pos (sub_pos.2 h12) hvpos]

/-- **Footnote 56** (Tirole, p. 157), instance: the optimal menu `(2/5, 16/25)`, `(2/3, 76/75)`
of `nt_quad_instance` (`V = quadV`, `θ₁ = 2`, `θ₂ = 3`, `lam = 3/4`, `c = 1`) cannot be
implemented by any menu of two-part tariffs. -/
theorem footnote_3_56_instance {ι : Type*} (A p : ι → ℝ) :
    ¬ (TPImplements quadV A p 2 (2 / 5) (16 / 25) ∧ TPImplements quadV A p 3 (2 / 3) (76 / 75)) :=
  footnote_3_56 (lam := 3 / 4) (c := 1) A p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [quadV]) (by norm_num) (quadV_deriv _).1 (by norm_num) nt_quad_instance.1

/-! ### More general demand functions: (3.14') -/

/-- **(3.14')** (Tirole, p. 157). For a gross surplus `V(q, θ)`, at a type with `f(θ) > 0`, an
interior maximiser `x > 0` of `[V(q, θ) − cq]f(θ) − (∂V/∂θ)(q, θ)[1 − F(θ)]` (with
`W = V(·, θ)`, `Wθ = ∂V/∂θ(·, θ)`) satisfies `∂V/∂q = c + ((1 − F)/f) ∂²V/∂q∂θ`. -/
theorem eq_3_14_prime {W Wθ : ℝ → ℝ} {c Fθ fθ x wq wqθ : ℝ} (hf : 0 < fθ) (hx : 0 < x)
    (hW : HasDerivAt W wq x) (hWθ : HasDerivAt Wθ wqθ x)
    (hmax : OCArgmax (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ)) x) :
    wq = c + (1 - Fθ) / fθ * wqθ := by
  have hloc : IsLocalMax (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ)) x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hmax.2 y (le_of_lt hy)
  have hder : HasDerivAt (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ))
      ((wq - c * 1) * fθ - wqθ * (1 - Fθ)) x :=
    ((hW.sub ((hasDerivAt_id' x).const_mul c)).mul_const fθ).sub (hWθ.mul_const (1 - Fθ))
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h1 : (1 - Fθ) / fθ * wqθ = wq - c := by
    rw [div_mul_eq_mul_div, div_eq_iff hf.ne']
    linear_combination (-1 : ℝ) * h0
  linarith

/-! ### Quantity premia (p. 158) -/

/-- **Claim** (Tirole, p. 158). The low-demand consumer's gross surplus: `1` for one unit or
more, `0` otherwise. -/
def premiaLow (n : ℕ) : ℝ := if 1 ≤ n then 1 else 0

/-- **Claim** (Tirole, p. 158). The high-demand consumer's gross surplus: `4` for two units or
more, `0` otherwise. -/
def premiaHigh (n : ℕ) : ℝ := if 2 ≤ n then 4 else 0

/-- A feasible menu `(n₁, T₁)`, `(n₂, T₂)` of integer quantities and payments: individual
rationality and incentive compatibility for both types (Tirole, p. 158). -/
def PremiaFeasible (n₁ : ℕ) (T₁ : ℝ) (n₂ : ℕ) (T₂ : ℝ) : Prop :=
  0 ≤ premiaLow n₁ - T₁ ∧ 0 ≤ premiaHigh n₂ - T₂ ∧ premiaLow n₂ - T₂ ≤ premiaLow n₁ - T₁ ∧
    premiaHigh n₁ - T₁ ≤ premiaHigh n₂ - T₂

/-- The profit `lam(T₁ − cn₁) + (1 − lam)(T₂ − cn₂)` (unit cost `c`). -/
def premiaProfit (lam c : ℝ) (n₁ : ℕ) (T₁ : ℝ) (n₂ : ℕ) (T₂ : ℝ) : ℝ :=
  lam * (T₁ - c * n₁) + (1 - lam) * (T₂ - c * n₂)

/-- **Claim** (Tirole, p. 158), quantity premia. The tariff `T(1) = 1`, `T(2) = 4` is feasible,
extracts both types' whole surplus (perfect discrimination) and maximises profit over all
feasible menus (for any proportion `lam ∈ [0, 1]` and unit cost `0 ≤ c ≤ 1`, the book's case
being `c = 0`); the average price is `1` for one unit and `2` for two units, a premium. -/
theorem claim_3_5_1_2_n {lam c : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) :
    PremiaFeasible 1 1 2 4 ∧
      (∀ n₁ T₁ n₂ T₂, PremiaFeasible n₁ T₁ n₂ T₂ →
        premiaProfit lam c n₁ T₁ n₂ T₂ ≤ premiaProfit lam c 1 1 2 4) ∧
      premiaLow 1 - 1 = 0 ∧ premiaHigh 2 - 4 = 0 ∧ (1 : ℝ) / 1 < 4 / 2 := by
  refine ⟨by norm_num [PremiaFeasible, premiaLow, premiaHigh], fun n₁ T₁ n₂ T₂ h => ?_,
    by norm_num [premiaLow], by norm_num [premiaHigh], by norm_num⟩
  obtain ⟨h1, h2, -, -⟩ := h
  have b1 : premiaLow n₁ - c * n₁ ≤ 1 - c := by
    unfold premiaLow
    split_ifs with hn
    · have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn
      nlinarith
    · have : n₁ = 0 := by omega
      subst this; simp; linarith
  have b2 : premiaHigh n₂ - c * n₂ ≤ 4 - c * 2 := by
    unfold premiaHigh
    split_ifs with hn
    · have : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn
      nlinarith
    · have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      nlinarith
  have e1 : T₁ - c * n₁ ≤ 1 - c := by linarith
  have e2 : T₂ - c * n₂ ≤ 4 - c * 2 := by linarith
  unfold premiaProfit
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left e1 hl0, mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hl1)]

/-! ### Ramsey prices (§3.5.1.3, p. 158) -/

/-- **Claim** (Tirole, §3.5.1.3, p. 158). For the `q`th unit (with `V'(q) = v > 0`) at price `p`,
the indifferent type is `θ*(p) = p/v` (`θ*(p)V'(q) = p`), `dθ*/dp = 1/v = θ*/p` (i.e.
`dθ*/θ* = dp/p`), and the demand `D_q(p) = 1 − F(θ*(p))` has `dD_q/dp = −f(θ*)dθ*/dp`. -/
theorem claim_3_5_1_3_a {F : ℝ → ℝ} {v p fθ : ℝ} (hv : 0 < v) (hp : p ≠ 0)
    (hF : HasDerivAt F fθ (p / v)) :
    p / v * v = p ∧ HasDerivAt (fun p' => p' / v) (1 / v) p ∧ 1 / v = p / v / p ∧
      HasDerivAt (fun p' => 1 - F (p' / v)) (-(fθ * (1 / v))) p := by
  have hd : HasDerivAt (fun p' => p' / v) (1 / v) p := (hasDerivAt_id' p).div_const v
  refine ⟨by field_simp, hd, by field_simp, ?_⟩
  exact (hF.comp p hd).const_sub 1

/-- **Claim** (Tirole, p. 158), the inverse-elasticity rule: if the price `p > 0` of the `q`th
unit maximises (locally) `(p − c)D_q(p)` and `D_q'(p) = d ≠ 0`, then
`(p − c)/p = −(dp/dD_q)(D_q/p)` with `dp/dD_q = 1/d`. -/
theorem claim_3_5_1_3_b {D : ℝ → ℝ} {c p d : ℝ} (hp : 0 < p) (hd : HasDerivAt D d p)
    (hd0 : d ≠ 0) (hmax : IsLocalMax (fun p' => (p' - c) * D p') p) :
    (p - c) / p = -(1 / d) * (D p / p) := by
  have hder : HasDerivAt (fun p' => (p' - c) * D p') (1 * D p + (p - c) * d) p :=
    ((hasDerivAt_id' p).sub_const c).mul hd
  have h0 := hmax.hasDerivAt_eq_zero hder
  have h1 : p - c = -(D p) / d := by
    rw [eq_div_iff hd0]; linarith
  rw [h1]
  field_simp

/-- **Claim** (Tirole, p. 158), "which is nothing but equation 3.15": the profit-maximising price
`p > 0` of the `q`th unit (`V'(q) = v > 0`, `f(θ*) > 0`) satisfies
`(p − c)/p = (1 − F(θ*(p)))/(θ*(p)f(θ*(p)))`, `θ*(p) = p/v`. -/
theorem claim_3_5_1_3_c {F : ℝ → ℝ} {c v p fθ : ℝ} (hv : 0 < v) (hp : 0 < p) (hf : 0 < fθ)
    (hF : HasDerivAt F fθ (p / v))
    (hmax : IsLocalMax (fun p' => (p' - c) * (1 - F (p' / v))) p) :
    (p - c) / p = (1 - F (p / v)) / (p / v * fθ) := by
  obtain ⟨-, -, -, hD⟩ := claim_3_5_1_3_a hv hp.ne' hF
  have hd0 : -(fθ * (1 / v)) ≠ 0 := by
    have : 0 < fθ * (1 / v) := mul_pos hf (by positivity)
    linarith
  rw [claim_3_5_1_3_b hp hD hd0 hmax]
  field_simp

/-! ### Exercise 3.7 -/

/-- **Exercise 3.7** (Tirole, p. 157; Answers p. 165). The gross surplus
`V(q, θ) = [1 − (1 − q)²]/2 + θq` with `θ = −t`. -/
noncomputable def ex37V (q θ : ℝ) : ℝ := quadV q + θ * q

/-- **Exercise 3.7 (i)** (Tirole, p. 157). With `θ ≡ −t` the consumer's utility
`[1 − (1 − q)²]/2 − tq − T` is `V(q, θ) − T`; `∂V/∂θ = q` (positive for `q > 0`),
`∂V/∂q = 1 − q + θ`, `∂²V/∂θ∂q = 1 > 0`; and with `F(θ) = 1 − G(−θ)`, `F'(θ) = g(−θ) = f(θ)`
wherever `G'(−θ) = g(−θ)`. -/
theorem exercise_3_7_i {G : ℝ → ℝ} {g : ℝ → ℝ} (q t T θ : ℝ)
    (hG : HasDerivAt G (g (-θ)) (-θ)) :
    quadV q - t * q - T = ex37V q (-t) - T ∧ HasDerivAt (fun θ' => ex37V q θ') q θ ∧
      HasDerivAt (fun y => ex37V y θ) (1 - q + θ) q ∧ HasDerivAt (fun y : ℝ => y) 1 q ∧
      HasDerivAt (fun θ' => 1 - G (-θ')) (g (-θ)) θ := by
  refine ⟨by unfold ex37V; ring, ?_, ?_, hasDerivAt_id' q, ?_⟩
  · exact ((hasDerivAt_id' θ).mul_const q).const_add (quadV q) |>.congr_deriv (by ring)
  · exact ((quadV_deriv q).1.add ((hasDerivAt_id' q).const_mul θ)).congr_deriv (by ring)
  · exact ((hG.comp θ (hasDerivAt_neg θ)).const_sub 1).congr_deriv (by ring)

/-- **Exercise 3.7 (i)** (Tirole, p. 157), `F(θ) ≡ 1 − G(−θ)` is the distribution function of
`θ = −t`: for the law `μ` of `t` with no atom at `−θ`, `P(−t ≤ θ) = 1 − G(−θ)`,
`G(x) = P(t ≤ x)`. -/
theorem exercise_3_7_i_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ) (h0 : μ {-θ} = 0) :
    μ.real {t | -t ≤ θ} = 1 - μ.real (Set.Iic (-θ)) := by
  have e1 : {t : ℝ | -t ≤ θ} = (Set.Iio (-θ))ᶜ := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt]
    constructor
    · intro h; change -t ≤ θ at h; linarith
    · intro h; change -t ≤ θ; linarith
  have e2 : μ (Set.Iic (-θ)) = μ (Set.Iio (-θ)) := by
    rw [← Set.Iio_union_right]
    refine le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [e1, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, measureReal_def, e2]

/-- **Exercise 3.7 (ii)** (Tirole, p. 157). If type `θ` optimally buys `q > 0` under a tariff with
marginal price `T'(q) = p`, then `p(q) = 1 − q + θ`; if moreover `q > 0` maximises the virtual
surplus `[V(q, θ) − cq]f(θ) − q[1 − F(θ)]` (`∂V/∂θ = q`), (3.14') gives
`p(q) = c + (1 − F(θ))/f(θ)`. -/
theorem exercise_3_7_ii {T : ℝ → ℝ} {θ q p c Fθ fθ : ℝ} (hq : 0 < q) (hT : HasDerivAt T p q)
    (hcons : ∀ y, 0 ≤ y → ex37V y θ - T y ≤ ex37V q θ - T q) (hf : 0 < fθ)
    (hmax : OCArgmax (fun y => (ex37V y θ - c * y) * fθ - y * (1 - Fθ)) q) :
    p = 1 - q + θ ∧ p = c + (1 - Fθ) / fθ := by
  have hV : HasDerivAt (fun y => ex37V y θ) (1 - q + θ) q :=
    ((quadV_deriv q).1.add ((hasDerivAt_id' q).const_mul θ)).congr_deriv (by ring)
  have hloc : IsLocalMax (fun y => ex37V y θ - T y) q :=
    Filter.mem_of_superset (Ioi_mem_nhds hq) fun y hy => hcons y (le_of_lt hy)
  have h1 := hloc.hasDerivAt_eq_zero (hV.sub hT)
  have h2 := eq_3_14_prime (W := fun y => ex37V y θ) (Wθ := fun y => y) hf hq hV
    (hasDerivAt_id' q) hmax
  refine ⟨by linarith, by rw [mul_one] at h2; linarith⟩

/-- The density of `θ = −t` when `G(t) = t^α` on `[0, 1]`: `f(θ) = α(−θ)^(α−1)` on `[−1, 0)`
(the value at the single point `θ = 0` is set to `α`, so that `f > 0` on `[−1, 0]`). -/
noncomputable def ex37dens (α : ℝ) : ℝ → ℝ :=
  (Set.Icc (-1 : ℝ) 0).indicator fun θ => if θ = 0 then α else α * (-θ) ^ (α - 1)

/-- `∫_{−1}^{θ} f = 1 − (−θ)^α` for `θ ∈ [−1, 0]`. -/
theorem ex37_integral {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) :
    ∫ x in (-1 : ℝ)..θ, ex37dens α x = 1 - (-θ) ^ α := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) θ → ex37dens α x = α * (-x) ^ (α - 1) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hxI
    rw [Set.uIoc_of_le hθ.1] at hxI
    have hx0 : x ≠ 0 := hx
    unfold ex37dens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (-1 : ℝ) 0 from ⟨hxI.1.le, hxI.2.trans hθ.2⟩)]
    simp only [hx0, ↓reduceIte]
  rw [intervalIntegral.integral_congr_ae hae]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := θ)
    (f := fun x => α * x ^ (α - 1))
  simp only [neg_neg] at h
  rw [h, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel, Real.one_rpow]
  field_simp

/-- **Exercise 3.7 (iii)** (Tirole, p. 157). The distribution of `θ = −t` on `[−1, 0]` when
`G(t) = t^α` on `[0, 1]` (`α > 0`), as an MWG `TypeDensity`. -/
noncomputable def ex37Density (α : ℝ) (hα : 0 < α) : TypeDensity where
  lo := -1
  hi := 0
  lo_lt_hi := by norm_num
  dens := ex37dens α
  measurable_dens := by
    unfold ex37dens
    exact (Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul (measurable_neg.pow_const _))).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    unfold ex37dens
    rw [Set.indicator_of_mem hx]
    split_ifs with h
    · exact hα
    · have : x < 0 := lt_of_le_of_ne hx.2 h
      exact mul_pos hα (Real.rpow_pos_of_pos (by linarith) _)
  dens_eq_zero := fun x hx => by unfold ex37dens; exact Set.indicator_of_notMem hx _
  integral_dens := by
    rw [ex37_integral (θ := 0) hα ⟨by norm_num, le_rfl⟩, neg_zero, Real.zero_rpow hα.ne', sub_zero]

/-- The unconstrained optimal quantity `1 − c + θ(1 + α)/α` of type `θ` in (iii). -/
noncomputable def ex37Star (α c θ : ℝ) : ℝ := 1 - c + θ * (1 + α) / α

/-- The optimal quantity schedule of (iii), `q(θ) = max(0, 1 − c + θ(1 + α)/α)` (types with
`t > α(1 − c)/(1 + α)` are excluded). -/
noncomputable def ex37Q (α c θ : ℝ) : ℝ := max 0 (ex37Star α c θ)

/-- The optimal tariff of (iii), `T(q) = ((1 + αc)q − q²/2)/(1 + α)`, with marginal price
`p(q) = (α/(1 + α))c + (1/(1 + α))(1 − q)`. -/
noncomputable def ex37Tariff (α c x : ℝ) : ℝ := ((1 + α * c) * x - x ^ 2 / 2) / (1 + α)

/-- **Exercise 3.7** feasibility (Tirole, p. 157): `q ≥ 0`, incentive compatibility and
individual rationality for `V(q, θ) − T`, and the integrability of the schedules. -/
def Ex37Feasible (D : TypeDensity) (q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, ∀ θh ∈ Set.Icc D.lo D.hi,
      ex37V (q θh) θ - T θh ≤ ex37V (q θ) θ - T θ) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37V (q θ) θ - T θ) ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => quadV (q θ)) D.measure ∧
    Integrable (fun θ => θ * q θ) D.measure ∧
    Integrable (fun θ => q θ * ((1 - D.cdf θ) / D.dens θ)) D.measure

/-- Bridge to MWG Example 23.F.1: `g(e) = e`, `v(e) = V₀(e) − ce` (`V₀ = quadV`), and transfer
`t = V₀(q) − T`. -/
theorem ex37_ocFeasible {D : TypeDensity} {q T : ℝ → ℝ} (c : ℝ) (h : Ex37Feasible D q T) :
    OCFeasible D (fun x => quadV x - c * x) (fun x => x) 0 q (fun θ => quadV (q θ) - T θ) := by
  obtain ⟨hq, hIC, hIR, hqi, hT, hV, hθq, hr⟩ := h
  refine ⟨hq, fun θ hθ θh hθh => ?_, fun θ hθ => ?_, hV.sub (hqi.const_mul c), hV.sub hT, hθq,
    hr⟩
  · have := hIC θ hθ θh hθh
    unfold ex37V at this
    linarith
  · have := hIR θ hθ
    unfold ex37V at this
    unfold ocU
    linarith

/-- Profit as MWG's principal payoff in Exercise 3.7. -/
theorem ex37_profit_eq (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T =
      ocPayoff D (fun x => quadV x - c * x) q (fun θ => quadV (q θ) - T θ) := by
  unfold ncProfit ocPayoff
  congr 1; funext θ; ring

/-- `x ↦ xs − x²/2` is maximised over `x ≥ 0` at `max(0, s)`, with a nonnegative maximum. -/
theorem ex37_quad_max (s x : ℝ) (hx : 0 ≤ x) :
    x * s - x ^ 2 / 2 ≤ max 0 s * s - (max 0 s) ^ 2 / 2 ∧
      0 ≤ max 0 s * s - (max 0 s) ^ 2 / 2 := by
  rcases le_total s 0 with h | h
  · rw [max_eq_left h]; constructor <;> nlinarith
  · rw [max_eq_right h]; constructor <;> nlinarith [sq_nonneg (x - s)]

/-- **Exercise 3.7 (iii)** (Tirole, p. 157; Answers p. 165). With `G(t) = t^α` on `[0, 1]`
(`α > 0`) and `0 ≤ c ≤ 1`: `F(θ) = 1 − (−θ)^α` and `(1 − F)/f = −θ/α = t/α` on `[−1, 0]`; the
menu `q(θ) = max(0, 1 − c + θ(1 + α)/α)` with the tariff `T(q) = ((1 + αc)q − q²/2)/(1 + α)` is
feasible and maximises profit among all feasible menus; `T'(q) = (αc + 1 − q)/(1 + α)`, which
for every served type equals both `1 − q − t` and `c + t/α`. -/
theorem exercise_3_7_iii {α c : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := ex37Density α hα
    (∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = 1 - (-θ) ^ α ∧ (1 - D.cdf θ) / D.dens θ = -θ / α) ∧
      Ex37Feasible D (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ)) ∧
      (∀ q T, Ex37Feasible D q T →
        ncProfit D c q T ≤ ncProfit D c (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ))) ∧
      (∀ x, HasDerivAt (ex37Tariff α c) ((α * c + 1 - x) / (1 + α)) x) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, 0 < ex37Q α c θ →
        (α * c + 1 - ex37Q α c θ) / (1 + α) = 1 - ex37Q α c θ + θ ∧
          (α * c + 1 - ex37Q α c θ) / (1 + α) = c + -θ / α := by
  intro D
  have hα1 : (0 : ℝ) < 1 + α := by linarith
  have hcdf : ∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = 1 - (-θ) ^ α := fun θ hθ => ex37_integral hα hθ
  have hr : ∀ θ ∈ Set.Icc D.lo D.hi, (1 - D.cdf θ) / D.dens θ = -θ / α := by
    intro θ hθ
    rw [hcdf θ hθ]
    have hd : D.dens θ = if θ = 0 then α else α * (-θ) ^ (α - 1) := by
      change ex37dens α θ = _
      unfold ex37dens
      exact Set.indicator_of_mem hθ _
    rw [hd]
    split_ifs with h0
    · rw [h0, neg_zero, Real.zero_rpow hα.ne']; simp
    · have hneg : 0 < -θ := by have : θ < 0 := lt_of_le_of_ne hθ.2 h0; linarith
      rw [Real.rpow_sub_one hneg.ne']
      have := Real.rpow_pos_of_pos hneg α
      field_simp
      ring
  have hJ : ∀ θ ∈ Set.Icc D.lo D.hi, D.virtualValue θ = θ * (1 + α) / α := by
    intro θ hθ
    simp only [TypeDensity.virtualValue]
    rw [hr θ hθ]
    field_simp
    ring
  -- the net utility of type `θ` from `x` under `T` is `(α/(1+α))(x s − x²/2)`
  have hutil : ∀ θ x, ex37V x θ - ex37Tariff α c x =
      α / (1 + α) * (x * ex37Star α c θ - x ^ 2 / 2) := by
    intro θ x
    unfold ex37V ex37Tariff ex37Star quadV
    field_simp
    ring
  have hk : 0 ≤ α / (1 + α) := div_nonneg hα.le hα1.le
  have hQb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37Q α c θ ∧ ex37Q α c θ ≤ 1 := by
    intro θ hθ
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have h1 : θ * (1 + α) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ.2 hα1.le) hα.le
    unfold ex37Star
    linarith
  have hQc : Continuous (ex37Q α c) := by unfold ex37Q ex37Star; fun_prop
  have hTc : Continuous (fun θ => ex37Tariff α c (ex37Q α c θ)) := by
    unfold ex37Tariff; fun_prop
  have hTb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37Tariff α c (ex37Q α c θ) ∧
      ex37Tariff α c (ex37Q α c θ) ≤ 1 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hQb θ hθ
    have hac : 0 ≤ α * c := mul_nonneg hα.le hc0
    have hac1 : α * c ≤ α := by nlinarith
    unfold ex37Tariff
    refine ⟨div_nonneg (by nlinarith) hα1.le, (div_le_one hα1).2 (by nlinarith)⟩
  have hfeas : Ex37Feasible D (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ)) := by
    refine ⟨fun θ => le_max_left _ _, fun θ _ θh _ => ?_, fun θ _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hutil, hutil]
      exact mul_le_mul_of_nonneg_left (ex37_quad_max _ _ (le_max_left _ _)).1 hk
    · rw [hutil]
      exact mul_nonneg hk (ex37_quad_max _ _ le_rfl).2
    · exact oc_integrable_of_bound D hQc.measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hQb θ hθ
        rw [abs_le]; constructor <;> linarith
    · exact oc_integrable_of_bound D hTc.measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hTb θ hθ
        rw [abs_le]; constructor <;> linarith
    · exact oc_integrable_of_bound D (quadV_differentiable.continuous.comp hQc).measurable 1
        fun θ hθ => by
          obtain ⟨h0, h1⟩ := hQb θ hθ
          unfold quadV
          rw [abs_le]; constructor <;> nlinarith
    · exact oc_integrable_of_bound D (continuous_id.mul hQc).measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hQb θ hθ
        have h2 : (-1 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 0 := hθ.2
        rw [abs_le]; constructor <;> nlinarith
    · exact oc_integrable_of_bound D (hQc.measurable.mul
        ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) (1 / α)
        fun θ hθ => by
          obtain ⟨h0, h1⟩ := hQb θ hθ
          rw [hr θ hθ]
          have h2 : (-1 : ℝ) ≤ θ := hθ.1
          have h3 : θ ≤ 0 := hθ.2
          have h4 : 0 ≤ -θ / α := div_nonneg (by linarith) hα.le
          have h5 : -θ / α ≤ 1 / α := div_le_div_of_nonneg_right (by linarith) hα.le
          have h6 : ex37Q α c θ * (-θ / α) ≤ 1 * (1 / α) := mul_le_mul h1 h5 h4 zero_le_one
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h4]
  have hlo : D.lo = -1 := rfl
  have hU : ocU (fun x => x) (ex37Q α c)
      (fun θ => quadV (ex37Q α c θ) - ex37Tariff α c (ex37Q α c θ)) D.lo = 0 := by
    have hs : ex37Star α c (-1) < 0 := by
      unfold ex37Star
      have : (-1) * (1 + α) / α = -1 - 1 / α := by field_simp; ring
      rw [this]
      have := one_div_pos.2 hα
      linarith
    have hq : ex37Q α c (-1) = 0 := max_eq_left hs.le
    rw [hlo]
    simp only [ocU, hq, ex37Tariff, quadV]
    norm_num
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax
      (fun x => (fun x => quadV x - c * x) x + (fun x => x) x * D.virtualValue θ)
      (ex37Q α c θ) := by
    intro θ hθ
    have e : ∀ x, (quadV x - c * x) + x * D.virtualValue θ = x * ex37Star α c θ - x ^ 2 / 2 := by
      intro x; rw [hJ θ hθ]; unfold quadV ex37Star; ring
    refine ⟨le_max_left _ _, fun x hx => ?_⟩
    simp only [e]
    exact (ex37_quad_max _ _ hx).1
  refine ⟨fun θ hθ => ⟨hcdf θ hθ, hr θ hθ⟩, hfeas, fun q T h => ?_, fun x => ?_,
    fun θ hθ hpos => ?_⟩
  · rw [ex37_profit_eq, ex37_profit_eq]
    exact example_23_F_1 D (ex37_ocFeasible c hfeas) hU hmax (ex37_ocFeasible c h)
  · have h1 : HasDerivAt (fun x => (1 + α * c) * x - x ^ 2 / 2) ((1 + α * c) * 1 - x) x := by
      have := ((hasDerivAt_id' x).const_mul (1 + α * c)).sub ((hasDerivAt_pow 2 x).div_const 2)
      exact this.congr_deriv (by push_cast; ring)
    exact (h1.div_const (1 + α)).congr_deriv (by ring)
  · have hs : 0 < ex37Star α c θ := by
      rcases lt_max_iff.1 hpos with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    have hq : ex37Q α c θ = ex37Star α c θ := max_eq_right hs.le
    rw [hq]
    unfold ex37Star
    constructor <;> field_simp <;> ring

/-- **Exercise 3.7 (iii)** (Tirole, p. 157; Answers p. 165), quantity discounts: the marginal
price `p(q) = (αc + 1 − q)/(1 + α)` is strictly decreasing in `q`, and so is the average price
`T(q)/q = (1 + αc − q/2)/(1 + α)` (`q > 0`). -/
theorem exercise_3_7_iii_discount {α c : ℝ} (hα : 0 < α) :
    StrictAnti (fun x : ℝ => (α * c + 1 - x) / (1 + α)) ∧
      StrictAntiOn (fun x => ex37Tariff α c x / x) (Set.Ioi 0) := by
  have hα1 : (0 : ℝ) < 1 + α := by linarith
  have e : ∀ x : ℝ, 0 < x → ex37Tariff α c x / x = (1 + α * c - x / 2) / (1 + α) := by
    intro x hx
    unfold ex37Tariff
    field_simp
  refine ⟨fun x y hxy => div_lt_div_of_pos_right (by linarith) hα1, fun x hx y hy hxy => ?_⟩
  simp only
  rw [e x hx, e y hy]
  exact div_lt_div_of_pos_right (by linarith) hα1

/-! ### Hazard rates of the distributions listed on p. 156 -/

/-- The exponential distribution function `F(x) = 1 − e^{−rx}` (support `[0, ∞)`). -/
noncomputable def hrExpCdf (r x : ℝ) : ℝ := 1 - Real.exp (-(r * x))

/-- The exponential density `f(x) = re^{−rx}`. -/
noncomputable def hrExpPdf (r x : ℝ) : ℝ := r * Real.exp (-(r * x))

/-- **Claim** (Tirole, p. 156), the exponential distribution: with rate `r > 0`, `F' = f > 0`,
`F(0) = 0`, and the hazard rate `f/(1 − F)` is the constant `r`, hence nondecreasing on the
support `[0, ∞)` (weakly: it is not strictly increasing). -/
theorem claim_3_5_1_2_h_exponential {r : ℝ} (hr : 0 < r) :
    (∀ x, HasDerivAt (hrExpCdf r) (hrExpPdf r x) x) ∧ (∀ x, 0 < hrExpPdf r x) ∧
      hrExpCdf r 0 = 0 ∧ (∀ x, hrExpPdf r x / (1 - hrExpCdf r x) = r) ∧
      MonotoneOn (fun x => hrExpPdf r x / (1 - hrExpCdf r x)) (Set.Ici 0) := by
  have hhaz : ∀ x, hrExpPdf r x / (1 - hrExpCdf r x) = r := by
    intro x
    unfold hrExpPdf hrExpCdf
    have := (Real.exp_pos (-(r * x))).ne'
    field_simp
    ring
  refine ⟨fun x => ?_, fun x => mul_pos hr (Real.exp_pos _), by simp [hrExpCdf], hhaz,
    fun x _ y _ _ => by simp only [hhaz]; rfl⟩
  have h : HasDerivAt (fun y => Real.exp (-(r * y))) (Real.exp (-(r * x)) * -(r * 1)) x :=
    ((hasDerivAt_id' x).const_mul r).neg.exp
  unfold hrExpCdf hrExpPdf
  convert (hasDerivAt_const x (1 : ℝ)).sub h using 1
  ring

/-- The logistic distribution function `F(x) = 1/(1 + e^{−x})` (support `ℝ`). -/
noncomputable def hrLogCdf (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- The logistic density `f(x) = e^{−x}/(1 + e^{−x})²`. -/
noncomputable def hrLogPdf (x : ℝ) : ℝ := Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

/-- **Claim** (Tirole, p. 156), the logistic distribution: `F' = f > 0`, and the hazard rate
`f/(1 − F)` equals `F` itself, hence is strictly increasing on `ℝ`. -/
theorem claim_3_5_1_2_h_logistic :
    (∀ x, HasDerivAt hrLogCdf (hrLogPdf x) x) ∧ (∀ x, 0 < hrLogPdf x) ∧
      (∀ x, hrLogPdf x / (1 - hrLogCdf x) = hrLogCdf x) ∧
      StrictMono (fun x => hrLogPdf x / (1 - hrLogCdf x)) := by
  have hhaz : ∀ x, hrLogPdf x / (1 - hrLogCdf x) = hrLogCdf x := by
    intro x
    unfold hrLogPdf hrLogCdf
    have h1 := Real.exp_pos (-x)
    have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨fun x => ?_, fun x => by unfold hrLogPdf; positivity, hhaz, fun a b hab => ?_⟩
  · have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (Real.exp (-x) * -1) x :=
      ((hasDerivAt_id' x).neg.exp).const_add 1
    have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
    unfold hrLogCdf hrLogPdf
    convert h1.inv h2 using 1
    ring
  · simp only [hhaz]
    unfold hrLogCdf
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have := Real.exp_lt_exp.2 (neg_lt_neg hab)
    linarith

/-- The Pareto distribution function `F(x) = 1 − m^α x^{−α}` (support `[m, ∞)`). -/
noncomputable def hrParCdf (α m x : ℝ) : ℝ := 1 - m ^ α * x ^ (-α)

/-- The Pareto density `f(x) = αm^α x^{−α−1}`. -/
noncomputable def hrParPdf (α m x : ℝ) : ℝ := α * m ^ α * x ^ (-α - 1)

/-- **Claim** (Tirole, p. 156), the Pareto distribution, a correction: with `α, m > 0`,
`F' = f > 0` on `(0, ∞)`, `F(m) = 0`, and the hazard rate is `f/(1 − F) = α/x`, which is strictly
DECREASING on the support `[m, ∞)`; so the Pareto distribution does not have an increasing hazard
rate, contrary to the text. -/
theorem claim_3_5_1_2_h_pareto {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    (∀ x, 0 < x → HasDerivAt (hrParCdf α m) (hrParPdf α m x) x) ∧
      (∀ x, 0 < x → 0 < hrParPdf α m x) ∧ hrParCdf α m m = 0 ∧
      (∀ x, 0 < x → hrParPdf α m x / (1 - hrParCdf α m x) = α / x) ∧
      StrictAntiOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) ∧
      ¬ MonotoneOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) := by
  have hma : 0 < m ^ α := Real.rpow_pos_of_pos hm α
  have hhaz : ∀ x, 0 < x → hrParPdf α m x / (1 - hrParCdf α m x) = α / x := by
    intro x hx
    unfold hrParPdf hrParCdf
    have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx _
    rw [Real.rpow_sub_one hx.ne', sub_sub_cancel]
    field_simp
  have hanti : StrictAntiOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    simp only
    rw [hhaz a ha0, hhaz b (ha0.trans hab)]
    exact div_lt_div_of_pos_left hα ha0 hab
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, hhaz, hanti, fun hmono => ?_⟩
  · have h := ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul
      (m ^ α)).const_sub 1
    unfold hrParCdf hrParPdf
    convert h using 1
    ring
  · unfold hrParPdf
    have := Real.rpow_pos_of_pos hx (-α - 1)
    positivity
  · unfold hrParCdf
    rw [Real.rpow_neg hm.le, mul_inv_cancel₀ hma.ne', sub_self]
  · have hm0 : m ∈ Set.Ici m := Set.mem_Ici.2 le_rfl
    have hm1 : m + 1 ∈ Set.Ici m := Set.mem_Ici.2 (by linarith)
    have h1 := hmono hm0 hm1 (by linarith)
    have h2 := hanti hm0 hm1 (by linarith)
    exact absurd h1 (not_le.2 h2)

/-- The normal density shifted by `s`: `φ(x + s) = φ(x)e^{−(2(x − μ)s + s²)/(2v)}`. -/
theorem hr_normal_shift (μ : ℝ) (v : NNReal) (x s : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ v (s + x) =
      ProbabilityTheory.gaussianPDFReal μ v x *
        Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v))) := by
  simp only [ProbabilityTheory.gaussianPDFReal]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The normal Mills ratio `M(x) = ∫_0^∞ e^{−(2(x − μ)s + s²)/(2v)} ds` (`= (1 − Φ(x))/φ(x)`). -/
noncomputable def hrMills (μ : ℝ) (v : NNReal) (x : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v)))

/-- The Mills-ratio integrand is integrable on `(0, ∞)`. -/
theorem hr_mills_integrable (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    IntegrableOn (fun s => Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v))))
      (Set.Ioi (0 : ℝ)) := by
  have hpos := ProbabilityTheory.gaussianPDFReal_pos μ v x hv
  have h := ((ProbabilityTheory.integrable_gaussianPDFReal μ v).comp_add_right x).const_mul
    (ProbabilityTheory.gaussianPDFReal μ v x)⁻¹
  refine (h.congr (Filter.Eventually.of_forall fun s => ?_)).integrableOn
  simp only [hr_normal_shift]
  field_simp

/-- The normal tail: `1 − Φ(x) = ∫_x^∞ φ = φ(x)M(x)`. -/
theorem hr_normal_tail (μ : ℝ) (v : NNReal) (x : ℝ) :
    ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t =
      ProbabilityTheory.gaussianPDFReal μ v x * hrMills μ v x := by
  have h1 : ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t =
      ∫ s in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal μ v (s + x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ x]
    congr 1
    funext s
    simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
  rw [h1, hrMills, ← integral_const_mul]
  simp only [hr_normal_shift]

/-- The Mills ratio is positive and strictly decreasing. -/
theorem hr_mills_pos_strictAnti (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (∀ x, 0 < hrMills μ v x) ∧ StrictAnti (hrMills μ v) := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.1 h.symm))
  have hvol : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := by simp
  refine ⟨fun x => ?_, fun a b hab => ?_⟩
  · unfold hrMills
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le) (hr_mills_integrable μ hv x)]
    refine lt_of_lt_of_le hvol (measure_mono fun s hs => ⟨?_, hs⟩)
    exact (Real.exp_pos _).ne'
  · have hd : 0 < hrMills μ v a - hrMills μ v b := by
      unfold hrMills
      rw [← integral_sub (hr_mills_integrable μ hv a) (hr_mills_integrable μ hv b)]
      have hlt : ∀ s ∈ Set.Ioi (0 : ℝ),
          Real.exp (-((2 * (b - μ) * s + s ^ 2) / (2 * v))) <
            Real.exp (-((2 * (a - μ) * s + s ^ 2) / (2 * v))) := by
        intro s hs
        refine Real.exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right ?_ (by positivity)))
        have : 0 < s := hs
        nlinarith
      have h0 : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s =>
          Real.exp (-((2 * (a - μ) * s + s ^ 2) / (2 * v))) -
            Real.exp (-((2 * (b - μ) * s + s ^ 2) / (2 * v))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (sub_pos.2 (hlt s hs)).le
      refine (setIntegral_pos_iff_support_of_nonneg_ae h0
        ((hr_mills_integrable μ hv a).sub (hr_mills_integrable μ hv b))).2 ?_
      refine lt_of_lt_of_le hvol (measure_mono fun s hs => ⟨?_, hs⟩)
      exact (sub_pos.2 (hlt s hs)).ne'
    linarith

/-- **Claim** (Tirole, p. 156), the normal distribution `N(μ, v)`, `v > 0` (Mathlib's
`gaussianReal`, density `gaussianPDFReal`): `1 − Φ(x) = ∫_x^∞ φ = φ(x)M(x)` with the Mills ratio
`M` strictly decreasing, so the hazard rate `φ/(1 − Φ) = 1/M` is strictly increasing on `ℝ`.
(This is the Mills-ratio inequality `φ(x) > ((x − μ)/v)(1 − Φ(x))` in integrated form.) -/
theorem claim_3_5_1_2_h_normal (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (∀ x, 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x =
      ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t) ∧
      (∀ x, 0 < 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x) ∧
      StrictMono (fun x => ProbabilityTheory.gaussianPDFReal μ v x /
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x)) := by
  obtain ⟨hMpos, hManti⟩ := hr_mills_pos_strictAnti μ hv
  have htail : ∀ x, 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x =
      ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t := by
    intro x
    rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
      Set.compl_Iic, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral μ hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        fun t _ => ProbabilityTheory.gaussianPDFReal_nonneg μ v t)]
  have hpos : ∀ x, 0 < 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x := by
    intro x
    rw [htail, hr_normal_tail]
    exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos μ v x hv) (hMpos x)
  refine ⟨htail, hpos, fun a b hab => ?_⟩
  simp only [htail, hr_normal_tail]
  have ha := ProbabilityTheory.gaussianPDFReal_pos μ v a hv
  have hb := ProbabilityTheory.gaussianPDFReal_pos μ v b hv
  rw [div_mul_cancel_left₀ ha.ne', div_mul_cancel_left₀ hb.ne']
  exact (inv_lt_inv₀ (hMpos a) (hMpos b)).2 (hManti hab)

/-- **Claim** (Tirole, p. 156), truncation: if `F` (with `F ≤ 1`) has a nondecreasing hazard rate
`f/(1 − F)` on `[a, b)` and `F(x) < F(b)` there, the distribution truncated to `[a, b]` (density
`f/(F(b) − F(a))`, distribution function `(F − F(a))/(F(b) − F(a))`) has hazard rate
`f/(F(b) − F)`, which is again nondecreasing on `[a, b)`. -/
theorem claim_3_5_1_2_h_truncation {f F : ℝ → ℝ} {a b : ℝ} (hFb : F b ≤ 1)
    (hlt : ∀ x ∈ Set.Ico a b, F x < F b) (hmono : MonotoneOn F (Set.Ico a b))
    (hf0 : ∀ x, 0 ≤ f x) (hhaz : MonotoneOn (fun x => f x / (1 - F x)) (Set.Ico a b)) :
    (∀ x ∈ Set.Ico a b,
      (f x / (F b - F a)) / (1 - (F x - F a) / (F b - F a)) = f x / (F b - F x)) ∧
      MonotoneOn (fun x => f x / (F b - F x)) (Set.Ico a b) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have ha : F a < F b := hlt a ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
    have hx' := hlt x hx
    have h1 : F b - F a ≠ 0 := (sub_pos.2 ha).ne'
    have h2 : F b - F x ≠ 0 := (sub_pos.2 hx').ne'
    rw [one_sub_div h1, div_div_div_cancel_right₀ h1]
    congr 1
    ring
  · have hx' := hlt x hx
    have hy' := hlt y hy
    have hFxy := hmono hx hy hxy
    have hx1 : 0 < 1 - F x := by linarith
    have hy1 : 0 < 1 - F y := by linarith
    have hr : (1 - F x) / (F b - F x) ≤ (1 - F y) / (F b - F y) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hh := hhaz hx hy hxy
    simp only at hh ⊢
    have ex : f x / (F b - F x) = f x / (1 - F x) * ((1 - F x) / (F b - F x)) := by
      field_simp
    have ey : f y / (F b - F y) = f y / (1 - F y) * ((1 - F y) / (F b - F y)) := by
      field_simp
    rw [ex, ey]
    exact mul_le_mul hh hr (div_nonneg hx1.le (by linarith))
      (div_nonneg (hf0 y) hy1.le)

/-! ### More general gross surplus functions `V(q, θ)` (p. 157) -/

/-- **Model** (Tirole, p. 157). With a general gross surplus `V(q, θ)` (`V x θ`), the utility of
type `θ` from his own bundle, `U(θ) = V(q(θ), θ) − T(q(θ))`. -/
def gvU (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (θ : ℝ) : ℝ := V (q θ) θ - T θ

/-- **Model** (Tirole, p. 157). Incentive compatibility for a general `V(q, θ)`:
`V(q(θ), θ) − T(q(θ)) ≥ V(q(θ̂), θ) − T(q(θ̂))` for all `θ, θ̂ ∈ [θ̲, θ̄]`. -/
def GVIC (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θh ∈ Set.Icc lo hi, V (q θh) θ - T θh ≤ gvU V q T θ

/-- **Model** (Tirole, p. 157). Individual rationality for a general `V(q, θ)`. -/
def GVIR (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, 0 ≤ gvU V q T θ

/-- **Model** (Tirole, p. 157), the regularity of a general `V(q, θ)` used below, with `Vθ` the
partial derivative `∂V/∂θ`: (i) `∂V/∂θ` exists at interior types; (ii) `V` is Lipschitz in `θ`
uniformly over bounded quantity sets; (iii) `∂V/∂θ` is strictly increasing in `q` (the sorting
condition `∂²V/∂q∂θ > 0`, in integrated form); (iv) `∂V/∂θ ≥ 0`; (v) `∂V/∂θ(x, ·)` is
integrable on `[θ̲, θ̄]`. -/
def GVRegular (V Vθ : ℝ → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  (∀ x, 0 ≤ x → ∀ t ∈ Set.Ioo lo hi, HasDerivAt (V x) (Vθ x t) t) ∧
    (∀ M, ∃ K, ∀ x ∈ Set.Icc 0 M, ∀ b ∈ Set.Icc lo hi, ∀ d ∈ Set.Icc lo hi,
      |V x b - V x d| ≤ K * |b - d|) ∧
    (∀ x x', 0 ≤ x → x < x' → ∀ t ∈ Set.Icc lo hi, Vθ x t < Vθ x' t) ∧
    (∀ x, 0 ≤ x → ∀ t ∈ Set.Icc lo hi, 0 ≤ Vθ x t) ∧
    (∀ x, 0 ≤ x → IntervalIntegrable (Vθ x) volume lo hi)

/-- **Model** (Tirole, p. 157). A feasible menu for a general `V(q, θ)`: `q ≥ 0`, incentive
compatibility, individual rationality, and the integrability that makes `Πᵐ` and its
integration by parts meaningful. -/
def GVFeasible (D : TypeDensity) (V Vθ : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧ GVIC V q T D.lo D.hi ∧ GVIR V q T D.lo D.hi ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => V (q θ) θ) D.measure ∧
    Integrable (fun θ => Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) D.measure ∧
    IntervalIntegrable (fun θ => Vθ (q θ) θ) volume D.lo D.hi

/-- **Model** (Tirole, p. 157). The virtual surplus for a general `V(q, θ)`:
`[V(x, θ) − cx]f(θ) − (∂V/∂θ)(x, θ)[1 − F(θ)]`. -/
noncomputable def gvVirtualSurplus (D : TypeDensity) (c : ℝ) (V Vθ : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (V x θ - c * x) * D.dens θ - Vθ x θ * (1 - D.cdf θ)

/-- **Model** (Tirole, p. 157). The payment leaving type `θ` the utility
`U(θ) = ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du`. -/
noncomputable def gvTariff (V Vθ : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (lo θ : ℝ) : ℝ :=
  V (q θ) θ - ∫ u in lo..θ, Vθ (q u) u

/-- Under `GVRegular`, `V(x, ·)` is continuous on `[θ̲, θ̄]` for `x ≥ 0`. -/
theorem gv_continuousOn {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousOn (V x) (Set.Icc lo hi) := by
  obtain ⟨K, hK⟩ := hR.2.1 x
  refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun b hb d hd => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
  exact (hK x ⟨hx, le_rfl⟩ b hb d hd).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- Under `GVRegular`, `∫_a^b (∂V/∂θ)(x, u) du = V(x, b) − V(x, a)` for `θ̲ ≤ a ≤ b ≤ θ̄`. -/
theorem gv_ftc {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi) {x a b : ℝ}
    (hx : 0 ≤ x) (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    ∫ u in a..b, Vθ x u = V x b - V x a := by
  have hsub : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((gv_continuousOn hR hx).mono hsub)
    (fun t ht => hR.1 x hx t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩) ?_
  refine (hR.2.2.2.2 x hx).mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
  exact hsub

/-- **Claim** (Tirole, p. 157), the sorting condition: under `GVRegular` (`∂²V/∂q∂θ > 0` in
integrated form), `V` has strictly increasing differences: for `0 ≤ x < x'` and
`θ̲ ≤ t < t' ≤ θ̄`, `V(x', t) − V(x, t) < V(x', t') − V(x, t')`. -/
theorem gv_increasing_differences {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi)
    {x x' t t' : ℝ} (hx : 0 ≤ x) (hxx : x < x') (ht : t ∈ Set.Icc lo hi)
    (ht' : t' ∈ Set.Icc lo hi) (htt : t < t') : V x' t - V x t < V x' t' - V x t' := by
  have hx' : 0 ≤ x' := hx.trans hxx.le
  have hmono : StrictMonoOn (fun s => V x' s - V x s) (Set.Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      ((gv_continuousOn hR hx').sub (gv_continuousOn hR hx)) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [show (fun s => V x' s - V x s) = V x' - V x from rfl,
      ((hR.1 x' hx' s hs).sub (hR.1 x hx s hs)).deriv]
    exact sub_pos.2 (hR.2.2.1 x x' hx hxx s (Set.Ioo_subset_Icc_self hs))
  exact hmono ht ht' htt

/-- **Claim** (Tirole, p. 157), "the above theory holds", monotonicity: under the sorting
condition, every incentive-compatible menu has a nondecreasing quantity schedule. -/
theorem claim_3_5_1_2_o_monotone {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ} {lo hi : ℝ}
    (hR : GVRegular V Vθ lo hi) (hq : ∀ θ, 0 ≤ q θ) (hIC : GVIC V q T lo hi) :
    MonotoneOn q (Set.Icc lo hi) := by
  intro a ha b hb hab
  by_contra h
  have hlt : q b < q a := not_le.1 h
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
  have hd := gv_increasing_differences hR (hq b) hlt ha hb hab'
  have h1 := hIC a ha b hb
  have h2 := hIC b hb a ha
  unfold gvU at h1 h2
  linarith

/-- **Claim** (Tirole, p. 157), "the above theory holds", the envelope formula: under
`GVRegular`, every incentive-compatible menu has
`U(θ) = U(θ̲) + ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du` for all `θ ∈ [θ̲, θ̄]` (`U` is Lipschitz, hence
absolutely continuous, with `U'(θ) = ∂V/∂θ(q(θ), θ)` wherever it is differentiable). -/
theorem claim_3_5_1_2_o {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ} {lo hi : ℝ}
    (hR : GVRegular V Vθ lo hi) (hq : ∀ θ, 0 ≤ q θ) (hIC : GVIC V q T lo hi) :
    ∀ θ ∈ Set.Icc lo hi, gvU V q T θ = gvU V q T lo + ∫ u in lo..θ, Vθ (q u) u := by
  intro θ hθ
  have hle : lo ≤ hi := hθ.1.trans hθ.2
  have hmono := claim_3_5_1_2_o_monotone hR hq hIC
  obtain ⟨K, hK⟩ := hR.2.1 (q hi)
  have hqb : ∀ u ∈ Set.Icc lo hi, q u ∈ Set.Icc 0 (q hi) :=
    fun u hu => ⟨hq u, hmono hu ⟨hle, le_rfl⟩ hu.2⟩
  have hL : LipschitzOnWith K.toNNReal (gvU V q T) (Set.uIcc lo θ) := by
    rw [Set.uIcc_of_le hθ.1]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have ha' : a ∈ Set.Icc lo hi := ⟨ha.1, ha.2.trans hθ.2⟩
    have hb' : b ∈ Set.Icc lo hi := ⟨hb.1, hb.2.trans hθ.2⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
    have h1 := hIC b hb' a ha'
    have h2 := hIC a ha' b hb'
    have k1 := hK (q a) (hqb a ha') a ha' b hb'
    have k2 := hK (q b) (hqb b hb') a ha' b hb'
    have hm : K * |a - b| ≤ max K 0 * |a - b| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    unfold gvU at h1 h2 ⊢
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hAC := hL.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ := by
    rw [ae_iff]
    simp
  have hcongr : ∫ x in lo..θ, deriv (gvU V q T) x = ∫ x in lo..θ, Vθ (q x) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hAC.ae_differentiableAt, hne] with x hdx hxθ hxI
    rw [Set.uIoc_of_le hθ.1] at hxI
    have hxo : x ∈ Set.Ioo lo hi := ⟨hxI.1, lt_of_lt_of_le (lt_of_le_of_ne hxI.2 hxθ) hθ.2⟩
    have hd := hdx (by rw [Set.uIcc_of_le hθ.1]; exact Set.Ioc_subset_Icc_self hxI)
    have hmin : IsLocalMin (fun y => gvU V q T y - V (q x) y) x := by
      filter_upwards [Icc_mem_nhds hxo.1 hxo.2] with y hy
      have := hIC y hy x (Set.Ioo_subset_Icc_self hxo)
      unfold gvU at this ⊢
      linarith
    have h0 := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub (hR.1 (q x) (hq x) x hxo))
    linarith
  rw [← hcongr, hFTC]
  ring

/-- **Claim** (Tirole, pp. 156-157), integration by parts for a general `V(q, θ)`: for a feasible
menu, `Πᵐ = E[V(q(θ), θ) − cq(θ) − (∂V/∂θ)(q(θ), θ)(1 − F(θ))/f(θ)] − U(θ̲)`. -/
theorem claim_3_5_1_2_o_profit (D : TypeDensity) (c : ℝ) {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ}
    (hR : GVRegular V Vθ D.lo D.hi) (hF : GVFeasible D V Vθ q T) :
    ncProfit D c q T = ∫ θ, (V (q θ) θ - c * q θ -
      Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) ∂D.measure - gvU V q T D.lo := by
  have := D.isProbabilityMeasure
  have hle : D.lo ≤ D.hi := D.lo_lt_hi.le
  obtain ⟨hq, hIC, -, hqi, hT, hV, hr, hg⟩ := hF
  have henv := claim_3_5_1_2_o hR hq hIC
  set P : ℝ → ℝ := fun θ => ∫ s in D.lo..θ, Vθ (q s) s with hP
  have hae : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  have htP : T =ᵐ[D.measure] fun θ => V (q θ) θ - gvU V q T D.lo - P θ := by
    filter_upwards [hae] with θ hθ
    have := henv θ hθ
    unfold gvU at this ⊢
    simp only [hP]
    linarith
  have hPint : Integrable P D.measure := by
    refine ((hV.sub (integrable_const (gvU V q T D.lo))).sub hT).congr ?_
    filter_upwards [htP] with θ hθ
    simp only [Pi.sub_apply]
    rw [hθ]
    ring
  have hEP : ∫ θ, P θ ∂D.measure = ∫ s in D.lo..D.hi, Vθ (q s) s * (1 - D.cdf s) := by
    rw [hP, td_integral_integral_eq D.measure hle D.measure_compl_Icc hg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    simp only [D.measureReal_Ici hs]
  have hEr : ∫ θ, Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ) ∂D.measure =
      ∫ s in D.lo..D.hi, Vθ (q s) s * (1 - D.cdf s) := by
    rw [D.integral_eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    have := (D.dens_pos s hs).ne'
    field_simp
  have hET : ∫ θ, T θ ∂D.measure =
      ∫ θ, V (q θ) θ ∂D.measure - gvU V q T D.lo - ∫ θ, P θ ∂D.measure := by
    have e1 : ∫ θ, (V (q θ) θ - gvU V q T D.lo - P θ) ∂D.measure =
        ∫ θ, (V (q θ) θ - gvU V q T D.lo) ∂D.measure - ∫ θ, P θ ∂D.measure :=
      integral_sub (hV.sub (integrable_const _)) hPint
    have e2 : ∫ θ, (V (q θ) θ - gvU V q T D.lo) ∂D.measure =
        ∫ θ, V (q θ) θ ∂D.measure - ∫ _θ, gvU V q T D.lo ∂D.measure :=
      integral_sub hV (integrable_const _)
    rw [integral_congr_ae htP, e1, e2, integral_const, probReal_univ, one_smul]
  have e3 : ∫ θ, (T θ - c * q θ) ∂D.measure = ∫ θ, T θ ∂D.measure - ∫ θ, c * q θ ∂D.measure :=
    integral_sub hT (hqi.const_mul c)
  have e4 : ∫ θ, (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) ∂D.measure =
      ∫ θ, (V (q θ) θ - c * q θ) ∂D.measure -
        ∫ θ, Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ) ∂D.measure :=
    integral_sub (hV.sub (hqi.const_mul c)) hr
  have e5 : ∫ θ, (V (q θ) θ - c * q θ) ∂D.measure =
      ∫ θ, V (q θ) θ ∂D.measure - ∫ θ, c * q θ ∂D.measure :=
    integral_sub hV (hqi.const_mul c)
  unfold ncProfit
  rw [e3, e4, e5, hET, hEP, hEr]
  ring

/-- **Claim** (Tirole, p. 157), "the above theory holds", sufficiency: under `GVRegular`, let
`q ≥ 0` be nondecreasing and maximise the virtual surplus
`[V(q, θ) − cq]f(θ) − (∂V/∂θ)(q, θ)[1 − F(θ)]` pointwise, and let `T` leave
`U(θ) = ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du`. Then (given the integrability of `q`, `T`,
`V(q(θ), θ)`, `(∂V/∂θ)(q(θ), θ)(1 − F)/f` and `(∂V/∂θ)(q(θ), θ)`) the menu is incentive
compatible, individually rational, leaves `U(θ̲) = 0`, and maximises `Πᵐ` among all feasible
menus. -/
theorem claim_3_5_1_2_p (D : TypeDensity) (c : ℝ) {V Vθ : ℝ → ℝ → ℝ} {qs : ℝ → ℝ}
    (hR : GVRegular V Vθ D.lo D.hi) (hq : ∀ θ, 0 ≤ qs θ)
    (hmono : MonotoneOn qs (Set.Icc D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (gvVirtualSurplus D c V Vθ θ) (qs θ))
    (hqi : Integrable qs D.measure) (hTi : Integrable (gvTariff V Vθ qs D.lo) D.measure)
    (hVi : Integrable (fun θ => V (qs θ) θ) D.measure)
    (hr : Integrable (fun θ => Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) D.measure)
    (hg : IntervalIntegrable (fun θ => Vθ (qs θ) θ) volume D.lo D.hi) :
    GVFeasible D V Vθ qs (gvTariff V Vθ qs D.lo) ∧ gvU V qs (gvTariff V Vθ qs D.lo) D.lo = 0 ∧
      ∀ q T, GVFeasible D V Vθ q T →
        ncProfit D c q T ≤ ncProfit D c qs (gvTariff V Vθ qs D.lo) := by
  have hle : D.lo ≤ D.hi := D.lo_lt_hi.le
  set Ts := gvTariff V Vθ qs D.lo with hTs
  have hU : ∀ θ, gvU V qs Ts θ = ∫ u in D.lo..θ, Vθ (qs u) u := by
    intro θ; simp only [hTs, gvU, gvTariff]; ring
  have hgi : ∀ a b, a ∈ Set.Icc D.lo D.hi → b ∈ Set.Icc D.lo D.hi →
      IntervalIntegrable (fun θ => Vθ (qs θ) θ) volume a b := by
    intro a b ha hb
    refine hg.mono_set ?_
    rw [Set.uIcc_of_le hle]
    exact Set.uIcc_subset_Icc ha hb
  have hVθi : ∀ x, 0 ≤ x → ∀ a b, a ∈ Set.Icc D.lo D.hi → b ∈ Set.Icc D.lo D.hi →
      IntervalIntegrable (Vθ x) volume a b := by
    intro x hx a b ha hb
    refine (hR.2.2.2.2 x hx).mono_set ?_
    rw [Set.uIcc_of_le hle]
    exact Set.uIcc_subset_Icc ha hb
  have hpt : ∀ x, 0 ≤ x → ∀ u ∈ Set.Icc D.lo D.hi, x ≤ qs u → Vθ x u ≤ Vθ (qs u) u := by
    intro x hx u hu hxu
    rcases eq_or_lt_of_le hxu with h | h
    · rw [h]
    · exact (hR.2.2.1 x (qs u) hx h u hu).le
  have hpt' : ∀ x, 0 ≤ x → ∀ u ∈ Set.Icc D.lo D.hi, qs u ≤ x → Vθ (qs u) u ≤ Vθ x u := by
    intro x _ u hu hxu
    rcases eq_or_lt_of_le hxu with h | h
    · rw [h]
    · exact (hR.2.2.1 (qs u) x (hq u) h u hu).le
  have hIC : GVIC V qs Ts D.lo D.hi := by
    intro θ hθ θh hθh
    have hsplit : (∫ u in D.lo..θ, Vθ (qs u) u) - ∫ u in D.lo..θh, Vθ (qs u) u =
        ∫ u in θh..θ, Vθ (qs u) u :=
      intervalIntegral.integral_interval_sub_left (hgi _ _ ⟨le_rfl, hle⟩ hθ)
        (hgi _ _ ⟨le_rfl, hle⟩ hθh)
    have hTs' : Ts θh = V (qs θh) θh - ∫ u in D.lo..θh, Vθ (qs u) u := rfl
    rw [hU, hTs']
    rcases le_or_gt θh θ with h | h
    · have hf := gv_ftc hR (hq θh) hθh.1 h hθ.2
      have hm := intervalIntegral.integral_mono_on h (hVθi _ (hq θh) _ _ hθh hθ)
        (hgi _ _ hθh hθ) fun u hu =>
          hpt _ (hq θh) u ⟨hθh.1.trans hu.1, hu.2.trans hθ.2⟩
            (hmono hθh ⟨hθh.1.trans hu.1, hu.2.trans hθ.2⟩ hu.1)
      linarith
    · have hf := gv_ftc hR (hq θh) hθ.1 h.le hθh.2
      have hm := intervalIntegral.integral_mono_on h.le (hgi _ _ hθ hθh)
        (hVθi _ (hq θh) _ _ hθ hθh) fun u hu =>
          hpt' _ (hq θh) u ⟨hθ.1.trans hu.1, hu.2.trans hθh.2⟩
            (hmono ⟨hθ.1.trans hu.1, hu.2.trans hθh.2⟩ hθh hu.2)
      rw [intervalIntegral.integral_symm θ θh] at hsplit
      linarith
  have hIR : GVIR V qs Ts D.lo D.hi := by
    intro θ hθ
    rw [hU]
    exact intervalIntegral.integral_nonneg hθ.1 fun u hu =>
      hR.2.2.2.1 _ (hq u) u ⟨hu.1, hu.2.trans hθ.2⟩
  have hfeas : GVFeasible D V Vθ qs Ts := ⟨hq, hIC, hIR, hqi, hTi, hVi, hr, hg⟩
  have h0 : gvU V qs Ts D.lo = 0 := by rw [hU, intervalIntegral.integral_same]
  refine ⟨hfeas, h0, fun q T hF => ?_⟩
  have hIRlo := hF.2.2.1 D.lo ⟨le_rfl, hle⟩
  rw [claim_3_5_1_2_o_profit D c hR hF, claim_3_5_1_2_o_profit D c hR hfeas, h0]
  obtain ⟨hq', -, -, hqi', -, hV', hr', -⟩ := hF
  have hmon : ∫ θ, (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))
      ∂D.measure ≤ ∫ θ, (V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ))
      ∂D.measure := integral_mono_ae ((hV'.sub (hqi'.const_mul c)).sub hr')
    ((hVi.sub (hqi.const_mul c)).sub hr) (by
      filter_upwards [mem_ae_iff.2 D.measure_compl_Icc] with θ hθ
      have hd := D.dens_pos θ hθ
      have hm := (hmax θ hθ).2 (q θ) (hq' θ)
      unfold gvVirtualSurplus at hm
      have key : ((V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) -
          (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))) * D.dens θ =
          ((V (qs θ) θ - c * qs θ) * D.dens θ - Vθ (qs θ) θ * (1 - D.cdf θ)) -
          ((V (q θ) θ - c * q θ) * D.dens θ - Vθ (q θ) θ * (1 - D.cdf θ)) := by
        field_simp
      have hk : 0 ≤ ((V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) -
          (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))) := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) hd
        linarith
      linarith)
  linarith

/-- Exercise 3.7's gross surplus `V(q, θ) = [1 − (1 − q)²]/2 + θq`, with `∂V/∂θ = q`, satisfies
`GVRegular` on every type interval (`∂²V/∂q∂θ = 1 > 0`). -/
theorem gv_regular_ex37 (lo hi : ℝ) : GVRegular ex37V (fun x _ => x) lo hi := by
  refine ⟨fun x _ t _ => ?_, fun M => ⟨M, fun x hx b _ d _ => ?_⟩, fun x x' _ h t _ => h,
    fun x hx t _ => hx, fun x _ => continuous_const.intervalIntegrable _ _⟩
  · change HasDerivAt (fun θ => quadV x + θ * x) x t
    simpa using ((hasDerivAt_id' t).mul_const x).const_add (quadV x)
  · unfold ex37V
    rw [show quadV x + b * x - (quadV x + d * x) = (b - d) * x by ring, abs_mul,
      abs_of_nonneg hx.1, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)

/-- The schedule of the general-`V` instance, `q(θ) = max(0, 2θ − 2 − c)`. -/
noncomputable def gvEx37Q (c θ : ℝ) : ℝ := max 0 (2 * θ - 2 - c)

/-- **Claim** (Tirole, p. 157), a concrete instance of `claim_3_5_1_2_p` with a gross surplus
that is not of the form `θV(q)`: `V(q, θ) = [1 − (1 − q)²]/2 + θq` (Exercise 3.7's form,
`∂V/∂θ = q`), `θ` uniform on `[2, 3]` and `0 ≤ c ≤ 1`. The schedule `q(θ) = 2θ − 2 − c` (which
solves (3.14'), `1 − q + θ = c + (3 − θ) · 1`) with
`T(θ) = V(q(θ), θ) − (θ − 2)(θ − c)` is feasible, leaves `U(2) = 0`, and maximises `Πᵐ` among
all feasible menus. -/
theorem claim_3_5_1_2_p_instance {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := uniformDensity 2 3 (by norm_num)
    let q := gvEx37Q c
    GVFeasible D ex37V (fun x _ => x) q (gvTariff ex37V (fun x _ => x) q D.lo) ∧
      gvU ex37V q (gvTariff ex37V (fun x _ => x) q D.lo) D.lo = 0 ∧
      (∀ q' T', GVFeasible D ex37V (fun x _ => x) q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (gvTariff ex37V (fun x _ => x) q D.lo)) ∧
      ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 2 * θ - 2 - c ∧
        gvTariff ex37V (fun x _ => x) q D.lo θ = ex37V (q θ) θ - (θ - 2) * (θ - c) := by
  intro D q
  have hlo : D.lo = 2 := rfl
  have hqeq : ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 2 * θ - 2 - c := fun θ hθ =>
    max_eq_right (by linarith [hθ.1])
  have hq0 : ∀ θ, 0 ≤ q θ := fun θ => le_max_left _ _
  have hlin : Continuous fun θ : ℝ => 2 * θ - 2 - c :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const
  have hqc : Continuous q := continuous_const.max hlin
  have hint : ∀ θ ∈ Set.Icc (2 : ℝ) 3, ∫ u in (2 : ℝ)..θ, q u = (θ - 2) * (θ - c) := by
    intro θ hθ
    rw [intervalIntegral.integral_congr (g := fun u => 2 * u - 2 - c) fun u hu => by
      rw [Set.uIcc_of_le hθ.1] at hu
      exact hqeq u ⟨hu.1, hu.2.trans hθ.2⟩]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u ^ 2 - (2 + c) * u)
      (fun u _ => ?_) (hlin.intervalIntegrable _ _)]
    · ring
    · convert (hasDerivAt_pow 2 u).sub ((hasDerivAt_id' u).const_mul (2 + c)) using 1
      ring
  have hT : ∀ θ ∈ Set.Icc (2 : ℝ) 3,
      gvTariff ex37V (fun x _ => x) q D.lo θ = ex37V (q θ) θ - (θ - 2) * (θ - c) := by
    intro θ hθ
    change ex37V (q θ) θ - ∫ u in D.lo..θ, q u = _
    rw [hlo, hint θ hθ]
  have hmono : MonotoneOn q (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    rw [hqeq a ha, hqeq b hb]
    linarith
  have hd : ∀ θ ∈ Set.Icc D.lo D.hi, D.dens θ = 1 := by
    intro θ hθ
    change (Set.Icc (2 : ℝ) 3).indicator (fun _ => ((3 : ℝ) - 2)⁻¹) θ = 1
    rw [Set.indicator_of_mem (show θ ∈ Set.Icc (2 : ℝ) 3 from hθ)]
    norm_num
  have hF : ∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = θ - 2 := by
    intro θ hθ
    have h := oa_uniform_cdf (a := (2 : ℝ)) (b := 3) (by norm_num) (x := θ) hθ
    change (uniformDensity 2 3 (by norm_num)).cdf θ = _
    rw [h]
    norm_num
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi,
      OCArgmax (gvVirtualSurplus D c ex37V (fun x _ => x) θ) (q θ) := by
    intro θ hθ
    refine ⟨hq0 θ, fun y _ => ?_⟩
    unfold gvVirtualSurplus ex37V quadV
    rw [hd θ hθ, hF θ hθ, hqeq θ hθ]
    nlinarith [sq_nonneg (y - (2 * θ - 2 - c))]
  have hVc : Continuous fun θ => ex37V (q θ) θ :=
    (quadV_differentiable.continuous.comp hqc).add (continuous_id.mul hqc)
  have hb : ∀ θ ∈ Set.Icc D.lo D.hi, 1 - c ≤ q θ ∧ q θ ≤ 4 - c := by
    intro θ hθ
    rw [hqeq θ hθ]
    have h2 : (2 : ℝ) ≤ θ := hθ.1
    have h3 : θ ≤ 3 := hθ.2
    constructor <;> linarith
  have hVb : ∀ θ ∈ Set.Icc D.lo D.hi, |ex37V (q θ) θ| ≤ 20 := by
    intro θ hθ
    obtain ⟨h1, h4⟩ := hb θ hθ
    have h2 : (2 : ℝ) ≤ θ := hθ.1
    have h3 : θ ≤ 3 := hθ.2
    unfold ex37V quadV
    rw [abs_le]
    constructor <;> nlinarith
  have hfeas := claim_3_5_1_2_p D c (gv_regular_ex37 D.lo D.hi) hq0 hmono hmax
    (oc_integrable_of_bound D hqc.measurable 4 fun θ hθ => by
      obtain ⟨h1, h4⟩ := hb θ hθ
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D (show Continuous (gvTariff ex37V (fun x _ => x) q D.lo) from
      hVc.sub (intervalIntegral.continuous_primitive (fun a b => hqc.intervalIntegrable a b)
        D.lo)).measurable 30 fun θ hθ => by
      rw [hT θ hθ]
      have hv := abs_le.1 (hVb θ hθ)
      have h2 : (2 : ℝ) ≤ θ := hθ.1
      have h3 : θ ≤ 3 := hθ.2
      rw [abs_le]
      constructor <;> nlinarith)
    (oc_integrable_of_bound D hVc.measurable 20 hVb)
    (oc_integrable_of_bound D (hqc.measurable.mul
      ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) 4
      fun θ hθ => by
        rw [hF θ hθ, hd θ hθ]
        obtain ⟨h1, h4⟩ := hb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        rw [abs_le]
        constructor <;> nlinarith)
    (hqc.intervalIntegrable _ _)
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2, fun θ hθ => ⟨hqeq θ hθ, hT θ hθ⟩⟩

end TIO.PriceDiscrimination
