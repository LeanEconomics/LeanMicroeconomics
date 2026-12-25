import MWGMechanismDesign.LinearBIC
import MWGMechanismDesign.TypeDensity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Incentive compatibility for a single agent

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 9-14).

* `DirectMechanism`: a pair `(q, t)` (Definition 2.1). The book's restriction `q(θ) ∈ [0, 1]` is
  the separate condition `DirectMechanism.IsUnitAlloc`, because the characterisation of incentive
  compatibility does not need it. `payoff`, `IsIC` (Definition 2.2) and `IsIR` (Definition 2.3)
  refer to an arbitrary set `T` of types, so that finite type sets are covered too.
* For an arbitrary type set: `lemma_2_1` (`q` is increasing), `payoff_slope_bounds`,
  `IsIC.monotoneOn_payoff`, `IsIC.isIR_iff`, `IsIC.monotoneOn_t`, `IsIC.exists_extension` (a
  mechanism that is incentive compatible on a bounded set of types extends to an interval).
* For an interval of types: `lemma_2_2` (the payoff is increasing, convex, differentiable at all but
  countably many types, with derivative `q`), `lemma_2_3`, `lemma_2_4`, `proposition_2_2`,
  `proposition_2_3`. The last four hold for allocations `q` with any real values
  (`IsIC.payoff_eq`, `IsIC.t_eq`, `isIC_iff`, `isIC_iff_payoff`).

Departure: in Lemma 2.2 the equation `u'(θ) = q(θ)` holds at interior types. At the two ends only
one-sided derivatives exist, and they can differ from `q` (`lemma_2_2_printed_false`). The right
derivative at the lowest type is the limit of `q` from the right (`lemma_2_2_lowest`), and the left
derivative at the highest type its limit from the left (`lemma_2_2_highest`).
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology

/-- **Definition 2.1** (Börgers, p. 9). A direct mechanism: the buyer who reports `θ` gets the good
with probability `q θ` and pays `t θ`. The requirement `q θ ∈ [0, 1]` is `IsUnitAlloc`. -/
structure DirectMechanism where
  q : ℝ → ℝ
  t : ℝ → ℝ

namespace DirectMechanism

/-- The allocation of the mechanism is a probability at every type in `T`. -/
def IsUnitAlloc (K : DirectMechanism) (T : Set ℝ) : Prop := ∀ θ ∈ T, K.q θ ∈ Set.Icc (0 : ℝ) 1

/-- The expected utility `u(θ) = θ q(θ) - t(θ)` of type `θ` from telling the truth
(Börgers, p. 10). -/
def payoff (K : DirectMechanism) (θ : ℝ) : ℝ := θ * K.q θ - K.t θ

/-- **Definition 2.2** (Börgers, pp. 10-11). Incentive compatibility on the type set `T`: no type
in `T` gains by reporting another type in `T`. -/
def IsIC (K : DirectMechanism) (T : Set ℝ) : Prop :=
  ∀ θ ∈ T, ∀ r ∈ T, θ * K.q r - K.t r ≤ K.payoff θ

/-- **Definition 2.3** (Börgers, p. 11). Individual rationality on the type set `T`. -/
def IsIR (K : DirectMechanism) (T : Set ℝ) : Prop := ∀ θ ∈ T, 0 ≤ K.payoff θ

variable {K : DirectMechanism} {T : Set ℝ} {lo hi : ℝ}

theorem IsIC.mono {T' : Set ℝ} (h : K.IsIC T) (hT : T' ⊆ T) : K.IsIC T' :=
  fun θ hθ r hr => h θ (hT hθ) r (hT hr)

/-- The slope bounds behind the envelope formula: `(y - x) q(x) ≤ u(y) - u(x) ≤ (y - x) q(y)`. -/
theorem IsIC.payoff_slope_bounds (h : K.IsIC T) {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) :
    (y - x) * K.q x ≤ K.payoff y - K.payoff x ∧
      K.payoff y - K.payoff x ≤ (y - x) * K.q y := by
  have h1 := h y hy x hx
  have h2 := h x hx y hy
  unfold payoff at *
  constructor <;> linarith

/-- An incentive compatible mechanism has an increasing allocation, on any set of types. -/
theorem IsIC.monotoneOn_q (h : K.IsIC T) : MonotoneOn K.q T := by
  intro x hx y hy hxy
  rcases hxy.lt_or_eq with hlt | rfl
  · obtain ⟨h1, h2⟩ := h.payoff_slope_bounds hx hy
    by_contra hc
    push Not at hc
    nlinarith
  · exact le_rfl

/-- The payoff is increasing if the allocation is nonnegative, on any set of types. -/
theorem IsIC.monotoneOn_payoff (h : K.IsIC T) (hq : ∀ θ ∈ T, 0 ≤ K.q θ) :
    MonotoneOn K.payoff T := by
  intro x hx y hy hxy
  have h1 := (h.payoff_slope_bounds hx hy).1
  have := mul_nonneg (sub_nonneg.2 hxy) (hq x hx)
  linarith

/-- The payment is increasing on nonnegative types. In particular it is measurable: for incentive
compatible mechanisms the measurability asked for in endnote 2 (p. 9) is automatic. -/
theorem IsIC.monotoneOn_t (h : K.IsIC T) (h0 : ∀ θ ∈ T, 0 ≤ θ) : MonotoneOn K.t T := by
  intro x hx y hy hxy
  have h1 := h x hx y hy
  have := mul_nonneg (h0 x hx) (sub_nonneg.2 (h.monotoneOn_q hx hy hxy))
  unfold payoff at h1
  linarith

/-- For a type set with a lowest element `a` and a nonnegative allocation, individual rationality
is the participation constraint of the lowest type. -/
theorem IsIC.isIR_iff (h : K.IsIC T) (hq : ∀ θ ∈ T, 0 ≤ K.q θ) {a : ℝ} (ha : IsLeast T a) :
    K.IsIR T ↔ 0 ≤ K.payoff a :=
  ⟨fun h' => h' a ha.1, fun h' _ hθ => h'.trans (h.monotoneOn_payoff hq ha.1 hθ (ha.2 hθ))⟩

/-- Incentive compatibility in the notation of the project on MWG, Chapter 23. -/
theorem isIC_iff_linearIC : K.IsIC (Set.Icc lo hi) ↔
    MWG.MechanismDesign.LinearIC K.q (fun θ => -K.t θ) lo hi := by
  simp only [IsIC, MWG.MechanismDesign.LinearIC, payoff, sub_eq_add_neg]

/-- Incentive compatibility on an interval, for an allocation with any real values: `q` is
increasing and the payoff satisfies the envelope formula. -/
theorem isIC_iff_payoff : K.IsIC (Set.Icc lo hi) ↔ MonotoneOn K.q (Set.Icc lo hi) ∧
    ∀ θ ∈ Set.Icc lo hi, K.payoff θ = K.payoff lo + ∫ x in lo..θ, K.q x := by
  rw [isIC_iff_linearIC, MWG.MechanismDesign.linearIC_iff]
  simp only [payoff, sub_eq_add_neg]

/-- Incentive compatibility on an interval, for an allocation with any real values: `q` is
increasing and the payment satisfies the revenue formula. -/
theorem isIC_iff : K.IsIC (Set.Icc lo hi) ↔ MonotoneOn K.q (Set.Icc lo hi) ∧
    ∀ θ ∈ Set.Icc lo hi, K.t θ = K.t lo + (θ * K.q θ - lo * K.q lo) - ∫ x in lo..θ, K.q x := by
  rw [isIC_iff_payoff]
  refine and_congr_right fun _ => forall₂_congr fun θ _ => ?_
  unfold payoff
  constructor <;> intro h <;> linarith

theorem IsIC.payoff_eq (h : K.IsIC (Set.Icc lo hi)) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    K.payoff θ = K.payoff lo + ∫ x in lo..θ, K.q x := (isIC_iff_payoff.1 h).2 θ hθ

theorem IsIC.t_eq (h : K.IsIC (Set.Icc lo hi)) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    K.t θ = K.t lo + (θ * K.q θ - lo * K.q lo) - ∫ x in lo..θ, K.q x := (isIC_iff.1 h).2 θ hθ

/-- The payoff of an incentive compatible mechanism is convex on a convex set of types. -/
theorem IsIC.convexOn_payoff (h : K.IsIC T) (hT : Convex ℝ T) : ConvexOn ℝ T K.payoff := by
  refine ⟨hT, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := hT hx hy ha hb hab
  set z := a • x + b • y with hzdef
  have h1 := h x hx z hz
  have h2 := h y hy z hz
  have e : K.payoff z = a * (x * K.q z - K.t z) + b * (y * K.q z - K.t z) := by
    have : a * K.t z + b * K.t z = K.t z := by rw [← add_mul, hab, one_mul]
    have hz' : z = a * x + b * y := by simp [hzdef]
    unfold payoff
    calc z * K.q z - K.t z = (a * x + b * y) * K.q z - (a * K.t z + b * K.t z) := by
          rw [this, ← hz']
      _ = _ := by ring
  rw [e, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- A monotone function on an interval, extended to the real line by its end values. -/
noncomputable def extendIcc (h : lo ≤ hi) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (Set.projIcc lo hi h x)

theorem extendIcc_of_mem (h : lo ≤ hi) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    extendIcc h f x = f x := by rw [extendIcc, Set.projIcc_of_mem h hx]

theorem monotone_extendIcc (h : lo ≤ hi) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc lo hi)) :
    Monotone (extendIcc h f) := fun _ _ hxy =>
  hf (Subtype.coe_prop _) (Subtype.coe_prop _) (Set.monotone_projIcc h hxy)

theorem extendIcc_mem (h : lo ≤ hi) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x ∈ Set.Icc lo hi, f x ∈ s) (x : ℝ) : extendIcc h f x ∈ s :=
  hf _ (Subtype.coe_prop _)

/-- The envelope formula with the extended allocation, which is increasing on the whole line. -/
theorem IsIC.payoff_eq_extend (h : K.IsIC (Set.Icc lo hi)) (hle : lo ≤ hi) {θ : ℝ}
    (hθ : θ ∈ Set.Icc lo hi) :
    K.payoff θ = K.payoff lo + ∫ x in lo..θ, extendIcc hle K.q x := by
  rw [h.payoff_eq hθ]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.1] at hx
  exact (extendIcc_of_mem hle K.q ⟨hx.1, hx.2.trans hθ.2⟩).symm

/-- At an interior type where the extended allocation is continuous, the payoff has derivative
`q(θ)`. -/
theorem IsIC.hasDerivAt_payoff (h : K.IsIC (Set.Icc lo hi)) (hle : lo ≤ hi) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo lo hi) (hc : ContinuousAt (extendIcc hle K.q) θ) :
    HasDerivAt K.payoff (K.q θ) θ := by
  have hm := monotone_extendIcc hle h.monotoneOn_q
  have h1 : HasDerivAt (fun y => ∫ x in lo..y, extendIcc hle K.q x) (extendIcc hle K.q θ) θ :=
    intervalIntegral.integral_hasDerivAt_right hm.intervalIntegrable
      (hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hc
  rw [extendIcc_of_mem hle K.q (Set.Ioo_subset_Icc_self hθ)] at h1
  refine (h1.const_add (K.payoff lo)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
  exact h.payoff_eq_extend hle (Set.Ioo_subset_Icc_self hy)

/-- A mechanism that is incentive compatible and individually rational on a set `T` of types
contained in `[lo, hi]` extends to a mechanism on the whole interval with the same two properties:
the new types choose from the closure of the menu offered to `T`, with the option of staying out
added. -/
theorem IsIC.exists_extension (h : K.IsIC T) (hIR : K.IsIR T) (hq : K.IsUnitAlloc T)
    (hT : T ⊆ Set.Icc lo hi) (S : Set ℝ) :
    ∃ K' : DirectMechanism, (∀ θ ∈ T, K'.q θ = K.q θ ∧ K'.t θ = K.t θ) ∧
      K'.IsUnitAlloc S ∧ K'.IsIC S ∧ K'.IsIR S := by
  classical
  let M₀ : Set (ℝ × ℝ) := insert (0, 0) ((fun θ => (K.q θ, K.t θ)) '' T)
  have hbdd : ∃ B : ℝ, M₀ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-B) B := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp [M₀]⟩
    · refine ⟨max |hi| (|a| + |K.t a|), ?_⟩
      have hB : 0 ≤ max |hi| (|a| + |K.t a|) := (abs_nonneg _).trans (le_max_left _ _)
      refine Set.insert_subset ⟨by simp, by simp [hB]⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨hq θ hθ, ?_, ?_⟩
      · have h1 := h a ha θ hθ
        have h2 := hq a ha
        have h3 := hq θ hθ
        have e1 : a * K.q a - a * K.q θ ≤ |a| := by
          rw [← mul_sub]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
            linarith [h2.1, h2.2, h3.1, h3.2]
        have e2 := neg_abs_le (K.t a)
        have e3 := le_max_right |hi| (|a| + |K.t a|)
        unfold payoff at h1
        change -_ ≤ K.t θ
        linarith
      · have h1 := hIR θ hθ
        have h3 := hq θ hθ
        have h4 := (hT hθ).2
        have e1 : θ * K.q θ ≤ |hi| := by
          have : θ * K.q θ ≤ |hi| * K.q θ :=
            mul_le_mul_of_nonneg_right (h4.trans (le_abs_self _)) h3.1
          exact this.trans (mul_le_of_le_one_right (abs_nonneg _) h3.2)
        have e3 := le_max_left |hi| (|a| + |K.t a|)
        unfold payoff at h1
        change K.t θ ≤ _
        linarith
  obtain ⟨B, hB⟩ := hbdd
  have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-B) B) := isClosed_Icc.prod isClosed_Icc
  have hsub := closure_minimal hB hclosed
  have hcomp : IsCompact (closure M₀) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  have h0 : ((0, 0) : ℝ × ℝ) ∈ closure M₀ := subset_closure (Set.mem_insert _ _)
  have hcont : ∀ θ : ℝ, Continuous fun z : ℝ × ℝ => θ * z.1 - z.2 := fun θ => by fun_prop
  have hex : ∀ θ : ℝ, ∃ z ∈ closure M₀, (∀ w ∈ closure M₀, θ * w.1 - w.2 ≤ θ * z.1 - z.2) ∧
      (θ ∈ T → z = (K.q θ, K.t θ)) := by
    intro θ
    by_cases hθ : θ ∈ T
    · refine ⟨(K.q θ, K.t θ), subset_closure (Or.inr ⟨θ, hθ, rfl⟩), ?_, fun _ => rfl⟩
      have hc : IsClosed {w : ℝ × ℝ | θ * w.1 - w.2 ≤ θ * K.q θ - K.t θ} :=
        isClosed_le (hcont θ) continuous_const
      refine fun w hw => closure_minimal ?_ hc hw
      refine Set.insert_subset ?_ ?_
      · have := hIR θ hθ
        unfold payoff at this
        simpa using this
      · rintro _ ⟨r, hr, rfl⟩
        exact h θ hθ r hr
    · obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn ⟨_, h0⟩ (hcont θ).continuousOn
      exact ⟨z, hz, fun w hw => hmax hw, fun h' => absurd h' hθ⟩
  choose z hz hmax hT' using hex
  refine ⟨⟨fun θ => (z θ).1, fun θ => (z θ).2⟩, fun θ hθ => ?_, fun θ _ => (hsub (hz θ)).1,
    fun θ _ r _ => hmax θ _ (hz r), fun θ _ => ?_⟩
  · simp [hT' θ hθ]
  · have := hmax θ _ h0
    simpa [payoff] using this

end DirectMechanism

variable {K : DirectMechanism} {lo hi : ℝ}

/-- **Lemma 2.1** (Börgers, p. 11). In an incentive compatible direct mechanism `q` is
increasing. -/
theorem lemma_2_1 (h : K.IsIC (Set.Icc lo hi)) : MonotoneOn K.q (Set.Icc lo hi) := h.monotoneOn_q

/-- **Lemma 2.2** (Börgers, pp. 11-12). In an incentive compatible direct mechanism with `q ≥ 0`
the payoff `u` is increasing and convex; it is differentiable at all but countably many interior
types; and at every interior type where it is differentiable, `u'(θ) = q(θ)`. -/
theorem lemma_2_2 (h : K.IsIC (Set.Icc lo hi)) (hq : K.IsUnitAlloc (Set.Icc lo hi)) :
    MonotoneOn K.payoff (Set.Icc lo hi) ∧ ConvexOn ℝ (Set.Icc lo hi) K.payoff ∧
      {θ ∈ Set.Icc lo hi | ¬DifferentiableAt ℝ K.payoff θ}.Countable ∧
      ∀ θ ∈ Set.Ioo lo hi, DifferentiableAt ℝ K.payoff θ → deriv K.payoff θ = K.q θ := by
  refine ⟨h.monotoneOn_payoff fun θ hθ => (hq θ hθ).1, h.convexOn_payoff (convex_Icc _ _), ?_, ?_⟩
  · rcases le_or_gt lo hi with hle | hlt
    · have hm := DirectMechanism.monotone_extendIcc hle h.monotoneOn_q
      refine ((hm.countable_not_continuousAt.insert lo).insert hi).mono ?_
      rintro θ ⟨hθ, hd⟩
      by_cases h1 : θ = hi
      · exact Or.inl h1
      by_cases h2 : θ = lo
      · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr fun hc => hd ?_)
      exact (h.hasDerivAt_payoff hle ⟨lt_of_le_of_ne hθ.1 (Ne.symm h2), lt_of_le_of_ne hθ.2 h1⟩
        hc).differentiableAt
    · simp [Set.Icc_eq_empty (not_le.2 hlt)]
  · -- `u(y) - y q(θ)` has a minimum at `θ`, so its derivative vanishes
    intro θ hθ hd
    have h1 : HasDerivAt (fun y => K.payoff y - y * K.q θ) (deriv K.payoff θ - 1 * K.q θ) θ :=
      hd.hasDerivAt.sub ((hasDerivAt_id' θ).mul_const _)
    have h2 : IsLocalMin (fun y => K.payoff y - y * K.q θ) θ := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
      have := (h.payoff_slope_bounds (Set.Ioo_subset_Icc_self hθ) (Set.Ioo_subset_Icc_self hy)).1
      linarith
    have := IsLocalMin.hasDerivAt_eq_zero h2 h1
    linarith

/-- **Lemma 2.2 at the lowest type** (Börgers, p. 11). The right derivative of `u` at the lowest
type is the limit of `q` from the right, `inf_{θ > lo} q(θ)`, which is at least `q(lo)`. -/
theorem lemma_2_2_lowest (h : K.IsIC (Set.Icc lo hi)) (hlt : lo < hi) :
    HasDerivWithinAt K.payoff (sInf (K.q '' Set.Ioc lo hi)) (Set.Icc lo hi) lo ∧
      K.q lo ≤ sInf (K.q '' Set.Ioc lo hi) := by
  have hmem : lo ∈ Set.Icc lo hi := ⟨le_rfl, hlt.le⟩
  have hne : (K.q '' Set.Ioc lo hi).Nonempty := ⟨_, hi, ⟨hlt, le_rfl⟩, rfl⟩
  have hlb : ∀ z ∈ K.q '' Set.Ioc lo hi, K.q lo ≤ z := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.monotoneOn_q hmem ⟨hy.1.le, hy.2⟩ hy.1.le
  refine ⟨?_, le_csInf hne hlb⟩
  set Q := DirectMechanism.extendIcc hlt.le K.q
  have hm : Monotone Q := DirectMechanism.monotone_extendIcc hlt.le h.monotoneOn_q
  have himg : Q '' Set.Ioi lo = K.q '' Set.Ioc lo hi := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases le_or_gt y hi with hy' | hy'
      · exact ⟨y, ⟨hy, hy'⟩, (DirectMechanism.extendIcc_of_mem _ _ ⟨le_of_lt hy, hy'⟩).symm⟩
      · refine ⟨hi, ⟨hlt, le_rfl⟩, ?_⟩
        simp only [Q, DirectMechanism.extendIcc, Set.projIcc_of_right_le hlt.le hy'.le]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy.1, DirectMechanism.extendIcc_of_mem _ _ ⟨hy.1.le, hy.2⟩⟩
  have hlim : Tendsto Q (𝓝[>] lo) (𝓝 (sInf (K.q '' Set.Ioc lo hi))) := by
    rw [← himg]
    exact hm.tendsto_nhdsGT lo
  have h1 : HasDerivWithinAt (fun y => ∫ x in lo..y, Q x) (sInf (K.q '' Set.Ioc lo hi))
      (Set.Ici lo) lo :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Set.Ioi lo)
      hm.intervalIntegrable
      (hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) (hlim.mono_left inf_le_left)
  refine ((h1.mono Set.Icc_subset_Ici_self).const_add (K.payoff lo)).congr
    (fun y hy => h.payoff_eq_extend hlt.le hy) (h.payoff_eq_extend hlt.le hmem)

/-- **Lemma 2.2 at the highest type** (Börgers, p. 11). The left derivative of `u` at the highest
type is the limit of `q` from the left, `sup_{θ < hi} q(θ)`, which is at most `q(hi)`. -/
theorem lemma_2_2_highest (h : K.IsIC (Set.Icc lo hi)) (hlt : lo < hi) :
    HasDerivWithinAt K.payoff (sSup (K.q '' Set.Ico lo hi)) (Set.Icc lo hi) hi ∧
      sSup (K.q '' Set.Ico lo hi) ≤ K.q hi := by
  have hmem : hi ∈ Set.Icc lo hi := ⟨hlt.le, le_rfl⟩
  have hne : (K.q '' Set.Ico lo hi).Nonempty := ⟨_, lo, ⟨le_rfl, hlt⟩, rfl⟩
  have hub : ∀ z ∈ K.q '' Set.Ico lo hi, z ≤ K.q hi := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.monotoneOn_q ⟨hy.1, hy.2.le⟩ hmem hy.2.le
  refine ⟨?_, csSup_le hne hub⟩
  set Q := DirectMechanism.extendIcc hlt.le K.q
  have hm : Monotone Q := DirectMechanism.monotone_extendIcc hlt.le h.monotoneOn_q
  have himg : Q '' Set.Iio hi = K.q '' Set.Ico lo hi := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases le_or_gt lo y with hy' | hy'
      · exact ⟨y, ⟨hy', hy⟩, (DirectMechanism.extendIcc_of_mem _ _ ⟨hy', le_of_lt hy⟩).symm⟩
      · refine ⟨lo, ⟨le_rfl, hlt⟩, ?_⟩
        simp only [Q, DirectMechanism.extendIcc, Set.projIcc_of_le_left hlt.le hy'.le]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy.2, DirectMechanism.extendIcc_of_mem _ _ ⟨hy.1, hy.2.le⟩⟩
  have hlim : Tendsto Q (𝓝[<] hi) (𝓝 (sSup (K.q '' Set.Ico lo hi))) := by
    rw [← himg]
    exact hm.tendsto_nhdsLT hi
  have h1 : HasDerivWithinAt (fun y => ∫ x in lo..y, Q x) (sSup (K.q '' Set.Ico lo hi))
      (Set.Iic hi) hi :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Set.Iic hi)
      hm.intervalIntegrable
      (hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) (by
        have hae : 𝓝[≤] hi ⊓ ae (volume : Measure ℝ) ≤ 𝓝[<] hi := by
          have h2 : ∀ᵐ x : ℝ, x ≠ hi := by simp [ae_iff]
          intro s hs
          rw [mem_nhdsWithin_iff_eventually] at hs
          filter_upwards [mem_inf_of_left (mem_nhdsWithin_of_mem_nhds hs),
            mem_inf_of_left (self_mem_nhdsWithin : Set.Iic hi ∈ 𝓝[≤] hi),
            mem_inf_of_right h2] with x h3 h4 h5
          exact h3 (lt_of_le_of_ne h4 h5)
        exact hlim.mono_left hae)
  refine ((h1.mono Set.Icc_subset_Iic_self).const_add (K.payoff lo)).congr
    (fun y hy => h.payoff_eq_extend hlt.le hy) (h.payoff_eq_extend hlt.le hmem)

/-- The free good, refused to type zero: `q(0) = 0`, `q(θ) = 1` for other `θ`, and `t = 0`. -/
noncomputable def freeExceptZero : DirectMechanism where
  q θ := if θ = 0 then 0 else 1
  t _ := 0

/-- **Lemma 2.2 as printed is false at the lowest type** (Börgers, p. 11). The printed lemma puts
`u'(θ) = q(θ)` at every type where `u` is differentiable. For types in `[0, 1]` the mechanism
`freeExceptZero` is incentive compatible and individually rational, its payoff `u(θ) = θ` is
differentiable on `[0, 1]` with derivative `1` everywhere, but `q(0) = 0`. -/
theorem lemma_2_2_printed_false : freeExceptZero.IsUnitAlloc (Set.Icc 0 1) ∧
    freeExceptZero.IsIC (Set.Icc 0 1) ∧ freeExceptZero.IsIR (Set.Icc 0 1) ∧
    (∀ θ, HasDerivAt freeExceptZero.payoff 1 θ) ∧ freeExceptZero.q 0 ≠ 1 := by
  have hu : freeExceptZero.payoff = fun θ => θ := by
    funext θ
    by_cases h : θ = 0 <;> simp [DirectMechanism.payoff, freeExceptZero, h]
  refine ⟨fun θ _ => ?_, fun θ hθ r _ => ?_, fun θ hθ => ?_, fun θ => ?_, by simp [freeExceptZero]⟩
  · by_cases h : θ = 0 <;> simp [freeExceptZero, h]
  · rw [hu]
    by_cases h : r = 0 <;> simp [freeExceptZero, h, hθ.1]
  · rw [hu]
    exact hθ.1
  · rw [hu]
    exact hasDerivAt_id' θ

/-- **Lemma 2.3 (Payoff Equivalence)** (Börgers, pp. 12-13).
`u(θ) = u(lo) + ∫_{lo}^{θ} q(x) dx`. -/
theorem lemma_2_3 (h : K.IsIC (Set.Icc lo hi)) :
    ∀ θ ∈ Set.Icc lo hi, K.payoff θ = K.payoff lo + ∫ x in lo..θ, K.q x :=
  fun _ hθ => h.payoff_eq hθ

/-- **Lemma 2.4 (Revenue Equivalence)** (Börgers, p. 13).
`t(θ) = t(lo) + (θ q(θ) - lo q(lo)) - ∫_{lo}^{θ} q(x) dx`. -/
theorem lemma_2_4 (h : K.IsIC (Set.Icc lo hi)) : ∀ θ ∈ Set.Icc lo hi,
    K.t θ = K.t lo + (θ * K.q θ - lo * K.q lo) - ∫ x in lo..θ, K.q x :=
  fun _ hθ => h.t_eq hθ

/-- **Proposition 2.2** (Börgers, pp. 13-14). A direct mechanism is incentive compatible iff `q` is
increasing and the payments satisfy the formula of Lemma 2.4. No bound on `q` is needed. -/
theorem proposition_2_2 (K : DirectMechanism) (lo hi : ℝ) : K.IsIC (Set.Icc lo hi) ↔
    MonotoneOn K.q (Set.Icc lo hi) ∧ ∀ θ ∈ Set.Icc lo hi,
      K.t θ = K.t lo + (θ * K.q θ - lo * K.q lo) - ∫ x in lo..θ, K.q x :=
  DirectMechanism.isIC_iff

/-- **Proposition 2.3** (Börgers, p. 14). An incentive compatible direct mechanism is individually
rational iff `u(lo) ≥ 0`, equivalently `t(lo) ≤ lo q(lo)`. -/
theorem proposition_2_3 (hle : lo ≤ hi) (h : K.IsIC (Set.Icc lo hi))
    (hq : K.IsUnitAlloc (Set.Icc lo hi)) :
    (K.IsIR (Set.Icc lo hi) ↔ 0 ≤ K.payoff lo) ∧
      (K.IsIR (Set.Icc lo hi) ↔ K.t lo ≤ lo * K.q lo) := by
  have h1 := h.isIR_iff (fun θ hθ => (hq θ hθ).1) (isLeast_Icc hle)
  exact ⟨h1, h1.trans (by unfold DirectMechanism.payoff; exact sub_nonneg)⟩

/-- Börgers, p. 13: for a given increasing `q` and a given payment `c` of the lowest type there is
one and only one incentive compatible direct mechanism, up to its values outside `[lo, hi]`. -/
theorem claim_2_2_unique_payments {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi)) (c : ℝ) :
    ∃ t : ℝ → ℝ, (t lo = c ∧ (⟨q, t⟩ : DirectMechanism).IsIC (Set.Icc lo hi)) ∧
      ∀ t' : ℝ → ℝ, t' lo = c → (⟨q, t'⟩ : DirectMechanism).IsIC (Set.Icc lo hi) →
        ∀ θ ∈ Set.Icc lo hi, t' θ = t θ := by
  refine ⟨fun θ => c + (θ * q θ - lo * q lo) - ∫ x in lo..θ, q x, ⟨by simp, ?_⟩, ?_⟩
  · refine (proposition_2_2 _ _ _).2 ⟨hq, fun θ _ => by simp⟩
  · intro t' h0 h' θ hθ
    have := lemma_2_4 h' θ hθ
    simpa [h0] using this

/-- **Lemma 2.3 for two mechanisms** (Börgers, p. 13): two incentive compatible mechanisms with the
same `q` and the same payoff of the lowest type give every type the same payoff. -/
theorem claim_2_2_same_payoffs {K₁ K₂ : DirectMechanism} (h₁ : K₁.IsIC (Set.Icc lo hi))
    (h₂ : K₂.IsIC (Set.Icc lo hi)) (hq : ∀ θ ∈ Set.Icc lo hi, K₁.q θ = K₂.q θ)
    (hu : K₁.payoff lo = K₂.payoff lo) : ∀ θ ∈ Set.Icc lo hi, K₁.payoff θ = K₂.payoff θ := by
  intro θ hθ
  rw [h₁.payoff_eq hθ, h₂.payoff_eq hθ, hu]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.1] at hx
  exact hq x ⟨hx.1, hx.2.trans hθ.2⟩

/-- **Lemma 2.4 for two mechanisms** (Börgers, p. 13): two incentive compatible mechanisms with the
same `q` and the same payment of the lowest type have the same payments of all types. -/
theorem claim_2_2_same_payments {K₁ K₂ : DirectMechanism} (h₁ : K₁.IsIC (Set.Icc lo hi))
    (h₂ : K₂.IsIC (Set.Icc lo hi)) (hq : ∀ θ ∈ Set.Icc lo hi, K₁.q θ = K₂.q θ)
    (ht : K₁.t lo = K₂.t lo) : ∀ θ ∈ Set.Icc lo hi, K₁.t θ = K₂.t θ := by
  intro θ hθ
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hθ.1.trans hθ.2⟩
  have := claim_2_2_same_payoffs h₁ h₂ hq
    (by unfold DirectMechanism.payoff; rw [hq lo hlo, ht]) θ hθ
  unfold DirectMechanism.payoff at this
  rw [hq θ hθ] at this
  linarith

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Selling procedures and the revelation principle for one buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 8-10).

The seller commits to a game and to her own strategy in it; each terminal history carries a
probability distribution over `{0, 1} × ℝ` (does the buyer get the good, what does he pay). The
buyer then faces a decision problem.

* `Lottery`: a distribution on `Bool × ℝ` with integrable payment. `Lottery.utility_eq`: the
  expected utility of type `θ` is `θ` times the probability of getting the good minus the expected
  payment, so only these two numbers matter.
* `SellingProcedure S`: the reduced form of a mechanism in which the buyer has the strategy set `S`.
* `SellingProcedure.randomise`: the buyer may also randomise over his strategies.
* `DynamicProcedure`: a game tree with finitely many stages, a chance move (which includes the
  seller's randomisation), observed signals and actions; `DynamicProcedure.toProcedure` is its
  reduced form.
* `proposition_2_1`: the revelation principle for every selling procedure and every set of types;
  `proposition_2_1_randomised` and `proposition_2_1_dynamic` for the last two constructions.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The outcome attached to a terminal history (Börgers, p. 8): a probability distribution over
`{0, 1} × ℝ`. The first component says whether the buyer gets the good, the second is his payment,
which has to be integrable for expected utility to exist. -/
structure Lottery where
  law : Measure (Bool × ℝ)
  prob : IsProbabilityMeasure law
  integrable_pay : Integrable (fun z : Bool × ℝ => z.2) law

namespace Lottery

/-- The probability that the buyer gets the good. -/
noncomputable def win (L : Lottery) : ℝ := L.law.real {z | z.1 = true}

/-- The expected payment. -/
noncomputable def pay (L : Lottery) : ℝ := ∫ z, z.2 ∂L.law

theorem win_mem (L : Lottery) : L.win ∈ Set.Icc (0 : ℝ) 1 := by
  have := L.prob
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Börgers, pp. 6 and 9: with utility `θ - p` from buying at the price `p` and `-p` from paying `p`
without getting the good, the expected utility from a lottery depends on the probability of getting
the good and on the expected payment only. -/
theorem utility_eq (L : Lottery) (θ : ℝ) :
    ∫ z, ((if z.1 = true then θ else 0) - z.2) ∂L.law = θ * L.win - L.pay := by
  have := L.prob
  have hs : MeasurableSet {z : Bool × ℝ | z.1 = true} := measurable_fst (measurableSet_singleton _)
  have e : (fun z : Bool × ℝ => if z.1 = true then θ else 0) =
      {z : Bool × ℝ | z.1 = true}.indicator fun _ => θ := by
    funext z
    by_cases h : z.1 = true <;> simp [h]
  have hi : Integrable (fun z : Bool × ℝ => if z.1 = true then θ else 0) L.law := by
    rw [e]
    exact (integrable_const θ).indicator hs
  rw [integral_sub hi L.integrable_pay, e, integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  rfl

/-- The sure outcome: the good is transferred iff `b`, and the payment is `p`. -/
noncomputable def sure (b : Bool) (p : ℝ) : Lottery where
  law := Measure.dirac (b, p)
  prob := inferInstance
  integrable_pay := integrable_dirac (by simp)

theorem sure_win (b : Bool) (p : ℝ) : (sure b p).win = if b = true then 1 else 0 := by
  have hs : MeasurableSet {z : Bool × ℝ | z.1 = true} := measurable_fst (measurableSet_singleton _)
  cases b <;> simp [win, sure, measureReal_def, Measure.dirac_apply' _ hs]

theorem sure_pay (b : Bool) (p : ℝ) : (sure b p).pay = p := by simp [pay, sure]

end Lottery

/-- The reduced form of a mechanism (Börgers, pp. 8-9). The seller has committed to a game and to
her strategy; `S` is the set of the buyer's strategies, `win s` the probability that he gets the
good and `pay s` his expected payment if he plays `s`. -/
structure SellingProcedure (S : Type*) where
  win : S → ℝ
  pay : S → ℝ
  win_mem : ∀ s, win s ∈ Set.Icc (0 : ℝ) 1

namespace SellingProcedure

variable {S : Type*} (P : SellingProcedure S)

/-- The reduced form of a game whose strategies lead to lotteries over outcomes. -/
noncomputable def ofLotteries (L : S → Lottery) : SellingProcedure S where
  win s := (L s).win
  pay s := (L s).pay
  win_mem s := (L s).win_mem

/-- The expected utility of type `θ` from the strategy `s`. -/
def payoff (θ : ℝ) (s : S) : ℝ := θ * P.win s - P.pay s

/-- The strategy `s` maximises the expected utility of type `θ`. -/
def IsBest (θ : ℝ) (s : S) : Prop := ∀ s', P.payoff θ s' ≤ P.payoff θ s

/-- The buyer's randomised strategies: probability measures on `S` for which the probability of
getting the good and the expected payment exist. -/
abbrev Mixed [MeasurableSpace S] : Type _ :=
  {m : Measure S // IsProbabilityMeasure m ∧ Integrable P.win m ∧ Integrable P.pay m}

/-- The procedure in which the buyer may randomise over the strategies of `P`. -/
noncomputable def randomise [MeasurableSpace S] : SellingProcedure P.Mixed where
  win m := ∫ s, P.win s ∂m.1
  pay m := ∫ s, P.pay s ∂m.1
  win_mem m := by
    have := m.2.1
    refine ⟨integral_nonneg fun s => (P.win_mem s).1, ?_⟩
    have := integral_mono m.2.2.1 (integrable_const (1 : ℝ)) fun s => (P.win_mem s).2
    simpa using this

/-- Randomisation does not help the buyer: a best pure strategy is as good as any randomised
strategy. -/
theorem IsBest.randomise_le [MeasurableSpace S] {P : SellingProcedure S} {θ : ℝ} {s : S}
    (h : P.IsBest θ s) (m : P.Mixed) : P.randomise.payoff θ m ≤ P.payoff θ s := by
  have := m.2.1
  have h1 : P.randomise.payoff θ m = ∫ s', P.payoff θ s' ∂m.1 := by
    unfold payoff randomise
    rw [integral_sub (m.2.2.1.const_mul θ) m.2.2.2, integral_const_mul]
  rw [h1]
  have h2 : Integrable (fun s' => P.payoff θ s') m.1 := (m.2.2.1.const_mul θ).sub m.2.2.2
  refine (integral_mono h2 (integrable_const (P.payoff θ s)) h).trans ?_
  simp

end SellingProcedure

/-- A direct mechanism as a selling procedure: the buyer's strategies are the reports in `T`. -/
def DirectMechanism.procedure (K : DirectMechanism) {T : Set ℝ} (hK : K.IsUnitAlloc T) :
    SellingProcedure T where
  win r := K.q r
  pay r := K.t r
  win_mem r := hK r r.2

/-- **Definition 2.2** (Börgers, pp. 10-11): incentive compatibility says that telling the truth is
an optimal strategy in the direct mechanism, for every type. -/
theorem DirectMechanism.isIC_iff_isBest {K : DirectMechanism} {T : Set ℝ} (hK : K.IsUnitAlloc T) :
    K.IsIC T ↔ ∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩ :=
  ⟨fun h θ hθ r => h θ hθ r r.2, fun h θ hθ r hr => h θ hθ ⟨r, hr⟩⟩

/-- **Proposition 2.1 (Revelation Principle)** (Börgers, pp. 9-10). For every mechanism and every
optimal strategy `σ` of the buyer there is a direct mechanism in which telling the truth is optimal
for every type, and in which every type gets the good with the same probability and makes the same
expected payment as under `σ`. The set `T` of types is arbitrary. -/
theorem proposition_2_1 {S : Type*} (P : SellingProcedure S) (T : Set ℝ) (σ : ℝ → S)
    (hσ : ∀ θ ∈ T, P.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = P.win (σ θ) ∧ K.t θ = P.pay (σ θ) :=
  ⟨⟨fun θ => P.win (σ θ), fun θ => P.pay (σ θ)⟩, fun θ _ => P.win_mem (σ θ),
    fun θ hθ r => hσ θ hθ (σ r), fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Proposition 2.1 with randomising buyers** (Börgers, pp. 9-10). The optimal strategy `σ` may be
a randomisation for every type; `q` and `t` are the probability of getting the good and the
expected payment under it. -/
theorem proposition_2_1_randomised {S : Type*} [MeasurableSpace S] (P : SellingProcedure S)
    (T : Set ℝ) (σ : ℝ → P.Mixed) (hσ : ∀ θ ∈ T, P.randomise.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = ∫ s, P.win s ∂(σ θ).1 ∧ K.t θ = ∫ s, P.pay s ∂(σ θ).1 :=
  proposition_2_1 P.randomise T σ hσ

/-! ### Games with several stages -/

/-- A game tree with `horizon` stages after the seller has committed to her strategy (Börgers,
pp. 8-9). A chance move `ω` with law `P` collects all moves of nature and all randomisation by the
seller. A history is the list of past signals and actions. At each stage the buyer observes a
signal, which depends on the history and on `ω`, and chooses an action. Each terminal history
carries a lottery over outcomes. -/
structure DynamicProcedure (Ω X A : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  horizon : ℕ
  signal : List (X × A) → Ω → X
  outcome : List (X × A) → Ω → Lottery

namespace DynamicProcedure

variable {Ω X A : Type*} [MeasurableSpace Ω] (G : DynamicProcedure Ω X A)

/-- The history after `n` stages when the buyer plays `s` and chance chooses `ω`. A strategy selects
an action for every history and every current signal. -/
def history (s : List (X × A) → X → A) (ω : Ω) : ℕ → List (X × A)
  | 0 => []
  | n + 1 => history s ω n ++
      [(G.signal (history s ω n) ω, s (history s ω n) (G.signal (history s ω n) ω))]

/-- The lottery reached by the strategy `s` when chance chooses `ω`. -/
def reached (s : List (X × A) → X → A) (ω : Ω) : Lottery :=
  G.outcome (G.history s ω G.horizon) ω

/-- The strategies of the buyer for which his expected utility exists. -/
abbrev Strategy : Type _ :=
  {s : List (X × A) → X → A // AEStronglyMeasurable (fun ω => (G.reached s ω).win) G.P ∧
    Integrable (fun ω => (G.reached s ω).pay) G.P}

/-- The reduced form of the game: the probability of getting the good and the expected payment as
functions of the buyer's strategy. -/
noncomputable def toProcedure : SellingProcedure G.Strategy where
  win s := ∫ ω, (G.reached s.1 ω).win ∂G.P
  pay s := ∫ ω, (G.reached s.1 ω).pay ∂G.P
  win_mem s := by
    have := G.prob
    have hi : Integrable (fun ω => (G.reached s.1 ω).win) G.P :=
      Integrable.of_bound s.2.1 1 (Filter.Eventually.of_forall fun ω => by
        have := (G.reached s.1 ω).win_mem
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact this.2)
    refine ⟨integral_nonneg fun ω => (G.reached s.1 ω).win_mem.1, ?_⟩
    have := integral_mono hi (integrable_const (1 : ℝ)) fun ω => (G.reached s.1 ω).win_mem.2
    simpa using this

end DynamicProcedure

/-- **Proposition 2.1 for games with several stages** (Börgers, pp. 9-10). -/
theorem proposition_2_1_dynamic {Ω X A : Type*} [MeasurableSpace Ω] (G : DynamicProcedure Ω X A)
    (T : Set ℝ) (σ : ℝ → G.Strategy) (hσ : ∀ θ ∈ T, G.toProcedure.IsBest θ (σ θ)) :
    ∃ (K : DirectMechanism) (hK : K.IsUnitAlloc T),
      (∀ θ (hθ : θ ∈ T), (K.procedure hK).IsBest θ ⟨θ, hθ⟩) ∧
        ∀ θ ∈ T, K.q θ = ∫ ω, (G.reached (σ θ).1 ω).win ∂G.P ∧
          K.t θ = ∫ ω, (G.reached (σ θ).1 ω).pay ∂G.P :=
  proposition_2_1 G.toProcedure T σ hσ

/-- **Lemma 2.3 for indirect mechanisms** (Börgers, p. 13). Two mechanisms which, once the buyer
optimises, lead to the same `q` and the same utility of the lowest type give every type the same
expected utility. -/
theorem claim_2_2_payoff_equivalence_indirect {S₁ S₂ : Type*} (P₁ : SellingProcedure S₁)
    (P₂ : SellingProcedure S₂) {lo hi : ℝ} {σ₁ : ℝ → S₁} {σ₂ : ℝ → S₂}
    (h₁ : ∀ θ ∈ Set.Icc lo hi, P₁.IsBest θ (σ₁ θ)) (h₂ : ∀ θ ∈ Set.Icc lo hi, P₂.IsBest θ (σ₂ θ))
    (hq : ∀ θ ∈ Set.Icc lo hi, P₁.win (σ₁ θ) = P₂.win (σ₂ θ))
    (hu : P₁.payoff lo (σ₁ lo) = P₂.payoff lo (σ₂ lo)) :
    ∀ θ ∈ Set.Icc lo hi, P₁.payoff θ (σ₁ θ) = P₂.payoff θ (σ₂ θ) :=
  claim_2_2_same_payoffs (K₁ := ⟨fun θ => P₁.win (σ₁ θ), fun θ => P₁.pay (σ₁ θ)⟩)
    (K₂ := ⟨fun θ => P₂.win (σ₂ θ), fun θ => P₂.pay (σ₂ θ)⟩)
    (fun θ hθ r _ => h₁ θ hθ (σ₁ r)) (fun θ hθ r _ => h₂ θ hθ (σ₂ r)) hq hu

/-- **Lemma 2.4 for indirect mechanisms** (Börgers, p. 13). Two mechanisms which, once the buyer
optimises, lead to the same `q` and the same expected payment of the lowest type lead to the same
expected payment of every type, and so to the same expected revenue for every distribution `m` of
types on `[lo, hi]`. -/
theorem claim_2_2_revenue_equivalence_indirect {S₁ S₂ : Type*} (P₁ : SellingProcedure S₁)
    (P₂ : SellingProcedure S₂) {lo hi : ℝ} {σ₁ : ℝ → S₁} {σ₂ : ℝ → S₂}
    (h₁ : ∀ θ ∈ Set.Icc lo hi, P₁.IsBest θ (σ₁ θ)) (h₂ : ∀ θ ∈ Set.Icc lo hi, P₂.IsBest θ (σ₂ θ))
    (hq : ∀ θ ∈ Set.Icc lo hi, P₁.win (σ₁ θ) = P₂.win (σ₂ θ))
    (ht : P₁.pay (σ₁ lo) = P₂.pay (σ₂ lo)) :
    (∀ θ ∈ Set.Icc lo hi, P₁.pay (σ₁ θ) = P₂.pay (σ₂ θ)) ∧
      ∀ m : Measure ℝ, m (Set.Icc lo hi)ᶜ = 0 →
        ∫ θ, P₁.pay (σ₁ θ) ∂m = ∫ θ, P₂.pay (σ₂ θ) ∂m := by
  have h : ∀ θ ∈ Set.Icc lo hi, P₁.pay (σ₁ θ) = P₂.pay (σ₂ θ) :=
    claim_2_2_same_payments (K₁ := ⟨fun θ => P₁.win (σ₁ θ), fun θ => P₁.pay (σ₁ θ)⟩)
      (K₂ := ⟨fun θ => P₂.win (σ₂ θ), fun θ => P₂.pay (σ₂ θ)⟩)
      (fun θ hθ r _ => h₁ θ hθ (σ₁ r)) (fun θ hθ r _ => h₂ θ hθ (σ₂ r)) hq ht
  refine ⟨h, fun m hm => integral_congr_ae ?_⟩
  filter_upwards [mem_ae_iff.2 hm] with θ hθ using h θ hθ

/-- Börgers, p. 9: without a participation constraint the seller could take any amount `x` from the
buyer, with a game in which he has a single choice, which is then optimal. For `x > 0` every type
ends up with negative utility. -/
theorem claim_2_2_no_participation (x : ℝ) : ∃ P : SellingProcedure Unit,
    (∀ θ, P.IsBest θ ()) ∧ P.win () = 0 ∧ P.pay () = x ∧ (0 < x → ∀ θ, P.payoff θ () < 0) :=
  ⟨⟨fun _ => 0, fun _ => x, fun _ => by simp⟩, fun _ _ => le_rfl, rfl, rfl,
    fun hx θ => by simpa [SellingProcedure.payoff] using hx⟩

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The seller's expected revenue and posted prices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 7-8 and 14-17).

The type is distributed on `[lo, hi]`, `0 ≤ lo`, with a law `m`. The book's `F` has a strictly
positive density on `[lo, hi]`; this is `MWG.MechanismDesign.TypeDensity`, with law `D.measure` and
distribution function `D.cdf`. Most results here hold for every probability measure `m` with
`m [lo, hi]ᶜ = 0`; then `1 - F(p)` is replaced by the probability `m [p, ∞)` of a value of at
least `p`.

* `DirectMechanism.revenue`, `DirectMechanism.IsFeasible` (allocation in `[0, 1]`, IC and IR) and
  `DirectMechanism.IsOptimal` (maximal revenue among all feasible mechanisms).
* `postedPrice p x`: the price `p`, where the indifferent type `p` buys with probability `x`.
  `claim_2_2_posted_price_revenue`: its revenue is `p (1 - F(p))`.
* `exists_optimal_price`, `claim_2_2_optimal_price_exists`: an optimal price exists.
* `lemma_2_5`: at an optimum the participation constraint of the lowest type binds.
* `ruleRevenue`: the revenue (2.15) from an increasing `q` if the lowest type gets zero.
* `claim_2_2_nonstochastic`: increasing `{0, 1}`-valued allocations are thresholds.
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology MWG.MechanismDesign

/-- An increasing function on `[lo, hi]` is integrable for every finite law on `[lo, hi]`. -/
theorem integrable_of_monotoneOn_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hle : lo ≤ hi) (hm : m (Set.Icc lo hi)ᶜ = 0) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc lo hi)) : Integrable f m := by
  have h1 : IntegrableOn f (Set.Icc lo hi) m :=
    hf.integrableOn_of_measure_ne_top (isLeast_Icc hle) (isGreatest_Icc hle)
      (measure_ne_top _ _) measurableSet_Icc
  have h2 : ∀ᵐ x ∂m, x ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h2] at h1

namespace DirectMechanism

/-- The seller's expected revenue when the type has the law `m` and the buyer tells the truth. -/
noncomputable def revenue (K : DirectMechanism) (m : Measure ℝ) : ℝ := ∫ θ, K.t θ ∂m

/-- The mechanisms from which the seller chooses: the allocation is a probability, and the
mechanism is incentive compatible and individually rational. -/
def IsFeasible (K : DirectMechanism) (T : Set ℝ) : Prop :=
  K.IsUnitAlloc T ∧ K.IsIC T ∧ K.IsIR T

/-- The mechanism maximises expected revenue among all feasible mechanisms. -/
def IsOptimal (K : DirectMechanism) (m : Measure ℝ) (T : Set ℝ) : Prop :=
  K.IsFeasible T ∧ ∀ K' : DirectMechanism, K'.IsFeasible T → K'.revenue m ≤ K.revenue m

theorem revenue_congr {K K' : DirectMechanism} {m : Measure ℝ} {T : Set ℝ} (hm : m Tᶜ = 0)
    (h : ∀ θ ∈ T, K.t θ = K'.t θ) : K.revenue m = K'.revenue m :=
  integral_congr_ae (by filter_upwards [mem_ae_iff.2 hm] with θ hθ using h θ hθ)

end DirectMechanism

/-! ### Posted prices -/

/-- The posted price `p` as a direct mechanism: types above `p` buy, types below `p` do not, and the
indifferent type `p` buys with probability `x`. -/
noncomputable def postedPrice (p x : ℝ) : DirectMechanism where
  q θ := if p < θ then 1 else if θ = p then x else 0
  t θ := p * (if p < θ then 1 else if θ = p then x else 0)

theorem postedPrice_t (p x θ : ℝ) : (postedPrice p x).t θ = p * (postedPrice p x).q θ := rfl

theorem postedPrice_of_gt {p x θ : ℝ} (h : p < θ) :
    (postedPrice p x).q θ = 1 ∧ (postedPrice p x).t θ = p := by simp [postedPrice, h]

theorem postedPrice_of_lt {p x θ : ℝ} (h : θ < p) :
    (postedPrice p x).q θ = 0 ∧ (postedPrice p x).t θ = 0 := by
  simp [postedPrice, h.le, h.ne]

theorem postedPrice_self (p x : ℝ) :
    (postedPrice p x).q p = x ∧ (postedPrice p x).t p = p * x := by simp [postedPrice]

theorem postedPrice_payoff (p x θ : ℝ) :
    (postedPrice p x).payoff θ = (θ - p) * (postedPrice p x).q θ := by
  rw [DirectMechanism.payoff, postedPrice_t]
  ring

theorem postedPrice_mem {p x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    (postedPrice p x).q θ ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [postedPrice]
  split_ifs
  exacts [⟨zero_le_one, le_rfl⟩, hx, ⟨le_rfl, zero_le_one⟩]

/-- A posted price is incentive compatible and individually rational on every set of types. -/
theorem postedPrice_isFeasible {p x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (T : Set ℝ) :
    (postedPrice p x).IsFeasible T := by
  refine ⟨fun θ _ => postedPrice_mem hx θ, fun θ _ r _ => ?_, fun θ _ => ?_⟩
  · have hr := postedPrice_mem (p := p) hx r
    rw [postedPrice_payoff, postedPrice_t, ← sub_mul]
    rcases lt_trichotomy θ p with h | h | h
    · rw [(postedPrice_of_lt h).1]
      nlinarith [hr.1]
    · simp [h]
    · rw [(postedPrice_of_gt h).1]
      nlinarith [hr.2]
  · rw [postedPrice_payoff]
    rcases lt_trichotomy θ p with h | h | h
    · simp [(postedPrice_of_lt (x := x) h).1]
    · simp [h]
    · rw [(postedPrice_of_gt h).1]
      linarith

/-- The probability that the good is sold at the price `p`, and the revenue. -/
theorem postedPrice_revenue (m : Measure ℝ) [IsFiniteMeasure m] (p x : ℝ) :
    ∫ θ, (postedPrice p x).q θ ∂m = m.real (Set.Ioi p) + x * m.real {p} ∧
      (postedPrice p x).revenue m = p * (m.real (Set.Ioi p) + x * m.real {p}) := by
  have e : (postedPrice p x).q = fun θ =>
      (Set.Ioi p).indicator (fun _ => (1 : ℝ)) θ + ({p} : Set ℝ).indicator (fun _ => x) θ := by
    funext θ
    rcases lt_trichotomy θ p with h | h | h
    · simp [(postedPrice_of_lt (x := x) h).1, h.le, h.ne]
    · simp [h, (postedPrice_self p x).1]
    · simp [(postedPrice_of_gt (x := x) h).1, h, h.ne']
  have h1 : ∫ θ, (postedPrice p x).q θ ∂m = m.real (Set.Ioi p) + x * m.real {p} := by
    rw [e, integral_add ((integrable_const _).indicator measurableSet_Ioi)
      ((integrable_const _).indicator (measurableSet_singleton p)),
      integral_indicator_const _ measurableSet_Ioi,
      integral_indicator_const _ (measurableSet_singleton p)]
    simp [mul_comm]
  refine ⟨h1, ?_⟩
  rw [← h1, DirectMechanism.revenue, ← integral_const_mul]
  rfl

/-- If the indifferent type buys, the price `p` is paid with probability `m [p, ∞)`. -/
theorem postedPrice_one_revenue (m : Measure ℝ) [IsFiniteMeasure m] (p : ℝ) :
    (postedPrice p 1).revenue m = p * m.real (Set.Ici p) := by
  rw [(postedPrice_revenue m p 1).2, one_mul, add_comm,
    ← measureReal_union (by simp) measurableSet_Ioi, Set.singleton_union, Set.Ioi_insert]

/-- Without an atom at `p` the decision of the indifferent type does not matter for revenue. -/
theorem postedPrice_revenue_of_noAtom (m : Measure ℝ) [IsFiniteMeasure m] {p : ℝ}
    (hp : m {p} = 0) (x : ℝ) : (postedPrice p x).revenue m = p * m.real (Set.Ici p) := by
  rw [← postedPrice_one_revenue, (postedPrice_revenue m p x).2, (postedPrice_revenue m p 1).2]
  simp [measureReal_def, hp]

/-- Börgers, pp. 7-8. If the value has the distribution function `F` with a positive density on
`[lo, hi]`, it is at most `p` with probability `F(p)`, the price `p` is accepted with probability
`1 - F(p)`, and expected revenue is `p (1 - F(p))`; what the indifferent type does is irrelevant. -/
theorem claim_2_2_posted_price_revenue (D : TypeDensity) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (x : ℝ) : D.measure.real (Set.Iic p) = D.cdf p ∧
      ∫ θ, (postedPrice p x).q θ ∂D.measure = 1 - D.cdf p ∧
      (postedPrice p x).revenue D.measure = p * (1 - D.cdf p) := by
  have := D.isProbabilityMeasure
  refine ⟨D.measureReal_Iic hp, ?_, ?_⟩
  · have h0 : D.measure.real {p} = 0 := by simp [measureReal_def, D.measure_singleton p]
    rw [(postedPrice_revenue D.measure p x).1, h0, mul_zero, add_zero, ← D.measureReal_Ici hp,
      ← Set.Ioi_insert, ← Set.singleton_union, measureReal_union (by simp) measurableSet_Ioi, h0,
      zero_add]
  · rw [postedPrice_revenue_of_noAtom _ (D.measure_singleton p), D.measureReal_Ici hp]

/-- For every finite law `m` and every interval of nonnegative prices, some price maximises
`p · m [p, ∞)`. -/
theorem exists_optimal_price (m : Measure ℝ) [IsFiniteMeasure m] {lo hi : ℝ} (h0 : 0 ≤ lo)
    (hle : lo ≤ hi) : ∃ p ∈ Set.Icc lo hi, ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p) := by
  have husc : UpperSemicontinuousOn (fun p => p * m.real (Set.Ici p)) (Set.Icc lo hi) := by
    intro p _ y hy
    have hlim : Tendsto (fun n : ℕ => p * m.real (Set.Ici (p - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (p * m.real (Set.Ici p))) := by
      have h1 : Antitone fun n : ℕ => Set.Ici (p - 1 / ((n : ℝ) + 1)) := by
        intro a b hab
        refine Set.Ici_subset_Ici.2 (sub_le_sub_left ?_ _)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
      have h2 : ⋂ n : ℕ, Set.Ici (p - 1 / ((n : ℝ) + 1)) = Set.Ici p := by
        ext z
        simp only [Set.mem_iInter, Set.mem_Ici]
        refine ⟨fun h => ?_, fun h n => ?_⟩
        · have h' : Tendsto (fun n : ℕ => p - 1 / ((n : ℝ) + 1)) atTop (𝓝 p) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub p
          exact le_of_tendsto h' (Eventually.of_forall h)
        · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have h3 := tendsto_measure_iInter_atTop (μ := m)
        (fun n : ℕ => (measurableSet_Ici (a := p - 1 / ((n : ℝ) + 1))).nullMeasurableSet) h1
        ⟨0, measure_ne_top _ _⟩
      rw [h2] at h3
      exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3).const_mul p
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hy)).exists
    set a := p - 1 / ((n : ℝ) + 1) with ha
    have hap : a < p := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hc : Tendsto (fun p' => p' * m.real (Set.Ici a)) (𝓝 p) (𝓝 (p * m.real (Set.Ici a))) :=
      (continuous_id.mul continuous_const).tendsto p
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hn)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hap), self_mem_nhdsWithin] with p' h1 h2 h3
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (h0.trans h3.1)) h1
    exact measureReal_mono (Set.Ici_subset_Ici.2 (le_of_lt h2))
  obtain ⟨p, hp, hmax⟩ := husc.exists_isMaxOn
    (Set.nonempty_Icc.2 hle) isCompact_Icc
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

/-- Börgers, p. 8: some price maximises `p (1 - F(p))`, so the argmax in Proposition 2.5 is not
empty. -/
theorem claim_2_2_optimal_price_exists (D : TypeDensity) (h0 : 0 ≤ D.lo) :
    ∃ p ∈ Set.Icc D.lo D.hi, ∀ p' ∈ Set.Icc D.lo D.hi,
      p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p) := by
  have := D.isProbabilityMeasure
  obtain ⟨p, hp, h⟩ := exists_optimal_price D.measure h0 D.lo_lt_hi.le
  refine ⟨p, hp, fun p' hp' => ?_⟩
  rw [← D.measureReal_Ici hp, ← D.measureReal_Ici hp']
  exact h p' hp'

/-! ### The lowest type's payment and formula (2.15) -/

variable {m : Measure ℝ} {lo hi : ℝ}

/-- **Lemma 2.5** (Börgers, pp. 14-15), for every law of types on `[lo, hi]`. If a feasible
mechanism maximises expected revenue, then `t(lo) = lo q(lo)`. -/
theorem lemma_2_5 [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {K : DirectMechanism} (hK : K.IsOptimal m (Set.Icc lo hi)) :
    K.t lo = lo * K.q lo := by
  obtain ⟨⟨hq, hic, hir⟩, hopt⟩ := hK
  have h1 : K.t lo ≤ lo * K.q lo := (proposition_2_3 hle hic hq).2.1 hir
  -- raise all payments by the utility of the lowest type
  let K' : DirectMechanism := ⟨K.q, fun θ => K.t θ + (lo * K.q lo - K.t lo)⟩
  have hic' : K'.IsIC (Set.Icc lo hi) := fun θ hθ r hr => by
    have := hic θ hθ r hr
    simp only [K', DirectMechanism.payoff] at this ⊢
    linarith
  have hir' : K'.IsIR (Set.Icc lo hi) :=
    (proposition_2_3 hle hic' hq).1.2 (by simp [K', DirectMechanism.payoff])
  have h2 := hopt K' ⟨hq, hic', hir'⟩
  have hint := integrable_of_monotoneOn_Icc hle hm (hic.monotoneOn_t fun θ hθ => h0.trans hθ.1)
  have h3 : K'.revenue m = K.revenue m + (lo * K.q lo - K.t lo) := by
    simp only [DirectMechanism.revenue, K']
    rw [integral_add hint (integrable_const _)]
    simp
  linarith

/-- The expected value of the payments (2.15), `θ q(θ) - ∫_{lo}^{θ} q(x) dx` (Börgers, p. 15): the
seller's objective as a function of the allocation `q`. -/
noncomputable def ruleRevenue (m : Measure ℝ) (lo : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ θ, (θ * q θ - ∫ x in lo..θ, q x) ∂m

/-- The mechanism with allocation `q` and the payments (2.15). -/
noncomputable def rentMechanism (lo : ℝ) (q : ℝ → ℝ) : DirectMechanism where
  q := q
  t θ := θ * q θ - ∫ x in lo..θ, q x

/-- **(2.15)** (Börgers, p. 15). For every increasing `q` with values in `[0, 1]` the payments
(2.15) give a feasible mechanism; the lowest type has utility zero, and the utility of type `θ`, his
information rent, is `∫_{lo}^{θ} q(x) dx`. -/
theorem claim_2_2_equation_2_15 (hle : lo ≤ hi) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    (rentMechanism lo q).IsFeasible (Set.Icc lo hi) ∧ (rentMechanism lo q).payoff lo = 0 ∧
      (∀ θ, (rentMechanism lo q).payoff θ = ∫ x in lo..θ, q x) ∧
      (rentMechanism lo q).revenue m = ruleRevenue m lo q := by
  have hu : ∀ θ, (rentMechanism lo q).payoff θ = ∫ x in lo..θ, q x := fun θ => by
    simp [DirectMechanism.payoff, rentMechanism]
  have hlo : (rentMechanism lo q).payoff lo = 0 := by simp [hu]
  have hic : (rentMechanism lo q).IsIC (Set.Icc lo hi) :=
    DirectMechanism.isIC_iff_payoff.2 ⟨hq, fun θ _ => by rw [hlo, hu, zero_add]; rfl⟩
  exact ⟨⟨hq1, hic, (proposition_2_3 hle hic hq1).1.2 hlo.ge⟩, hlo, hu, rfl⟩

/-- The payment (2.15) is integrable, and so are its two parts. -/
theorem integrable_rent [IsFiniteMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun θ => θ * q θ - ∫ x in lo..θ, q x) m ∧ Integrable (fun θ => θ * q θ) m ∧
      Integrable (fun θ => ∫ x in lo..θ, q x) m := by
  have h1 : MonotoneOn (fun θ => θ * q θ) (Set.Icc lo hi) := fun x hx y hy hxy =>
    mul_le_mul hxy (hq hx hy hxy) (hq1 x hx).1 (h0.trans hy.1)
  have hf := claim_2_2_equation_2_15 (m := m) hle hq hq1
  have h2 : MonotoneOn (fun θ => ∫ x in lo..θ, q x) (Set.Icc lo hi) := by
    have := hf.1.2.1.monotoneOn_payoff fun θ hθ => (hq1 θ hθ).1
    exact this.congr fun θ _ => hf.2.2.1 θ
  have i1 := integrable_of_monotoneOn_Icc hle hm h1
  have i2 := integrable_of_monotoneOn_Icc hle hm h2
  exact ⟨i1.sub i2, i1, i2⟩

/-- Börgers, p. 15. The revenue of a feasible mechanism is the value of (2.15) at its allocation
minus the utility of the lowest type, so it is at most the value of (2.15). -/
theorem revenue_eq_ruleRevenue [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {K : DirectMechanism} (hK : K.IsFeasible (Set.Icc lo hi)) :
    K.revenue m = ruleRevenue m lo K.q - K.payoff lo ∧ K.revenue m ≤ ruleRevenue m lo K.q := by
  obtain ⟨hq, hic, hir⟩ := hK
  have h1 : K.revenue m = ruleRevenue m lo K.q - K.payoff lo := by
    have hi1 := (integrable_rent h0 hle hm hic.monotoneOn_q hq).1
    have : ruleRevenue m lo K.q - K.payoff lo =
        ∫ θ, ((θ * K.q θ - ∫ x in lo..θ, K.q x) - K.payoff lo) ∂m := by
      rw [integral_sub hi1 (integrable_const _)]
      simp [ruleRevenue]
    rw [this]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hm] with θ hθ
    have := hic.payoff_eq hθ
    unfold DirectMechanism.payoff at this ⊢
    linarith
  have h2 := hir lo ⟨le_rfl, hle⟩
  exact ⟨h1, by linarith⟩

/-- Only the values of `q` on `[lo, hi]` matter for (2.15). -/
theorem ruleRevenue_congr (hm : m (Set.Icc lo hi)ᶜ = 0) {q q' : ℝ → ℝ}
    (h : ∀ θ ∈ Set.Icc lo hi, q θ = q' θ) : ruleRevenue m lo q = ruleRevenue m lo q' := by
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hm] with θ hθ
  rw [h θ hθ]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.1] at hx
  exact h x ⟨hx.1, hx.2.trans hθ.2⟩

/-- For a posted price `p ∈ [lo, hi]` the payments (2.15) are those of the posted price. -/
theorem rent_postedPrice {p x θ : ℝ} (hp : p ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Icc lo hi) :
    θ * (postedPrice p x).q θ - ∫ y in lo..θ, (postedPrice p x).q y = (postedPrice p x).t θ := by
  rw [((postedPrice_isFeasible hx (Set.Icc lo hi)).2.1).t_eq hθ, postedPrice_t]
  rcases hp.1.eq_or_lt with h | h
  · rw [h]; ring
  · rw [(postedPrice_of_lt h).1]; ring

theorem ruleRevenue_postedPrice (hm : m (Set.Icc lo hi)ᶜ = 0) {p x : ℝ}
    (hp : p ∈ Set.Icc lo hi) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ruleRevenue m lo (postedPrice p x).q = (postedPrice p x).revenue m :=
  integral_congr_ae (by
    filter_upwards [mem_ae_iff.2 hm] with θ hθ using rent_postedPrice hp hx hθ)

/-- Börgers, p. 17. A nonstochastic allocation, `q(θ) ∈ {0, 1}` for all `θ`, is increasing on
`[lo, hi]` iff there is some `p ∈ [lo, hi]` with `q(θ) = 0` for `θ < p` and `q(θ) = 1` for
`θ > p`. -/
theorem claim_2_2_nonstochastic (hle : lo ≤ hi) {q : ℝ → ℝ}
    (hq : ∀ θ ∈ Set.Icc lo hi, q θ = 0 ∨ q θ = 1) :
    MonotoneOn q (Set.Icc lo hi) ↔ ∃ p ∈ Set.Icc lo hi,
      ∀ θ ∈ Set.Icc lo hi, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1) := by
  constructor
  · intro hmono
    by_cases hne : ∃ θ ∈ Set.Icc lo hi, q θ = 1
    · set A := {θ | θ ∈ Set.Icc lo hi ∧ q θ = 1}
      have hA : A.Nonempty := hne
      have hb : BddBelow A := ⟨lo, fun θ hθ => hθ.1.1⟩
      have hpm : sInf A ∈ Set.Icc lo hi := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨le_csInf ⟨a, ha⟩ fun θ hθ => hθ.1.1, (csInf_le hb ha).trans ha.1.2⟩
      refine ⟨sInf A, hpm, fun θ hθ => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hq θ hθ).resolve_right fun h1 => absurd (csInf_le hb ⟨hθ, h1⟩) (not_le.2 h)
      · obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hA h
        refine (hq θ hθ).resolve_left fun h1 => ?_
        have := hmono ha.1 hθ hlt.le
        rw [ha.2, h1] at this
        linarith
    · push Not at hne
      exact ⟨hi, ⟨hle, le_rfl⟩, fun θ hθ => ⟨fun _ => (hq θ hθ).resolve_right (hne θ hθ),
        fun h => absurd hθ.2 (not_le.2 h)⟩⟩
  · rintro ⟨p, _, h⟩ x hx y hy hxy
    rcases lt_or_ge x p with h1 | h1
    · rw [(h x hx).1 h1]
      rcases hq y hy with h2 | h2 <;> simp [h2]
    · rcases h1.eq_or_lt with h1 | h1
      · rcases hxy.eq_or_lt with h2 | h2
        · rw [h2]
        · rw [(h y hy).2 (h1 ▸ h2)]
          rcases hq x hx with h3 | h3 <;> simp [h3]
      · rw [(h x hx).2 h1, (h y hy).2 (h1.trans_le hxy)]

/-- An allocation that is `0` below `p`, `1` above `p` and in `[0, 1]` at `p` is the allocation of
the posted price `p`. -/
theorem eq_postedPrice_of_threshold {p : ℝ} {q : ℝ → ℝ} {T : Set ℝ}
    (h : ∀ θ ∈ T, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1)) :
    ∀ θ ∈ T, q θ = (postedPrice p (q p)).q θ := by
  intro θ hθ
  rcases lt_trichotomy θ p with h1 | h1 | h1
  · rw [(h θ hθ).1 h1, (postedPrice_of_lt h1).1]
  · rw [h1, (postedPrice_self _ _).1]
  · rw [(h θ hθ).2 h1, (postedPrice_of_gt h1).1]

/-- An increasing nonstochastic allocation is a posted price `p`, and its revenue (2.15) is at most
`p · m [p, ∞)`. -/
theorem ruleRevenue_nonstochastic_le [IsFiniteMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hmono : MonotoneOn q (Set.Icc lo hi))
    (hq : ∀ θ ∈ Set.Icc lo hi, q θ = 0 ∨ q θ = 1) :
    ∃ p ∈ Set.Icc lo hi, (∀ θ ∈ Set.Icc lo hi, (θ < p → q θ = 0) ∧ (p < θ → q θ = 1)) ∧
      ruleRevenue m lo q ≤ p * m.real (Set.Ici p) := by
  obtain ⟨p, hp, h⟩ := (claim_2_2_nonstochastic hle hq).1 hmono
  have hx : q p ∈ Set.Icc (0 : ℝ) 1 := by rcases hq p hp with h | h <;> simp [h]
  refine ⟨p, hp, h, ?_⟩
  rw [ruleRevenue_congr hm (eq_postedPrice_of_threshold h), ruleRevenue_postedPrice hm hp hx,
    ← postedPrice_one_revenue, (postedPrice_revenue m p _).2, (postedPrice_revenue m p _).2]
  refine mul_le_mul_of_nonneg_left ?_ (h0.trans hp.1)
  gcongr
  exact hx.2

/-- The revenue (2.15) as a linear functional of `q`:
`∫ θ q(θ) dm - ∫_{lo}^{hi} q(x) m[x, ∞) dx`. -/
theorem ruleRevenue_eq [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc lo hi))
    (hq1 : ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1) :
    ruleRevenue m lo q = ∫ θ, θ * q θ ∂m - ∫ x in lo..hi, q x * m.real (Set.Ici x) := by
  obtain ⟨-, i1, i2⟩ := integrable_rent h0 hle hm hq hq1
  rw [ruleRevenue, integral_sub i1 i2, td_integral_integral_eq m hle hm]
  rw [← Set.uIcc_of_le hle] at hq
  exact hq.intervalIntegrable

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The set of increasing allocations is compact and convex

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 15-16).

* `IncreasingRules lo hi`: the book's set `M` of functions that are increasing on `[lo, hi]` with
  values in `[0, 1]` there.
* `helly_unitInterval`, `helly_Icc`: Helly's selection theorem. A sequence in `M` has a subsequence
  that converges at **every** point of `[lo, hi]` to a function in `M`. The proof uses the
  sequential compactness of a countable product of unit intervals twice: once for the rational
  points, once for the countably many points where the limit found from the rational points jumps.
* `increasingClasses`: the classes of such functions in `L¹` of a finite measure on `[lo, hi]`. The
  book's `L¹`-"norm" on functions vanishes at nonzero functions, so the normed space is a space of
  classes.
* `lemma_2_6`: `M` is compact and convex, for Lebesgue measure; `lemma_2_6_general` for every finite
  measure on `[lo, hi]`; `lemma_2_6_functions` is the statement for functions and the distance
  `∫ |f - g|`.
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology

/-- The set `M` of Börgers, p. 16: functions that are increasing on `[lo, hi]` with values in
`[0, 1]`. Values outside `[lo, hi]` are not restricted and play no role. -/
def IncreasingRules (lo hi : ℝ) : Set (ℝ → ℝ) :=
  {q | MonotoneOn q (Set.Icc lo hi) ∧ ∀ θ ∈ Set.Icc lo hi, q θ ∈ Set.Icc (0 : ℝ) 1}

/-- **Helly's selection theorem** (Börgers, p. 16) for increasing functions from the line to
`[0, 1]`: some subsequence converges at every point, and the limit is increasing. -/
theorem helly_unitInterval (Q : ℕ → ℝ → Set.Icc (0 : ℝ) 1) (hQ : ∀ n, Monotone (Q n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ℝ → Set.Icc (0 : ℝ) 1, Monotone q ∧
      ∀ x, Tendsto (fun n => Q (φ n) x) atTop (𝓝 (q x)) := by
  -- a subsequence that converges at all rational points
  obtain ⟨g, φ, hφ, hg⟩ := CompactSpace.tendsto_subseq fun n (r : ℚ) => Q n (r : ℝ)
  have hg' : ∀ r : ℚ, Tendsto (fun n => Q (φ n) (r : ℝ)) atTop (𝓝 (g r)) := fun r =>
    (tendsto_pi_nhds.1 hg) r
  let L : ℝ → Set.Icc (0 : ℝ) 1 := fun x => liminf (fun n => Q (φ n) x) atTop
  let U : ℝ → Set.Icc (0 : ℝ) 1 := fun x => limsup (fun n => Q (φ n) x) atTop
  have hL : Monotone L := fun x y hxy =>
    liminf_le_liminf (Eventually.of_forall fun n => hQ (φ n) hxy)
  have hUL : ∀ x y, x < y → U x ≤ L y := by
    intro x y hxy
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hxy
    calc U x ≤ limsup (fun n => Q (φ n) (r : ℝ)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => hQ (φ n) h1.le)
      _ = g r := (hg' r).limsup_eq
      _ = liminf (fun n => Q (φ n) (r : ℝ)) atTop := (hg' r).liminf_eq.symm
      _ ≤ L y := liminf_le_liminf (Eventually.of_forall fun n => hQ (φ n) h2.le)
  have hcont : ∀ x, ContinuousAt L x → Tendsto (fun n => Q (φ n) x) atTop (𝓝 (L x)) := by
    intro x hx
    have h1 : U x ≤ L x := by
      refine ge_of_tendsto (hx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using hUL x y hy
    exact tendsto_of_liminf_eq_limsup rfl (le_antisymm h1 liminf_le_limsup)
  -- a further subsequence that converges at the countably many jumps of `L`
  let S := {x | ¬ContinuousAt L x}
  have hS : Countable S := hL.countable_not_continuousAt.to_subtype
  obtain ⟨g₂, ψ, hψ, hg₂⟩ := CompactSpace.tendsto_subseq fun n (x : S) => Q (φ n) (x : ℝ)
  have hlim : ∀ x, ∃ l, Tendsto (fun n => Q (φ (ψ n)) x) atTop (𝓝 l) := by
    intro x
    by_cases hx : ContinuousAt L x
    · exact ⟨_, (hcont x hx).comp hψ.tendsto_atTop⟩
    · exact ⟨_, (tendsto_pi_nhds.1 hg₂) ⟨x, hx⟩⟩
  choose q hq using hlim
  exact ⟨φ ∘ ψ, hφ.comp hψ, q, fun x y hxy =>
    le_of_tendsto_of_tendsto' (hq x) (hq y) fun n => hQ _ hxy, hq⟩

/-- **Helly's selection theorem on an interval** (Börgers, p. 16): every sequence in `M` has a
subsequence that converges at every point of `[lo, hi]` to a function in `M`. -/
theorem helly_Icc {lo hi : ℝ} (hle : lo ≤ hi) (Q : ℕ → ℝ → ℝ)
    (hQ : ∀ n, Q n ∈ IncreasingRules lo hi) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q ∈ IncreasingRules lo hi,
      ∀ x ∈ Set.Icc lo hi, Tendsto (fun n => Q (φ n) x) atTop (𝓝 (q x)) := by
  obtain ⟨φ, hφ, q, hq, hlim⟩ := helly_unitInterval
    (fun n x => ⟨Q n (Set.projIcc lo hi hle x), (hQ n).2 _ (Subtype.coe_prop _)⟩)
    (fun n x y hxy => (hQ n).1 (Subtype.coe_prop _) (Subtype.coe_prop _)
      (Set.monotone_projIcc hle hxy))
  refine ⟨φ, hφ, fun x => q x, ⟨fun x _ y _ hxy => hq hxy, fun x _ => (q x).2⟩, fun x hx => ?_⟩
  have := (continuous_subtype_val.tendsto _).comp (hlim x)
  refine this.congr fun n => ?_
  simp [Set.projIcc_of_mem hle hx]

/-- `M` is convex as a set of functions (Börgers, p. 16). -/
theorem convex_increasingRules (lo hi : ℝ) : Convex ℝ (IncreasingRules lo hi) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 hx hy hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.1 hx hy hxy) hb)
  · exact convex_Icc (0 : ℝ) 1 (hf.2 x hx) (hg.2 x hx) ha hb hab

variable {m : Measure ℝ} {lo hi : ℝ}

/-- Functions in `M` are integrable for every finite measure on `[lo, hi]`. -/
theorem integrable_of_mem_increasingRules [IsFiniteMeasure m] (hm : m (Set.Icc lo hi)ᶜ = 0)
    {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) : Integrable q m := by
  have h2 : ∀ᵐ x ∂m, x ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  have h1 : AEStronglyMeasurable q m := by
    have := (aemeasurable_restrict_of_monotoneOn (μ := m) measurableSet_Icc hq.1)
    rw [Measure.restrict_eq_self_of_ae_mem h2] at this
    exact this.aestronglyMeasurable
  refine Integrable.of_bound h1 1 ?_
  filter_upwards [h2] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.2 x hx).1]
  exact (hq.2 x hx).2

/-- **Lemma 2.6 for functions** (Börgers, p. 16). Every sequence in `M` has a subsequence that
converges to some `q ∈ M` at every point and also in the distance `∫ |f - g| dm`. -/
theorem lemma_2_6_functions [IsFiniteMeasure m] (hle : lo ≤ hi) (hm : m (Set.Icc lo hi)ᶜ = 0)
    (Q : ℕ → ℝ → ℝ) (hQ : ∀ n, Q n ∈ IncreasingRules lo hi) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q ∈ IncreasingRules lo hi,
      (∀ x ∈ Set.Icc lo hi, Tendsto (fun n => Q (φ n) x) atTop (𝓝 (q x))) ∧
      Tendsto (fun n => ∫ x, |Q (φ n) x - q x| ∂m) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, q, hq, hlim⟩ := helly_Icc hle Q hQ
  refine ⟨φ, hφ, q, hq, hlim, ?_⟩
  have h2 : ∀ᵐ x ∂m, x ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  have key := tendsto_integral_of_dominated_convergence (μ := m)
    (F := fun n x => |Q (φ n) x - q x|) (f := fun _ => 0) (fun _ => (1 : ℝ))
    (fun n => ((integrable_of_mem_increasingRules hm (hQ _)).sub
      (integrable_of_mem_increasingRules hm hq)).abs.aestronglyMeasurable)
    (integrable_const _) (fun n => by
      filter_upwards [h2] with x hx
      have h3 := (hQ (φ n)).2 x hx
      have h4 := hq.2 x hx
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2])
    (by
      filter_upwards [h2] with x hx
      have := ((hlim x hx).sub_const (q x)).abs
      simpa using this)
  simpa using key

/-- The set `M` in `L¹(m)`: the classes of functions that are increasing on `[lo, hi]` with values
in `[0, 1]` (Börgers, p. 16). -/
def increasingClasses (m : Measure ℝ) (lo hi : ℝ) : Set (Lp ℝ 1 m) :=
  {f | ∃ q ∈ IncreasingRules lo hi, f =ᵐ[m] q}

/-- The distance in `L¹` through representatives. -/
theorem dist_L1_eq_integral {f g : Lp ℝ 1 m} {p q : ℝ → ℝ} (hf : f =ᵐ[m] p) (hg : g =ᵐ[m] q) :
    dist f g = ∫ x, |p x - q x| ∂m := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg, Lp.coeFn_sub f g] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2, Real.norm_eq_abs]

/-- Every function in `M` has its class in the set `increasingClasses`. -/
theorem exists_class_of_mem [IsFiniteMeasure m] (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ}
    (hq : q ∈ IncreasingRules lo hi) : ∃ f ∈ increasingClasses m lo hi, f =ᵐ[m] q := by
  have h := memLp_one_iff_integrable.2 (integrable_of_mem_increasingRules hm hq)
  exact ⟨h.toLp q, ⟨q, hq, h.coeFn_toLp⟩, h.coeFn_toLp⟩

/-- **Lemma 2.6** (Börgers, p. 16) for every finite measure on `[lo, hi]`: the set `M` is a
nonempty, compact and convex subset of `L¹`. -/
theorem lemma_2_6_general [IsFiniteMeasure m] (hle : lo ≤ hi) (hm : m (Set.Icc lo hi)ᶜ = 0) :
    IsCompact (increasingClasses m lo hi) ∧ Convex ℝ (increasingClasses m lo hi) ∧
      (increasingClasses m lo hi).Nonempty := by
  refine ⟨IsSeqCompact.isCompact fun F hF => ?_, ?_, ?_⟩
  · choose Q hQ hFQ using hF
    obtain ⟨φ, hφ, q, hq, -, hint⟩ := lemma_2_6_functions hle hm Q hQ
    obtain ⟨f, hf, hfq⟩ := exists_class_of_mem hm hq
    refine ⟨f, hf, φ, hφ, tendsto_iff_dist_tendsto_zero.2 (hint.congr fun n => ?_)⟩
    exact (dist_L1_eq_integral (hFQ (φ n)) hfq).symm
  · rintro f ⟨p, hp, hfp⟩ g ⟨q, hq, hgq⟩ a b ha hb hab
    refine ⟨a • p + b • q, convex_increasingRules lo hi hp hq ha hb hab, ?_⟩
    filter_upwards [hfp, hgq, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
      Lp.coeFn_smul b g] with x h1 h2 h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h1, h2]
    rfl
  · obtain ⟨f, hf, -⟩ := exists_class_of_mem hm (q := fun _ => (0 : ℝ))
      ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨f, hf⟩

/-- **Lemma 2.6** (Börgers, p. 16). The set `M` of increasing functions from `[lo, hi]` to `[0, 1]`
is compact and convex in `L¹` of Lebesgue measure on `[lo, hi]`. -/
theorem lemma_2_6 (hle : lo ≤ hi) :
    IsCompact (increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi) ∧
      Convex ℝ (increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi) := by
  have h := lemma_2_6_general (m := volume.restrict (Set.Icc lo hi)) hle
    (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp)
  exact ⟨h.1, h.2.1⟩

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Extreme points of the set of increasing allocations

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 16-17).

* `definition_2_4`: the book's definition of an extreme point agrees with Mathlib's
  `Set.extremePoints`; `claim_2_2_triangle`, `claim_2_2_circle`: the two examples of p. 16.
* `proposition_2_4`: the extreme point theorem, from the Krein-Milman lemma applied to the set of
  maximisers; `proposition_2_4_general` for locally convex spaces.
* `lemma_2_7`: the extreme points of `M` in `L¹` are the classes of increasing functions with values
  in `{0, 1}` almost everywhere; `lemma_2_7_general` for every finite measure.

Departure: Lemma 2.7 is printed for functions, with "almost all" in the characterisation. For
functions, as opposed to classes, that is false (`lemma_2_7_printed_false`): the extreme points of
the set of increasing functions are those with values in `{0, 1}` everywhere
(`lemma_2_7_functions`).
-/

namespace Borgers.Screening

open MeasureTheory

/-! ### Extreme points -/

/-- **Definition 2.4** (Börgers, p. 16) agrees with Mathlib's: `x` is an extreme point of the
convex set `C` iff `x ∈ C` and for every `y ≠ 0` one of `x + y` and `x - y` is not in `C`. -/
theorem definition_2_4 {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    (x : E) : x ∈ C.extremePoints ℝ ↔ x ∈ C ∧ ∀ y : E, y ≠ 0 → x + y ∉ C ∨ x - y ∉ C := by
  rw [mem_extremePoints]
  refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h x₁ h₁ x₂ h₂ hs => ?_⟩
  · by_contra hc
    push Not at hc
    have hs : x ∈ openSegment ℝ (x + y) (x - y) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact hy (by simpa using (h _ hc.1 _ hc.2 hs).1)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
    by_cases he : x₁ = x₂
    · rw [he, ← add_smul, hab, one_smul]
      exact ⟨rfl, rfl⟩
    · exfalso
      have hm : 0 < min a b := lt_min ha hb
      have hy : min a b • (x₁ - x₂) ≠ 0 := smul_ne_zero hm.ne' (sub_ne_zero.2 he)
      have e1 : a • x₁ + b • x₂ + min a b • (x₁ - x₂) =
          (a + min a b) • x₁ + (b - min a b) • x₂ := by module
      have e2 : a • x₁ + b • x₂ - min a b • (x₁ - x₂) =
          (a - min a b) • x₁ + (b + min a b) • x₂ := by module
      rcases h _ hy with h3 | h3
      · refine h3 ?_
        rw [e1]
        exact hC h₁ h₂ (by linarith) (sub_nonneg.2 (min_le_right _ _)) (by linarith)
      · refine h3 ?_
        rw [e2]
        exact hC h₁ h₂ (sub_nonneg.2 (min_le_left _ _)) (by linarith) (by linarith)

/-- Börgers, p. 16: the corners of a triangle are its extreme points. -/
theorem claim_2_2_triangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hp : AffineIndependent ℝ p) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  have hfin : (Set.range p).Finite := Set.finite_range p
  have hc : p i ∉ convexHull ℝ (Set.range p \ {p i}) := by
    refine fun h => hp.notMem_affineSpan_sdiff i Set.univ (affineSpan_mono ℝ ?_
      (convexHull_subset_affineSpan _ h))
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, ⟨Set.mem_univ _, fun h => hj (by rw [h]; rfl)⟩, rfl⟩
  by_contra hne
  refine hc ?_
  have h1 : p i ∈ closure (convexHull ℝ ((convexHull ℝ (Set.range p)).extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints (hfin.isCompact_convexHull (𝕜 := ℝ))
      (convex_convexHull ℝ _)]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  refine closure_minimal (convexHull_mono fun x hx => ?_)
    ((hfin.sdiff (t := {p i})).isClosed_convexHull (𝕜 := ℝ)) h1
  exact ⟨extremePoints_convexHull_subset hx, fun h => hne (h ▸ hx)⟩

/-- Börgers, p. 16: the extreme points of a disc are the points of its circumference. -/
theorem claim_2_2_circle (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (Metric.closedBall x r).extremePoints ℝ = Metric.sphere x r :=
  StrictConvexSpace.extremePoints_closedBall_eq_sphere

/-- **Proposition 2.4 (Extreme Point Theorem)** (Börgers, p. 16) in a locally convex space: a
nonempty compact set has extreme points, and a continuous linear function on it attains its maximum
at one of them. -/
theorem proposition_2_4_general {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {X : Set E} (hX : IsCompact X) (hne : X.Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ e ∈ X.extremePoints ℝ, ∀ x ∈ X, f x ≤ f e := by
  have hF : IsExposed ℝ X (f.toExposed X) := ContinuousLinearMap.toExposed.isExposed
  have hFne : (f.toExposed X).Nonempty := by
    obtain ⟨x, hx, hmax⟩ := hX.exists_isMaxOn hne f.continuous.continuousOn
    exact ⟨x, hx, fun y hy => hmax hy⟩
  obtain ⟨e, he⟩ := (hF.isCompact hX).extremePoints_nonempty hFne
  exact ⟨e, hF.isExtreme.extremePoints_subset_extremePoints he, he.1.2⟩

/-- **Proposition 2.4 (Extreme Point Theorem)** (Börgers, p. 16). Let `X` be a nonempty compact
convex subset of a normed space and `f` a continuous linear function. The set of extreme points of
`X` is nonempty, and some extreme point maximises `f` over `X`. (Convexity is not needed. The book
leaves `X ≠ ∅` implicit.) -/
theorem proposition_2_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hX : IsCompact X) (_hconv : Convex ℝ X) (hne : X.Nonempty) (f : E →L[ℝ] ℝ) :
    (X.extremePoints ℝ).Nonempty ∧ ∃ e ∈ X.extremePoints ℝ, ∀ x ∈ X, f x ≤ f e := by
  obtain ⟨e, he, h⟩ := proposition_2_4_general hX hne f
  exact ⟨⟨e, he⟩, e, he, h⟩

/-- Börgers, p. 17: an extreme point that maximises `f` among the extreme points of `X` maximises
`f` over `X`. -/
theorem claim_2_2_extreme_points_suffice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : IsCompact X) {f : E →L[ℝ] ℝ} {e : E}
    (he : ∀ x ∈ X.extremePoints ℝ, f x ≤ f e) : ∀ x ∈ X, f x ≤ f e := by
  intro x hx
  obtain ⟨e', he', h⟩ := proposition_2_4_general hX ⟨x, hx⟩ f
  exact (h x hx).trans (he e' he')

/-! ### Extreme points of the set of increasing allocations -/

/-- The perturbation in the proof of Lemma 2.7 (Börgers, p. 17): `q` where `q ≤ 1/2`, and `1 - q`
where `q > 1/2`. -/
noncomputable def perturbation (r : ℝ) : ℝ := if r ≤ 1 / 2 then r else 1 - r

theorem perturbation_add (r : ℝ) : r + perturbation r = min (2 * r) 1 := by
  unfold perturbation
  split_ifs with h
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

theorem perturbation_sub (r : ℝ) : r - perturbation r = max 0 (2 * r - 1) := by
  unfold perturbation
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem perturbation_eq_zero {r : ℝ} (h : perturbation r = 0) : r = 0 ∨ r = 1 := by
  unfold perturbation at h
  split_ifs at h with h1
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Adding and subtracting the perturbation stays in the set `M`. -/
theorem perturbation_mem {lo hi : ℝ} {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) :
    (fun θ => q θ + perturbation (q θ)) ∈ IncreasingRules lo hi ∧
      (fun θ => q θ - perturbation (q θ)) ∈ IncreasingRules lo hi := by
  simp only [perturbation_add, perturbation_sub]
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩, ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩⟩
  · have := hq.1 hx hy hxy
    exact min_le_min_right _ (by linarith)
  · have := hq.2 x hx
    exact ⟨le_min (by linarith [this.1]) zero_le_one, min_le_right _ _⟩
  · have := hq.1 hx hy hxy
    exact max_le_max_left _ (by linarith)
  · have := hq.2 x hx
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [this.2])⟩

/-- At a value `0` or `1` no nonzero change can be both added and subtracted within `[0, 1]`. -/
theorem eq_zero_of_add_sub_mem {r y : ℝ} (hr : r = 0 ∨ r = 1) (h1 : r + y ∈ Set.Icc (0 : ℝ) 1)
    (h2 : r - y ∈ Set.Icc (0 : ℝ) 1) : y = 0 := by
  rcases hr with rfl | rfl <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma 2.7** (Börgers, p. 17) for every finite measure `m` on `[lo, hi]`. A class `f ∈ M` is an
extreme point of `M` iff its values are `0` or `1` almost everywhere. -/
theorem lemma_2_7_general {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ} (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {f : Lp ℝ 1 m} (hf : f ∈ increasingClasses m lo hi) :
    f ∈ (increasingClasses m lo hi).extremePoints ℝ ↔ ∀ᵐ θ ∂m, f θ = 0 ∨ f θ = 1 := by
  rw [definition_2_4 (lemma_2_6_general hle hm).2.1]
  have hmem : ∀ᵐ θ ∂m, θ ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨q, hq, hfq⟩ := hf
    obtain ⟨h1, h2⟩ := perturbation_mem hq
    have hi1 : Integrable (fun θ => perturbation (q θ)) m := by
      have := (integrable_of_mem_increasingRules hm h1).sub
        (integrable_of_mem_increasingRules hm hq)
      refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
      simp
    have hL := memLp_one_iff_integrable.2 hi1
    have hy : hL.toLp _ = 0 := by
      by_contra hne
      rcases h _ hne with h3 | h3
      · refine h3 ⟨_, h1, ?_⟩
        filter_upwards [hfq, Lp.coeFn_add f (hL.toLp _), hL.coeFn_toLp] with θ e1 e2 e3
        rw [e2, Pi.add_apply, e1, e3]
      · refine h3 ⟨_, h2, ?_⟩
        filter_upwards [hfq, Lp.coeFn_sub f (hL.toLp _), hL.coeFn_toLp] with θ e1 e2 e3
        rw [e2, Pi.sub_apply, e1, e3]
    filter_upwards [hfq, hL.coeFn_toLp, (Lp.eq_zero_iff_ae_eq_zero).1 hy] with θ e1 e2 e3
    rw [e1]
    exact perturbation_eq_zero (by rw [← e2, e3]; rfl)
  · refine fun h => ⟨hf, fun y hy => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨p₁, hp₁, h1⟩, p₂, hp₂, h2⟩ := hc
    refine hy ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [h, h1, h2, Lp.coeFn_add f y, Lp.coeFn_sub f y, hmem] with θ e0 e1 e2 e3 e4 hθ
    refine eq_zero_of_add_sub_mem e0 ?_ ?_
    · rw [← Pi.add_apply, ← e3, e1]
      exact hp₁.2 θ hθ
    · rw [← Pi.sub_apply, ← e4, e2]
      exact hp₂.2 θ hθ

/-- **Lemma 2.7** (Börgers, p. 17), with "almost all" for Lebesgue measure (endnotes 4-6): an
element of `M` is an extreme point of `M` iff it is `0` or `1` at almost all types. -/
theorem lemma_2_7 {lo hi : ℝ} (hle : lo ≤ hi) {f : Lp ℝ 1 (volume.restrict (Set.Icc lo hi))}
    (hf : f ∈ increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi) :
    f ∈ (increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi).extremePoints ℝ ↔
      ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), f θ = 0 ∨ f θ = 1 :=
  lemma_2_7_general hle (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp) hf

/-- The set `M` as a set of functions on `[lo, hi]`, without identifying functions that agree
almost everywhere. -/
def increasingFunctions (lo hi : ℝ) : Set (Set.Icc lo hi → ℝ) :=
  {f | Monotone f ∧ ∀ θ, f θ ∈ Set.Icc (0 : ℝ) 1}

theorem convex_increasingFunctions (lo hi : ℝ) : Convex ℝ (increasingFunctions lo hi) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x y hxy => ?_, fun x => convex_Icc (0 : ℝ) 1 (hf.2 x) (hg.2 x) ha hb hab⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 hxy) ha)
    (mul_le_mul_of_nonneg_left (hg.1 hxy) hb)

/-- **Lemma 2.7 for functions** (Börgers, p. 17). In the vector space of functions on `[lo, hi]`, a
function in `M` is an extreme point of `M` iff it is `0` or `1` at every type. -/
theorem lemma_2_7_functions {lo hi : ℝ} {f : Set.Icc lo hi → ℝ}
    (hf : f ∈ increasingFunctions lo hi) :
    f ∈ (increasingFunctions lo hi).extremePoints ℝ ↔ ∀ θ, f θ = 0 ∨ f θ = 1 := by
  rw [definition_2_4 (convex_increasingFunctions lo hi)]
  constructor
  · rintro ⟨-, h⟩ θ
    have h0 : (fun θ => perturbation (f θ)) = 0 := by
      by_contra hne
      rcases h _ hne with h3 | h3
      · refine h3 ⟨fun x y hxy => ?_, fun x => ?_⟩
        · simp only [Pi.add_apply, perturbation_add]
          exact min_le_min_right _ (by linarith [hf.1 hxy])
        · simp only [Pi.add_apply, perturbation_add]
          exact ⟨le_min (by linarith [(hf.2 x).1]) zero_le_one, min_le_right _ _⟩
      · refine h3 ⟨fun x y hxy => ?_, fun x => ?_⟩
        · simp only [Pi.sub_apply, perturbation_sub]
          exact max_le_max_left _ (by linarith [hf.1 hxy])
        · simp only [Pi.sub_apply, perturbation_sub]
          exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hf.2 x).2])⟩
    exact perturbation_eq_zero (congrFun h0 θ)
  · refine fun h => ⟨hf, fun y hy => ?_⟩
    by_contra hc
    push Not at hc
    exact hy (funext fun θ => eq_zero_of_add_sub_mem (h θ) (hc.1.2 θ) (hc.2.2 θ))

/-- **Lemma 2.7 as printed is false for functions** (Börgers, p. 17). The increasing function on
`[0, 1]` that is `0` below `1/2`, `1` above `1/2` and `1/2` at `1/2` has values in `{0, 1}` at
almost all types, but it is not an extreme point of the set of increasing functions. In `L¹`, where
functions that agree almost everywhere are identified, the lemma is correct (`lemma_2_7`). -/
theorem lemma_2_7_printed_false : ∃ f ∈ increasingFunctions 0 1,
    (∀ θ : Set.Icc (0 : ℝ) 1, (θ : ℝ) ≠ 1 / 2 → f θ = 0 ∨ f θ = 1) ∧
      f ∉ (increasingFunctions 0 1).extremePoints ℝ := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun θ =>
    if (θ : ℝ) < 1 / 2 then 0 else if (θ : ℝ) = 1 / 2 then 1 / 2 else 1
  have hf : f ∈ increasingFunctions 0 1 := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · have h : (x : ℝ) ≤ y := hxy
      simp only [f]
      split_ifs <;> first | (norm_num; done) | (exfalso; grind)
    · simp only [f]
      split_ifs <;> norm_num
  refine ⟨f, hf, fun θ hθ => ?_, fun h => ?_⟩
  · simp only [f, hθ, ↓reduceIte]
    split_ifs <;> simp
  · have := (lemma_2_7_functions hf).1 h ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [f] at this
    norm_num at this

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A posted price is an optimal selling mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 16-18).

* `revenueFunctional`: expected revenue as a continuous linear function on `L¹`. The measure is the
  sum of the law of types and Lebesgue measure on `[lo, hi]`; for the book's `F` it has the
  same null sets as Lebesgue measure. (With Lebesgue measure alone the functional need not be
  continuous on the whole space; see the module `RevenueContinuity`.)
* `exists_nonstochastic_optimum`: the book's argument. By Lemma 2.6, Proposition 2.4 and Lemma 2.7
  some increasing allocation with values in `{0, 1}` maximises revenue.
* `proposition_2_5`: a price that maximises `p (1 - F(p))` is optimal among all incentive compatible
  and individually rational direct mechanisms. `proposition_2_5_general` is the version for an
  arbitrary law of types on `[lo, hi]`, with `1 - F(p)` replaced by the probability of a value of at
  least `p`. No regularity assumption is made, and the measurability of the competing mechanisms
  follows from incentive compatibility.
* `proposition_2_5_all_mechanisms`: the same among all selling procedures, by Proposition 2.1.
* `ruleRevenue_eq_mixture`, `ruleRevenue_le_elementary`: a second proof without extreme points.
  Every increasing allocation is a mixture of posted prices.
* `proposition_2_5_unique`: if the optimal price `p` is unique, every optimal mechanism coincides
  with the posted price at all types except possibly `p` itself.
  `claim_2_2_mixture_optimal`: with two optimal prices there are stochastic optimal mechanisms.
-/

namespace Borgers.Screening

open MeasureTheory Filter MWG.MechanismDesign

/-! ### Revenue as a continuous linear functional -/

variable {m : Measure ℝ} {lo hi : ℝ}

theorem integrable_weight_mul {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (f : Lp ℝ 1 n) : Integrable (fun x => w x * f x) r :=
  ((L1.integrable_coeFn f).mono_measure hr).bdd_mul hw.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- The functional `f ↦ ∫ w f dr` on `L¹(n)`, for a bounded weight `w` and a measure `r ≤ n`. -/
noncomputable def weightedIntegral {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) : Lp ℝ 1 n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, w x * f x ∂r
      map_add' := fun f g => by
        rw [← integral_add (integrable_weight_mul hr hw hC f) (integrable_weight_mul hr hw hC g)]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.absolutelyContinuous_of_le hr).ae_le (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.absolutelyContinuous_of_le hr).ae_le (Lp.coeFn_smul c f)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    C fun f => by
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hi1 := (L1.integrable_coeFn f).norm
      change ‖∫ x, w x * f x ∂r‖ ≤ C * ‖f‖
      calc ‖∫ x, w x * f x ∂r‖ ≤ ∫ x, C * ‖f x‖ ∂r := by
            refine norm_integral_le_of_norm_le ((hi1.mono_measure hr).const_mul C)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
        _ = C * ∫ x, ‖f x‖ ∂r := integral_const_mul _ _
        _ ≤ C * ∫ x, ‖f x‖ ∂n := mul_le_mul_of_nonneg_left
            (integral_mono_measure hr (Eventually.of_forall fun x => norm_nonneg _) hi1) hC0
        _ = C * ‖f‖ := by rw [L1.norm_eq_integral_norm]

theorem weightedIntegral_apply {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (f : Lp ℝ 1 n) :
    weightedIntegral hr hw hC f = ∫ x, w x * f x ∂r := rfl

/-- The reference measure: the law of types plus Lebesgue measure on `[lo, hi]`. -/
noncomputable def referenceMeasure (m : Measure ℝ) (lo hi : ℝ) : Measure ℝ :=
  m + volume.restrict (Set.Icc lo hi)

theorem law_le_referenceMeasure : m ≤ referenceMeasure m lo hi := Measure.le_add_right le_rfl

theorem lebesgue_le_referenceMeasure :
    volume.restrict (Set.Icc lo hi) ≤ referenceMeasure m lo hi := Measure.le_add_left le_rfl

theorem referenceMeasure_compl (hm : m (Set.Icc lo hi)ᶜ = 0) :
    referenceMeasure m lo hi (Set.Icc lo hi)ᶜ = 0 := by
  rw [referenceMeasure, Measure.add_apply, hm, Measure.restrict_apply measurableSet_Icc.compl]
  simp

theorem measurable_tail (m : Measure ℝ) [IsFiniteMeasure m] :
    Measurable fun x => m.real (Set.Ici x) :=
  Antitone.measurable fun _ _ hxy => measureReal_mono (Set.Ici_subset_Ici.2 hxy)

theorem abs_projIcc_le (hle : lo ≤ hi) (h0 : 0 ≤ lo) (x : ℝ) :
    |(Set.projIcc lo hi hle x : ℝ)| ≤ hi := by
  have := (Set.projIcc lo hi hle x).2
  rw [abs_of_nonneg (h0.trans this.1)]
  exact this.2

theorem abs_tail_le (m : Measure ℝ) [IsFiniteMeasure m] (x : ℝ) :
    |m.real (Set.Ici x)| ≤ m.real Set.univ := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

/-- Börgers, p. 16: the seller's objective, the expected value of (2.15), as a continuous linear
function of the allocation: `f ↦ ∫ θ f(θ) dm - ∫_{lo}^{hi} f(x) m[x, ∞) dx`. -/
noncomputable def revenueFunctional (m : Measure ℝ) [IsFiniteMeasure m] (hle : lo ≤ hi)
    (h0 : 0 ≤ lo) : Lp ℝ 1 (referenceMeasure m lo hi) →L[ℝ] ℝ :=
  weightedIntegral (law_le_referenceMeasure (m := m) (lo := lo) (hi := hi))
      (continuous_subtype_val.comp continuous_projIcc).measurable (abs_projIcc_le hle h0) -
    weightedIntegral (lebesgue_le_referenceMeasure (m := m) (lo := lo) (hi := hi))
      (measurable_tail m) (abs_tail_le m)

/-- On `M` the functional is the seller's expected revenue (Börgers, p. 16). -/
theorem revenueFunctional_apply [IsProbabilityMeasure m] (hle : lo ≤ hi) (h0 : 0 ≤ lo)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {f : Lp ℝ 1 (referenceMeasure m lo hi)} {q : ℝ → ℝ}
    (hq : q ∈ IncreasingRules lo hi) (hf : f =ᵐ[referenceMeasure m lo hi] q) :
    revenueFunctional m hle h0 f = ruleRevenue m lo q := by
  have h1 : f =ᵐ[m] q :=
    (Measure.absolutelyContinuous_of_le law_le_referenceMeasure).ae_le hf
  have h2 : f =ᵐ[volume.restrict (Set.Icc lo hi)] q :=
    (Measure.absolutelyContinuous_of_le lebesgue_le_referenceMeasure).ae_le hf
  rw [ruleRevenue_eq h0 hle hm hq.1 hq.2, revenueFunctional, sub_apply,
    weightedIntegral_apply, weightedIntegral_apply, intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [h1, mem_ae_iff.2 hm] with x hx hx'
    rw [hx, Function.comp_apply, Set.projIcc_of_mem hle hx']
  · refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx, mul_comm]

/-- Börgers, p. 16: expected revenue is linear in `q`. -/
theorem claim_2_2_revenue_linear [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p q : ℝ → ℝ} (hp : p ∈ IncreasingRules lo hi)
    (hq : q ∈ IncreasingRules lo hi) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ruleRevenue m lo (fun θ => a * p θ + b * q θ) =
      a * ruleRevenue m lo p + b * ruleRevenue m lo q := by
  have hr : (fun θ => a * p θ + b * q θ) ∈ IncreasingRules lo hi :=
    convex_increasingRules lo hi hp hq ha hb hab
  have : IsFiniteMeasure (referenceMeasure m lo hi) := by
    unfold referenceMeasure; infer_instance
  have hc := referenceMeasure_compl hm
  obtain ⟨f, -, hf⟩ := exists_class_of_mem hc hp
  obtain ⟨g, -, hg⟩ := exists_class_of_mem hc hq
  have hfg : (a • f + b • g : Lp ℝ 1 (referenceMeasure m lo hi))
      =ᵐ[referenceMeasure m lo hi] fun θ => a * p θ + b * q θ := by
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
      Lp.coeFn_smul b g] with x h1 h2 h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h1, h2, smul_eq_mul, smul_eq_mul]
  rw [← revenueFunctional_apply hle h0 hm hr hfg, ← revenueFunctional_apply hle h0 hm hp hf,
    ← revenueFunctional_apply hle h0 hm hq hg, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-! ### The extreme point argument -/

/-- Börgers, p. 17: the seller can restrict attention to nonstochastic allocations. Some increasing
allocation with values in `{0, 1}` maximises expected revenue among all increasing allocations with
values in `[0, 1]`. The proof combines Lemma 2.6, Proposition 2.4 and Lemma 2.7. -/
theorem exists_nonstochastic_optimum [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) : ∃ q ∈ IncreasingRules lo hi, (∀ θ, q θ = 0 ∨ q θ = 1) ∧
      ∀ q' ∈ IncreasingRules lo hi, ruleRevenue m lo q' ≤ ruleRevenue m lo q := by
  have : IsFiniteMeasure (referenceMeasure m lo hi) := by
    unfold referenceMeasure; infer_instance
  have hc := referenceMeasure_compl hm
  obtain ⟨hcomp, hconv, hne⟩ := lemma_2_6_general hle hc
  obtain ⟨-, e, he, hmax⟩ := proposition_2_4 hcomp hconv hne (revenueFunctional m hle h0)
  have h01 := (lemma_2_7_general hle hc he.1).1 he
  obtain ⟨r, hr, her⟩ := he.1
  -- a representative with values in `{0, 1}` at every type
  let q : ℝ → ℝ := fun θ => if 1 / 2 ≤ r θ then 1 else 0
  have hq : q ∈ IncreasingRules lo hi := by
    refine ⟨fun x hx y hy hxy => ?_, fun x _ => ?_⟩
    · have := hr.1 hx hy hxy
      simp only [q]
      split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
    · simp only [q]
      split_ifs <;> norm_num
  have heq : e =ᵐ[referenceMeasure m lo hi] q := by
    filter_upwards [h01, her] with θ h1 h2
    rw [h2] at h1 ⊢
    rcases h1 with h | h <;> simp only [q, h] <;> norm_num
  refine ⟨q, hq, fun θ => ?_, fun q' hq' => ?_⟩
  · simp only [q]
    split_ifs <;> simp
  · obtain ⟨f, hf, hfq⟩ := exists_class_of_mem hc hq'
    rw [← revenueFunctional_apply hle h0 hm hq heq, ← revenueFunctional_apply hle h0 hm hq' hfq]
    exact hmax f hf

/-- The revenue from an increasing allocation is at most the revenue from the best posted price. -/
theorem ruleRevenue_le [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {B : ℝ} (hB : ∀ p ∈ Set.Icc lo hi, p * m.real (Set.Ici p) ≤ B)
    {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) : ruleRevenue m lo q ≤ B := by
  obtain ⟨e, he, h01, hmax⟩ := exists_nonstochastic_optimum h0 hle hm
  obtain ⟨p, hp, -, h⟩ := ruleRevenue_nonstochastic_le h0 hle hm he.1 fun θ _ => h01 θ
  exact (hmax q hq).trans (h.trans (hB p hp))

/-- **Proposition 2.5 for an arbitrary law of types** `m` on `[lo, hi]`, `0 ≤ lo` (Börgers,
pp. 17-18). If `p` maximises `p · m [p, ∞)` over `[lo, hi]`, then posting the price `p`, with
indifferent types buying, maximises expected revenue among all direct mechanisms that are incentive
compatible and individually rational on `[lo, hi]`. -/
theorem proposition_2_5_general [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p : ℝ} (hmax : ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) :
    (postedPrice p 1).IsOptimal m (Set.Icc lo hi) := by
  refine ⟨postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _, fun K hK => ?_⟩
  rw [postedPrice_one_revenue]
  exact (revenue_eq_ruleRevenue h0 hle hm hK).2.trans
    (ruleRevenue_le h0 hle hm hmax ⟨hK.2.1.monotoneOn_q, hK.1⟩)

/-- A mechanism that agrees on `T` with a feasible mechanism is feasible. -/
theorem DirectMechanism.IsFeasible.congr {K K' : DirectMechanism} {T : Set ℝ}
    (h : K.IsFeasible T) (hq : ∀ θ ∈ T, K'.q θ = K.q θ) (ht : ∀ θ ∈ T, K'.t θ = K.t θ) :
    K'.IsFeasible T := by
  refine ⟨fun θ hθ => by rw [hq θ hθ]; exact h.1 θ hθ, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩
  · rw [payoff, hq θ hθ, ht θ hθ, hq r hr, ht r hr]
    exact h.2.1 θ hθ r hr
  · rw [payoff, hq θ hθ, ht θ hθ]
    exact h.2.2 θ hθ

/-- A mechanism of the form in Proposition 2.5 agrees on `T` with a posted price. The type `p`
itself pays `p q(p)`. -/
theorem agrees_postedPrice {K : DirectMechanism} {T : Set ℝ} {p : ℝ}
    (hhigh : ∀ θ ∈ T, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ T, θ < p → K.q θ = 0 ∧ K.t θ = 0) (hp : K.t p = p * K.q p) :
    ∀ θ ∈ T, K.q θ = (postedPrice p (K.q p)).q θ ∧ K.t θ = (postedPrice p (K.q p)).t θ := by
  intro θ hθ
  rcases lt_trichotomy θ p with h | h | h
  · rw [(postedPrice_of_lt h).1, (postedPrice_of_lt h).2]
    exact hlow θ hθ h
  · rw [h, (postedPrice_self _ _).1, (postedPrice_self _ _).2]
    exact ⟨rfl, hp⟩
  · rw [(postedPrice_of_gt h).1, (postedPrice_of_gt h).2]
    exact hhigh θ hθ h

/-- **Proposition 2.5** (Börgers, pp. 17-18). The type has the distribution function `F` with a
positive density on `[lo, hi]`, `0 ≤ lo`, and `p` maximises `p (1 - F(p))` over `[lo, hi]`. A direct
mechanism with `q = 1`, `t = p` for types above `p` and `q = t = 0` for types below `p` maximises
the seller's expected revenue among all incentive compatible, individually rational direct
mechanisms. The printed statement says nothing about the type `p` itself: he may get the good with
any probability `q(p) ∈ [0, 1]`, for the payment `p q(p)`. By `proposition_2_5_boundary_type` no
other payment is possible. -/
theorem proposition_2_5 (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    {K : DirectMechanism} (hhigh : ∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0)
    (hqp : K.q p ∈ Set.Icc (0 : ℝ) 1) (htp : K.t p = p * K.q p) :
    K.IsOptimal D.measure (Set.Icc D.lo D.hi) := by
  have := D.isProbabilityMeasure
  have hag := agrees_postedPrice hhigh hlow htp
  refine ⟨(postedPrice_isFeasible hqp _).congr (fun θ hθ => (hag θ hθ).1)
    fun θ hθ => (hag θ hθ).2, fun K' hK' => ?_⟩
  rw [DirectMechanism.revenue_congr D.measure_compl_Icc fun θ hθ => (hag θ hθ).2,
    postedPrice_revenue_of_noAtom _ (D.measure_singleton p), ← postedPrice_one_revenue]
  refine (proposition_2_5_general h0 D.lo_lt_hi.le D.measure_compl_Icc fun p' hp' => ?_).2 K' hK'
  rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
  exact hmax p' hp'

/-- The type `p` in Proposition 2.5 (Börgers, p. 17). If a mechanism as printed is incentive
compatible and individually rational, with `lo < hi`, then type `p` has utility zero: his payment
is `p q(p)`. -/
theorem proposition_2_5_boundary_type {K : DirectMechanism} {p : ℝ} (hlt : lo < hi)
    (hp : p ∈ Set.Icc lo hi) (hK : K.IsFeasible (Set.Icc lo hi))
    (hhigh : ∀ θ ∈ Set.Icc lo hi, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ Set.Icc lo hi, θ < p → K.q θ = 0 ∧ K.t θ = 0) : K.t p = p * K.q p := by
  obtain ⟨hq, hic, hir⟩ := hK
  have h1 := hir p hp
  have h2 : K.payoff p ≤ 0 := by
    rcases hp.2.lt_or_eq with h | h
    · -- types slightly above `p` have utility `θ - p`
      by_contra hc
      push Not at hc
      have hθ : min hi (p + K.payoff p / 2) ∈ Set.Icc lo hi :=
        ⟨le_min hlt.le (by linarith [hp.1]), min_le_left _ _⟩
      have hpθ : p < min hi (p + K.payoff p / 2) := lt_min h (by linarith)
      have h3 := hic.monotoneOn_payoff (fun θ hθ => (hq θ hθ).1) hp hθ hpθ.le
      have h4 : K.payoff (min hi (p + K.payoff p / 2)) = min hi (p + K.payoff p / 2) - p := by
        rw [DirectMechanism.payoff, (hhigh _ hθ hpθ).1, (hhigh _ hθ hpθ).2, mul_one]
      have h5 := min_le_right hi (p + K.payoff p / 2)
      linarith
    · -- types slightly below `p = hi` have utility zero
      by_contra hc
      push Not at hc
      have hlp : lo < p := h ▸ hlt
      have hθ : max lo (p - K.payoff p / 2) ∈ Set.Icc lo hi :=
        ⟨le_max_left _ _, max_le hlt.le (by linarith [hp.2])⟩
      have hpθ : max lo (p - K.payoff p / 2) < p := max_lt hlp (by linarith)
      have h3 := (hic.payoff_slope_bounds hθ hp).2
      have h4 : K.payoff (max lo (p - K.payoff p / 2)) = 0 := by
        rw [DirectMechanism.payoff, (hlow _ hθ hpθ).1, (hlow _ hθ hpθ).2]
        ring
      have h5 := le_max_right lo (p - K.payoff p / 2)
      have h6 := mul_le_of_le_one_right (sub_nonneg.2 hpθ.le) (hq p hp).2
      linarith
  unfold DirectMechanism.payoff at h1 h2
  linarith

/-- **Proposition 2.5 with existence** (Börgers, pp. 17-18): for every distribution with a positive
density there is a price `p ∈ [lo, hi]` such that posting `p` is an optimal mechanism, with
expected revenue `p (1 - F(p))`. -/
theorem proposition_2_5_exists (D : TypeDensity) (h0 : 0 ≤ D.lo) : ∃ p ∈ Set.Icc D.lo D.hi,
    (∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p)) ∧
      (postedPrice p 1).IsOptimal D.measure (Set.Icc D.lo D.hi) ∧
      (postedPrice p 1).revenue D.measure = p * (1 - D.cdf p) := by
  obtain ⟨p, hp, hmax⟩ := claim_2_2_optimal_price_exists D h0
  refine ⟨p, hp, hmax, ?_, (claim_2_2_posted_price_revenue D hp 1).2.2⟩
  exact proposition_2_5 D h0 hp hmax (fun θ _ h => postedPrice_of_gt h)
    (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ p)
    (postedPrice_t p 1 p)

/-- **Proposition 2.5 among all mechanisms** (Börgers, pp. 8-9 and 17-18). Let the seller commit to
any selling procedure, let `σ θ` be an optimal strategy of type `θ`, and let every type be willing
to participate. Then expected revenue is at most that of the optimal posted price. By
`SellingProcedure.randomise` and `DynamicProcedure.toProcedure` this includes randomising buyers and
games with several stages. -/
theorem proposition_2_5_all_mechanisms (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    {S : Type*} (P : SellingProcedure S) (σ : ℝ → S)
    (hσ : ∀ θ ∈ Set.Icc D.lo D.hi, P.IsBest θ (σ θ))
    (hir : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ P.payoff θ (σ θ)) :
    ∫ θ, P.pay (σ θ) ∂D.measure ≤ p * (1 - D.cdf p) := by
  obtain ⟨K, hK, hbest, heq⟩ := proposition_2_1 P (Set.Icc D.lo D.hi) σ hσ
  have h1 : K.IsFeasible (Set.Icc D.lo D.hi) := by
    refine ⟨hK, (DirectMechanism.isIC_iff_isBest hK).2 hbest, fun θ hθ => ?_⟩
    rw [DirectMechanism.payoff, (heq θ hθ).1, (heq θ hθ).2]
    exact hir θ hθ
  have h2 : ∫ θ, P.pay (σ θ) ∂D.measure = K.revenue D.measure :=
    DirectMechanism.revenue_congr (K := ⟨K.q, fun θ => P.pay (σ θ)⟩) D.measure_compl_Icc
      fun θ hθ => (heq θ hθ).2.symm
  rw [h2, ← (claim_2_2_posted_price_revenue D hp 1).2.2]
  exact (proposition_2_5 D h0 hp hmax (fun θ _ h => postedPrice_of_gt h)
    (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ p)
    (postedPrice_t p 1 p)).2 K h1

/-! ### The second proof: mixtures of posted prices -/

/-- The posted price inside `q` at the level `s`: sell to the types with `q(θ) > s`. -/
noncomputable def levelRule (q : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun θ => if s < q θ then 1 else 0

theorem levelRule_mem {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) (s : ℝ) :
    levelRule q s ∈ IncreasingRules lo hi ∧ ∀ θ, levelRule q s θ = 0 ∨ levelRule q s θ = 1 := by
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x _ => ?_⟩, fun θ => ?_⟩
  · have := hq.1 hx hy hxy
    simp only [levelRule]
    split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
  · simp only [levelRule]
    split_ifs <;> norm_num
  · simp only [levelRule]
    split_ifs <;> simp

/-- A number in `[0, 1]` is the length of the set of levels below it. -/
theorem integral_level {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in Set.Ioc (0 : ℝ) 1, (if s < c then (1 : ℝ) else 0) = c := by
  have e : (fun s : ℝ => if s < c then (1 : ℝ) else 0) = (Set.Iio c).indicator fun _ => 1 := by
    funext s
    simp [Set.indicator]
  have h2 : Set.Iio c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo 0 c := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith [hc.2]⟩
  rw [e, integral_indicator_const _ measurableSet_Iio, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, h2]
  simp [hc.1]

/-- Integrals of `q` against a bounded weight are averages over the levels `s ∈ (0, 1)`. -/
theorem layerCake {r : Measure ℝ} [IsFiniteMeasure r] {w : ℝ → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) {q : ℝ → ℝ} (hq : Measurable q) (hq1 : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun s => ∫ x, w x * levelRule q s x ∂r) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ∫ x, w x * q x ∂r = ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x, w x * levelRule q s x ∂r := by
  have hF : Integrable (Function.uncurry fun s x => w x * levelRule q s x)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod r) := by
    refine Integrable.of_bound (C := C) ?_ (Eventually.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (hw.comp measurable_snd).mul (Measurable.ite
        (measurableSet_lt measurable_fst (hq.comp measurable_snd)) measurable_const
        measurable_const)
    · simp only [Function.uncurry, levelRule, Real.norm_eq_abs]
      split_ifs
      · simpa using hC z.2
      · simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [levelRule]
  rw [integral_const_mul, integral_level (hq1 x)]

/-- **Every increasing allocation is a mixture of posted prices**: its revenue is the average over
`s ∈ (0, 1)` of the revenue from selling to the types with `q(θ) > s`. -/
theorem ruleRevenue_eq_mixture [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) :
    Integrable (fun s => ruleRevenue m lo (levelRule q s)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ruleRevenue m lo q = ∫ s in Set.Ioc (0 : ℝ) 1, ruleRevenue m lo (levelRule q s) := by
  -- replace `q` by its extension to the line, which is measurable
  let q' := DirectMechanism.extendIcc hle q
  have hq'e : ∀ θ ∈ Set.Icc lo hi, q θ = q' θ := fun θ hθ =>
    (DirectMechanism.extendIcc_of_mem hle q hθ).symm
  have hq'm : Measurable q' := (DirectMechanism.monotone_extendIcc hle hq.1).measurable
  have hq'1 : ∀ x, q' x ∈ Set.Icc (0 : ℝ) 1 := DirectMechanism.extendIcc_mem hle hq.2
  have hq' : q' ∈ IncreasingRules lo hi :=
    ⟨(DirectMechanism.monotone_extendIcc hle hq.1).monotoneOn _, fun x _ => hq'1 x⟩
  have hw : Measurable fun x : ℝ => (Set.projIcc lo hi hle x : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable
  obtain ⟨i1, e1⟩ := layerCake (r := m) hw (abs_projIcc_le hle h0) hq'm hq'1
  obtain ⟨i2, e2⟩ := layerCake (r := volume.restrict (Set.Icc lo hi)) (measurable_tail m)
    (abs_tail_le m) hq'm hq'1
  have key : ∀ g ∈ IncreasingRules lo hi, ruleRevenue m lo g =
      ∫ x, (Set.projIcc lo hi hle x : ℝ) * g x ∂m -
        ∫ x in Set.Icc lo hi, m.real (Set.Ici x) * g x := by
    intro g hg
    rw [ruleRevenue_eq h0 hle hm hg.1 hg.2, intervalIntegral.integral_of_le hle,
      ← integral_Icc_eq_integral_Ioc]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.2 hm] with x hx
      rw [Set.projIcc_of_mem hle hx]
    · exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hlev : ∀ s, ruleRevenue m lo (levelRule q s) =
      ∫ x, (Set.projIcc lo hi hle x : ℝ) * levelRule q' s x ∂m -
        ∫ x in Set.Icc lo hi, m.real (Set.Ici x) * levelRule q' s x := fun s => by
    rw [← key _ (levelRule_mem hq' s).1]
    exact ruleRevenue_congr hm fun θ hθ => by simp only [levelRule, hq'e θ hθ]
  simp only [hlev]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, ← e1, ← e2, ← key _ hq', ruleRevenue_congr hm hq'e]

/-- **Proposition 2.5, second proof** (Börgers, pp. 17-18): the bound `ruleRevenue_le` without
compactness and extreme points. A mixture of posted prices earns at most what the best posted
price earns. -/
theorem ruleRevenue_le_elementary [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {B : ℝ} (hB : ∀ p ∈ Set.Icc lo hi, p * m.real (Set.Ici p) ≤ B)
    {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) : ruleRevenue m lo q ≤ B := by
  obtain ⟨hi1, he⟩ := ruleRevenue_eq_mixture h0 hle hm hq
  rw [he]
  have h1 := integral_mono hi1 (integrable_const B) fun s => by
    obtain ⟨p, hp, -, h⟩ := ruleRevenue_nonstochastic_le h0 hle hm (levelRule_mem hq s).1.1
      fun θ _ => (levelRule_mem hq s).2 θ
    exact h.trans (hB p hp)
  simpa using h1

/-- **Uniqueness in Proposition 2.5** (Börgers, pp. 17-18), for an arbitrary law of types on
`[lo, hi]`. If `p` is the only maximiser of `p · m [p, ∞)` in `[lo, hi]`, then every optimal
mechanism agrees on `[lo, hi]` with the posted price `p`: types above `p` get the good and pay `p`,
types below `p` get nothing and pay nothing, and type `p` gets the good with some probability
`x` and pays `p x`. -/
theorem proposition_2_5_unique [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p : ℝ} (hp : p ∈ Set.Icc lo hi)
    (hmax : ∀ p' ∈ Set.Icc lo hi, p' ≠ p → p' * m.real (Set.Ici p') < p * m.real (Set.Ici p))
    {K : DirectMechanism} (hK : K.IsOptimal m (Set.Icc lo hi)) : ∀ θ ∈ Set.Icc lo hi,
      K.q θ = (postedPrice p (K.q p)).q θ ∧ K.t θ = (postedPrice p (K.q p)).t θ := by
  have hq : K.q ∈ IncreasingRules lo hi := ⟨hK.1.2.1.monotoneOn_q, hK.1.1⟩
  set B := p * m.real (Set.Ici p) with hBdef
  have hB : ∀ p' ∈ Set.Icc lo hi, p' * m.real (Set.Ici p') ≤ B := fun p' hp' => by
    by_cases h : p' = p
    · rw [h]
    · exact (hmax p' hp' h).le
  obtain ⟨hi1, he⟩ := ruleRevenue_eq_mixture h0 hle hm hq
  -- the level rules, and the price that each of them posts
  have hlev : ∀ s, ∃ p' ∈ Set.Icc lo hi, (∀ θ ∈ Set.Icc lo hi,
      (θ < p' → levelRule K.q s θ = 0) ∧ (p' < θ → levelRule K.q s θ = 1)) ∧
      ruleRevenue m lo (levelRule K.q s) ≤ p' * m.real (Set.Ici p') := fun s =>
    ruleRevenue_nonstochastic_le h0 hle hm (levelRule_mem hq s).1.1
      fun θ _ => (levelRule_mem hq s).2 θ
  have hge : B ≤ ruleRevenue m lo K.q := by
    rw [hBdef, ← postedPrice_one_revenue]
    exact (hK.2 _ (postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _)).trans
      (revenue_eq_ruleRevenue h0 hle hm hK.1).2
  -- almost every level rule is optimal
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ruleRevenue m lo (levelRule K.q s) = B := by
    have hnn : ∀ s, 0 ≤ B - ruleRevenue m lo (levelRule K.q s) := fun s => by
      obtain ⟨p', hp', -, h⟩ := hlev s
      linarith [hB p' hp']
    have hzero : ∫ s in Set.Ioc (0 : ℝ) 1, (B - ruleRevenue m lo (levelRule K.q s)) = 0 := by
      refine le_antisymm ?_ (integral_nonneg hnn)
      rw [integral_sub (integrable_const _) hi1, ← he]
      simpa using hge
    have := (integral_eq_zero_iff_of_nonneg hnn ((integrable_const _).sub hi1)).1 hzero
    filter_upwards [this] with s hs
    have : B - ruleRevenue m lo (levelRule K.q s) = 0 := hs
    linarith
  -- so in every interval of levels some rule posts the price `p`
  have hpick : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ s ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc lo hi,
      (θ < p → levelRule K.q s θ = 0) ∧ (p < θ → levelRule K.q s θ = 1) := by
    intro a b ha hab hb
    have hsub : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs =>
      ⟨lt_of_le_of_lt ha hs.1, hs.2.le.trans hb⟩
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), ruleRevenue m lo (levelRule K.q s) = B :=
      ae_restrict_of_ae_restrict_of_subset hsub hae
    have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simpa using hab
    obtain ⟨s, h2, hs⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    obtain ⟨p', hp', h3, h4⟩ := hlev s
    have : p' = p := by
      by_contra hne'
      have := hmax p' hp' hne'
      linarith
    exact ⟨s, hs, this ▸ h3⟩
  have hhigh : ∀ θ ∈ Set.Icc lo hi, p < θ → K.q θ = 1 := by
    intro θ hθ h
    refine le_antisymm (hq.2 θ hθ).2 (not_lt.1 fun hc => ?_)
    obtain ⟨s, hs, h1⟩ := hpick _ _ (hq.2 θ hθ).1 hc le_rfl
    have h2 := (h1 θ hθ).2 h
    simp only [levelRule, not_lt.2 hs.1.le, ↓reduceIte] at h2
    exact zero_ne_one h2
  have hlow : ∀ θ ∈ Set.Icc lo hi, θ < p → K.q θ = 0 := by
    intro θ hθ h
    refine le_antisymm (not_lt.1 fun hc => ?_) (hq.2 θ hθ).1
    obtain ⟨s, hs, h1⟩ := hpick _ _ le_rfl hc (hq.2 θ hθ).2
    have h2 := (h1 θ hθ).1 h
    simp only [levelRule, hs.2, ↓reduceIte] at h2
    exact one_ne_zero h2
  have hqe : ∀ θ ∈ Set.Icc lo hi, K.q θ = (postedPrice p (K.q p)).q θ :=
    eq_postedPrice_of_threshold fun θ hθ => ⟨hlow θ hθ, hhigh θ hθ⟩
  have hx := hq.2 p hp
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hle⟩
  have ht0 : K.t lo = (postedPrice p (K.q p)).t lo := by
    rw [lemma_2_5 h0 hle hm hK, postedPrice_t, ← hqe lo hlo]
    rcases hp.1.eq_or_lt with h | h
    · rw [h]
    · rw [hlow lo hlo h]; ring
  exact fun θ hθ => ⟨hqe θ hθ, claim_2_2_same_payments hK.1.2.1
    (postedPrice_isFeasible hx _).2.1 hqe ht0 θ hθ⟩

/-- **Uniqueness in Proposition 2.5** for the book's distributions (Börgers, pp. 17-18): if
`p (1 - F(p))` has a single maximiser `p`, every optimal mechanism agrees with the posted price `p`
at all types other than `p`, hence with probability one. -/
theorem proposition_2_5_unique_density (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' ≠ p → p' * (1 - D.cdf p') < p * (1 - D.cdf p))
    {K : DirectMechanism} (hK : K.IsOptimal D.measure (Set.Icc D.lo D.hi)) :
    (∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p) ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0) ∧
      ∀ᵐ θ ∂D.measure, K.q θ = (postedPrice p 1).q θ ∧ K.t θ = (postedPrice p 1).t θ := by
  have := D.isProbabilityMeasure
  have h := proposition_2_5_unique h0 D.lo_lt_hi.le D.measure_compl_Icc hp (fun p' hp' hne => by
    rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
    exact hmax p' hp' hne) hK
  have h1 : ∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p := fun θ hθ hlt => by
    rw [(h θ hθ).1, (h θ hθ).2]
    exact postedPrice_of_gt hlt
  have h2 : ∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0 := fun θ hθ hlt => by
    rw [(h θ hθ).1, (h θ hθ).2]
    exact postedPrice_of_lt hlt
  refine ⟨h1, h2, ?_⟩
  have h3 : ∀ᵐ θ ∂D.measure, θ ≠ p := by
    rw [ae_iff]
    simpa using D.measure_singleton p
  filter_upwards [mem_ae_iff.2 D.measure_compl_Icc, h3] with θ hθ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [(postedPrice_of_lt hlt).1, (postedPrice_of_lt hlt).2]
    exact h2 θ hθ hlt
  · rw [(postedPrice_of_gt hlt).1, (postedPrice_of_gt hlt).2]
    exact h1 θ hθ hlt

/-- Without uniqueness of the optimal price the optimal mechanism is not unique: if two prices
`p₁ < p₂` are both optimal, then a coin toss between them is optimal too, and it is stochastic: the
types between `p₁` and `p₂` get the good with probability `1/2`. -/
theorem claim_2_2_mixture_optimal [IsProbabilityMeasure m] {T : Set ℝ} {p₁ p₂ : ℝ}
    (h₁ : (postedPrice p₁ 1).IsOptimal m T) (h₂ : (postedPrice p₂ 1).IsOptimal m T) :
    ∃ K : DirectMechanism, K.IsOptimal m T ∧
      ∀ θ, p₁ < θ → θ < p₂ → K.q θ = 1 / 2 ∧ K.t θ = p₁ / 2 := by
  let K : DirectMechanism :=
    ⟨fun θ => ((postedPrice p₁ 1).q θ + (postedPrice p₂ 1).q θ) / 2,
      fun θ => ((postedPrice p₁ 1).t θ + (postedPrice p₂ 1).t θ) / 2⟩
  have hint : ∀ p, Integrable (postedPrice p 1).t m := fun p => by
    refine Integrable.of_bound (C := |p|) (Measurable.aestronglyMeasurable ?_)
      (Eventually.of_forall fun θ => ?_)
    · exact measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite (measurableSet_singleton p) measurable_const measurable_const))
    · have := postedPrice_mem (p := p) (x := 1) ⟨zero_le_one, le_rfl⟩ θ
      rw [postedPrice_t, Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
      exact mul_le_of_le_one_right (abs_nonneg _) this.2
  have hrev : K.revenue m = ((postedPrice p₁ 1).revenue m + (postedPrice p₂ 1).revenue m) / 2 := by
    simp only [DirectMechanism.revenue, K]
    rw [integral_div, integral_add (hint p₁) (hint p₂)]
  have h12 := h₁.2 _ h₂.1
  have h21 := h₂.2 _ h₁.1
  refine ⟨K, ⟨⟨fun θ hθ => ?_, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩, fun K' hK' => ?_⟩, ?_⟩
  · have e1 := h₁.1.1 θ hθ
    have e2 := h₂.1.1 θ hθ
    exact ⟨by simp only [K]; linarith [e1.1, e2.1], by simp only [K]; linarith [e1.2, e2.2]⟩
  · have e1 := h₁.1.2.1 θ hθ r hr
    have e2 := h₂.1.2.1 θ hθ r hr
    simp only [K, DirectMechanism.payoff] at e1 e2 ⊢
    linarith
  · have e1 := h₁.1.2.2 θ hθ
    have e2 := h₂.1.2.2 θ hθ
    simp only [K, DirectMechanism.payoff] at e1 e2 ⊢
    linarith
  · have := h₁.2 K' hK'
    rw [hrev]
    linarith
  · intro θ hl hr
    simp only [K, (postedPrice_of_gt (x := 1) hl).1, (postedPrice_of_gt (x := 1) hl).2,
      (postedPrice_of_lt (x := 1) hr).1, (postedPrice_of_lt (x := 1) hr).2]
    constructor <;> ring

/-- **Proposition 2.5, an instance** (Börgers, pp. 8 and 17): for types uniformly distributed on
`[0, 1]` the unique optimal price is `1/2`; posting it is an optimal mechanism and earns `1/4`. -/
theorem proposition_2_5_uniform :
    (postedPrice (1 / 2) 1).IsOptimal uniform01.measure (Set.Icc 0 1) ∧
      (postedPrice (1 / 2) 1).revenue uniform01.measure = 1 / 4 ∧
      ∀ K : DirectMechanism, K.IsOptimal uniform01.measure (Set.Icc 0 1) →
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 / 2 < θ → K.q θ = 1 ∧ K.t θ = 1 / 2) ∧
          (θ < 1 / 2 → K.q θ = 0 ∧ K.t θ = 0) := by
  have hF : ∀ x ∈ Set.Icc uniform01.lo uniform01.hi, uniform01.cdf x = x := fun x hx =>
    uniform01_cdf hx
  have hp : (1 / 2 : ℝ) ∈ Set.Icc uniform01.lo uniform01.hi := by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  have h0 : (0 : ℝ) ≤ uniform01.lo := le_rfl
  have hmax : ∀ p' ∈ Set.Icc uniform01.lo uniform01.hi, p' ≠ 1 / 2 →
      p' * (1 - uniform01.cdf p') < 1 / 2 * (1 - uniform01.cdf (1 / 2)) := fun p' hp' hne => by
    rw [hF p' hp', hF _ hp]
    have := pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 2
    rw [sq_abs] at this
    nlinarith
  refine ⟨?_, ?_, fun K hK θ hθ => ?_⟩
  · refine proposition_2_5 uniform01 h0 hp (fun p' hp' => ?_) (fun θ _ h => postedPrice_of_gt h)
      (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ _)
      (postedPrice_t _ 1 _)
    by_cases h : p' = 1 / 2
    · rw [h]
    · exact (hmax p' hp' h).le
  · rw [(claim_2_2_posted_price_revenue uniform01 hp 1).2.2, hF _ hp]
    norm_num
  · have h := proposition_2_5_unique_density uniform01 h0 hp hmax hK
    exact ⟨h.1 θ hθ, h.2.1 θ hθ⟩

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuity of expected revenue in the allocation

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (p. 16). The text says
that the seller's objective, the expected value of (2.15), is a continuous linear function of `q`
for the `L¹`-norm of Lebesgue measure on `[lo, hi]`.

* `claim_2_2_revenue_continuous`: it is continuous on the set `M` of increasing allocations with
  values in `[0, 1]`. This is what the argument in the book needs.
* `claim_2_2_revenue_bounded_density`: it is a bounded linear functional on all integrable functions
  if the density is bounded.
* `claim_2_2_revenue_continuous_printed_false`: it is not continuous on the space of all bounded
  functions in general. The density `1 / (2 √(1 - θ))` on `[0, 1]` is a counterexample.
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology MWG.MechanismDesign

/-- **Continuity of revenue on `M`** (Börgers, p. 16). If the allocations `Q n ∈ M` converge to
`q ∈ M` in the `L¹`-norm of Lebesgue measure on `[lo, hi]`, then expected revenue converges. The
density of types need not be bounded. -/
theorem claim_2_2_revenue_continuous (D : TypeDensity) (h0 : 0 ≤ D.lo) {Q : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hQ : ∀ n, Q n ∈ IncreasingRules D.lo D.hi) (hq : q ∈ IncreasingRules D.lo D.hi)
    (hlim : Tendsto (fun n => ∫ θ in Set.Icc D.lo D.hi, |Q n θ - q θ|) atTop (𝓝 0)) :
    Tendsto (fun n => ruleRevenue D.measure D.lo (Q n)) atTop
      (𝓝 (ruleRevenue D.measure D.lo q)) := by
  have hP := D.isProbabilityMeasure
  have hle := D.lo_lt_hi.le
  have hm := D.measure_compl_Icc
  set r : Measure ℝ := volume.restrict (Set.Icc D.lo D.hi) with hr
  have hrc : r (Set.Icc D.lo D.hi)ᶜ = 0 := by
    rw [hr, Measure.restrict_apply measurableSet_Icc.compl]; simp
  have hac : D.measure ≪ r := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    have h1 : D.measure (s ∩ Set.Icc D.lo D.hi) = 0 := by
      rw [hr, Measure.restrict_apply hs] at h
      exact (withDensity_absolutelyContinuous _ _) h
    refine measure_mono_null (t := (s ∩ Set.Icc D.lo D.hi) ∪ (Set.Icc D.lo D.hi)ᶜ) ?_
      (measure_union_null h1 hm)
    intro x hx
    by_cases hx' : x ∈ Set.Icc D.lo D.hi
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr hx'
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a further subsequence converges almost everywhere
  have hint : ∀ n, Integrable (fun θ => Q n θ - q θ) r := fun n =>
    (integrable_of_mem_increasingRules hrc (hQ n)).sub (integrable_of_mem_increasingRules hrc hq)
  have h1 : TendstoInMeasure r (fun n => Q (ns n)) atTop q := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h2 : ∀ n, eLpNorm (Q n - q) 1 r = ENNReal.ofReal (∫ θ, |Q n θ - q θ| ∂r) := fun n => by
      rw [eLpNorm_one_eq_lintegral_enorm]
      · exact (ofReal_integral_norm_eq_lintegral_enorm (hint n)).symm
      · exact (hint n).aestronglyMeasurable
    simp only [h2]
    have := (ENNReal.continuous_ofReal.tendsto _).comp (hlim.comp hns)
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨ms, -, hms⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  simp only [ruleRevenue_eq h0 hle hm (hQ _).1 (hQ _).2, ruleRevenue_eq h0 hle hm hq.1 hq.2]
  refine Tendsto.sub ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ => D.hi)
      (fun n => (integrable_rent h0 hle hm (hQ _).1 (hQ _).2).2.1.aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [mem_ae_iff.2 hm] with θ hθ
      have h3 := (hQ (ns (ms n))).2 θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0.trans hθ.1) h3.1)]
      exact (mul_le_of_le_one_right (h0.trans hθ.1) h3.2).trans hθ.2
    · filter_upwards [hac.ae_le hms] with θ hθ using hθ.const_mul θ
  · simp only [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    have hmeas : Measurable fun x => D.measure.real (Set.Ici x) :=
      Antitone.measurable fun _ _ hxy => measureReal_mono (Set.Ici_subset_Ici.2 hxy)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (integrable_of_mem_increasingRules hrc (hQ _)).aestronglyMeasurable.mul
        hmeas.aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [mem_ae_iff.2 hrc] with θ hθ
      have h3 := (hQ (ns (ms n))).2 θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.1 measureReal_nonneg)]
      exact (mul_le_of_le_one_left measureReal_nonneg h3.2).trans measureReal_le_one
    · filter_upwards [hms] with θ hθ using hθ.mul_const _

/-- If the density is at most `C`, expected revenue is a bounded linear functional for the `L¹`-norm
of Lebesgue measure, on all integrable functions (Börgers, p. 16):
`|E[θ f(θ) - ∫_{lo}^{θ} f]| ≤ (hi C + 1) ∫ |f|`. -/
theorem claim_2_2_revenue_bounded_density (D : TypeDensity) (h0 : 0 ≤ D.lo) {C : ℝ}
    (hC : ∀ θ ∈ Set.Icc D.lo D.hi, D.dens θ ≤ C) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc D.lo D.hi)) :
    |ruleRevenue D.measure D.lo f| ≤ (D.hi * C + 1) * ∫ θ in Set.Icc D.lo D.hi, |f θ| := by
  have hP := D.isProbabilityMeasure
  have hC0 : 0 ≤ C := (D.dens_nonneg _).trans (hC D.lo ⟨le_rfl, D.lo_lt_hi.le⟩)
  have hle : D.measure ≤ ENNReal.ofReal C • volume.restrict (Set.Icc D.lo D.hi) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [TypeDensity.measure, withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    calc ∫⁻ x in s, ((D.dens x).toNNReal : ENNReal)
        ≤ ∫⁻ x in s, (Set.Icc D.lo D.hi).indicator (fun _ => ENNReal.ofReal C) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Set.Icc D.lo D.hi
          · rw [Set.indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal (hC x hx)
          · simp [D.dens_eq_zero x hx]
      _ = ENNReal.ofReal C * volume (s ∩ Set.Icc D.lo D.hi) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
            Measure.restrict_apply measurableSet_Icc, Set.inter_comm]
  set I := ∫ θ in Set.Icc D.lo D.hi, |f θ| with hI
  have hfa : Integrable (fun θ => |f θ|) (volume.restrict (Set.Icc D.lo D.hi)) := hf.abs
  have hfs : Integrable (fun θ => |f θ|)
      (ENNReal.ofReal C • volume.restrict (Set.Icc D.lo D.hi)) :=
    hfa.smul_measure ENNReal.ofReal_ne_top
  have hfD : Integrable (fun θ => |f θ|) D.measure := hfs.mono_measure hle
  have h1 : ∫ θ, |f θ| ∂D.measure ≤ C * I := by
    have := integral_mono_measure hle (Eventually.of_forall fun θ => abs_nonneg (f θ)) hfs
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hC0, smul_eq_mul] at this
  have h2 : |ruleRevenue D.measure D.lo f| ≤ ∫ θ, (D.hi * |f θ| + I) ∂D.measure := by
    rw [ruleRevenue, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hfD.const_mul _).add (integrable_const _)) ?_
    filter_upwards [mem_ae_iff.2 D.measure_compl_Icc] with θ hθ
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (h0.trans hθ.1)]
      exact mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
    · refine (intervalIntegral.abs_integral_le_integral_abs hθ.1).trans ?_
      rw [intervalIntegral.integral_of_le hθ.1]
      exact setIntegral_mono_set hfa (Eventually.of_forall fun x => abs_nonneg (f x))
        (Eventually.of_forall fun x hx => ⟨hx.1.le, hx.2.trans hθ.2⟩)
  have h3 : ∫ θ, (D.hi * |f θ| + I) ∂D.measure = D.hi * ∫ θ, |f θ| ∂D.measure + I := by
    rw [integral_add (hfD.const_mul _) (integrable_const _), integral_const_mul]
    simp
  have h4 := mul_le_mul_of_nonneg_left h1 (h0.trans D.lo_lt_hi.le)
  rw [h3] at h2
  linarith

/-- The unbounded density `1 / (2 √(1 - θ))` on `[0, 1)`. -/
noncomputable def spikeDens (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then (if x = 1 then 1 else (1 - x) ^ (-1 / 2 : ℝ) / 2) else 0

theorem integral_spikeDens {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..p, spikeDens x = 1 - √(1 - p) := by
  have h1 : ∫ x in (0 : ℝ)..p, spikeDens x = ∫ x in (0 : ℝ)..p, (1 - x) ^ (-1 / 2 : ℝ) / 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h2] with x hx hx'
    rw [Set.uIoc_of_le hp.1] at hx'
    have h3 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'.1.le, hx'.2.trans hp.2⟩
    simp only [spikeDens, h3, hx, ↓reduceIte]
  rw [h1, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-1 / 2 : ℝ)) 1,
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, sub_zero, Real.one_rpow]
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  ring

/-- The distribution with density `1 / (2 √(1 - θ))` on `[0, 1]`: `F(θ) = 1 - √(1 - θ)`. -/
noncomputable def spikeDensity : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := spikeDens
  measurable_dens := by
    refine Measurable.ite measurableSet_Icc (Measurable.ite (measurableSet_singleton 1)
      measurable_const ?_) measurable_const
    fun_prop
  dens_pos := fun x hx => by
    simp only [spikeDens, hx, ↓reduceIte]
    split_ifs with h
    · exact zero_lt_one
    · have : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 h)
      positivity
  dens_eq_zero := fun x hx => by simp only [spikeDens, hx, ↓reduceIte]
  integral_dens := by rw [integral_spikeDens ⟨zero_le_one, le_rfl⟩]; simp

/-- **The continuity claim of p. 16 fails on the space of all bounded functions** (Börgers, p. 16).
For the density `1 / (2 √(1 - θ))` on `[0, 1]` there are bounded functions `g n` that converge to
`0` in the `L¹`-norm of Lebesgue measure while the seller's objective, the expected value of (2.15),
converges to `1`; its value at the function `0` is `0`. On the set `M` the objective is
continuous (`claim_2_2_revenue_continuous`), which suffices for Proposition 2.5. -/
theorem claim_2_2_revenue_continuous_printed_false : ∃ g : ℕ → ℝ → ℝ,
    (∀ n, ∃ B, ∀ θ, |g n θ| ≤ B) ∧
      Tendsto (fun n => ∫ θ in Set.Icc (0 : ℝ) 1, |g n θ|) atTop (𝓝 0) ∧
      Tendsto (fun n => ruleRevenue spikeDensity.measure 0 (g n)) atTop (𝓝 1) ∧
      ruleRevenue spikeDensity.measure 0 (fun _ => 0) = 0 := by
  have hP := spikeDensity.isProbabilityMeasure
  -- `n + 1` times the posted price `1 - 1 / (n + 1)²`
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n ∧ a n ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact (div_le_one (by positivity)).2 (by linarith)
  have hlim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 1 - a n ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨by nlinarith [ha n], by nlinarith [ha n]⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun n θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ, fun n => ⟨(a n)⁻¹, fun θ => ?_⟩,
    ?_, ?_, by simp [ruleRevenue]⟩
  · have h1 := postedPrice_mem (p := 1 - a n ^ 2) hx1 θ
    have h2 := inv_pos.2 (ha n).1
    rw [abs_of_nonneg (mul_nonneg h2.le h1.1)]
    exact mul_le_of_le_one_right h2.le h1.2
  · have h1 : ∀ n, ∫ θ in Set.Icc (0 : ℝ) 1,
        |(a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ| = a n := by
      intro n
      have h2 := inv_pos.2 (ha n).1
      have e : ∀ θ, |(a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ| =
          (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ := fun θ =>
        abs_of_nonneg (mul_nonneg h2.le (postedPrice_mem hx1 θ).1)
      simp only [e]
      rw [integral_const_mul, (postedPrice_revenue _ _ _).1, measureReal_def, measureReal_def,
        Measure.restrict_apply measurableSet_Ioi,
        Measure.restrict_apply (measurableSet_singleton _)]
      have h3 : Set.Ioi (1 - a n ^ 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 - a n ^ 2) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hp n).1.trans h.1.le, h.2⟩⟩
      have h4 : volume ({1 - a n ^ 2} ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null Set.inter_subset_left Real.volume_singleton
      rw [h3, h4, Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith [ha n])]
      have := (ha n).1.ne'
      simp only [ENNReal.toReal_zero, mul_zero, add_zero]
      field_simp
      ring
    simp only [h1]
    exact hlim
  · have h1 : ∀ n, ruleRevenue spikeDensity.measure 0
        (fun θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ) = 1 - a n ^ 2 := by
      intro n
      have h2 : ruleRevenue spikeDensity.measure 0
          (fun θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ) =
          (a n)⁻¹ * ruleRevenue spikeDensity.measure 0 (postedPrice (1 - a n ^ 2) 1).q := by
        simp only [ruleRevenue]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        simp only [intervalIntegral.integral_const_mul]
        ring
      have h3 : spikeDensity.cdf (1 - a n ^ 2) = 1 - a n := by
        change ∫ x in (0 : ℝ)..(1 - a n ^ 2), spikeDens x = _
        rw [integral_spikeDens (hp n), sub_sub_cancel, Real.sqrt_sq (ha n).1.le]
      have h4 : ruleRevenue spikeDensity.measure 0 (postedPrice (1 - a n ^ 2) 1).q =
          (postedPrice (1 - a n ^ 2) 1).revenue spikeDensity.measure :=
        ruleRevenue_postedPrice (hi := 1) spikeDensity.measure_compl_Icc (hp n) hx1
      rw [h2, h4,
        (claim_2_2_posted_price_revenue spikeDensity (hp n) 1).2.2, h3]
      have := (ha n).1.ne'
      field_simp
      ring
    simp only [h1]
    simpa using (hlim.pow 2).const_sub 1

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems (a), (b) and (c) of Chapter 2

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.6 (p. 30).

* **Problem (a)**: the seller posts the price `1/2`; if the buyer declines, a price is drawn from
  the uniform distribution on `[lo, hi]` and offered. `twoStage` is this game as a
  `DynamicProcedure`; `problem_2_a_optimal` gives the buyer's optimal strategy, and `problem_2_a`
  the equivalent direct mechanism. Type `θ` accepts the first price iff
  `(θ - lo)² / (2 (hi - lo)) ≤ θ - 1/2`; by `problem_2_a_cutoff` this means
  `θ ≥ hi - √((hi - lo)(hi + lo - 1))` if `lo + hi ≥ 1`, and never happens if `lo + hi < 1`.
* **Problem (b)**: with the two types `1` and `2` revenue equivalence fails (`problem_2_b`).
* **Problem (c)**: Proposition 2.5 remains true for discrete distributions, and for every law of
  types concentrated on any set of types in `[lo, hi]`, although the mechanism only has to satisfy
  the constraints of the types in that set (`problem_2_c`). For finitely many types an optimal price
  is one of the types (`problem_2_c_finite`). Two changes are needed: indifferent types must buy,
  and `1 - F(p)` must be replaced by the probability of a value of at least `p`; with `1 - F(p)` an
  optimal price need not exist (`problem_2_c_printed_price_fails`).
-/

namespace Borgers.Screening

open MeasureTheory Filter MWG.MechanismDesign

/-! ### Problem (a) -/

variable {lo hi : ℝ}

/-- **Problem 2(a)** (Börgers, p. 30): the two-stage mechanism. The signal at each stage is the
price offered: `1/2` at the first stage, and a price drawn from the uniform distribution on
`[lo, hi]` at the second. The action says whether the buyer accepts; if he accepts the first price,
the second stage is irrelevant. -/
noncomputable def twoStage (h : lo < hi) : DynamicProcedure ℝ ℝ Bool where
  P := (uniformDensity lo hi h).measure
  prob := (uniformDensity lo hi h).isProbabilityMeasure
  horizon := 2
  signal
    | [], _ => 1 / 2
    | _ :: _, w => w
  outcome
    | (p₁, true) :: _, _ => Lottery.sure true p₁
    | [(_, false), (p₂, true)], _ => Lottery.sure true p₂
    | _, _ => Lottery.sure false 0

/-- Buying at the first stage: the utility `θ - 1/2` is at least the expected utility
`(θ - lo)² / (2 (hi - lo))` from waiting for the random price. -/
def BuysFirst (lo hi θ : ℝ) : Prop := (θ - lo) ^ 2 / (2 * (hi - lo)) ≤ θ - 1 / 2

/-- **Problem 2(a)**, the first-stage decision in closed form (Börgers, p. 30). For types in
`[lo, hi]`: if `lo + hi ≥ 1`, the types that buy at the price `1/2` are those above the cutoff
`hi - √((hi - lo)(hi + lo - 1))`. If `lo + hi < 1`, no type does. -/
theorem problem_2_a_cutoff (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (1 ≤ lo + hi → (BuysFirst lo hi θ ↔ hi - √((hi - lo) * (hi + lo - 1)) ≤ θ)) ∧
      (lo + hi < 1 → ¬BuysFirst lo hi θ) := by
  have hL : 0 < 2 * (hi - lo) := by linarith
  have key : BuysFirst lo hi θ ↔ (hi - θ) ^ 2 ≤ (hi - lo) * (hi + lo - 1) := by
    rw [BuysFirst, div_le_iff₀ hL]
    constructor <;> intro h' <;> nlinarith
  have hy : 0 ≤ hi - θ := by linarith [hθ.2]
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · have h4 := mul_nonneg (sub_nonneg.2 h.le) (by linarith : (0 : ℝ) ≤ hi + lo - 1)
    have h5 : (hi - θ) ^ 2 ≤ (hi - lo) * (hi + lo - 1) ↔ hi - θ ≤ √((hi - lo) * (hi + lo - 1)) :=
      ⟨fun h' => Real.le_sqrt_of_sq_le h', fun h' => by
        rw [← Real.sq_sqrt h4]
        exact pow_le_pow_left₀ hy h' 2⟩
    rw [key, h5]
    constructor <;> intro h' <;> linarith
  · have h3 := key.1 h2
    have h4 : (hi - lo) * (hi + lo - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith [sq_nonneg (hi - θ)]

/-- Integrals over the prices not above `θ` under the uniform distribution. -/
theorem uniform_integral_below (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) (g : ℝ → ℝ) :
    ∫ w, (if w ≤ θ then g w else 0) ∂(uniformDensity lo hi h).measure =
      (hi - lo)⁻¹ * ∫ x in lo..θ, g x := by
  have e : ∀ x ∈ Set.Ioc lo hi, (if x ≤ θ then g x else 0) * (uniformDensity lo hi h).dens x =
      (Set.Iic θ).indicator (fun x => (hi - lo)⁻¹ * g x) x := by
    intro x hx
    have h1 : (uniformDensity lo hi h).dens x = (hi - lo)⁻¹ := by
      change (Set.Icc lo hi).indicator (fun _ => (hi - lo)⁻¹) x = _
      exact Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx) _
    rw [h1]
    by_cases h2 : x ≤ θ
    · simp [h2, mul_comm]
    · simp [h2]
  rw [TypeDensity.integral_eq]
  change ∫ x in lo..hi, _ = _
  rw [intervalIntegral.integral_of_le h.le, setIntegral_congr_fun measurableSet_Ioc e,
    setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hθ.2,
    integral_const_mul, intervalIntegral.integral_of_le hθ.1]

/-- The outcome of a strategy in the two-stage mechanism. -/
theorem twoStage_reached (h : lo < hi) (s : List (ℝ × Bool) → ℝ → Bool) (w : ℝ) :
    (twoStage h).reached s w = if s [] (1 / 2) = true then Lottery.sure true (1 / 2) else
      if s [(1 / 2, false)] w = true then Lottery.sure true w else Lottery.sure false 0 := by
  have e : (twoStage h).reached s w = (twoStage h).outcome
      [(1 / 2, s [] (1 / 2)), (w, s [(1 / 2, s [] (1 / 2))] w)] w := rfl
  rw [e]
  cases h1 : s [] (1 / 2)
  · cases h2 : s [(1 / 2, false)] w <;> simp [twoStage]
  · simp [twoStage]

open Classical in
/-- The buyer's strategy: at the first stage accept iff `BuysFirst`, later accept iff the price
does not exceed the value. -/
noncomputable def twoStageRule (lo hi θ : ℝ) : List (ℝ × Bool) → ℝ → Bool
  | [], _ => decide (BuysFirst lo hi θ)
  | _ :: _, p => decide (p ≤ θ)

open Classical in
theorem twoStageRule_reached (h : lo < hi) (θ w : ℝ) :
    ((twoStage h).reached (twoStageRule lo hi θ) w).win =
        (if BuysFirst lo hi θ then 1 else if w ≤ θ then 1 else 0) ∧
      ((twoStage h).reached (twoStageRule lo hi θ) w).pay =
        (if BuysFirst lo hi θ then 1 / 2 else if w ≤ θ then w else 0) := by
  rw [twoStage_reached]
  by_cases h1 : BuysFirst lo hi θ <;> by_cases h2 : w ≤ θ <;>
    simp [twoStageRule, h1, h2, Lottery.sure_win, Lottery.sure_pay]

theorem integrable_below (h : lo < hi) (θ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun w => if w ≤ θ then g w else 0) (uniformDensity lo hi h).measure := by
  have := (uniformDensity lo hi h).isProbabilityMeasure
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (C := max B 0) (Measurable.aestronglyMeasurable
    (Measurable.ite measurableSet_Iic hg.measurable measurable_const)) ?_
  filter_upwards [mem_ae_iff.2 (uniformDensity lo hi h).measure_compl_Icc] with x hx
  split_ifs
  · exact (hB x hx).trans (le_max_left _ _)
  · simp

/-- The strategy of type `θ`, for which expected utility exists. -/
noncomputable def twoStageStrategy (h : lo < hi) (θ : ℝ) : (twoStage h).Strategy :=
  ⟨twoStageRule lo hi θ, by
    have := (uniformDensity lo hi h).isProbabilityMeasure
    simp only [(twoStageRule_reached h θ _).1, (twoStageRule_reached h θ _).2]
    change AEStronglyMeasurable _ (uniformDensity lo hi h).measure ∧
      Integrable _ (uniformDensity lo hi h).measure
    by_cases h1 : BuysFirst lo hi θ
    · simp only [h1, ↓reduceIte]
      exact ⟨aestronglyMeasurable_const, integrable_const _⟩
    · simp only [h1, ↓reduceIte]
      exact ⟨(integrable_below h θ continuous_const).aestronglyMeasurable,
        integrable_below h θ continuous_id⟩⟩

open Classical in
/-- **Problem 2(a)** (Börgers, p. 30): the equivalent direct mechanism. Types that accept the price
`1/2` get the good and pay `1/2`. Every other type `θ` gets the good with probability
`(θ - lo)/(hi - lo)` and pays `(θ² - lo²)/(2 (hi - lo))` in expectation. -/
noncomputable def twoStageDirect (lo hi : ℝ) : DirectMechanism where
  q θ := if BuysFirst lo hi θ then 1 else (θ - lo) / (hi - lo)
  t θ := if BuysFirst lo hi θ then 1 / 2 else (θ ^ 2 - lo ^ 2) / (2 * (hi - lo))

/-- The probability of getting the good and the expected payment under the buyer's strategy. -/
theorem twoStage_win_pay (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (twoStage h).toProcedure.win (twoStageStrategy h θ) = (twoStageDirect lo hi).q θ ∧
      (twoStage h).toProcedure.pay (twoStageStrategy h θ) = (twoStageDirect lo hi).t θ := by
  classical
  have hP := (uniformDensity lo hi h).isProbabilityMeasure
  have hL : hi - lo ≠ 0 := by linarith
  have e1 : (twoStage h).toProcedure.win (twoStageStrategy h θ) =
      ∫ w, (if BuysFirst lo hi θ then (1 : ℝ) else if w ≤ θ then 1 else 0)
        ∂(uniformDensity lo hi h).measure :=
    integral_congr_ae (Eventually.of_forall fun w => (twoStageRule_reached h θ w).1)
  have e2 : (twoStage h).toProcedure.pay (twoStageStrategy h θ) =
      ∫ w, (if BuysFirst lo hi θ then (1 / 2 : ℝ) else if w ≤ θ then w else 0)
        ∂(uniformDensity lo hi h).measure :=
    integral_congr_ae (Eventually.of_forall fun w => (twoStageRule_reached h θ w).2)
  rw [e1, e2]
  by_cases h1 : BuysFirst lo hi θ
  · simp [h1, twoStageDirect]
  · simp only [h1, ↓reduceIte, twoStageDirect]
    rw [uniform_integral_below h hθ fun _ => 1, uniform_integral_below h hθ fun w => w]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
    constructor <;> field_simp

/-- The utility of type `θ` in the two-stage mechanism is the larger of `θ - 1/2` and
`(θ - lo)²/(2 (hi - lo))`. -/
theorem twoStageDirect_payoff (h : lo < hi) (θ : ℝ) :
    (twoStageDirect lo hi).payoff θ = max (θ - 1 / 2) ((θ - lo) ^ 2 / (2 * (hi - lo))) := by
  have hL : hi - lo ≠ 0 := by linarith
  by_cases h1 : BuysFirst lo hi θ
  · rw [max_eq_left h1]
    simp [DirectMechanism.payoff, twoStageDirect, h1]
  · rw [max_eq_right (le_of_lt (not_le.1 h1))]
    simp only [DirectMechanism.payoff, twoStageDirect, h1, ↓reduceIte]
    field_simp
    ring

/-- **Problem 2(a)**, the buyer's optimal strategy (Börgers, p. 30). For every type in `[lo, hi]` it
is optimal, among all strategies for which expected utility exists, to accept the price `1/2` iff
`θ - 1/2 ≥ (θ - lo)²/(2 (hi - lo))`, and to accept the random price iff it is at most `θ`. -/
theorem problem_2_a_optimal (h : lo < hi) {θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    (twoStage h).toProcedure.IsBest θ (twoStageStrategy h θ) := by
  intro s
  have hP := (uniformDensity lo hi h).isProbabilityMeasure
  have hL : hi - lo ≠ 0 := by linarith
  have hR : (twoStage h).toProcedure.payoff θ (twoStageStrategy h θ) =
      max (θ - 1 / 2) ((θ - lo) ^ 2 / (2 * (hi - lo))) := by
    rw [SellingProcedure.payoff, (twoStage_win_pay h hθ).1, (twoStage_win_pay h hθ).2]
    exact twoStageDirect_payoff h θ
  rw [hR]
  have hw := s.2.1
  have hp := s.2.2
  have e : (twoStage h).toProcedure.payoff θ s =
      θ * ∫ w, ((twoStage h).reached s.1 w).win ∂(uniformDensity lo hi h).measure -
        ∫ w, ((twoStage h).reached s.1 w).pay ∂(uniformDensity lo hi h).measure := rfl
  rw [e]
  simp only [twoStage_reached] at hw hp ⊢
  change AEStronglyMeasurable _ (uniformDensity lo hi h).measure at hw
  change Integrable _ (uniformDensity lo hi h).measure at hp
  by_cases h1 : s.1 [] (1 / 2) = true
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [h1, ↓reduceIte, Lottery.sure_win, Lottery.sure_pay, integral_const]
    simp
  · refine le_trans ?_ (le_max_right _ _)
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw hp ⊢
    have hw' : Integrable (fun w => (if s.1 [(1 / 2, false)] w = true then Lottery.sure true w
        else Lottery.sure false 0).win) (uniformDensity lo hi h).measure := by
      refine Integrable.of_bound hw 1 (Eventually.of_forall fun w => ?_)
      have := (if s.1 [(1 / 2, false)] w = true then Lottery.sure true w
        else Lottery.sure false 0).win_mem
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
    rw [← integral_const_mul, ← integral_sub (hw'.const_mul θ) hp]
    have h2 : ∫ w, (if w ≤ θ then θ - w else 0) ∂(uniformDensity lo hi h).measure =
        (θ - lo) ^ 2 / (2 * (hi - lo)) := by
      have h3 : ∫ x in lo..θ, (θ - x) = (θ - lo) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
          smul_eq_mul]
        ring
      rw [uniform_integral_below h hθ fun w => θ - w, h3]
      field_simp
    rw [← h2]
    refine integral_mono ((hw'.const_mul θ).sub hp)
      (integrable_below h θ (continuous_const.sub continuous_id)) fun w => ?_
    by_cases h3 : s.1 [(1 / 2, false)] w = true <;> by_cases h4 : w ≤ θ <;>
      simp only [h3, h4, Bool.false_eq_true, ↓reduceIte, Lottery.sure_win, Lottery.sure_pay] <;>
      linarith

/-- **Problem 2(a)** (Börgers, p. 30). In the direct mechanism `twoStageDirect` every type gets the
good with the same probability and makes the same expected payment as under his optimal strategy in
the two-stage mechanism; it is incentive compatible, so telling the truth is optimal, and it is
individually rational. -/
theorem problem_2_a (h : lo < hi) :
    (∀ θ ∈ Set.Icc lo hi, (twoStage h).toProcedure.IsBest θ (twoStageStrategy h θ) ∧
      (twoStageDirect lo hi).q θ = (twoStage h).toProcedure.win (twoStageStrategy h θ) ∧
      (twoStageDirect lo hi).t θ = (twoStage h).toProcedure.pay (twoStageStrategy h θ)) ∧
      (twoStageDirect lo hi).IsFeasible (Set.Icc lo hi) := by
  refine ⟨fun θ hθ => ⟨problem_2_a_optimal h hθ, (twoStage_win_pay h hθ).1.symm,
    (twoStage_win_pay h hθ).2.symm⟩, fun θ hθ => ?_, fun θ hθ r hr => ?_, fun θ _ => ?_⟩
  · rw [← (twoStage_win_pay h hθ).1]
    exact (twoStage h).toProcedure.win_mem _
  · have := problem_2_a_optimal h hθ (twoStageStrategy h r)
    unfold SellingProcedure.payoff at this
    rwa [(twoStage_win_pay h hθ).1, (twoStage_win_pay h hθ).2, (twoStage_win_pay h hr).1,
      (twoStage_win_pay h hr).2] at this
  · rw [twoStageDirect_payoff h]
    exact le_max_of_le_right (div_nonneg (sq_nonneg _) (by linarith))

/-- **Problem 2(a)** for types in `[0, 1]` (Börgers, p. 30): no type below `1` buys at the first
stage, type `1` is indifferent, and the equivalent direct mechanism has `q(θ) = θ` and
`t(θ) = θ²/2` for `θ < 1`. -/
theorem problem_2_a_unit {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ¬BuysFirst 0 1 θ ∧ BuysFirst 0 1 1 ∧ (twoStageDirect 0 1).q θ = θ ∧
      (twoStageDirect 0 1).t θ = θ ^ 2 / 2 := by
  have h1 : ¬BuysFirst 0 1 θ := by
    unfold BuysFirst
    nlinarith [mul_pos (sub_pos.2 hθ.2) (sub_pos.2 hθ.2)]
  refine ⟨h1, by unfold BuysFirst; norm_num, ?_, ?_⟩ <;> simp [twoStageDirect, h1]

/-! ### Problem (b) -/

/-- The law of a type that is `1` or `2` with equal probability. -/
noncomputable def twoTypes : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2

theorem twoTypes_isProbabilityMeasure : IsProbabilityMeasure twoTypes := by
  refine ⟨?_⟩
  simp [twoTypes, ENNReal.inv_two_add_inv_two]

theorem twoTypes_compl : twoTypes ({1, 2} : Set ℝ)ᶜ = 0 := by
  have hs : MeasurableSet ({1, 2} : Set ℝ)ᶜ := (Set.toFinite _).measurableSet.compl
  simp [twoTypes, Measure.dirac_apply' _ hs]

theorem integral_twoTypes (f : ℝ → ℝ) : ∫ x, f x ∂twoTypes = (f 1 + f 2) / 2 := by
  have h : ∀ a : ℝ, Integrable f ((1 / 2 : ENNReal) • Measure.dirac a) := fun a =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoTypes, integral_add_measure (h 1) (h 2), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-- The mechanisms of Problem 2(b): type `2` gets the good and pays `c`, type `1` gets nothing and
pays nothing. -/
noncomputable def highOnly (c : ℝ) : DirectMechanism where
  q θ := if θ = 2 then 1 else 0
  t θ := if θ = 2 then c else 0

/-- **Problem 2(b)** (Börgers, p. 30). Let the buyer have the two possible types `1` and `2`. For
every `c ∈ [1, 2]` the mechanism `highOnly c` is incentive compatible and individually rational. All
these mechanisms have the same `q`, the same payment and the same utility of the lowest type,
but the payment `c` of type `2` and the expected revenue `c/2` differ. So the conclusions of
Lemmas 2.3 and 2.4 fail with two types. -/
theorem problem_2_b : (∀ c ∈ Set.Icc (1 : ℝ) 2, (highOnly c).IsFeasible {1, 2}) ∧
    (∀ c, (highOnly c).q = (highOnly 1).q ∧ (highOnly c).t 1 = 0 ∧ (highOnly c).payoff 1 = 0 ∧
      (highOnly c).t 2 = c ∧ (highOnly c).revenue twoTypes = c / 2) ∧
    (highOnly 1).revenue twoTypes ≠ (highOnly 2).revenue twoTypes := by
  have hrev : ∀ c, (highOnly c).revenue twoTypes = c / 2 := fun c => by
    rw [DirectMechanism.revenue, integral_twoTypes]
    norm_num [highOnly]
  refine ⟨fun c hc => ⟨?_, ?_, ?_⟩, fun c => ⟨rfl, by simp [highOnly],
    by simp [highOnly, DirectMechanism.payoff], by simp [highOnly], hrev c⟩, ?_⟩
  · rintro θ (rfl | rfl) <;> simp [highOnly]
  · rintro θ (rfl | rfl) r (rfl | rfl) <;> norm_num [highOnly, DirectMechanism.payoff] <;>
      linarith [hc.1, hc.2]
  · rintro θ (rfl | rfl) <;> norm_num [highOnly, DirectMechanism.payoff]
    exact hc.2
  · rw [hrev, hrev]
    norm_num

/-! ### Problem (c) -/

/-- **Problem 2(c)** (Börgers, p. 30): yes. Let the type have any law `m` concentrated on a set `T`
of types in `[lo, hi]`, `0 ≤ lo`; `T` may be finite or countable. Some price `p` maximises the
revenue `p · m [p, ∞)`, and every such price, with indifferent types buying, is optimal among all
direct mechanisms that satisfy incentive compatibility and individual rationality for the types in
`T` only. -/
theorem problem_2_c {m : Measure ℝ} [IsProbabilityMeasure m] {T : Set ℝ} (h0 : 0 ≤ lo)
    (hle : lo ≤ hi) (hT : T ⊆ Set.Icc lo hi) (hm : m Tᶜ = 0) :
    (∃ p ∈ Set.Icc lo hi, ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) ∧
    ∀ p : ℝ, (∀ p' ∈ Set.Icc lo hi, p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) →
      (postedPrice p 1).IsOptimal m T := by
  refine ⟨exists_optimal_price m h0 hle, fun p hmax =>
    ⟨postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _, fun K hK => ?_⟩⟩
  obtain ⟨K', hag, h1, h2, h3⟩ :=
    hK.2.1.exists_extension hK.2.2 hK.1 hT (Set.Icc lo hi)
  rw [DirectMechanism.revenue_congr hm fun θ hθ => (hag θ hθ).2.symm]
  exact (proposition_2_5_general h0 hle (measure_mono_null (Set.compl_subset_compl.2 hT) hm)
    hmax).2 K' ⟨h1, h2, h3⟩

/-- **Problem 2(c)** for finitely many types (Börgers, p. 30): one of the types is an optimal
price. -/
theorem problem_2_c_finite {m : Measure ℝ} [IsProbabilityMeasure m] {T : Finset ℝ}
    (hne : T.Nonempty) (h0 : ∀ θ ∈ T, 0 ≤ θ) (hm : m (T : Set ℝ)ᶜ = 0) :
    ∃ p ∈ T, (postedPrice p 1).IsOptimal m T := by
  obtain ⟨p, hp, hmax⟩ := T.exists_max_image (fun p => p * m.real (Set.Ici p)) hne
  have hT : (T : Set ℝ) ⊆ Set.Icc (T.min' hne) (T.max' hne) := fun θ hθ =>
    ⟨T.min'_le θ hθ, T.le_max' θ hθ⟩
  refine ⟨p, hp, (problem_2_c (h0 _ (T.min'_mem hne)) (T.min'_le_max' hne) hT hm).2 p
    fun p' hp' => ?_⟩
  -- raise the price to the next type
  have hS : (T.filter fun θ => p' ≤ θ).Nonempty :=
    ⟨T.max' hne, Finset.mem_filter.2 ⟨T.max'_mem hne, hp'.2⟩⟩
  set r := (T.filter fun θ => p' ≤ θ).min' hS with hr
  have hrm := Finset.mem_filter.1 ((T.filter fun θ => p' ≤ θ).min'_mem hS)
  have h1 : m.real (Set.Ici p') ≤ m.real (Set.Ici r) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [mem_ae_iff.2 hm] with θ hθ hθ'
    exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hθ, hθ'⟩)
  have h2 : 0 ≤ r := h0 r hrm.1
  calc p' * m.real (Set.Ici p') ≤ r * m.real (Set.Ici p') :=
        mul_le_mul_of_nonneg_right hrm.2 measureReal_nonneg
    _ ≤ r * m.real (Set.Ici r) := mul_le_mul_of_nonneg_left h1 h2
    _ ≤ p * m.real (Set.Ici p) := hmax r hrm.1

theorem twoTypes_real_Iic (p : ℝ) : twoTypes.real (Set.Iic p) =
    ((if 1 ≤ p then 1 else 0) + (if 2 ≤ p then 1 else 0)) / 2 := by
  have := integral_twoTypes ((Set.Iic p).indicator fun _ => 1)
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at this
  rw [this]
  simp [Set.indicator]

/-- **Problem 2(c)**, why the formula of Proposition 2.5 has to change (Börgers, pp. 17 and 30). If
the type is `1` or `2` with equal probability and `F` is its distribution function, no price in
`[1, 2]` maximises `p (1 - F(p))`: prices just below `2` earn almost `1`, but `1 - F(2) = 0`. So
the argmax in the printed proposition is empty, although the posted prices `1` and `2`, accepted by
indifferent types, are optimal. -/
theorem problem_2_c_printed_price_fails :
    (¬∃ p ∈ Set.Icc (1 : ℝ) 2, ∀ p' ∈ Set.Icc (1 : ℝ) 2,
      p' * (1 - twoTypes.real (Set.Iic p')) ≤ p * (1 - twoTypes.real (Set.Iic p))) ∧
    (postedPrice 1 1).IsOptimal twoTypes {1, 2} ∧ (postedPrice 2 1).IsOptimal twoTypes {1, 2} := by
  have hP := twoTypes_isProbabilityMeasure
  have hrev : ∀ p, (postedPrice p 1).revenue twoTypes =
      p * ((if p ≤ 1 then 1 else 0) + (if p ≤ 2 then 1 else 0)) / 2 := fun p => by
    rw [postedPrice_one_revenue]
    have := integral_twoTypes ((Set.Ici p).indicator fun _ => 1)
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at this
    rw [this]
    simp [Set.indicator, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    rw [twoTypes_real_Iic] at h
    rcases hp.2.lt_or_eq with h2 | h2
    · have h3 := h ((p + 2) / 2) ⟨by linarith [hp.1], by linarith⟩
      rw [twoTypes_real_Iic] at h3
      have a1 : (1 : ℝ) ≤ (p + 2) / 2 := by linarith [hp.1]
      have a2 : ¬(2 : ℝ) ≤ (p + 2) / 2 := by linarith
      simp only [a1, a2, hp.1, not_le.2 h2, ↓reduceIte] at h3
      linarith
    · have h3 := h 1 ⟨le_rfl, by norm_num⟩
      rw [twoTypes_real_Iic, h2] at h3
      norm_num at h3
  · have hT : ({1, 2} : Set ℝ) ⊆ Set.Icc 1 2 := by rintro θ (rfl | rfl) <;> norm_num
    have key := (problem_2_c (m := twoTypes) zero_le_one one_le_two hT twoTypes_compl).2
    have hbound : ∀ p' ∈ Set.Icc (1 : ℝ) 2, p' * twoTypes.real (Set.Ici p') ≤ 1 := fun p' hp' => by
      rw [← postedPrice_one_revenue, hrev]
      rcases hp'.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · simp only [not_le.2 h, hp'.2, ↓reduceIte]
        linarith [hp'.2]
    constructor
    · refine key 1 fun p' hp' => (hbound p' hp').trans (le_of_eq ?_)
      rw [← postedPrice_one_revenue, hrev]; norm_num
    · refine key 2 fun p' hp' => (hbound p' hp').trans (le_of_eq ?_)
      rw [← postedPrice_one_revenue, hrev]; norm_num

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing: direct mechanisms

Börgers, Section 2.3, pp. 18-20 and Problem (e), p. 30. A monopolist sells a divisible good to one
buyer with utility `θ ν(q) - t`. This module has the assumptions on `ν`, the direct mechanisms
of Definition 2.5, incentive compatibility and individual rationality, the revelation principle for
this model, and the characterisations (2.18) and (2.19), which the book states without proof.

The set of types is an interval `S` with least element `lo`. The book has `S = [lo, hi]`;
Problem (d) needs `S = [0, ∞)`, so both are covered.

Example 2.1 and Problem (d) use utilities whose slope at zero is infinite, which the book's
assumption of differentiability at every `q ≥ 0` excludes. `NonlinearUtility` is the weaker
bundle that covers them; `NonlinearSmoothUtility` is the bundle as printed and implies it.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The properties of the utility function `ν` used in Section 2.3: `ν(0) = 0`, and `ν` is
continuous, strictly increasing and strictly concave on `[0, ∞)`, and differentiable at every
positive quantity. The slope at zero may be infinite. -/
structure NonlinearUtility (ν : ℝ → ℝ) : Prop where
  zero : ν 0 = 0
  cont : ContinuousOn ν (Set.Ici 0)
  strictMono : StrictMonoOn ν (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) ν
  diff : ∀ q, 0 < q → DifferentiableAt ℝ ν q

/-- The assumptions on `ν` as printed on p. 18: `ν(0) = 0`, and `ν` is twice differentiable on
`[0, ∞)` (one-sided at zero) with first derivative `ν₁ > 0` and second derivative `ν₂ < 0`. -/
structure NonlinearSmoothUtility (ν ν₁ ν₂ : ℝ → ℝ) : Prop where
  zero : ν 0 = 0
  deriv₁ : ∀ q, 0 ≤ q → HasDerivWithinAt ν (ν₁ q) (Set.Ici 0) q
  deriv₂ : ∀ q, 0 ≤ q → HasDerivWithinAt ν₁ (ν₂ q) (Set.Ici 0) q
  pos : ∀ q, 0 ≤ q → 0 < ν₁ q
  neg : ∀ q, 0 ≤ q → ν₂ q < 0

/-- At a positive quantity the one-sided derivative is the derivative. -/
theorem NonlinearSmoothUtility.hasDerivAt {ν ν₁ ν₂ : ℝ → ℝ} (h : NonlinearSmoothUtility ν ν₁ ν₂)
    {q : ℝ} (hq : 0 < q) : HasDerivAt ν (ν₁ q) q :=
  (h.deriv₁ q hq.le).hasDerivAt (Ici_mem_nhds hq)

/-- The marginal utility `ν₁` is continuous on `[0, ∞)`. -/
theorem NonlinearSmoothUtility.continuousOn₁ {ν ν₁ ν₂ : ℝ → ℝ}
    (h : NonlinearSmoothUtility ν ν₁ ν₂) : ContinuousOn ν₁ (Set.Ici 0) :=
  fun q hq => (h.deriv₂ q hq).continuousWithinAt

/-- (Börgers, p. 23.) The marginal utility `ν₁` is strictly decreasing on `[0, ∞)`. -/
theorem NonlinearSmoothUtility.strictAntiOn₁ {ν ν₁ ν₂ : ℝ → ℝ}
    (h : NonlinearSmoothUtility ν ν₁ ν₂) : StrictAntiOn ν₁ (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn₁ fun q hq => ?_
  rw [interior_Ici] at hq
  rw [((h.deriv₂ q (le_of_lt hq)).hasDerivAt (Ici_mem_nhds hq)).deriv]
  exact h.neg q (le_of_lt hq)

/-- The printed assumptions on `ν` imply the weaker bundle used in the proofs. -/
theorem NonlinearSmoothUtility.toUtility {ν ν₁ ν₂ : ℝ → ℝ} (h : NonlinearSmoothUtility ν ν₁ ν₂) :
    NonlinearUtility ν := by
  have hc : ContinuousOn ν (Set.Ici 0) := fun q hq => (h.deriv₁ q hq).continuousWithinAt
  refine ⟨h.zero, hc, ?_, ?_, fun q hq => (h.hasDerivAt hq).differentiableAt⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun q hq => ?_
    rw [interior_Ici] at hq
    rw [(h.hasDerivAt hq).deriv]
    exact h.pos q (le_of_lt hq)
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hc ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(h.hasDerivAt hx).deriv, (h.hasDerivAt hy).deriv]
    exact h.strictAntiOn₁ (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy

/-- Utility from a nonnegative quantity is nonnegative. -/
theorem NonlinearUtility.nonneg {ν : ℝ → ℝ} (h : NonlinearUtility ν) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ ν q := by
  have := h.strictMono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [h.zero] at this

/-- A concrete instance of the printed assumptions: `ν(q) = 1 - 1 / (1 + q)`. -/
theorem nonlinearSmoothUtility_instance :
    NonlinearSmoothUtility (fun q => 1 - (1 + q)⁻¹) (fun q => ((1 + q) ^ 2)⁻¹)
      (fun q => -2 * ((1 + q) ^ 3)⁻¹) where
  zero := by norm_num
  deriv₁ q hq := by
    have h1 : (1 + q) ≠ 0 := by linarith
    have h := (((hasDerivAt_id q).const_add 1).inv h1).const_sub 1
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
  deriv₂ q hq := by
    have h1 : (1 + q) ≠ 0 := by linarith
    have h := (((hasDerivAt_id q).const_add 1).pow 2).inv (pow_ne_zero 2 h1)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id, Pi.pow_apply]
    field_simp
    norm_num
    ring
  pos q hq := by positivity
  neg q hq := by
    have : 0 < ((1 + q) ^ 3)⁻¹ := by positivity
    linarith

/-- An interval of types with least element `lo`. -/
structure NonlinearTypeSet (S : Set ℝ) (lo : ℝ) : Prop where
  lo_mem : lo ∈ S
  lo_le : ∀ θ ∈ S, lo ≤ θ
  ord : S.OrdConnected

/-- The book's set of types `[lo, hi]`. -/
theorem nonlinearTypeSet_Icc {lo hi : ℝ} (h : lo ≤ hi) : NonlinearTypeSet (Set.Icc lo hi) lo :=
  ⟨⟨le_rfl, h⟩, fun _ hθ => hθ.1, Set.ordConnected_Icc⟩

/-- The unbounded set of types `[lo, ∞)` of Problem (d). -/
theorem nonlinearTypeSet_Ici (lo : ℝ) : NonlinearTypeSet (Set.Ici lo) lo :=
  ⟨Set.mem_Ici.2 le_rfl, fun _ hθ => hθ, Set.ordConnected_Ici⟩

/-- Every type below a given type, down to `lo`, belongs to the type set. -/
theorem NonlinearTypeSet.Icc_subset {S : Set ℝ} {lo : ℝ} (h : NonlinearTypeSet S lo) {θ : ℝ}
    (hθ : θ ∈ S) : Set.Icc lo θ ⊆ S := h.ord.out h.lo_mem hθ

/-- **Definition 2.5** (Börgers, p. 19). A direct mechanism for nonlinear pricing: a quantity
`q(θ) ≥ 0` and a transfer `t(θ)` for every type `θ` in the type set `S`. -/
structure NonlinearMechanism (S : Set ℝ) where
  q : ℝ → ℝ
  t : ℝ → ℝ
  q_nonneg : ∀ θ ∈ S, 0 ≤ q θ

/-- Incentive compatibility: no type gains by reporting another type. -/
def NonlinearIC {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearMechanism S) : Prop :=
  ∀ θ ∈ S, ∀ θ' ∈ S, θ * ν (m.q θ') - m.t θ' ≤ θ * ν (m.q θ) - m.t θ

/-- Individual rationality: every type gets at least the utility zero of not trading. -/
def NonlinearIR {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearMechanism S) : Prop :=
  ∀ θ ∈ S, 0 ≤ θ * ν (m.q θ) - m.t θ

/-- **Revelation principle for nonlinear pricing** (Börgers, p. 19, stated there by analogy with
Proposition 2.1). A mechanism with an arbitrary message set `M`, quantities `Q ≥ 0` and transfers
`T`, and an optimal strategy `σ` of the buyer, have an incentive-compatible direct mechanism with
the same quantity and transfer for every type. If in addition some message gives every type at
least utility zero, then that direct mechanism is individually rational. -/
theorem claim_2_3_revelation {S : Set ℝ} {ν : ℝ → ℝ} {M : Type*} (Q T : M → ℝ)
    (hQ : ∀ m, 0 ≤ Q m) (σ : ℝ → M)
    (hσ : ∀ θ ∈ S, ∀ m, θ * ν (Q m) - T m ≤ θ * ν (Q (σ θ)) - T (σ θ)) :
    ∃ d : NonlinearMechanism S, (∀ θ ∈ S, d.q θ = Q (σ θ) ∧ d.t θ = T (σ θ)) ∧ NonlinearIC ν d ∧
      ((∀ θ ∈ S, ∃ m, 0 ≤ θ * ν (Q m) - T m) → NonlinearIR ν d) := by
  refine ⟨⟨fun θ => Q (σ θ), fun θ => T (σ θ), fun _ _ => hQ _⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun θ hθ θ' _ => hσ θ hθ _, fun h θ hθ => ?_⟩
  obtain ⟨m, hm⟩ := h θ hθ
  exact hm.trans (hσ θ hθ m)

/-- The characterisation of incentive compatibility in terms of the utility `w(θ) = ν(q(θ))` that
the buyer gets from the good, on any interval of types. -/
theorem nonlinear_ic_iff_aux {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) (w t : ℝ → ℝ) :
    (∀ θ ∈ S, ∀ θ' ∈ S, θ * w θ' - t θ' ≤ θ * w θ - t θ) ↔
      MonotoneOn w S ∧ ∀ θ ∈ S, θ * w θ - t θ = (lo * w lo - t lo) + ∫ x in lo..θ, w x := by
  have key : ∀ θ, MWG.MechanismDesign.LinearIC w (fun x => -t x) lo θ ↔
      MonotoneOn w (Set.Icc lo θ) ∧ ∀ x ∈ Set.Icc lo θ,
        x * w x + -t x = (lo * w lo + -t lo) + ∫ s in lo..x, w s :=
    fun θ => MWG.MechanismDesign.linearIC_iff
  constructor
  · intro h
    have h1 : ∀ θ ∈ S, MWG.MechanismDesign.LinearIC w (fun x => -t x) lo θ := by
      intro θ hθ x hx y hy
      have := h x (hS.Icc_subset hθ hx) y (hS.Icc_subset hθ hy)
      simp only
      linarith
    refine ⟨fun x hx y hy hxy => ?_, fun θ hθ => ?_⟩
    · exact ((key y).1 (h1 y hy)).1 ⟨hS.lo_le x hx, hxy⟩ ⟨hS.lo_le y hy, le_rfl⟩ hxy
    · have := ((key θ).1 (h1 θ hθ)).2 θ ⟨hS.lo_le θ hθ, le_rfl⟩
      linarith
  · rintro ⟨hm, hU⟩ θ hθ θ' hθ'
    have hM : max θ θ' ∈ S := by rcases max_choice θ θ' with h | h <;> rw [h] <;> assumption
    have := (key (max θ θ')).2 ⟨hm.mono (hS.Icc_subset hM), fun x hx => by
      have := hU x (hS.Icc_subset hM hx); linarith⟩ θ ⟨hS.lo_le θ hθ, le_max_left _ _⟩ θ'
      ⟨hS.lo_le θ' hθ', le_max_right _ _⟩
    linarith

/-- For nonnegative quantities, `q` is increasing exactly when `ν(q(·))` is. -/
theorem nonlinear_monotone_iff {S : Set ℝ} {ν q : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0))
    (hq : ∀ θ ∈ S, 0 ≤ q θ) : MonotoneOn (fun θ => ν (q θ)) S ↔ MonotoneOn q S :=
  ⟨fun h x hx y hy hxy => (hν.le_iff_le (hq x hx) (hq y hy)).1 (h hx hy hxy),
    fun h x hx y hy hxy => (hν.le_iff_le (hq x hx) (hq y hy)).2 (h hx hy hxy)⟩

/-- **Equation (2.18)** (Börgers, p. 20, stated without proof). A direct mechanism is incentive
compatible if and only if (i) `q` is increasing and (ii) the transfer is
`t(θ) = t(lo) + (θ ν(q(θ)) - lo ν(q(lo))) - ∫_{lo}^{θ} ν(q(x)) dx`. Only strict monotonicity of `ν`
is needed, and no bound on the quantities is assumed. -/
theorem equation_2_18 {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) {ν : ℝ → ℝ}
    (hν : StrictMonoOn ν (Set.Ici 0)) (m : NonlinearMechanism S) :
    NonlinearIC ν m ↔ MonotoneOn m.q S ∧ ∀ θ ∈ S,
      m.t θ = m.t lo + (θ * ν (m.q θ) - lo * ν (m.q lo)) - ∫ x in lo..θ, ν (m.q x) := by
  have h := nonlinear_ic_iff_aux hS (fun θ => ν (m.q θ)) m.t
  rw [nonlinear_monotone_iff hν m.q_nonneg] at h
  refine h.trans (and_congr_right fun _ => forall₂_congr fun θ _ => ?_)
  constructor <;> intro h <;> linarith

/-- **Problem 2.6 (e)** (Börgers, p. 30): the conditions (i) and (ii) of (2.18) are sufficient for
incentive compatibility, on the type interval `[lo, hi]`. -/
theorem problem_2_e {lo hi : ℝ} (hlh : lo ≤ hi) {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0))
    (m : NonlinearMechanism (Set.Icc lo hi)) (hq : MonotoneOn m.q (Set.Icc lo hi))
    (ht : ∀ θ ∈ Set.Icc lo hi,
      m.t θ = m.t lo + (θ * ν (m.q θ) - lo * ν (m.q lo)) - ∫ x in lo..θ, ν (m.q x)) :
    NonlinearIC ν m :=
  (equation_2_18 (nonlinearTypeSet_Icc hlh) hν m).2 ⟨hq, ht⟩

/-- **Equation (2.19)** (Börgers, p. 20, stated without proof). An incentive-compatible direct
mechanism is individually rational if and only if `t(lo) ≤ lo ν(q(lo))`. -/
theorem equation_2_19 {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) {ν : ℝ → ℝ}
    (hν : NonlinearUtility ν) {m : NonlinearMechanism S} (hm : NonlinearIC ν m) :
    NonlinearIR ν m ↔ m.t lo ≤ lo * ν (m.q lo) := by
  constructor
  · intro h
    have := h lo hS.lo_mem
    linarith
  · intro h θ hθ
    have h1 := ((nonlinear_ic_iff_aux hS (fun θ => ν (m.q θ)) m.t).1 hm).2 θ hθ
    have h2 : 0 ≤ ∫ x in lo..θ, ν (m.q x) :=
      intervalIntegral.integral_nonneg (hS.lo_le θ hθ) fun x hx =>
        hν.nonneg (m.q_nonneg x (hS.Icc_subset hθ hx))
    linarith

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing: the pointwise problem

Börgers, Section 2.3, pp. 22-23, equations (2.25)-(2.32). For a fixed weight `w` the seller
maximises `w ν(q) - c q` over `q ≥ 0`. With `w = θ` this is the surplus of trade with type `θ`; with
`w` the virtual value of `θ` it is the virtual surplus.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The surplus `w ν(q) - c q`; for `w` equal to the virtual value it is the virtual surplus. -/
def nonlinearSurplus (ν : ℝ → ℝ) (c w q : ℝ) : ℝ := w * ν q - c * q

/-- The first-order condition of the pointwise problem in a form that allows an infinite slope of
`ν` at zero: either `q = 0` and `w ν'(x) ≤ c` at all positive quantities `x`, or `q > 0` and
`w ν'(q) = c`. -/
def NonlinearFOC (ν : ℝ → ℝ) (c w q : ℝ) : Prop :=
  (q = 0 ∧ ∀ x, 0 < x → w * deriv ν x ≤ c) ∨ (0 < q ∧ w * deriv ν q = c)

/-- For a positive weight the surplus is strictly concave in the quantity. -/
theorem nonlinearSurplus_strictConcaveOn {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ}
    (hw : 0 < w) : StrictConcaveOn ℝ (Set.Ici 0) (nonlinearSurplus ν c w) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := mul_lt_mul_of_pos_left (hν.strictConcave.2 hx hy hxy ha hb hab) hw
  simp only [nonlinearSurplus, smul_eq_mul] at h ⊢
  linarith

/-- The surplus is differentiable at positive quantities. -/
theorem nonlinearSurplus_hasDerivAt {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (c w : ℝ) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (nonlinearSurplus ν c w) (w * deriv ν q - c) q := by
  have h := ((hν.diff q hq).hasDerivAt.const_mul w).sub ((hasDerivAt_id q).const_mul c)
  simp only [mul_one] at h
  exact h

/-- The surplus is continuous on `[0, ∞)`. -/
theorem nonlinearSurplus_continuousOn {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (c w : ℝ) :
    ContinuousOn (nonlinearSurplus ν c w) (Set.Ici 0) :=
  (hν.cont.const_mul w).sub (by fun_prop)

/-- The derivative of `ν` at a positive quantity is nonnegative. -/
theorem nonlinear_deriv_nonneg {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {q : ℝ} (hq : 0 < q) :
    0 ≤ deriv ν q := by
  have h := hν.strictConcave.concaveOn.slope_le_of_hasDerivAt (x := q) (y := q + 1)
    (Set.mem_Ici.2 hq.le)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith) (hν.diff q hq).hasDerivAt
  have h2 := hν.strictMono (Set.mem_Ici.2 hq.le)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith)
  rw [slope_def_field] at h
  refine le_trans ?_ h
  exact div_nonneg (by linarith) (by linarith)

/-- (Börgers, (2.27)-(2.28), p. 22.) If the weight `w` is not positive then `w ν'(q) = c` has no
solution. -/
theorem claim_2_3_no_solution {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    (hw : w ≤ 0) {q : ℝ} (hq : 0 < q) : w * deriv ν q ≠ c := by
  have := mul_nonpos_of_nonpos_of_nonneg hw (nonlinear_deriv_nonneg hν hq)
  linarith

/-- (Börgers, (2.25)-(2.32), pp. 22-23.) The first-order condition characterises the quantities
that maximise the surplus `w ν(q) - c q` over `q ≥ 0`. -/
theorem claim_2_3_foc_iff_max {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q : ℝ} (hq : 0 ≤ q) :
    NonlinearFOC ν c w q ↔ IsMaxOn (nonlinearSurplus ν c w) (Set.Ici 0) q := by
  rcases le_or_gt w 0 with hw | hw
  · have h0 : ∀ x, 0 < x → nonlinearSurplus ν c w x < nonlinearSurplus ν c w 0 := by
      intro x hx
      have := mul_nonpos_of_nonpos_of_nonneg hw (hν.nonneg hx.le)
      have := mul_pos hc hx
      simp only [nonlinearSurplus, hν.zero]
      linarith
    constructor
    · rintro (⟨rfl, -⟩ | ⟨hq0, h⟩)
      · intro x hx
        change nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w 0
        rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hx
        · exact le_rfl
        · exact (h0 x hx).le
      · exact absurd h (claim_2_3_no_solution hν hc hw hq0)
    · intro h
      refine Or.inl ⟨?_, fun x hx => ?_⟩
      · by_contra hne
        have h1 := h0 q (lt_of_le_of_ne hq (Ne.symm hne))
        have h2 : nonlinearSurplus ν c w 0 ≤ nonlinearSurplus ν c w q := h (Set.mem_Ici.2 le_rfl)
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg hw (nonlinear_deriv_nonneg hν hx)
        linarith
  · have hcv := (nonlinearSurplus_strictConcaveOn hν (c := c) hw).concaveOn
    constructor
    · rintro (⟨rfl, h⟩ | ⟨hq0, h⟩) x hx <;>
        change nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w _
      · rcases (Set.mem_Ici.1 hx).eq_or_lt with rfl | hx
        · exact le_rfl
        · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (nonlinearSurplus ν c w)
            (fun y => w * deriv ν y - c) hx
            ((nonlinearSurplus_continuousOn hν c w).mono Set.Icc_subset_Ici_self)
            fun y hy => nonlinearSurplus_hasDerivAt hν c w hy.1
          have h1 := h ξ hξ.1
          have h2 : (nonlinearSurplus ν c w x - nonlinearSurplus ν c w 0) / (x - 0) ≤ 0 := by
            rw [← he]; linarith
          rw [sub_zero, div_le_iff₀ hx] at h2
          linarith
      · have hd := nonlinearSurplus_hasDerivAt hν c w hq0
        rw [h, sub_self] at hd
        rcases lt_trichotomy x q with hlt | rfl | hlt
        · have h1 := hcv.le_slope_of_hasDerivAt hx (Set.mem_Ici.2 hq) hlt hd
          rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
          linarith
        · exact le_rfl
        · have h1 := hcv.slope_le_of_hasDerivAt (Set.mem_Ici.2 hq) hx hlt hd
          rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
          linarith
    · intro h
      rcases hq.eq_or_lt with rfl | hq0
      · refine Or.inl ⟨rfl, fun x hx => ?_⟩
        have h1 := hcv.le_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
          (nonlinearSurplus_hasDerivAt hν c w hx)
        have h2 : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w 0 := h (Set.mem_Ici.2 hx.le)
        rw [slope_def_field, le_div_iff₀ (by linarith), sub_zero] at h1
        by_contra hcon
        have := mul_pos (by linarith : 0 < w * deriv ν x - c) hx
        linarith
      · refine Or.inr ⟨hq0, ?_⟩
        have := (h.isLocalMax (Ici_mem_nhds hq0)).hasDerivAt_eq_zero
          (nonlinearSurplus_hasDerivAt hν c w hq0)
        linarith

/-- The maximiser of the surplus is unique: every other quantity gives strictly less. -/
theorem claim_2_3_max_strict {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q x : ℝ} (hq : 0 ≤ q) (h : NonlinearFOC ν c w q) (hx : 0 ≤ x) (hxq : x ≠ q) :
    nonlinearSurplus ν c w x < nonlinearSurplus ν c w q := by
  have hmax := (claim_2_3_foc_iff_max hν hc hq).1 h
  have hle : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w q := hmax (Set.mem_Ici.2 hx)
  refine lt_of_le_of_ne hle fun he => ?_
  rcases le_or_gt w 0 with hw | hw
  · have h0 : ∀ y, 0 ≤ y → NonlinearFOC ν c w y → y = 0 := by
      rintro y - (⟨h, -⟩ | ⟨hy, h⟩)
      · exact h
      · exact absurd h (claim_2_3_no_solution hν hc hw hy)
    have hx' : NonlinearFOC ν c w x := (claim_2_3_foc_iff_max hν hc hx).2 fun y hy =>
      (hmax hy).trans he.ge
    exact hxq ((h0 x hx hx').trans (h0 q hq h).symm)
  · exact hxq ((nonlinearSurplus_strictConcaveOn hν hw).eq_of_isMaxOn
      (fun y hy => (hmax hy).trans he.ge) hmax (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hq))

/-- Two solutions of the first-order condition with the same weight coincide. -/
theorem nonlinearFOC_unique {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w : ℝ} (hc : 0 < c)
    {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : NonlinearFOC ν c w q) (h' : NonlinearFOC ν c w x) :
    x = q := by
  by_contra hne
  have h1 := claim_2_3_max_strict hν hc hq h hx hne
  have h2 := claim_2_3_max_strict hν hc hx h' hq (Ne.symm hne)
  linarith

/-- (Börgers, p. 23.) The pointwise optimal quantity is increasing in the weight. This is why
Assumption 2.1 makes the quantity schedule increasing. -/
theorem claim_2_3_monotone_in_weight {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c w w' : ℝ}
    (hc : 0 < c) {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : NonlinearFOC ν c w q)
    (h' : NonlinearFOC ν c w' q') (hw : w ≤ w') : q ≤ q' := by
  rcases hw.eq_or_lt with rfl | hw
  · exact (nonlinearFOC_unique hν hc hq' hq h' h).le
  · by_contra hlt
    push Not at hlt
    have h1 := claim_2_3_max_strict hν hc hq h hq' hlt.ne
    have h2 := claim_2_3_max_strict hν hc hq' h' hq hlt.ne'
    have h3 := hν.strictMono (Set.mem_Ici.2 hq') (Set.mem_Ici.2 hq) hlt
    simp only [nonlinearSurplus] at h1 h2
    nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 h3)]

/-- (Börgers, p. 23.) If the marginal value `w̄ ν'` falls below `c` at some quantity, then for every
weight `w ≤ w̄` the pointwise problem has a solution, and it is unique. -/
theorem claim_2_3_foc_exists {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c wbar w : ℝ} (hc : 0 < c)
    (hlim : ∃ x, 0 < x ∧ wbar * deriv ν x < c) (hw : w ≤ wbar) :
    ∃! q, 0 ≤ q ∧ NonlinearFOC ν c w q := by
  obtain ⟨x, hx, hlt⟩ := hlim
  have hwx : w * deriv ν x < c :=
    (mul_le_mul_of_nonneg_right hw (nonlinear_deriv_nonneg hν hx)).trans_lt hlt
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_isMaxOn
    ⟨0, ⟨le_rfl, hx.le⟩⟩
    ((nonlinearSurplus_continuousOn hν c w).mono Set.Icc_subset_Ici_self)
  have hglob : IsMaxOn (nonlinearSurplus ν c w) (Set.Ici 0) q := by
    intro y hy
    change nonlinearSurplus ν c w y ≤ nonlinearSurplus ν c w q
    rcases le_or_gt y x with hyx | hyx
    · exact hmax ⟨hy, hyx⟩
    · have hxq : nonlinearSurplus ν c w x ≤ nonlinearSurplus ν c w q := hmax ⟨hx.le, le_rfl⟩
      refine le_trans ?_ hxq
      rcases le_or_gt w 0 with hw0 | hw0
      · have h1 := hν.strictMono (Set.mem_Ici.2 hx.le) hy hyx
        have h2 := mul_le_mul_of_nonpos_left h1.le hw0
        have h3 := mul_lt_mul_of_pos_left hyx hc
        simp only [nonlinearSurplus]
        linarith
      · have hcv := (nonlinearSurplus_strictConcaveOn hν (c := c) hw0).concaveOn
        have h1 := hcv.slope_le_of_hasDerivAt (Set.mem_Ici.2 hx.le) hy hyx
          (nonlinearSurplus_hasDerivAt hν c w hx)
        rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
        have := mul_neg_of_neg_of_pos (by linarith : w * deriv ν x - c < 0) (sub_pos.2 hyx)
        linarith
  exact ⟨q, ⟨hq.1, (claim_2_3_foc_iff_max hν hc hq.1).2 hglob⟩, fun y hy =>
    nonlinearFOC_unique hν hc hq.1 hy.1 ((claim_2_3_foc_iff_max hν hc hq.1).2 hglob) hy.2⟩

/-- (Börgers, (2.26)-(2.32), pp. 22-23, in the printed form.) Under the printed assumptions on `ν`,
the first-order condition says: `q = 0` if `ν'(0) w ≤ c`, and `ν'(q) w = c` otherwise. -/
theorem claim_2_3_foc_printed {ν ν₁ ν₂ : ℝ → ℝ} (hν : NonlinearSmoothUtility ν ν₁ ν₂) {c w q : ℝ}
    (hc : 0 < c) (hq : 0 ≤ q) :
    NonlinearFOC ν c w q ↔ (ν₁ 0 * w ≤ c → q = 0) ∧ (c < ν₁ 0 * w → ν₁ q * w = c) := by
  have h0 : (∀ x, 0 < x → w * deriv ν x ≤ c) ↔ ν₁ 0 * w ≤ c := by
    constructor
    · intro h
      have ht : Filter.Tendsto ν₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν₁ 0)) :=
        (hν.continuousOn₁ 0 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self
      refine le_of_tendsto (ht.mul_const w) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := h x hx
      rw [(hν.hasDerivAt hx).deriv] at this
      linarith
    · intro h x hx
      rw [(hν.hasDerivAt hx).deriv]
      rcases le_or_gt w 0 with hw | hw
      · have := mul_nonpos_of_nonpos_of_nonneg hw (hν.pos x hx.le).le
        linarith
      · have h1 := hν.strictAntiOn₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
        nlinarith
  unfold NonlinearFOC
  rw [h0]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => h1, fun h => absurd h (not_lt.2 h2)⟩
    · have h3 := h2
      rw [(hν.hasDerivAt h1).deriv] at h3
      refine ⟨fun h => ?_, fun _ => by linarith⟩
      have h4 := h0.2 h (q / 2) (by linarith)
      rw [(hν.hasDerivAt (by linarith : 0 < q / 2)).deriv] at h4
      have h5 := hν.strictAntiOn₁ (Set.mem_Ici.2 (by linarith : 0 ≤ q / 2)) (Set.mem_Ici.2 hq)
        (by linarith)
      have h6 := hν.pos q hq
      have h7 : 0 < w := by
        by_contra hw
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hw) h6.le
        linarith
      nlinarith
  · rintro ⟨h1, h2⟩
    rcases le_or_gt (ν₁ 0 * w) c with h | h
    · exact Or.inl ⟨h1 h, h⟩
    · have h3 := h2 h
      have h4 : 0 < q := lt_of_le_of_ne hq (by rintro rfl; linarith)
      refine Or.inr ⟨h4, ?_⟩
      rw [(hν.hasDerivAt h4).deriv]
      linarith

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing: the seller's objective and the optimality theorem

Börgers, Section 2.3, pp. 20-24, equations (2.20)-(2.24). The change of the order of integration
(2.23), the seller's profit as expected virtual surplus (2.24), and the optimality theorem behind
Proposition 2.6 for an arbitrary interval of types.

The book does not discuss integrability. On `[lo, hi]` it is automatic
(`nonlinear_profit_integrable` in `NonlinearPricing`), because quantities of an
incentive-compatible mechanism are increasing. On an unbounded type set the theorem compares with
every feasible mechanism whose expected profit exists.
-/

namespace Borgers.Screening

open MeasureTheory

/-- **Change of the order of integration** (Börgers, (2.23), pp. 20-21) for nonnegative `g` and `f`
and any σ-finite measure `μ` on the line. The double integral
`∫ (∫_{x ≤ θ} g(x) dx) f(θ) dθ` exists if and only if `∫ g(x) (∫_{θ ≥ x} f(θ) dθ) dx` does, and then
the two are equal. -/
theorem nonlinear_swap {μ : Measure ℝ} [SFinite μ] {g f : ℝ → ℝ} (hg : AEStronglyMeasurable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hgi : ∀ᵐ θ ∂μ, IntegrableOn g (Set.Iic θ) μ) (hfi : Integrable f μ) :
    (Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ ↔
      Integrable (fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ) μ) ∧
    (Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ →
      ∫ θ, (∫ x in Set.Iic θ, g x ∂μ) * f θ ∂μ = ∫ x, g x * ∫ θ in Set.Ici x, f θ ∂μ ∂μ) := by
  let h : ℝ × ℝ → ℝ := Set.indicator {p | p.2 ≤ p.1} fun p => g p.2 * f p.1
  have hmeas : AEStronglyMeasurable h (μ.prod μ) :=
    (hg.comp_snd.mul hfi.aestronglyMeasurable.comp_fst).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have e1 : ∀ θ, (fun x => h (θ, x)) = Set.indicator (Set.Iic θ) fun x => g x * f θ := by
    intro θ; funext x; simp only [h, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
  have e2 : ∀ x, (fun θ => h (θ, x)) = Set.indicator (Set.Ici x) fun θ => g x * f θ := by
    intro x; funext θ; simp only [h, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
  have i1 : ∀ θ, ∫ x, h (θ, x) ∂μ = (∫ x in Set.Iic θ, g x ∂μ) * f θ := by
    intro θ
    rw [e1 θ, integral_indicator measurableSet_Iic, integral_mul_const]
  have i2 : ∀ x, ∫ θ, h (θ, x) ∂μ = g x * ∫ θ in Set.Ici x, f θ ∂μ := by
    intro x
    rw [e2 x, integral_indicator measurableSet_Ici, integral_const_mul]
  have n1 : (fun θ => ∫ x, ‖h (θ, x)‖ ∂μ) =ᵐ[μ] fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ := by
    filter_upwards [hf0] with θ hθ
    rw [← i1 θ]
    refine integral_congr_ae ?_
    filter_upwards [hg0] with x hx
    refine Real.norm_of_nonneg ?_
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact mul_nonneg hx hθ
    · exact le_rfl
  have n2 : (fun x => ∫ θ, ‖h (θ, x)‖ ∂μ) =ᵐ[μ] fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ := by
    filter_upwards [hg0] with x hx
    rw [← i2 x]
    refine integral_congr_ae ?_
    filter_upwards [hf0] with θ hθ
    refine Real.norm_of_nonneg ?_
    simp only [h, Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact mul_nonneg hx hθ
    · exact le_rfl
  have p1 : Integrable h (μ.prod μ) ↔
      Integrable (fun θ => (∫ x in Set.Iic θ, g x ∂μ) * f θ) μ := by
    rw [integrable_prod_iff hmeas, integrable_congr n1]
    refine and_iff_right ?_
    filter_upwards [hgi] with θ hθ
    rw [e1 θ, integrable_indicator_iff measurableSet_Iic]
    exact hθ.mul_const _
  have p2 : Integrable h (μ.prod μ) ↔ Integrable (fun x => g x * ∫ θ in Set.Ici x, f θ ∂μ) μ := by
    rw [integrable_prod_iff' hmeas, integrable_congr n2]
    refine and_iff_right (Filter.Eventually.of_forall fun x => ?_)
    rw [e2 x, integrable_indicator_iff measurableSet_Ici]
    exact hfi.integrableOn.const_mul _
  refine ⟨p1.symm.trans p2, fun hi => ?_⟩
  have hh := p1.2 hi
  calc ∫ θ, (∫ x in Set.Iic θ, g x ∂μ) * f θ ∂μ = ∫ θ, ∫ x, h (θ, x) ∂μ ∂μ := by simp only [i1]
    _ = ∫ x, ∫ θ, h (θ, x) ∂μ ∂μ := integral_integral_swap hh
    _ = _ := by simp only [i2]

/-- A density of the seller's beliefs on the interval of types `S` with least element `lo`:
integrable, strictly positive on `S`, with total mass one (Börgers, p. 19). -/
structure NonlinearDensity (f : ℝ → ℝ) (S : Set ℝ) (lo : ℝ) : Prop where
  typeSet : NonlinearTypeSet S lo
  integrable : IntegrableOn f S
  pos : ∀ θ ∈ S, 0 < f θ
  mass : ∫ x in S, f x = 1

/-- The cumulative distribution function `F(θ)` of the density `f` on the type set `S`. -/
noncomputable def nonlinearCDF (f : ℝ → ℝ) (S : Set ℝ) (θ : ℝ) : ℝ := ∫ x in Set.Iic θ ∩ S, f x

/-- The virtual value `θ - (1 - F(θ)) / f(θ)`. -/
noncomputable def nonlinearVirtual (f : ℝ → ℝ) (S : Set ℝ) (θ : ℝ) : ℝ :=
  θ - (1 - nonlinearCDF f S θ) / f θ

/-- The type set is measurable. -/
theorem NonlinearTypeSet.measurableSet {S : Set ℝ} {lo : ℝ} (h : NonlinearTypeSet S lo) :
    MeasurableSet S := h.ord.measurableSet

/-- The probability of the types above `θ` is `1 - F(θ)`. -/
theorem nonlinear_survival {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (θ : ℝ) :
    ∫ x in Set.Ici θ, f x ∂(volume.restrict S) = 1 - nonlinearCDF f S θ := by
  have h1 := integral_add_compl (μ := volume.restrict S) (measurableSet_Iic (a := θ)) hf.integrable
  rw [hf.mass, Set.compl_Iic, Measure.restrict_restrict measurableSet_Iic] at h1
  have h2 : ∫ x in Set.Ici θ, f x ∂(volume.restrict S) =
      ∫ x in Set.Ioi θ, f x ∂(volume.restrict S) := integral_Ici_eq_integral_Ioi
  rw [h2]
  unfold nonlinearCDF
  linarith

/-- `F(θ) ≤ 1`: the subtracted term of the virtual value is nonnegative, so that the virtual value
is at most the type (Börgers, p. 22). -/
theorem nonlinearCDF_le_one {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (θ : ℝ) :
    nonlinearCDF f S θ ≤ 1 := by
  have h : 0 ≤ ∫ x in Set.Ici θ, f x ∂(volume.restrict S) := by
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    exact (ae_restrict_iff' hf.typeSet.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => (hf.pos x hx).le)
  rw [nonlinear_survival hf] at h
  linarith

/-- The virtual value is at most the type. -/
theorem nonlinearVirtual_le {f : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    {θ : ℝ} (hθ : θ ∈ S) : nonlinearVirtual f S θ ≤ θ := by
  have := div_nonneg (sub_nonneg.2 (nonlinearCDF_le_one hf θ)) (hf.pos θ hθ).le
  unfold nonlinearVirtual
  linarith

/-- On the type set, the integral of `w` up to `θ` is the interval integral from `lo`. -/
theorem nonlinear_integral_Iic {S : Set ℝ} {lo : ℝ} (hS : NonlinearTypeSet S lo) (w : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ∈ S) : ∫ x in Set.Iic θ, w x ∂(volume.restrict S) = ∫ x in lo..θ, w x := by
  have h : Set.Iic θ ∩ S = Set.Icc lo θ := by
    ext x
    exact ⟨fun hx => ⟨hS.lo_le x hx.2, hx.1⟩, fun hx => ⟨hx.2, hS.Icc_subset hθ hx⟩⟩
  rw [Measure.restrict_restrict measurableSet_Iic, h, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (hS.lo_le θ hθ)]

/-- (2.23) for a nonnegative increasing `w` and the density `f`: the integral of
`(∫_{lo}^{θ} w) f(θ)` equals the integral of `w (1 - F)`, and one exists iff the other does. -/
theorem equation_2_23 {f w : ℝ → ℝ} {S : Set ℝ} {lo : ℝ} (hf : NonlinearDensity f S lo)
    (hw : MonotoneOn w S) (hw0 : ∀ θ ∈ S, 0 ≤ w θ) :
    (IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S ↔
      IntegrableOn (fun θ => w θ * (1 - nonlinearCDF f S θ)) S) ∧
    (IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S →
      ∫ θ in S, (∫ x in lo..θ, w x) * f θ = ∫ θ in S, w θ * (1 - nonlinearCDF f S θ)) := by
  have hSm := hf.typeSet.measurableSet
  have hae : ∀ {p : ℝ → Prop}, (∀ θ ∈ S, p θ) → ∀ᵐ θ ∂(volume.restrict S), p θ := fun h =>
    (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall h)
  have h := nonlinear_swap (μ := volume.restrict S) (g := w) (f := f)
    (aemeasurable_restrict_of_monotoneOn hSm hw).aestronglyMeasurable (hae hw0)
    (hae fun θ hθ => (hf.pos θ hθ).le) (hae fun θ hθ => by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      have h1 : Set.Iic θ ∩ S = Set.Icc lo θ := by
        ext x
        exact ⟨fun hx => ⟨hf.typeSet.lo_le x hx.2, hx.1⟩,
          fun hx => ⟨hx.2, hf.typeSet.Icc_subset hθ hx⟩⟩
      rw [h1]
      exact (hw.mono (hf.typeSet.Icc_subset hθ)).integrableOn_isCompact isCompact_Icc) hf.integrable
  simp only [nonlinear_survival hf] at h
  have hc : (fun θ => (∫ x in Set.Iic θ, w x ∂(volume.restrict S)) * f θ)
      =ᵐ[volume.restrict S] fun θ => (∫ x in lo..θ, w x) * f θ :=
    hae fun θ hθ => congrArg (· * f θ) (nonlinear_integral_Iic hf.typeSet w hθ)
  rw [integrable_congr hc, integral_congr_ae hc] at h
  exact h

/-- **Expected profit as expected virtual surplus** (Börgers, (2.22)-(2.24), pp. 20-21). Let `w ≥ 0`
be increasing, let the transfer `t` leave type `θ` the utility `U₀ + ∫_{lo}^{θ} w`, and let `k` be
the cost. If the expected profit and the expected utility of the buyer exist, then expected profit
equals the expectation of `w(θ) ψ(θ) - k(θ)`, with `ψ` the virtual value, minus `U₀`. -/
theorem equation_2_24 {f w t k : ℝ → ℝ} {S : Set ℝ} {lo U₀ : ℝ} (hf : NonlinearDensity f S lo)
    (hw : MonotoneOn w S) (hw0 : ∀ θ ∈ S, 0 ≤ w θ)
    (hU : ∀ θ ∈ S, θ * w θ - t θ = U₀ + ∫ x in lo..θ, w x)
    (hUi : IntegrableOn (fun θ => (∫ x in lo..θ, w x) * f θ) S)
    (hP : IntegrableOn (fun θ => (t θ - k θ) * f θ) S) :
    IntegrableOn (fun θ => (nonlinearVirtual f S θ * w θ - k θ) * f θ) S ∧
      ∫ θ in S, (t θ - k θ) * f θ =
        (∫ θ in S, (nonlinearVirtual f S θ * w θ - k θ) * f θ) - U₀ := by
  have hSm := hf.typeSet.measurableSet
  obtain ⟨h1, h2⟩ := equation_2_23 hf hw hw0
  have hsw := h1.1 hUi
  have hcongr : Set.EqOn (fun θ => (nonlinearVirtual f S θ * w θ - k θ) * f θ)
      (fun θ => (t θ - k θ) * f θ + U₀ * f θ + (∫ x in lo..θ, w x) * f θ -
        w θ * (1 - nonlinearCDF f S θ)) S := by
    intro θ hθ
    have hne := (hf.pos θ hθ).ne'
    have h3 := hU θ hθ
    have h4 : (∫ x in lo..θ, w x) = θ * w θ - t θ - U₀ := by linarith
    simp only [nonlinearVirtual]
    rw [h4]
    field_simp
    ring
  have hU0 : IntegrableOn (fun θ => U₀ * f θ) S := hf.integrable.const_mul U₀
  have h5 : IntegrableOn (fun θ => (t θ - k θ) * f θ + U₀ * f θ) S := hP.add hU0
  have h6 : IntegrableOn (fun θ => (t θ - k θ) * f θ + U₀ * f θ + (∫ x in lo..θ, w x) * f θ) S :=
    h5.add hUi
  refine ⟨(h6.sub hsw).congr_fun hcongr.symm hSm, ?_⟩
  rw [setIntegral_congr_fun hSm hcongr, integral_sub h6 hsw, integral_add h5 hUi,
    integral_add hP hU0, integral_const_mul, hf.mass, h2 hUi]
  ring

/-- The seller's expected profit from a direct mechanism. -/
noncomputable def nonlinearProfit {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearMechanism S) : ℝ :=
  ∫ θ in S, (m.t θ - c * m.q θ) * f θ

/-- The expected profit exists. -/
def NonlinearProfitIntegrable {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearMechanism S) : Prop :=
  IntegrableOn (fun θ => (m.t θ - c * m.q θ) * f θ) S

/-- For an incentive-compatible and individually rational mechanism whose expected profit exists,
the expected utility of the buyer exists as well, as soon as the largest possible surplus of each
type has an integrable upper bound `B`. -/
theorem nonlinear_utility_integrable {f ν B : ℝ → ℝ} {S : Set ℝ} {lo c : ℝ}
    (hf : NonlinearDensity f S lo) (hν : NonlinearUtility ν)
    (hB : IntegrableOn (fun θ => B θ * f θ) S)
    (hBb : ∀ θ ∈ S, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B θ) {m : NonlinearMechanism S}
    (hIC : NonlinearIC ν m) (hIR : NonlinearIR ν m) (hP : NonlinearProfitIntegrable f c m) :
    IntegrableOn (fun θ => (∫ x in lo..θ, ν (m.q x)) * f θ) S := by
  have hSm := hf.typeSet.measurableSet
  obtain ⟨hw, hU⟩ := (nonlinear_ic_iff_aux hf.typeSet (fun θ => ν (m.q θ)) m.t).1 hIC
  have hw0 : ∀ θ ∈ S, 0 ≤ ν (m.q θ) := fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)
  have hlo := hIR lo hf.typeSet.lo_mem
  have hii : ∀ θ ∈ S, IntervalIntegrable (fun x => ν (m.q x)) volume lo θ := fun θ hθ =>
    (hw.mono (by
      rw [Set.uIcc_of_le (hf.typeSet.lo_le θ hθ)]
      exact hf.typeSet.Icc_subset hθ)).intervalIntegrable
  have hm : MonotoneOn (fun θ => ∫ x in lo..θ, ν (m.q x)) S := by
    intro x hx y hy hxy
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii x hx)
      ((hii x hx).symm.trans (hii y hy))]
    have : 0 ≤ ∫ s in x..y, ν (m.q s) := intervalIntegral.integral_nonneg hxy fun s hs =>
      hw0 s (hf.typeSet.ord.out hx hy hs)
    linarith
  refine Integrable.mono' (hB.sub hP)
    ((aemeasurable_restrict_of_monotoneOn hSm hm).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
  have h0 : 0 ≤ ∫ x in lo..θ, ν (m.q x) :=
    intervalIntegral.integral_nonneg (hf.typeSet.lo_le θ hθ) fun x hx =>
      hw0 x (hf.typeSet.Icc_subset hθ hx)
  have hfp := hf.pos θ hθ
  rw [Real.norm_of_nonneg (mul_nonneg h0 hfp.le)]
  have h1 := hU θ hθ
  have h2 := hBb θ hθ (m.q θ) (m.q_nonneg θ hθ)
  simp only [nonlinearSurplus] at h1 h2
  simp only [Pi.sub_apply]
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hfp.le

/-- **Optimality for a general interval of types.** Suppose `q⋆ ≥ 0` is increasing on `S` and solves
for every type the first-order condition with the virtual value as weight, and
`t⋆(θ) = θ ν(q⋆(θ)) - ∫_{lo}^{θ} ν(q⋆(x)) dx`. If the largest surplus of each type has an integrable
upper bound `B`, then `(q⋆, t⋆)` is incentive compatible, individually rational, has an expected
profit, and is at least as good as every other such mechanism; and any mechanism that does equally
well agrees with it, in quantity and transfer, for almost every type. -/
theorem nonlinear_optimal {f ν B : ℝ → ℝ} {S : Set ℝ} {lo c : ℝ}
    (hf : NonlinearDensity f S lo) (hν : NonlinearUtility ν) (hc : 0 < c)
    (hB : IntegrableOn (fun θ => B θ * f θ) S)
    (hBb : ∀ θ ∈ S, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B θ) (ms : NonlinearMechanism S)
    (hmono : MonotoneOn ms.q S)
    (hfoc : ∀ θ ∈ S, NonlinearFOC ν c (nonlinearVirtual f S θ) (ms.q θ))
    (ht : ∀ θ ∈ S, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    NonlinearIC ν ms ∧ NonlinearIR ν ms ∧ NonlinearProfitIntegrable f c ms ∧
    ∀ m : NonlinearMechanism S, NonlinearIC ν m → NonlinearIR ν m →
      NonlinearProfitIntegrable f c m → nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict S), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) := by
  have hSm := hf.typeSet.measurableSet
  have hae : ∀ {p : ℝ → Prop}, (∀ θ ∈ S, p θ) → ∀ᵐ θ ∂(volume.restrict S), p θ := fun h =>
    (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall h)
  have hw : MonotoneOn (fun θ => ν (ms.q θ)) S :=
    (nonlinear_monotone_iff hν.strictMono ms.q_nonneg).2 hmono
  have hw0 : ∀ θ ∈ S, 0 ≤ ν (ms.q θ) := fun θ hθ => hν.nonneg (ms.q_nonneg θ hθ)
  have hlo : ms.t lo = lo * ν (ms.q lo) := by
    have := ht lo hf.typeSet.lo_mem
    rw [intervalIntegral.integral_same] at this
    linarith
  have hIC : NonlinearIC ν ms := by
    refine (equation_2_18 hf.typeSet hν.strictMono ms).2 ⟨hmono, fun θ hθ => ?_⟩
    rw [ht θ hθ, hlo]
    ring
  have hIR : NonlinearIR ν ms := (equation_2_19 hf.typeSet hν hIC).2 hlo.le
  have hUs : ∀ θ ∈ S, θ * ν (ms.q θ) - ms.t θ = 0 + ∫ x in lo..θ, ν (ms.q x) := by
    intro θ hθ
    rw [ht θ hθ]
    ring
  -- the surplus of the candidate is integrable
  have hqm := (aemeasurable_restrict_of_monotoneOn hSm hmono (μ := volume)).aestronglyMeasurable
  have hwm := (aemeasurable_restrict_of_monotoneOn hSm hw (μ := volume)).aestronglyMeasurable
  have hvs0 : ∀ θ ∈ S, 0 ≤ nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ := by
    intro θ hθ
    have h : nonlinearSurplus ν c (nonlinearVirtual f S θ) 0 ≤
        nonlinearSurplus ν c (nonlinearVirtual f S θ) (ms.q θ) :=
      (claim_2_3_foc_iff_max hν hc (ms.q_nonneg θ hθ)).1 (hfoc θ hθ) (Set.mem_Ici.2 le_rfl)
    simpa [nonlinearSurplus, hν.zero] using h
  have hle : ∀ θ ∈ S, nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ ≤
      θ * ν (ms.q θ) - c * ms.q θ := fun θ hθ =>
    sub_le_sub_right (mul_le_mul_of_nonneg_right (nonlinearVirtual_le hf hθ) (hw0 θ hθ)) _
  have hsi : IntegrableOn (fun θ => (θ * ν (ms.q θ) - c * ms.q θ) * f θ) S := by
    refine Integrable.mono' hB
      (((aestronglyMeasurable_id.mul hwm).sub (hqm.const_mul c)).mul
        hf.integrable.aestronglyMeasurable) (hae fun θ hθ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ((hvs0 θ hθ).trans (hle θ hθ)) (hf.pos θ hθ).le)]
    exact mul_le_mul_of_nonneg_right (hBb θ hθ _ (ms.q_nonneg θ hθ)) (hf.pos θ hθ).le
  have hsf : ∀ θ ∈ S, ν (ms.q θ) * (1 - nonlinearCDF f S θ) =
      (θ * ν (ms.q θ) - c * ms.q θ) * f θ -
        (nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ := by
    intro θ hθ
    have := (hf.pos θ hθ).ne'
    unfold nonlinearVirtual
    field_simp
    ring
  have hcdf : AEStronglyMeasurable (nonlinearCDF f S) (volume.restrict S) := by
    refine (aemeasurable_restrict_of_monotoneOn hSm fun x _ y _ hxy => ?_).aestronglyMeasurable
    refine setIntegral_mono_set (hf.integrable.mono_set Set.inter_subset_right) ?_
      (Set.inter_subset_inter_left S (Set.Iic_subset_Iic.2 hxy)).eventuallyLE
    exact (ae_restrict_iff' (measurableSet_Iic.inter hSm)).2
      (Filter.Eventually.of_forall fun z hz => (hf.pos z hz.2).le)
  have hsurv : IntegrableOn (fun θ => ν (ms.q θ) * (1 - nonlinearCDF f S θ)) S := by
    refine Integrable.mono' hsi (hwm.mul (aestronglyMeasurable_const.sub hcdf))
      (hae fun θ hθ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 θ hθ) (sub_nonneg.2 (nonlinearCDF_le_one hf θ))),
      hsf θ hθ]
    have := mul_nonneg (hvs0 θ hθ) (hf.pos θ hθ).le
    linarith
  have hUi := (equation_2_23 hf hw hw0).1.2 hsurv
  have hPs : NonlinearProfitIntegrable f c ms := by
    refine (hsi.sub hUi).congr_fun (fun θ hθ => ?_) hSm
    simp only [Pi.sub_apply]
    rw [ht θ hθ]
    ring
  obtain ⟨hvi, hve⟩ := equation_2_24 (k := fun θ => c * ms.q θ) hf hw hw0 hUs hUi hPs
  refine ⟨hIC, hIR, hPs, fun m h1 h2 h3 => ?_⟩
  obtain ⟨hmw, hmU⟩ := (nonlinear_ic_iff_aux hf.typeSet (fun θ => ν (m.q θ)) m.t).1 h1
  have hmU' := nonlinear_utility_integrable hf hν hB hBb h1 h2 h3
  obtain ⟨hmi, hme⟩ := equation_2_24 (k := fun θ => c * m.q θ) hf hmw
    (fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)) hmU hmU' h3
  have hU0 := h2 lo hf.typeSet.lo_mem
  have hpt : ∀ θ ∈ S, (nonlinearVirtual f S θ * ν (m.q θ) - c * m.q θ) * f θ ≤
      (nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ := fun θ hθ =>
    mul_le_mul_of_nonneg_right
      ((claim_2_3_foc_iff_max hν hc (ms.q_nonneg θ hθ)).1 (hfoc θ hθ)
        (Set.mem_Ici.2 (m.q_nonneg θ hθ))) (hf.pos θ hθ).le
  have hint := setIntegral_mono_on hmi hvi hSm hpt
  have e1 : nonlinearProfit f c m = _ := hme
  have e2 : nonlinearProfit f c ms = _ := hve
  refine ⟨by rw [e1, e2]; linarith, fun heq => ?_⟩
  rw [e1, e2] at heq
  have hd0 : ∫ θ in S, ((nonlinearVirtual f S θ * ν (ms.q θ) - c * ms.q θ) * f θ -
      (nonlinearVirtual f S θ * ν (m.q θ) - c * m.q θ) * f θ) = 0 := by
    rw [integral_sub hvi hmi]
    linarith
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (hae fun θ hθ => sub_nonneg.2 (hpt θ hθ)) (hvi.sub hmi)).1 hd0
  have hq : ∀ᵐ θ ∂(volume.restrict S), m.q θ = ms.q θ := by
    filter_upwards [hz, hae fun θ hθ => hθ] with θ h hθ
    by_contra hne
    have h4 := claim_2_3_max_strict hν hc (ms.q_nonneg θ hθ) (hfoc θ hθ) (m.q_nonneg θ hθ) hne
    have h5 := mul_lt_mul_of_pos_right h4 (hf.pos θ hθ)
    simp only [nonlinearSurplus] at h5
    simp only [Pi.zero_apply] at h
    linarith
  filter_upwards [hq, hae fun θ hθ => hθ] with θ h hθ
  refine ⟨h, ?_⟩
  have h6 : ∫ x in lo..θ, ν (m.q x) = ∫ x in lo..θ, ν (ms.q x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h7 := (ae_restrict_iff' hSm).1 hq
    filter_upwards [h7] with x hx hxm
    rw [Set.uIoc_of_le (hf.typeSet.lo_le θ hθ)] at hxm
    rw [hx (hf.typeSet.Icc_subset hθ ⟨hxm.1.le, hxm.2⟩)]
  have h8 := hmU θ hθ
  have h9 := hUs θ hθ
  rw [h6, h] at h8
  have h10 : lo * ν (m.q lo) - m.t lo = 0 := by linarith
  rw [h10] at h8
  linarith

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal nonlinear pricing

Börgers, Section 2.3, pp. 18-24: the model with types in `[lo, hi]`, Assumption 2.1,
Proposition 2.6, the absence of distortion at the top and the downward distortion below it.

`NonlinearPrintedModel` has the assumptions exactly as printed. `NonlinearModel` is weaker (the
slope of `ν` at zero may be infinite, as in Example 2.1) and the results are proved for it.
Expected profits of incentive-compatible mechanisms always exist on `[lo, hi]`, so the optimum is
over all incentive-compatible and individually rational direct mechanisms, without conditions of
measurability, integrability or boundedness.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The nonlinear pricing model with types in `[lo, hi]`. The last two fields say that the largest
type's marginal willingness to pay is above the marginal cost `c` at some positive quantity and
below it at another one. -/
structure NonlinearModel (ν f : ℝ → ℝ) (c lo hi : ℝ) : Prop where
  cost_pos : 0 < c
  lo_lt_hi : lo < hi
  utility : NonlinearUtility ν
  density : NonlinearDensity f (Set.Icc lo hi) lo
  top_trades : ∃ x, 0 < x ∧ c < hi * deriv ν x
  top_finite : ∃ x, 0 < x ∧ hi * deriv ν x < c

/-- The assumptions of Section 2.3 as printed on pp. 18-19, with `ν₁ = ν'`, `ν₂ = ν''`:
`hi ν'(0) > c`, and `hi ν'(q)` has a limit below `c` as `q → ∞`. -/
structure NonlinearPrintedModel (ν ν₁ ν₂ f : ℝ → ℝ) (c lo hi : ℝ) : Prop where
  cost_pos : 0 < c
  lo_lt_hi : lo < hi
  utility : NonlinearSmoothUtility ν ν₁ ν₂
  density : NonlinearDensity f (Set.Icc lo hi) lo
  top_trades : c < hi * ν₁ 0
  top_finite : ∃ L, Filter.Tendsto (fun q => hi * ν₁ q) Filter.atTop (nhds L) ∧ L < c

/-- The printed assumptions imply the weaker ones. -/
theorem NonlinearPrintedModel.toModel {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) : NonlinearModel ν f c lo hi := by
  refine ⟨h.cost_pos, h.lo_lt_hi, h.utility.toUtility, h.density, ?_, ?_⟩
  · have ht : Filter.Tendsto ν₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν₁ 0)) :=
      (h.utility.continuousOn₁ 0 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self
    obtain ⟨x, hx, hx0⟩ := (((ht.const_mul hi).eventually (lt_mem_nhds h.top_trades)).and
      self_mem_nhdsWithin).exists
    exact ⟨x, hx0, by rwa [(h.utility.hasDerivAt hx0).deriv]⟩
  · obtain ⟨L, hL, hLc⟩ := h.top_finite
    obtain ⟨x, hx, hx0⟩ := ((hL.eventually (gt_mem_nhds hLc)).and
      (Filter.eventually_gt_atTop 0)).exists
    exact ⟨x, hx0, by rwa [(h.utility.hasDerivAt hx0).deriv]⟩

/-- On `[lo, hi]` the distribution function is `F(θ) = ∫_{lo}^{θ} f`. -/
theorem nonlinearCDF_Icc (f : ℝ → ℝ) {lo hi θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    nonlinearCDF f (Set.Icc lo hi) θ = ∫ x in lo..θ, f x := by
  have h := nonlinear_integral_Iic (nonlinearTypeSet_Icc (hθ.1.trans hθ.2)) f hθ
  rwa [Measure.restrict_restrict measurableSet_Iic] at h

/-- The virtual value on `[lo, hi]` in the notation of the book. -/
theorem nonlinearVirtual_Icc (f : ℝ → ℝ) {lo hi θ : ℝ} (hθ : θ ∈ Set.Icc lo hi) :
    nonlinearVirtual f (Set.Icc lo hi) θ = θ - (1 - ∫ x in lo..θ, f x) / f θ := by
  rw [nonlinearVirtual, nonlinearCDF_Icc f hθ]

/-- **Assumption 2.1** (Börgers, p. 23), "regularity": the virtual value `θ - (1 - F(θ)) / f(θ)`
is (weakly) increasing on `[lo, hi]`. -/
def NonlinearRegular (f : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  MonotoneOn (fun θ => θ - (1 - ∫ x in lo..θ, f x) / f θ) (Set.Icc lo hi)

/-- Regularity in terms of `nonlinearVirtual`. -/
theorem nonlinearRegular_iff (f : ℝ → ℝ) (lo hi : ℝ) :
    NonlinearRegular f lo hi ↔
      MonotoneOn (nonlinearVirtual f (Set.Icc lo hi)) (Set.Icc lo hi) := by
  constructor <;> intro h x hx y hy hxy
  · rw [nonlinearVirtual_Icc f hx, nonlinearVirtual_Icc f hy]
    exact h hx hy hxy
  · have := h hx hy hxy
    rwa [nonlinearVirtual_Icc f hx, nonlinearVirtual_Icc f hy] at this

/-- The highest type has `F(hi) = 1`. -/
theorem nonlinearCDF_top {f : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hf : NonlinearDensity f (Set.Icc lo hi) lo) : ∫ x in lo..hi, f x = 1 := by
  rw [intervalIntegral.integral_of_le hlh, ← integral_Icc_eq_integral_Ioc, hf.mass]

/-- Every type below the highest has `F(θ) < 1`. -/
theorem nonlinearCDF_lt_one {f : ℝ → ℝ} {lo hi θ : ℝ} (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    (hθ : θ ∈ Set.Icc lo hi) (hlt : θ < hi) : ∫ x in lo..θ, f x < 1 := by
  have hi1 : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, IntervalIntegrable f volume a b :=
    fun a ha b hb => (hf.integrable.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hθ.1.trans hθ.2⟩
  have hhi : hi ∈ Set.Icc lo hi := ⟨hθ.1.trans hθ.2, le_rfl⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi1 lo hlo θ hθ) (hi1 θ hθ hi hhi)
  rw [nonlinearCDF_top hlo.2 hf] at h1
  have h2 : 0 < ∫ x in θ..hi, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi1 θ hθ hi hhi)
      (fun x hx => hf.pos x ⟨hθ.1.trans hx.1.le, hx.2.le⟩) hlt
  linarith

/-- (Börgers, p. 23.) A sufficient condition for regularity is an increasing hazard rate
`f(θ) / (1 - F(θ))`. At the highest type the rate is infinite, so the condition is on `[lo, hi)`. -/
theorem claim_2_3_hazard_rate {f : ℝ → ℝ} {lo hi : ℝ} (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    (h : MonotoneOn (fun θ => f θ / (1 - ∫ x in lo..θ, f x)) (Set.Ico lo hi)) :
    NonlinearRegular f lo hi := by
  intro x hx y hy hxy
  change x - (1 - ∫ s in lo..x, f s) / f x ≤ y - (1 - ∫ s in lo..y, f s) / f y
  rcases hy.2.eq_or_lt with rfl | hy1
  · have h1 : ∫ s in lo..y, f s = 1 := nonlinearCDF_top (hx.1.trans hx.2) hf
    have h2 := nonlinearVirtual_le hf hx
    rw [nonlinearVirtual_Icc f hx] at h2
    rw [h1]
    simp only [sub_self, zero_div, sub_zero]
    linarith
  · have h1 := h ⟨hx.1, hxy.trans_lt hy1⟩ ⟨hy.1, hy1⟩ hxy
    have h2 := sub_pos.2 (nonlinearCDF_lt_one hf hx (hxy.trans_lt hy1))
    have h3 := sub_pos.2 (nonlinearCDF_lt_one hf hy hy1)
    have h4 := one_div_le_one_div_of_le (div_pos (hf.pos x hx) h2) h1
    simp only [one_div, inv_div] at h4
    linarith

/-- A monotone function times an integrable one is integrable on `[lo, hi]`. -/
theorem nonlinear_mono_mul_integrable {g f : ℝ → ℝ} {lo hi : ℝ}
    (hg : MonotoneOn g (Set.Icc lo hi)) (hf : IntegrableOn f (Set.Icc lo hi)) :
    IntegrableOn (fun θ => g θ * f θ) (Set.Icc lo hi) := by
  refine Integrable.bdd_mul (c := |g lo| + |g hi|) hf
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
  have h1 := hg ⟨le_rfl, hθ.1.trans hθ.2⟩ hθ hθ.1
  have h2 := hg hθ ⟨hθ.1.trans hθ.2, le_rfl⟩ hθ.2
  rw [Real.norm_eq_abs, abs_le]
  have h3 := neg_abs_le (g lo)
  have h4 := le_abs_self (g hi)
  have h5 := abs_nonneg (g lo)
  have h6 := abs_nonneg (g hi)
  constructor <;> linarith

/-- On `[lo, hi]` the expected profit of every incentive-compatible mechanism exists, although the
book places no bound on quantities. -/
theorem nonlinear_profit_integrable {ν f : ℝ → ℝ} {c lo hi : ℝ} (hν : NonlinearUtility ν)
    (hf : IntegrableOn f (Set.Icc lo hi)) {m : NonlinearMechanism (Set.Icc lo hi)}
    (hm : NonlinearIC ν m) : NonlinearProfitIntegrable f c m := by
  rcases le_or_gt lo hi with hlh | hlh
  swap
  · simp [NonlinearProfitIntegrable, Set.Icc_eq_empty (not_le.2 hlh)]
  have hq := ((equation_2_18 (nonlinearTypeSet_Icc hlh) hν.strictMono m).1 hm).1
  have hw := (nonlinear_monotone_iff hν.strictMono m.q_nonneg).2 hq
  have hU : MonotoneOn (fun θ => θ * ν (m.q θ) - m.t θ) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hm y hy x hx
    have h2 := mul_nonneg (sub_nonneg.2 hxy) (hν.nonneg (m.q_nonneg x hx))
    simp only
    linarith
  have h1 := nonlinear_mono_mul_integrable (g := fun θ => θ) (fun _ _ _ _ h => h)
    (nonlinear_mono_mul_integrable hw hf)
  have h2 := nonlinear_mono_mul_integrable hU hf
  have h3 := (nonlinear_mono_mul_integrable hq hf).const_mul c
  refine ((h1.sub h2).sub h3).congr_fun (fun θ _ => ?_) measurableSet_Icc
  simp only [Pi.sub_apply]
  ring

/-- For each type the surplus is bounded by the largest surplus with the highest type. -/
theorem NonlinearModel.surplus_bound {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi) :
    ∃ B, ∀ θ ∈ Set.Icc lo hi, ∀ x, 0 ≤ x → nonlinearSurplus ν c θ x ≤ B := by
  obtain ⟨q, ⟨hq, hfoc⟩, -⟩ := claim_2_3_foc_exists h.utility h.cost_pos h.top_finite le_rfl
  refine ⟨nonlinearSurplus ν c hi q, fun θ hθ x hx => ?_⟩
  refine le_trans ?_ ((claim_2_3_foc_iff_max h.utility h.cost_pos hq).1 hfoc (Set.mem_Ici.2 hx))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hθ.2 (h.utility.nonneg hx)) _

/-- **Expected profit is expected virtual surplus** (Börgers, (2.22)-(2.24), pp. 20-21), for every
incentive-compatible mechanism on `[lo, hi]`; the utility of the lowest type is subtracted, and
(2.20) makes it zero. -/
theorem claim_2_3_virtual_surplus {ν f : ℝ → ℝ} {c lo hi : ℝ} (hlh : lo ≤ hi)
    (hν : NonlinearUtility ν) (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    {m : NonlinearMechanism (Set.Icc lo hi)} (hm : NonlinearIC ν m) :
    nonlinearProfit f c m = (∫ θ in Set.Icc lo hi,
      (ν (m.q θ) * (θ - (1 - ∫ x in lo..θ, f x) / f θ) - c * m.q θ) * f θ) -
        (lo * ν (m.q lo) - m.t lo) := by
  obtain ⟨hw, hU⟩ :=
    (nonlinear_ic_iff_aux (nonlinearTypeSet_Icc hlh) (fun θ => ν (m.q θ)) m.t).1 hm
  have hw0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ ν (m.q θ) := fun θ hθ => hν.nonneg (m.q_nonneg θ hθ)
  have hUm : MonotoneOn (fun θ => ∫ x in lo..θ, ν (m.q x)) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hU x hx
    have h2 := hU y hy
    have h3 := hm y hy x hx
    have h4 := mul_nonneg (sub_nonneg.2 hxy) (hw0 x hx)
    simp only at h1 h2 ⊢
    linarith
  have h := (equation_2_24 (k := fun θ => c * m.q θ) hf hw hw0 hU
    (nonlinear_mono_mul_integrable hUm hf.integrable)
    (nonlinear_profit_integrable hν hf.integrable hm)).2
  refine h.trans (congrArg (· - _) (setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_))
  rw [nonlinearVirtual_Icc f hθ]
  ring

/-- **Equation (2.20)** (Börgers, p. 20). At an optimum the lowest type gets utility zero: from any
incentive-compatible and individually rational mechanism, raising all transfers by the utility of
the lowest type gives such a mechanism with utility zero for that type, and raises expected profit
by exactly that utility. -/
theorem equation_2_20 {ν f : ℝ → ℝ} {c lo hi : ℝ} (hlh : lo ≤ hi)
    (hν : NonlinearUtility ν) (hf : NonlinearDensity f (Set.Icc lo hi) lo)
    {m : NonlinearMechanism (Set.Icc lo hi)} (hm : NonlinearIC ν m) :
    ∃ m' : NonlinearMechanism (Set.Icc lo hi), m'.q = m.q ∧ NonlinearIC ν m' ∧ NonlinearIR ν m' ∧
      m'.t lo = lo * ν (m'.q lo) ∧
      nonlinearProfit f c m' = nonlinearProfit f c m + (lo * ν (m.q lo) - m.t lo) := by
  have hIC : NonlinearIC ν (⟨m.q, fun θ => m.t θ + (lo * ν (m.q lo) - m.t lo), m.q_nonneg⟩ :
      NonlinearMechanism (Set.Icc lo hi)) := fun θ hθ θ' hθ' => by
    have := hm θ hθ θ' hθ'
    simp only
    linarith
  refine ⟨⟨m.q, fun θ => m.t θ + (lo * ν (m.q lo) - m.t lo), m.q_nonneg⟩, rfl, hIC,
    (equation_2_19 (nonlinearTypeSet_Icc hlh) hν hIC).2 (by simp), by simp, ?_⟩
  rw [claim_2_3_virtual_surplus hlh hν hf hIC, claim_2_3_virtual_surplus hlh hν hf hm]
  simp only
  ring

/-- **Proposition 2.6 without assuming a finite slope of `ν` at zero** (Börgers, p. 24). In the
regular model, any mechanism that solves the pointwise first-order condition with the virtual
value as weight, with transfers `t(θ) = θ ν(q(θ)) - ∫_{lo}^{θ} ν(q(x)) dx`, is incentive compatible
and individually rational, and maximises expected profit among all such direct mechanisms; every
other optimal mechanism agrees with it for almost every type. -/
theorem proposition_2_6_general {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (hreg : NonlinearRegular f lo hi) (ms : NonlinearMechanism (Set.Icc lo hi))
    (hfoc : ∀ θ ∈ Set.Icc lo hi,
      NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ))
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    MonotoneOn ms.q (Set.Icc lo hi) ∧ NonlinearIC ν ms ∧ NonlinearIR ν ms ∧
    ∀ m : NonlinearMechanism (Set.Icc lo hi), NonlinearIC ν m → NonlinearIR ν m →
      nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) := by
  obtain ⟨B, hB⟩ := h.surplus_bound
  have hmono : MonotoneOn ms.q (Set.Icc lo hi) := fun x hx y hy hxy =>
    claim_2_3_monotone_in_weight h.utility h.cost_pos (ms.q_nonneg x hx) (ms.q_nonneg y hy)
      (hfoc x hx) (hfoc y hy) (hreg hx hy hxy)
  obtain ⟨h1, h2, -, h4⟩ := nonlinear_optimal (B := fun _ => B) h.density h.utility h.cost_pos
    (h.density.integrable.const_mul B) hB ms hmono
    (fun θ hθ => by rw [nonlinearVirtual_Icc f hθ]; exact hfoc θ hθ) ht
  exact ⟨hmono, h1, h2, fun m hm hm' =>
    h4 m hm hm' (nonlinear_profit_integrable h.utility h.density.integrable hm)⟩

/-- **Proposition 2.6, existence.** A mechanism as described in the proposition exists, and its
quantity schedule is unique on `[lo, hi]`. -/
theorem proposition_2_6_exists {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi) :
    (∃ ms : NonlinearMechanism (Set.Icc lo hi), (∀ θ ∈ Set.Icc lo hi,
        NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ)) ∧
      ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) ∧
    ∀ θ ∈ Set.Icc lo hi,
      ∃! q, 0 ≤ q ∧ NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q := by
  have hex : ∀ θ ∈ Set.Icc lo hi,
      ∃! q, 0 ≤ q ∧ NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q := by
    intro θ hθ
    refine claim_2_3_foc_exists h.utility h.cost_pos h.top_finite ?_
    have := nonlinearVirtual_le h.density hθ
    rw [nonlinearVirtual_Icc f hθ] at this
    exact this.trans hθ.2
  refine ⟨?_, hex⟩
  choose! q hq _ using hex
  exact ⟨⟨q, fun θ => θ * ν (q θ) - ∫ x in lo..θ, ν (q x), fun θ hθ => (hq θ hθ).1⟩,
    fun θ hθ => (hq θ hθ).2, fun θ _ => rfl⟩

/-- **Proposition 2.6** (Börgers, p. 24), with the printed assumptions and conditions. Suppose `F`
is regular and (i) `q(θ) = 0` if `ν'(0) (θ - (1 - F(θ)) / f(θ)) ≤ c`, (ii)
`ν'(q(θ)) (θ - (1 - F(θ)) / f(θ)) = c` otherwise, and
`t(θ) = θ ν(q(θ)) - ∫_{lo}^{θ} ν(q(x)) dx`. Then `q` is increasing, `(q, t)` is incentive compatible
and individually rational and maximises expected profit among all such direct mechanisms, and
every maximiser agrees with it for almost every type. -/
theorem proposition_2_6 {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) (hreg : NonlinearRegular f lo hi)
    (ms : NonlinearMechanism (Set.Icc lo hi))
    (hq0 : ∀ θ ∈ Set.Icc lo hi, ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) ≤ c → ms.q θ = 0)
    (hq1 : ∀ θ ∈ Set.Icc lo hi, c < ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) →
      ν₁ (ms.q θ) * (θ - (1 - ∫ x in lo..θ, f x) / f θ) = c)
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x)) :
    MonotoneOn ms.q (Set.Icc lo hi) ∧ NonlinearIC ν ms ∧ NonlinearIR ν ms ∧
    ∀ m : NonlinearMechanism (Set.Icc lo hi), NonlinearIC ν m → NonlinearIR ν m →
      nonlinearProfit f c m ≤ nonlinearProfit f c ms ∧
      (nonlinearProfit f c m = nonlinearProfit f c ms →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), m.q θ = ms.q θ ∧ m.t θ = ms.t θ) :=
  proposition_2_6_general h.toModel hreg ms
    (fun θ hθ => (claim_2_3_foc_printed h.utility h.cost_pos (ms.q_nonneg θ hθ)).2
      ⟨hq0 θ hθ, hq1 θ hθ⟩) ht

/-- **Existence of the schedule of Proposition 2.6 under the printed assumptions** (Börgers,
pp. 22-23): conditions (i) and (ii) determine exactly one quantity for every type. -/
theorem proposition_2_6_schedule {ν ν₁ ν₂ f : ℝ → ℝ} {c lo hi : ℝ}
    (h : NonlinearPrintedModel ν ν₁ ν₂ f c lo hi) :
    ∀ θ ∈ Set.Icc lo hi, ∃! q, 0 ≤ q ∧
      (ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) ≤ c → q = 0) ∧
      (c < ν₁ 0 * (θ - (1 - ∫ x in lo..θ, f x) / f θ) →
        ν₁ q * (θ - (1 - ∫ x in lo..θ, f x) / f θ) = c) := by
  intro θ hθ
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := (proposition_2_6_exists h.toModel).2 θ hθ
  exact ⟨q, ⟨h1, (claim_2_3_foc_printed h.utility h.cost_pos h1).1 h2⟩, fun y hy =>
    h3 y ⟨hy.1, (claim_2_3_foc_printed h.utility h.cost_pos hy.1).2 hy.2⟩⟩

/-- **The first best** (Börgers, pp. 22 and 24). If the seller observes the type `θ`, no quantity
`q ≥ 0` and transfer `t` that type `θ` accepts give a profit above the maximal surplus, and the
quantity `q⋆` that maximises the surplus, sold for `θ ν(q⋆)`, attains it. -/
theorem claim_2_3_observable {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {c θ qs : ℝ} (hc : 0 < c)
    (hqs : 0 ≤ qs) (h : NonlinearFOC ν c θ qs) :
    (∀ q t, 0 ≤ q → 0 ≤ θ * ν q - t → t - c * q ≤ nonlinearSurplus ν c θ qs) ∧
      0 ≤ θ * ν qs - θ * ν qs ∧ θ * ν qs - c * qs = nonlinearSurplus ν c θ qs := by
  refine ⟨fun q t hq ht => ?_, by simp, rfl⟩
  have h1 : nonlinearSurplus ν c θ q ≤ nonlinearSurplus ν c θ qs :=
    (claim_2_3_foc_iff_max hν hc hqs).1 h (Set.mem_Ici.2 hq)
  simp only [nonlinearSurplus] at h1 ⊢
  linarith

/-- **No distortion at the top**, (2.33) (Börgers, p. 24). In a schedule that solves the
pointwise problem, the highest type buys a positive quantity with `hi ν'(q(hi)) = c`, which is the
unique first-best quantity for that type. -/
theorem claim_2_3_no_distortion_top {ν f : ℝ → ℝ} {c lo hi q : ℝ} (h : NonlinearModel ν f c lo hi)
    (hq : 0 ≤ q) (hfoc : NonlinearFOC ν c (hi - (1 - ∫ x in lo..hi, f x) / f hi) q) :
    0 < q ∧ hi * deriv ν q = c ∧
      ∀ x, 0 ≤ x → x ≠ q → nonlinearSurplus ν c hi x < nonlinearSurplus ν c hi q := by
  rw [nonlinearCDF_top h.lo_lt_hi.le h.density, sub_self, zero_div, sub_zero] at hfoc
  have hst := fun x hx hne => claim_2_3_max_strict h.utility h.cost_pos hq hfoc (x := x) hx hne
  rcases hfoc with ⟨-, h1⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, hlt⟩ := h.top_trades
    exact absurd (h1 x hx) (not_le.2 hlt)
  · exact ⟨h1, h2, hst⟩

/-- **Downward distortion** (Börgers, pp. 24-25). Every type gets at most the first-best quantity,
and every type below the highest that buys a positive quantity gets strictly less than it. -/
theorem claim_2_3_downward_distortion {ν f : ℝ → ℝ} {c lo hi θ q qF : ℝ}
    (h : NonlinearModel ν f c lo hi) (hθ : θ ∈ Set.Icc lo hi) (hq : 0 ≤ q) (hqF : 0 ≤ qF)
    (hfoc : NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) q) (hF : NonlinearFOC ν c θ qF) :
    q ≤ qF ∧ (θ < hi → 0 < q → q < qF) := by
  have hle := nonlinearVirtual_le h.density hθ
  rw [nonlinearVirtual_Icc f hθ] at hle
  have h1 := claim_2_3_monotone_in_weight h.utility h.cost_pos hq hqF hfoc hF hle
  refine ⟨h1, fun hlt hpos => lt_of_le_of_ne h1 ?_⟩
  rintro rfl
  have h2 := div_pos (sub_pos.2 (nonlinearCDF_lt_one h.density hθ hlt)) (h.density.pos θ hθ)
  rcases hfoc with ⟨h3, -⟩ | ⟨-, h3⟩
  · exact hpos.ne' h3
  rcases hF with ⟨h4, -⟩ | ⟨-, h4⟩
  · exact hpos.ne' h4
  have h5 : (1 - ∫ x in lo..θ, f x) / f θ * deriv ν q = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact h2.ne' h6
  · rw [h6, mul_zero] at h4
    exact h.cost_pos.ne h4

/-- (Börgers, p. 18.) A larger `θ` means a larger willingness to pay `θ ν(q)` for every positive
quantity, and a larger marginal willingness to pay `θ ν'(q)`. -/
theorem claim_2_3_willingness_to_pay {ν ν₁ ν₂ : ℝ → ℝ} (hν : NonlinearSmoothUtility ν ν₁ ν₂)
    {θ θ' q : ℝ} (hθ : θ < θ') : (0 < q → θ * ν q < θ' * ν q) ∧ (0 ≤ q → θ * ν₁ q < θ' * ν₁ q) := by
  refine ⟨fun hq => mul_lt_mul_of_pos_right hθ ?_,
    fun hq => mul_lt_mul_of_pos_right hθ (hν.pos q hq)⟩
  have := hν.toUtility.strictMono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
  rwa [hν.zero] at this

/-- (Börgers, p. 22.) The term `(1 - F(θ)) / f(θ)` that is subtracted from the type in the virtual
surplus is positive for every type below the highest and zero for the highest. -/
theorem claim_2_3_information_rent {f : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hf : NonlinearDensity f (Set.Icc lo hi) lo) :
    (∀ θ ∈ Set.Icc lo hi, θ < hi → 0 < (1 - ∫ x in lo..θ, f x) / f θ) ∧
      (1 - ∫ x in lo..hi, f x) / f hi = 0 := by
  refine ⟨fun θ hθ hlt => div_pos (sub_pos.2 (nonlinearCDF_lt_one hf hθ hlt)) (hf.pos θ hθ), ?_⟩
  rw [nonlinearCDF_top hlh hf, sub_self, zero_div]

/-- The uniform density on `[0, 1]`. -/
theorem nonlinearDensity_uniform : NonlinearDensity (fun _ => 1) (Set.Icc 0 1) 0 where
  typeSet := nonlinearTypeSet_Icc zero_le_one
  integrable := integrableOn_const (by simp)
  pos _ _ := one_pos
  mass := by simp

/-- **Equation (2.34)** (Börgers, p. 25). For uniform types on `[0, 1]` the virtual value is
`2θ - 1`. -/
theorem equation_2_34 (θ : ℝ) : θ - (1 - ∫ _ in (0 : ℝ)..θ, (1 : ℝ)) / 1 = 2 * θ - 1 := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The uniform distribution on `[0, 1]` satisfies Assumption 2.1. -/
theorem nonlinearRegular_uniform : NonlinearRegular (fun _ => 1) 0 1 := by
  intro x _ y _ hxy
  simp only [equation_2_34]
  linarith

/-- A concrete instance of all printed assumptions of Section 2.3: `ν(q) = 1 - 1 / (1 + q)`,
`c = 1/2`, uniform types on `[0, 1]`. -/
theorem nonlinearPrintedModel_instance :
    NonlinearPrintedModel (fun q => 1 - (1 + q)⁻¹) (fun q => ((1 + q) ^ 2)⁻¹)
      (fun q => -2 * ((1 + q) ^ 3)⁻¹) (fun _ => 1) (1 / 2) 0 1 where
  cost_pos := by norm_num
  lo_lt_hi := one_pos
  utility := nonlinearSmoothUtility_instance
  density := nonlinearDensity_uniform
  top_trades := by norm_num
  top_finite := by
    refine ⟨0, ?_, by norm_num⟩
    simp only [one_mul]
    exact ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).inv_tendsto_atTop

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing with random quantities

Börgers, Section 2.3, p. 19 and note 7, p. 30. The book considers only deterministic quantities and
cites a proof that this is without loss of optimality under Assumption 2.1. Here a mechanism may
give each type a lottery over quantities. Replacing every lottery by its certainty equivalent leaves
all incentives unchanged and saves costs, so deterministic mechanisms suffice even without
Assumption 2.1.
-/

namespace Borgers.Screening

open MeasureTheory

/-- A direct mechanism with random quantities: each type `θ` of `S` gets a quantity drawn from the
probability distribution `κ θ` on `[0, ∞)`, with a finite mean, and pays `t θ`. -/
structure NonlinearStochasticMechanism (S : Set ℝ) where
  κ : ℝ → Measure ℝ
  t : ℝ → ℝ
  prob : ∀ θ ∈ S, IsProbabilityMeasure (κ θ)
  nonneg : ∀ θ ∈ S, ∀ᵐ q ∂(κ θ), 0 ≤ q
  mean : ∀ θ ∈ S, Integrable (fun q => q) (κ θ)

/-- Incentive compatibility with random quantities. -/
def NonlinearStochasticIC {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearStochasticMechanism S) : Prop :=
  ∀ θ ∈ S, ∀ θ' ∈ S, θ * (∫ q, ν q ∂(m.κ θ')) - m.t θ' ≤ θ * (∫ q, ν q ∂(m.κ θ)) - m.t θ

/-- Individual rationality with random quantities. -/
def NonlinearStochasticIR {S : Set ℝ} (ν : ℝ → ℝ) (m : NonlinearStochasticMechanism S) : Prop :=
  ∀ θ ∈ S, 0 ≤ θ * (∫ q, ν q ∂(m.κ θ)) - m.t θ

/-- Expected profit with random quantities. -/
noncomputable def nonlinearStochasticProfit {S : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (m : NonlinearStochasticMechanism S) : ℝ :=
  ∫ θ in S, (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ

/-- A concave utility with `ν(0) = 0` grows at most linearly: `ν(q) ≤ ν(1) (1 + q)`. -/
theorem nonlinear_utility_le_affine {ν : ℝ → ℝ} (hν : NonlinearUtility ν) {q : ℝ} (hq : 0 ≤ q) :
    ν q ≤ ν 1 * (1 + q) := by
  have h1 : 0 ≤ ν 1 := hν.nonneg zero_le_one
  rcases le_or_gt q 1 with h | h
  · have := hν.strictMono.monotoneOn (Set.mem_Ici.2 hq) (Set.mem_Ici.2 zero_le_one) h
    nlinarith
  · have hq0 : 0 < q := by linarith
    have h2 := hν.strictConcave.concaveOn.2 (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (le_refl (0 : ℝ)))
      (inv_nonneg.2 hq) (sub_nonneg.2 (inv_le_one_of_one_le₀ h.le)) (by ring)
    simp only [smul_eq_mul, hν.zero, mul_zero, add_zero, inv_mul_cancel₀ hq0.ne'] at h2
    have h3 : ν q ≤ q * ν 1 := by
      have := mul_le_mul_of_nonneg_left h2 hq
      rwa [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at this
    nlinarith

/-- **Certainty equivalent.** For a lottery on `[0, ∞)` with finite mean there is a sure quantity
with the same utility `ν`, and it is at most the mean of the lottery. -/
theorem nonlinear_certainty_equivalent {ν : ℝ → ℝ} (hν : NonlinearUtility ν) (κ : Measure ℝ)
    [IsProbabilityMeasure κ] (h0 : ∀ᵐ q ∂κ, 0 ≤ q) (hm : Integrable (fun q => q) κ) :
    ∃ q, 0 ≤ q ∧ ν q = ∫ x, ν x ∂κ ∧ q ≤ ∫ x, x ∂κ := by
  have hmem : ∀ᵐ q ∂κ, q ∈ Set.Ici (0 : ℝ) := h0
  have hmeas : AEStronglyMeasurable ν κ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact hν.cont.aestronglyMeasurable measurableSet_Ici
  have hi : Integrable ν κ := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hm).const_mul (ν 1)) hmeas ?_
    filter_upwards [h0] with q hq
    rw [Real.norm_of_nonneg (hν.nonneg hq)]
    exact nonlinear_utility_le_affine hν hq
  have hE : 0 ≤ ∫ x, x ∂κ := integral_nonneg_of_ae h0
  have hW : 0 ≤ ∫ x, ν x ∂κ := integral_nonneg_of_ae (by
    filter_upwards [h0] with q hq using hν.nonneg hq)
  have hJ : ∫ x, ν x ∂κ ≤ ν (∫ x, x ∂κ) :=
    hν.strictConcave.concaveOn.le_map_integral hν.cont isClosed_Ici hmem hm hi
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc hE (hν.cont.mono Set.Icc_subset_Ici_self)
    (show ∫ x, ν x ∂κ ∈ Set.Icc (ν 0) (ν (∫ x, x ∂κ)) from ⟨by rwa [hν.zero], hJ⟩)
  exact ⟨q, hq.1, he, hq.2⟩

/-- **Deterministic mechanisms suffice** (Börgers, note 7, p. 30, stated there under Assumption 2.1
with a reference). For every incentive-compatible and individually rational mechanism with random
quantities whose expected profit exists there is a deterministic one with the same transfers, the
same utility for every type, and at least the same expected profit. Assumption 2.1 is not needed. -/
theorem claim_2_3_deterministic {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (m : NonlinearStochasticMechanism (Set.Icc lo hi)) (hIC : NonlinearStochasticIC ν m)
    (hIR : NonlinearStochasticIR ν m)
    (hP : IntegrableOn (fun θ => (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ) (Set.Icc lo hi)) :
    ∃ d : NonlinearMechanism (Set.Icc lo hi), d.t = m.t ∧
      (∀ θ ∈ Set.Icc lo hi, ν (d.q θ) = ∫ q, ν q ∂(m.κ θ)) ∧ NonlinearIC ν d ∧ NonlinearIR ν d ∧
      nonlinearStochasticProfit f c m ≤ nonlinearProfit f c d := by
  have hex : ∀ θ ∈ Set.Icc lo hi,
      ∃ q, 0 ≤ q ∧ ν q = ∫ x, ν x ∂(m.κ θ) ∧ q ≤ ∫ x, x ∂(m.κ θ) := fun θ hθ => by
    have := m.prob θ hθ
    exact nonlinear_certainty_equivalent h.utility (m.κ θ) (m.nonneg θ hθ) (m.mean θ hθ)
  choose! q hq0 hq1 hq2 using hex
  have hdIC : NonlinearIC ν (⟨q, m.t, hq0⟩ : NonlinearMechanism (Set.Icc lo hi)) := by
    intro θ hθ θ' hθ'
    simp only
    rw [hq1 θ hθ, hq1 θ' hθ']
    exact hIC θ hθ θ' hθ'
  refine ⟨⟨q, m.t, hq0⟩, rfl, hq1, hdIC, fun θ hθ => ?_, ?_⟩
  · simp only
    rw [hq1 θ hθ]
    exact hIR θ hθ
  · refine setIntegral_mono_on hP
      (nonlinear_profit_integrable h.utility h.density.integrable hdIC) measurableSet_Icc
      fun θ hθ => ?_
    have := mul_le_mul_of_nonneg_left (hq2 θ hθ) h.cost_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) (h.density.pos θ hθ).le

/-- **The mechanism of Proposition 2.6 is optimal among mechanisms with random quantities**
(Börgers, note 7, p. 30). -/
theorem claim_2_3_note_7 {ν f : ℝ → ℝ} {c lo hi : ℝ} (h : NonlinearModel ν f c lo hi)
    (hreg : NonlinearRegular f lo hi) (ms : NonlinearMechanism (Set.Icc lo hi))
    (hfoc : ∀ θ ∈ Set.Icc lo hi,
      NonlinearFOC ν c (θ - (1 - ∫ x in lo..θ, f x) / f θ) (ms.q θ))
    (ht : ∀ θ ∈ Set.Icc lo hi, ms.t θ = θ * ν (ms.q θ) - ∫ x in lo..θ, ν (ms.q x))
    (m : NonlinearStochasticMechanism (Set.Icc lo hi)) (hIC : NonlinearStochasticIC ν m)
    (hIR : NonlinearStochasticIR ν m)
    (hP : IntegrableOn (fun θ => (m.t θ - c * ∫ q, q ∂(m.κ θ)) * f θ) (Set.Icc lo hi)) :
    nonlinearStochasticProfit f c m ≤ nonlinearProfit f c ms := by
  obtain ⟨d, -, -, h1, h2, h3⟩ := claim_2_3_deterministic h m hIC hIR hP
  exact h3.trans ((proposition_2_6_general h hreg ms hfoc ht).2.2.2 d h1 h2).1

/-- A deterministic mechanism as one with random quantities. -/
noncomputable def nonlinearDirac {S : Set ℝ} (m : NonlinearMechanism S) :
    NonlinearStochasticMechanism S where
  κ θ := Measure.dirac (m.q θ)
  t := m.t
  prob _ _ := inferInstance
  nonneg θ hθ := by rw [ae_dirac_eq]; exact m.q_nonneg θ hθ
  mean _ _ := integrable_dirac (by simp)

/-- The embedding of deterministic mechanisms preserves incentives and expected profit. -/
theorem nonlinearDirac_spec {S : Set ℝ} {ν f : ℝ → ℝ} {c : ℝ} (m : NonlinearMechanism S) :
    (NonlinearStochasticIC ν (nonlinearDirac m) ↔ NonlinearIC ν m) ∧
      (NonlinearStochasticIR ν (nonlinearDirac m) ↔ NonlinearIR ν m) ∧
      nonlinearStochasticProfit f c (nonlinearDirac m) = nonlinearProfit f c m := by
  simp [NonlinearStochasticIC, NonlinearIC, NonlinearStochasticIR, NonlinearIR,
    nonlinearStochasticProfit, nonlinearProfit, nonlinearDirac, integral_dirac]

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing: Example 2.1

Börgers, pp. 25-26, equations (2.34)-(2.40): `c = 1`, `ν(q) = √q`, types uniform on `[0, 1]`. The
optimal schedule, the transfers, the tariff `t(q) = q/2 + √q/2` that implements them, and the
quantity discount.

`√q` has an infinite slope at zero, so the example does not satisfy the assumptions stated on p. 18
(`example_2_1_outside_assumptions`); Proposition 2.6 is applied in its general form.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The square root has the properties of `ν` used in Section 2.3. -/
theorem nonlinearUtility_sqrt : NonlinearUtility Real.sqrt where
  zero := Real.sqrt_zero
  cont := Real.continuous_sqrt.continuousOn
  strictMono := Real.strictMonoOn_sqrt
  strictConcave := Real.strictConcaveOn_sqrt
  diff _ hq := (Real.hasDerivAt_sqrt hq.ne').differentiableAt

/-- The slope of `√` at a positive quantity. -/
theorem nonlinear_deriv_sqrt {q : ℝ} (hq : 0 < q) : deriv Real.sqrt q = 1 / (2 * √q) :=
  (Real.hasDerivAt_sqrt hq.ne').deriv

/-- `ν(q) = √q` is not differentiable at zero, so Example 2.1 is outside the assumptions of p. 18
(`ν` twice differentiable at every `q ≥ 0`), whatever functions are taken as derivatives. -/
theorem example_2_1_outside_assumptions : ¬ ∃ ν₁ ν₂, NonlinearSmoothUtility Real.sqrt ν₁ ν₂ := by
  rintro ⟨ν₁, ν₂, h⟩
  have h0 := h.pos 0 le_rfl
  have hy : 0 < 1 / (2 * (ν₁ 0 + 1)) := by positivity
  have hx : 0 < (1 / (2 * (ν₁ 0 + 1))) ^ 2 := by positivity
  have h1 := h.strictAntiOn₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  rw [← (h.hasDerivAt hx).deriv, nonlinear_deriv_sqrt hx, Real.sqrt_sq hy.le] at h1
  have h2 : 1 / (2 * (1 / (2 * (ν₁ 0 + 1)))) = ν₁ 0 + 1 := by field_simp
  linarith

/-- The data of Example 2.1 satisfy the assumptions of the general model. -/
theorem nonlinearModel_sqrt : NonlinearModel Real.sqrt (fun _ => 1) 1 0 1 where
  cost_pos := one_pos
  lo_lt_hi := one_pos
  utility := nonlinearUtility_sqrt
  density := nonlinearDensity_uniform
  top_trades := by
    refine ⟨(1 / 4) ^ 2, by norm_num, ?_⟩
    rw [nonlinear_deriv_sqrt (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  top_finite := by
    refine ⟨1, one_pos, ?_⟩
    rw [nonlinear_deriv_sqrt one_pos, Real.sqrt_one]
    norm_num

/-- The mechanism of Example 2.1: types up to `1/2` buy nothing and pay nothing; a type `θ > 1/2`
buys `(θ - 1/2)²` and pays `θ²/2 - 1/8`. -/
noncomputable def nonlinearSqrtMechanism : NonlinearMechanism (Set.Icc 0 1) where
  q θ := if θ ≤ 1 / 2 then 0 else (θ - 1 / 2) ^ 2
  t θ := if θ ≤ 1 / 2 then 0 else 1 / 2 * θ ^ 2 - 1 / 8
  q_nonneg θ _ := by split_ifs <;> positivity

/-- Types up to `1/2` buy nothing. -/
theorem nonlinearSqrt_low {θ : ℝ} (h : θ ≤ 1 / 2) : nonlinearSqrtMechanism.q θ = 0 := by
  simp only [nonlinearSqrtMechanism, h, ↓reduceIte]

/-- Types above `1/2` buy `(θ - 1/2)²`. -/
theorem nonlinearSqrt_high {θ : ℝ} (h : 1 / 2 < θ) :
    nonlinearSqrtMechanism.q θ = (θ - 1 / 2) ^ 2 := by
  simp only [nonlinearSqrtMechanism, not_le.2 h, ↓reduceIte]

/-- The utility from the quantity: `√(q(θ)) = max(θ - 1/2, 0)`. -/
theorem nonlinearSqrt_utility (θ : ℝ) :
    √(nonlinearSqrtMechanism.q θ) = max (θ - 1 / 2) 0 := by
  simp only [nonlinearSqrtMechanism]
  split_ifs with h
  · rw [Real.sqrt_zero, max_eq_right (by linarith)]
  · push Not at h
    rw [Real.sqrt_sq (by linarith), max_eq_left (by linarith)]

/-- The integral in (2.37). -/
theorem nonlinearSqrt_integral {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in (0 : ℝ)..θ, √(nonlinearSqrtMechanism.q x) =
      if θ ≤ 1 / 2 then 0 else (θ - 1 / 2) ^ 2 / 2 := by
  simp only [nonlinearSqrt_utility]
  have hz : ∀ b, 0 ≤ b → b ≤ 1 / 2 → ∫ x in (0 : ℝ)..b, max (x - 1 / 2) 0 = 0 := by
    intro b hb0 hb
    have h0 : ∫ x in (0 : ℝ)..b, max (x - 1 / 2) 0 = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb0] at hx
      exact max_eq_right (by linarith [hx.2])
    rw [h0, intervalIntegral.integral_zero]
  split_ifs with h
  · exact hz θ hθ h
  · push Not at h
    have hc : Continuous fun x : ℝ => max (x - 1 / 2) 0 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) θ), hz _ (by norm_num) le_rfl, zero_add]
    have : ∫ x in (1 / 2 : ℝ)..θ, max (x - 1 / 2) 0 = ∫ x in (1 / 2 : ℝ)..θ, (x - 1 / 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h.le] at hx
      exact max_eq_left (by linarith [hx.1])
    rw [this, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    ring

/-- The conditions of Proposition 2.6 hold for the mechanism of Example 2.1 ((2.35)-(2.37),
pp. 25-26). -/
theorem example_2_1_conditions :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, NonlinearFOC Real.sqrt 1
      (θ - (1 - ∫ _ in (0 : ℝ)..θ, (1 : ℝ)) / 1) (nonlinearSqrtMechanism.q θ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, nonlinearSqrtMechanism.t θ =
      θ * √(nonlinearSqrtMechanism.q θ) - ∫ x in (0 : ℝ)..θ, √(nonlinearSqrtMechanism.q x) := by
  refine ⟨fun θ _ => ?_, fun θ hθ => ?_⟩
  · rw [equation_2_34]
    rcases le_or_gt θ (1 / 2) with h | h
    · refine Or.inl ⟨nonlinearSqrt_low h, fun x hx => ?_⟩
      have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * θ - 1 ≤ 0)
        (nonlinear_deriv_nonneg nonlinearUtility_sqrt hx)
      linarith
    · have h0 : 0 < θ - 1 / 2 := by linarith
      rw [nonlinearSqrt_high h]
      refine Or.inr ⟨by positivity, ?_⟩
      rw [nonlinear_deriv_sqrt (by positivity), Real.sqrt_sq h0.le]
      rw [mul_one_div, div_eq_one_iff_eq (by linarith)]
      ring
  · rw [nonlinearSqrt_integral hθ.1, nonlinearSqrt_utility]
    simp only [nonlinearSqrtMechanism]
    split_ifs with h
    · rw [max_eq_right (by linarith)]
      ring
    · push Not at h
      rw [max_eq_left (by linarith)]
      ring

/-- **Example 2.1** (Börgers, pp. 25-26). The mechanism with `q(θ) = 0`, `t(θ) = 0` for `θ ≤ 1/2`
and `q(θ) = (θ - 1/2)²`, `t(θ) = θ²/2 - 1/8` for `θ > 1/2` is incentive compatible and individually
rational, maximises expected profit among all such direct mechanisms, and every maximiser agrees
with it for almost every type. -/
theorem example_2_1 :
    NonlinearIC Real.sqrt nonlinearSqrtMechanism ∧ NonlinearIR Real.sqrt nonlinearSqrtMechanism ∧
    ∀ m : NonlinearMechanism (Set.Icc 0 1), NonlinearIC Real.sqrt m → NonlinearIR Real.sqrt m →
      nonlinearProfit (fun _ => 1) 1 m ≤ nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism ∧
      (nonlinearProfit (fun _ => 1) 1 m = nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 1)),
          m.q θ = nonlinearSqrtMechanism.q θ ∧ m.t θ = nonlinearSqrtMechanism.t θ) :=
  (proposition_2_6_general nonlinearModel_sqrt nonlinearRegular_uniform nonlinearSqrtMechanism
    example_2_1_conditions.1 example_2_1_conditions.2).2

/-- **Equation (2.35)** (Börgers, p. 25): exactly the types `θ ≤ 1/2` buy nothing. -/
theorem equation_2_35 (θ : ℝ) : nonlinearSqrtMechanism.q θ = 0 ↔ θ ≤ 1 / 2 := by
  rcases le_or_gt θ (1 / 2) with h | h
  · exact ⟨fun _ => h, fun _ => nonlinearSqrt_low h⟩
  · rw [nonlinearSqrt_high h]
    refine ⟨fun h1 => ?_, fun h1 => absurd h1 (not_le.2 h)⟩
    have : 0 < (θ - 1 / 2) ^ 2 := pow_pos (by linarith) 2
    linarith

/-- The optimal expected profit in Example 2.1 is `1/24` (not stated in the book). -/
theorem example_2_1_profit :
    nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism = 1 / 24 := by
  let g : ℝ → ℝ := fun θ => if θ ≤ 1 / 2 then 0 else 1 / 2 * θ ^ 2 - 1 / 8 - (θ - 1 / 2) ^ 2
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro x rfl
    norm_num
  have h1 : nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism = ∫ θ in (0 : ℝ)..1, g θ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    simp only [nonlinearSqrtMechanism, g]
    split_ifs <;> ring
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2))
      (hg.intervalIntegrable (1 / 2) 1)]
  have h2 : ∫ θ in (0 : ℝ)..(1 / 2), g θ = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [g, hx.2, ↓reduceIte]
  have h3 : ∫ θ in (1 / 2 : ℝ)..1, g θ =
      ∫ θ in (1 / 2 : ℝ)..1, (1 / 2 * θ - 1 / 2 * θ ^ 2 + (1 / 2 * θ - 3 / 8)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [g]
    split_ifs with h
    · have : x = 1 / 2 := le_antisymm h hx.1
      subst this
      norm_num
    · ring
  rw [h2, h3, intervalIntegral.integral_zero]
  have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt
      (fun θ : ℝ => 1 / 2 * θ ^ 2 - 1 / 6 * θ ^ 3 - 3 / 8 * θ)
      (1 / 2 * x - 1 / 2 * x ^ 2 + (1 / 2 * x - 3 / 8)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (1 / 2)).sub
      ((hasDerivAt_pow 3 x).const_mul (1 / 6))).sub ((hasDerivAt_id x).const_mul (3 / 8))
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The tariff of Example 2.1: the price `q/2 + √q/2` of the quantity `q`. -/
noncomputable def nonlinearSqrtTariff (q : ℝ) : ℝ := 1 / 2 * q + 1 / 2 * √q

/-- **Equation (2.38)** (Börgers, p. 26): for `q > 0` the type that buys `q` is `√q + 1/2`. -/
theorem equation_2_38 {q θ : ℝ} (hq : 0 < q) :
    nonlinearSqrtMechanism.q θ = q ↔ θ = √q + 1 / 2 := by
  have hs := Real.sqrt_pos.2 hq
  constructor
  · intro h
    have h1 := nonlinearSqrt_utility θ
    rw [h] at h1
    rcases max_choice (θ - 1 / 2) 0 with h2 | h2 <;> rw [h2] at h1 <;> linarith
  · rintro rfl
    rw [nonlinearSqrt_high (by linarith), add_sub_cancel_right, Real.sq_sqrt hq.le]

/-- **Equation (2.39)** (Börgers, p. 26): the optimal transfers are the tariff
`t(q) = q/2 + √q/2`, evaluated at the quantity bought. -/
theorem equation_2_39 (θ : ℝ) :
    nonlinearSqrtMechanism.t θ = nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) := by
  rw [nonlinearSqrtTariff, nonlinearSqrt_utility]
  simp only [nonlinearSqrtMechanism]
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    ring
  · push Not at h
    rw [max_eq_left (by linarith)]
    ring

/-- **The optimal nonlinear pricing scheme** (Börgers, p. 26). The quantities bought are exactly
those in `[0, 1/4]`, and when the buyer may choose any quantity in `[0, 1/4]` at the tariff
`q/2 + √q/2`, the unique best choice of type `θ` is the quantity `q(θ)` of the optimal mechanism. -/
theorem claim_2_3_tariff :
    nonlinearSqrtMechanism.q '' Set.Icc 0 1 = Set.Icc 0 (1 / 4) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) (1 / 4), q ≠ nonlinearSqrtMechanism.q θ →
      θ * √q - nonlinearSqrtTariff q < θ * √(nonlinearSqrtMechanism.q θ) -
        nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) := by
  constructor
  · ext q
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨nonlinearSqrtMechanism.q_nonneg θ hθ, ?_⟩
      simp only [nonlinearSqrtMechanism]
      split_ifs with h
      · norm_num
      · nlinarith [hθ.2]
    · intro hq
      rcases hq.1.eq_or_lt with rfl | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (equation_2_35 0).2 (by norm_num)⟩
      · refine ⟨√q + 1 / 2, ⟨by positivity, ?_⟩, (equation_2_38 h).2 rfl⟩
        have : √q ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hq.2]⟩
        linarith
  · intro θ _ q hq hne
    have hs := Real.sq_sqrt hq.1
    have hs0 := Real.sqrt_nonneg q
    have hq' := nonlinearSqrt_utility θ
    have hs1 : √(nonlinearSqrtMechanism.q θ) ^ 2 = nonlinearSqrtMechanism.q θ :=
      Real.sq_sqrt (by simp only [nonlinearSqrtMechanism]; split_ifs <;> positivity)
    have hne' : √q ≠ max (θ - 1 / 2) 0 := by
      intro h
      rw [← hq'] at h
      rw [h] at hs
      exact hne (hs.symm.trans hs1)
    have e1 : θ * √q - nonlinearSqrtTariff q = (θ - 1 / 2) * √q - √q ^ 2 / 2 := by
      rw [nonlinearSqrtTariff, hs]
      ring
    have e2 : θ * √(nonlinearSqrtMechanism.q θ) - nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) =
        (θ - 1 / 2) * √(nonlinearSqrtMechanism.q θ) - √(nonlinearSqrtMechanism.q θ) ^ 2 / 2 := by
      rw [nonlinearSqrtTariff, hs1]
      ring
    rw [e1, e2, hq']
    rcases le_total (θ - 1 / 2) 0 with h | h
    · rw [max_eq_right h] at hne' ⊢
      have h1 : 0 < √q := lt_of_le_of_ne hs0 (Ne.symm hne')
      have h2 := mul_nonpos_of_nonpos_of_nonneg h hs0
      have h3 := pow_pos h1 2
      linarith
    · rw [max_eq_left h] at hne' ⊢
      have h1 := sq_pos_of_ne_zero (sub_ne_zero.2 hne')
      linarith

/-- **Equation (2.40), quantity discount** (Börgers, p. 26): for `q > 0` the price per unit is
`1/2 + 1/(2√q)`, and it is strictly decreasing in `q`. -/
theorem equation_2_40 :
    (∀ q, 0 < q → nonlinearSqrtTariff q / q = 1 / 2 + 1 / (2 * √q)) ∧
      StrictAntiOn (fun q => nonlinearSqrtTariff q / q) (Set.Ioi 0) := by
  have h : ∀ q, 0 < q → nonlinearSqrtTariff q / q = 1 / 2 + 1 / (2 * √q) := by
    intro q hq
    have h1 := Real.sqrt_pos.2 hq
    have h2 := Real.sq_sqrt hq.le
    rw [nonlinearSqrtTariff]
    field_simp
    linear_combination h2
  refine ⟨h, fun x hx y hy hxy => ?_⟩
  simp only
  rw [h x hx, h y hy]
  have h1 := Real.sqrt_pos.2 hx
  have h2 := Real.sqrt_lt_sqrt (le_of_lt hx) hxy
  have := one_div_lt_one_div_of_lt (by linarith : 0 < 2 * √x) (by linarith : 2 * √x < 2 * √y)
  linarith

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear pricing with exponential types: Problem (d)

Börgers, Section 2.6, p. 30: the model of Section 2.3 with `ν(q) = q^α`, `0 < α < 1`, and types on
`[0, ∞)` with the exponential distribution. The virtual value is `θ - 1/lam`. The optimal schedule
is found for every `α`, and in closed form without powers for `α = 1/2`.

The problem asks whether the unbounded support causes a difficulty. It does not: the largest
surplus of each type grows like a power of `θ`, so its expectation exists. Hence the
positive part of the profit of any individually rational mechanism has a finite expectation
(`problem_2_d_profit_bound`), expected profit is a number or `-∞`, and among the mechanisms for
which it is a number the schedule found by the analysis of Section 2.3 is the best.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The power utility `q^α`, `0 < α < 1`, has the properties of `ν` used in Section 2.3. -/
theorem nonlinearUtility_rpow {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    NonlinearUtility (fun q => q ^ α) where
  zero := Real.zero_rpow h0.ne'
  cont := (Real.continuous_rpow_const h0.le).continuousOn
  strictMono _ hx _ _ hxy := Real.rpow_lt_rpow hx hxy h0
  strictConcave := Real.strictConcaveOn_rpow h0 h1
  diff _ hq := (Real.hasDerivAt_rpow_const (Or.inl hq.ne')).differentiableAt

/-- The quantity `(α w / c)^(1/(1-α))` that maximises `w q^α - c q` for a weight `w ≥ 0`. -/
noncomputable def nonlinearPowerQuantity (α c w : ℝ) : ℝ := (α * w / c) ^ (1 / (1 - α))

/-- The utility `q^α` of the pointwise optimal quantity. -/
theorem nonlinearPowerQuantity_utility {α c w : ℝ} (hα : 0 < α) (hc : 0 < c) (hw : 0 ≤ w) :
    nonlinearPowerQuantity α c w ^ α = (α / c) ^ (α / (1 - α)) * w ^ (α / (1 - α)) := by
  rw [nonlinearPowerQuantity, ← Real.rpow_mul (by positivity),
    ← Real.mul_rpow (by positivity) hw]
  congr 1 <;> ring

/-- The quantity `nonlinearPowerQuantity` solves the first-order condition. -/
theorem nonlinearPowerQuantity_foc {α c : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 0 < c) (w : ℝ) :
    NonlinearFOC (fun q => q ^ α) c w (nonlinearPowerQuantity α c (max w 0)) := by
  have hr : 0 < 1 - α := by linarith
  rcases le_or_gt w 0 with hw | hw
  · refine Or.inl ⟨?_, fun x hx => ?_⟩
    · rw [max_eq_right hw, nonlinearPowerQuantity, mul_zero, zero_div,
        Real.zero_rpow (by positivity)]
    · have := mul_nonpos_of_nonpos_of_nonneg hw
        (nonlinear_deriv_nonneg (nonlinearUtility_rpow h0 h1) hx)
      linarith
  · rw [max_eq_left hw.le]
    have hb : 0 < α * w / c := by positivity
    have hq : 0 < nonlinearPowerQuantity α c w := Real.rpow_pos_of_pos hb _
    refine Or.inr ⟨hq, ?_⟩
    rw [(Real.hasDerivAt_rpow_const (Or.inl hq.ne')).deriv, nonlinearPowerQuantity,
      ← Real.rpow_mul hb.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring, Real.rpow_neg_one]
    field_simp

/-- The exponential density `lam e^(-lam θ)`. -/
noncomputable def nonlinearExpDensity (lam θ : ℝ) : ℝ := lam * Real.exp (-lam * θ)

/-- The probability of the types above `a`. -/
theorem nonlinearExp_tail {lam : ℝ} (h : 0 < lam) (a : ℝ) :
    ∫ x in Set.Ici a, nonlinearExpDensity lam x = Real.exp (-lam * a) := by
  unfold nonlinearExpDensity
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- The exponential density is a density on `[0, ∞)`. -/
theorem nonlinearDensity_exp {lam : ℝ} (h : 0 < lam) :
    NonlinearDensity (nonlinearExpDensity lam) (Set.Ici 0) 0 where
  typeSet := nonlinearTypeSet_Ici 0
  integrable := (integrableOn_Ici_iff_integrableOn_Ioi).2
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul lam)
  pos _ _ := mul_pos h (Real.exp_pos _)
  mass := by rw [nonlinearExp_tail h, mul_zero, Real.exp_zero]

/-- (Börgers, p. 30.) `F(θ) = 1 - e^(-lam θ)` for `θ ≥ 0`. -/
theorem nonlinearCDF_exp {lam θ : ℝ} (h : 0 < lam) (hθ : 0 ≤ θ) :
    nonlinearCDF (nonlinearExpDensity lam) (Set.Ici 0) θ = 1 - Real.exp (-lam * θ) := by
  have h1 := nonlinear_survival (nonlinearDensity_exp h) θ
  rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.2 (Set.Ici_subset_Ici.2 hθ),
    nonlinearExp_tail h] at h1
  linarith

/-- The virtual value of the exponential distribution is `θ - 1/lam`; in particular Assumption 2.1
holds. -/
theorem nonlinearVirtual_exp {lam θ : ℝ} (h : 0 < lam) (hθ : 0 ≤ θ) :
    nonlinearVirtual (nonlinearExpDensity lam) (Set.Ici 0) θ = θ - 1 / lam := by
  rw [nonlinearVirtual, nonlinearCDF_exp h hθ, nonlinearExpDensity]
  have := (Real.exp_pos (-lam * θ)).ne'
  field_simp
  ring

/-- The integral of `max(x - a, 0)^r` from `0` to `θ`. -/
theorem nonlinear_integral_max_rpow {a r θ : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ x in (0 : ℝ)..θ, max (x - a) 0 ^ r = max (θ - a) 0 ^ (r + 1) / (r + 1) := by
  have hz : ∀ b, 0 ≤ b → b ≤ a → ∫ x in (0 : ℝ)..b, max (x - a) 0 ^ r = 0 := by
    intro b hb0 hb
    have h0 : ∫ x in (0 : ℝ)..b, max (x - a) 0 ^ r = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb0] at hx
      rw [max_eq_right (by linarith [hx.2]), Real.zero_rpow hr.ne']
    rw [h0, intervalIntegral.integral_zero]
  rcases le_or_gt θ a with h | h
  · rw [hz θ hθ h, max_eq_right (by linarith), Real.zero_rpow (by linarith), zero_div]
  · have hc : Continuous fun x : ℝ => max (x - a) 0 ^ r :=
      (Real.continuous_rpow_const hr.le).comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a θ), hz a ha le_rfl, zero_add]
    have h1 : ∫ x in a..θ, max (x - a) 0 ^ r = ∫ x in a..θ, (x - a) ^ r := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h.le] at hx
      rw [max_eq_left (by linarith [hx.1])]
    rw [h1, intervalIntegral.integral_comp_sub_right (fun x => x ^ r), sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      max_eq_left (by linarith)]

/-- The optimal mechanism of Problem (d). Types up to `1/lam` buy nothing. -/
noncomputable def nonlinearExpMechanism (lam c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    NonlinearMechanism (Set.Ici 0) where
  q θ := nonlinearPowerQuantity α c (max (θ - 1 / lam) 0)
  t θ := θ * nonlinearPowerQuantity α c (max (θ - 1 / lam) 0) ^ α -
    (1 - α) * (α / c) ^ (α / (1 - α)) * max (θ - 1 / lam) 0 ^ (1 / (1 - α))
  q_nonneg _ _ := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hα.le (le_max_right _ _)) hc.le) _

/-- **Problem 2.6 (d), the role of the unbounded support** (Börgers, p. 30). There is a function
`B`, with a finite expectation under the exponential distribution, that bounds the profit from
type `θ` in every individually rational mechanism. So expected profit is a number or `-∞`. -/
theorem problem_2_d_profit_bound {lam c α : ℝ} (hlam : 0 < lam) (hc : 0 < c) (h0 : 0 < α)
    (h1 : α < 1) :
    ∃ B : ℝ → ℝ, IntegrableOn (fun θ => B θ * nonlinearExpDensity lam θ) (Set.Ici 0) ∧
      (∀ θ ∈ Set.Ici (0 : ℝ), ∀ q, 0 ≤ q → nonlinearSurplus (fun q => q ^ α) c θ q ≤ B θ) ∧
      ∀ m : NonlinearMechanism (Set.Ici 0), NonlinearIR (fun q => q ^ α) m →
        ∀ θ ∈ Set.Ici (0 : ℝ), m.t θ - c * m.q θ ≤ B θ := by
  have hr : 0 < α / (1 - α) := div_pos h0 (by linarith)
  have hb : ∀ θ ∈ Set.Ici (0 : ℝ), ∀ q, 0 ≤ q → nonlinearSurplus (fun q => q ^ α) c θ q ≤
      (α / c) ^ (α / (1 - α)) * θ ^ (α / (1 - α) + 1) := by
    intro θ hθ q hq
    have hθ' : (0 : ℝ) ≤ θ := hθ
    have hf := nonlinearPowerQuantity_foc h0 h1 hc θ
    rw [max_eq_left hθ'] at hf
    have hq0 : 0 ≤ nonlinearPowerQuantity α c θ := Real.rpow_nonneg (by positivity) _
    have h2 : nonlinearSurplus (fun q => q ^ α) c θ q ≤
        nonlinearSurplus (fun q => q ^ α) c θ (nonlinearPowerQuantity α c θ) :=
      (claim_2_3_foc_iff_max (nonlinearUtility_rpow h0 h1) hc hq0).1 hf (Set.mem_Ici.2 hq)
    refine h2.trans ?_
    simp only [nonlinearSurplus]
    rw [nonlinearPowerQuantity_utility h0 hc hθ', Real.rpow_add_one' hθ' (by linarith)]
    have := mul_nonneg hc.le hq0
    linarith
  refine ⟨_, ?_, hb, fun m hm θ hθ => ?_⟩
  · have h2 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := α / (1 - α) + 1) (p := 1) (b := lam)
      (by linarith) one_pos hlam).const_mul ((α / c) ^ (α / (1 - α)) * lam)
    refine (integrableOn_Ici_iff_integrableOn_Ioi).2 
      (IntegrableOn.congr_fun h2 (fun x _ => ?_) measurableSet_Ioi)
    simp only [Real.rpow_one, nonlinearExpDensity]
    ring
  · have h2 := hb θ hθ (m.q θ) (m.q_nonneg θ hθ)
    have h3 := hm θ hθ
    simp only [nonlinearSurplus] at h2
    linarith

/-- **Problem 2.6 (d)** (Börgers, p. 30). With exponential types on `[0, ∞)`, `ν(q) = q^α` and cost
`c q`, the schedule `q(θ) = (α (θ - 1/lam) / c)^(1/(1-α))` for `θ > 1/lam`, `q(θ) = 0` for
`θ ≤ 1/lam`, with `t(θ) = θ q(θ)^α - (1-α) (α/c)^(α/(1-α)) (θ - 1/lam)^(1/(1-α))` (and `0` for
`θ ≤ 1/lam`), is incentive compatible, individually rational and has a finite expected profit. It
maximises expected profit among all such direct mechanisms, and every maximiser agrees with it
for almost every type. -/
theorem problem_2_d {lam c α : ℝ} (hlam : 0 < lam) (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    NonlinearIC (fun q => q ^ α) (nonlinearExpMechanism lam c α hc h0) ∧
    NonlinearIR (fun q => q ^ α) (nonlinearExpMechanism lam c α hc h0) ∧
    NonlinearProfitIntegrable (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) ∧
    ∀ m : NonlinearMechanism (Set.Ici 0), NonlinearIC (fun q => q ^ α) m →
      NonlinearIR (fun q => q ^ α) m → NonlinearProfitIntegrable (nonlinearExpDensity lam) c m →
      nonlinearProfit (nonlinearExpDensity lam) c m ≤
        nonlinearProfit (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) ∧
      (nonlinearProfit (nonlinearExpDensity lam) c m =
          nonlinearProfit (nonlinearExpDensity lam) c (nonlinearExpMechanism lam c α hc h0) →
        ∀ᵐ θ ∂(volume.restrict (Set.Ici 0)),
          m.q θ = (nonlinearExpMechanism lam c α hc h0).q θ ∧
          m.t θ = (nonlinearExpMechanism lam c α hc h0).t θ) := by
  have hν := nonlinearUtility_rpow h0 h1
  have hr : 0 < 1 - α := by linarith
  obtain ⟨B, hB, hBb, -⟩ := problem_2_d_profit_bound hlam hc h0 h1
  have hfoc : ∀ θ, NonlinearFOC (fun q => q ^ α) c (θ - 1 / lam)
      ((nonlinearExpMechanism lam c α hc h0).q θ) := fun θ =>
    nonlinearPowerQuantity_foc h0 h1 hc (θ - 1 / lam)
  refine nonlinear_optimal (nonlinearDensity_exp hlam) hν hc hB hBb _ (fun x hx y hy hxy => ?_)
    (fun θ hθ => ?_) fun θ hθ => ?_
  · exact claim_2_3_monotone_in_weight hν hc ((nonlinearExpMechanism lam c α hc h0).q_nonneg x hx)
      ((nonlinearExpMechanism lam c α hc h0).q_nonneg y hy) (hfoc x) (hfoc y)
      (sub_le_sub_right hxy _)
  · rw [nonlinearVirtual_exp hlam hθ]
    exact hfoc θ
  · have he : ∀ x, (nonlinearExpMechanism lam c α hc h0).q x ^ α =
        (α / c) ^ (α / (1 - α)) * max (x - 1 / lam) 0 ^ (α / (1 - α)) := fun x =>
      nonlinearPowerQuantity_utility h0 hc (le_max_right _ _)
    simp only [he]
    rw [intervalIntegral.integral_const_mul,
      nonlinear_integral_max_rpow (by positivity) (div_pos h0 hr) hθ, ← he]
    simp only [nonlinearExpMechanism]
    rw [show α / (1 - α) + 1 = 1 / (1 - α) by field_simp; ring]
    field_simp

/-- Types up to `1/lam` buy nothing and pay nothing. -/
theorem problem_2_d_excluded {lam c α θ : ℝ} (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1)
    (hθ : θ ≤ 1 / lam) : (nonlinearExpMechanism lam c α hc h0).q θ = 0 ∧
      (nonlinearExpMechanism lam c α hc h0).t θ = 0 := by
  have hr : 1 / (1 - α) ≠ 0 := one_div_ne_zero (by linarith)
  have hq : nonlinearPowerQuantity α c 0 = 0 := by
    rw [nonlinearPowerQuantity, mul_zero, zero_div, Real.zero_rpow hr]
  simp only [nonlinearExpMechanism]
  rw [max_eq_right (by linarith), hq, Real.zero_rpow hr, Real.zero_rpow h0.ne']
  simp

/-- **Problem 2.6 (d) for `α = 1/2`** (Börgers, p. 30): types `θ ≥ 1/lam` buy
`(θ - 1/lam)² / (4c²)` and pay `(θ² - 1/lam²) / (4c)`. -/
theorem problem_2_d_half {lam c θ : ℝ} (hc : 0 < c) (hθ : 1 / lam ≤ θ) :
    (nonlinearExpMechanism lam c (1 / 2) hc one_half_pos).q θ =
        (θ - 1 / lam) ^ 2 / (4 * c ^ 2) ∧
      (nonlinearExpMechanism lam c (1 / 2) hc one_half_pos).t θ =
        (θ ^ 2 - (1 / lam) ^ 2) / (4 * c) := by
  have hw : 0 ≤ θ - 1 / lam := by linarith
  have e1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have e2 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  constructor
  · simp only [nonlinearExpMechanism, nonlinearPowerQuantity]
    rw [max_eq_left hw, e1, Real.rpow_two]
    field_simp
    norm_num
    ring
  · simp only [nonlinearExpMechanism]
    rw [max_eq_left hw, nonlinearPowerQuantity_utility one_half_pos hc hw, e1, e2, Real.rpow_two,
      Real.rpow_one, Real.rpow_one]
    field_simp
    ring

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bundling: mechanisms and the seller's revenue

Börgers, Section 2.4, pp. 27-29. A seller has two indivisible goods, `A` and `B`, of value zero to
her. The buyer's utility is `I_A v_A + I_B v_B - t`, (2.41), and `(v_A, v_B)` is uniform on
`[0, 1]²`. This module defines the direct mechanisms, possibly random, and expresses expected
revenue through the buyer's utility `u`: it is the integral of `u` over the edges `v_A = 1` and
`v_B = 1` minus three times the integral of `u` over the square.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The unit square of valuations `(v_A, v_B)`. -/
def bundlingSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- A direct mechanism for two goods: the probabilities `qA`, `qB` of obtaining each good and the
expected transfer `t`, as functions of the reported valuations. Because utility is additive only
these two marginal probabilities matter. -/
structure BundlingMechanism where
  qA : ℝ × ℝ → ℝ
  qB : ℝ × ℝ → ℝ
  t : ℝ × ℝ → ℝ
  qA_mem : ∀ v ∈ bundlingSquare, qA v ∈ Set.Icc (0 : ℝ) 1
  qB_mem : ∀ v ∈ bundlingSquare, qB v ∈ Set.Icc (0 : ℝ) 1
  qA_meas : AEStronglyMeasurable qA (volume.restrict bundlingSquare)
  qB_meas : AEStronglyMeasurable qB (volume.restrict bundlingSquare)

/-- The buyer's utility under truthful reporting, (2.41) in expectation. -/
def BundlingMechanism.u (m : BundlingMechanism) (v : ℝ × ℝ) : ℝ :=
  v.1 * m.qA v + v.2 * m.qB v - m.t v

/-- Incentive compatibility. -/
def BundlingMechanism.IC (m : BundlingMechanism) : Prop :=
  ∀ v ∈ bundlingSquare, ∀ v' ∈ bundlingSquare,
    v.1 * m.qA v' + v.2 * m.qB v' - m.t v' ≤ m.u v

/-- Individual rationality. -/
def BundlingMechanism.IR (m : BundlingMechanism) : Prop := ∀ v ∈ bundlingSquare, 0 ≤ m.u v

/-- Expected revenue under the uniform distribution on the unit square. -/
noncomputable def BundlingMechanism.revenue (m : BundlingMechanism) : ℝ :=
  ∫ v in bundlingSquare, m.t v

/-- The uniform distribution on the square is the product of those on the sides. -/
theorem bundling_measure : (volume : Measure (ℝ × ℝ)).restrict bundlingSquare =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, bundlingSquare, Measure.volume_eq_prod]

/-- Slope bounds of the utility in the first valuation. -/
theorem BundlingMechanism.IC.slopeA {m : BundlingMechanism} (h : m.IC) {x x' y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x' - x) * m.qA (x, y) ≤ m.u (x', y) - m.u (x, y) ∧
      m.u (x', y) - m.u (x, y) ≤ (x' - x) * m.qA (x', y) := by
  have h1 := h (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩
  have h2 := h (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩
  simp only [BundlingMechanism.u] at h1 h2 ⊢
  constructor <;> linarith

/-- Slope bounds of the utility in the second valuation. -/
theorem BundlingMechanism.IC.slopeB {m : BundlingMechanism} (h : m.IC) {x y y' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) :
    (y' - y) * m.qB (x, y) ≤ m.u (x, y') - m.u (x, y) ∧
      m.u (x, y') - m.u (x, y) ≤ (y' - y) * m.qB (x, y') := by
  have h1 := h (x, y') ⟨hx, hy'⟩ (x, y) ⟨hx, hy⟩
  have h2 := h (x, y) ⟨hx, hy⟩ (x, y') ⟨hx, hy'⟩
  simp only [BundlingMechanism.u] at h1 h2 ⊢
  constructor <;> linarith

/-- The utility increases in the first valuation with slope between zero and one. -/
theorem BundlingMechanism.IC.lipA {m : BundlingMechanism} (h : m.IC) {x x' y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxx : x ≤ x') : 0 ≤ m.u (x', y) - m.u (x, y) ∧ m.u (x', y) - m.u (x, y) ≤ x' - x := by
  obtain ⟨h1, h2⟩ := h.slopeA hx hx' hy
  have h3 := mul_nonneg (sub_nonneg.2 hxx) (m.qA_mem (x, y) ⟨hx, hy⟩).1
  have h4 := mul_le_mul_of_nonneg_left (m.qA_mem (x', y) ⟨hx', hy⟩).2 (sub_nonneg.2 hxx)
  constructor <;> linarith

/-- The utility increases in the second valuation with slope between zero and one. -/
theorem BundlingMechanism.IC.lipB {m : BundlingMechanism} (h : m.IC) {x y y' : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hy' : y' ∈ Set.Icc (0 : ℝ) 1)
    (hyy : y ≤ y') : 0 ≤ m.u (x, y') - m.u (x, y) ∧ m.u (x, y') - m.u (x, y) ≤ y' - y := by
  obtain ⟨h1, h2⟩ := h.slopeB hx hy hy'
  have h3 := mul_nonneg (sub_nonneg.2 hyy) (m.qB_mem (x, y) ⟨hx, hy⟩).1
  have h4 := mul_le_mul_of_nonneg_left (m.qB_mem (x, y') ⟨hx, hy'⟩).2 (sub_nonneg.2 hyy)
  constructor <;> linarith

/-- The utility of an incentive-compatible mechanism is continuous on the square. -/
theorem BundlingMechanism.IC.continuousOn {m : BundlingMechanism} (h : m.IC) :
    ContinuousOn m.u bundlingSquare := by
  have hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |m.u (x, y) - m.u (x', y)| ≤ |x - x'| := by
    intro x hx x' hx' y hy
    rcases le_total x x' with hl | hl
    · have := h.lipA hx hx' hy hl
      rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
    · have := h.lipA hx' hx hy hl
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
      |m.u (x, y) - m.u (x, y')| ≤ |y - y'| := by
    intro x hx y hy y' hy'
    rcases le_total y y' with hl | hl
    · have := h.lipB hx hy hy' hl
      rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
    · have := h.lipB hx hy' hy hl
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  have hL : LipschitzOnWith 2 m.u bundlingSquare := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    have h1 := hA x hx x' hx' y hy
    have h2 := hB x' hx' y hy y' hy'
    have h3 := abs_sub_le (m.u (x, y)) (m.u (x', y)) (m.u (x', y'))
    have h4 : |x - x'| ≤ dist (x, y) (x', y') := le_max_left _ _
    have h5 : |y - y'| ≤ dist (x, y) (x', y') := le_max_right _ _
    rw [Real.dist_eq, NNReal.coe_ofNat]
    linarith
  exact hL.continuousOn

/-- Integration by parts on `[0, 1]`: if `p` is increasing and nonnegative and `U` has slopes
between the values of `p`, then `∫ x p(x) dx = U(1) - ∫ U`. -/
theorem bundling_parts {p U : ℝ → ℝ} (hp : MonotoneOn p (Set.Icc 0 1))
    (hp0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p x)
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      (y - x) * p x ≤ U y - U x ∧ U y - U x ≤ (y - x) * p y) :
    ∫ x in Set.Icc 0 1, x * p x = U 1 - ∫ x in Set.Icc 0 1, U x := by
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF := MWG.MechanismDesign.integral_eq_of_slope_bounds hp hU
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hpi : IntegrableOn p (Set.Icc 0 1) := hp.integrableOn_isCompact isCompact_Icc
  have hii : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable p volume a b :=
    fun a ha b hb => (hpi.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hUm : MonotoneOn U (Set.Icc 0 1) := fun x hx y hy hxy => by
    have := (hU x hx y hy hxy).1
    have := mul_nonneg (sub_nonneg.2 hxy) (hp0 x hx)
    linarith
  have hUi : IntegrableOn U (Set.Icc 0 1) := hUm.integrableOn_isCompact isCompact_Icc
  have hs := nonlinear_swap (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (g := fun _ => 1) (f := p)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => zero_le_one) (hae hp0)
    (Filter.Eventually.of_forall fun _ => (integrable_const (1 : ℝ)).integrableOn) hpi
  have e1 : (fun θ => (∫ _ in Set.Iic θ, (1 : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) * p θ)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun θ => θ * p θ := hae fun θ hθ => by
    beta_reduce
    rw [nonlinear_integral_Iic (nonlinearTypeSet_Icc zero_le_one) (fun _ => (1 : ℝ)) hθ]
    simp
  have e2 : (fun x => (1 : ℝ) * ∫ θ in Set.Ici x, p θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x => U 1 - U x := hae fun x hx => by
    have h2 : Set.Ici x ∩ Set.Icc 0 1 = Set.Icc x 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hx.1.trans hz.1, hz.2⟩⟩
    beta_reduce
    rw [Measure.restrict_restrict measurableSet_Ici, h2, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.2, one_mul, hF 1 h1m, hF x hx,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 ⟨le_rfl, zero_le_one⟩ x hx)
        (hii x hx 1 h1m)]
    ring
  have hi : Integrable (fun x => U 1 - U x) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const _).sub hUi
  have hs2 := hs.2 (hs.1.2 (hi.congr e2.symm))
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_sub (integrable_const _) hUi] at hs2
  rw [hs2]
  simp

/-- **Revenue in terms of the buyer's utility.** For an incentive-compatible mechanism, expected
revenue is `∫ u(1, y) dy + ∫ u(x, 1) dx - 3 ∫∫ u`. In particular it depends only on the
buyer's utility. -/
theorem bundling_revenue_eq {m : BundlingMechanism} (h : m.IC) :
    m.revenue = (∫ y in Set.Icc 0 1, m.u (1, y)) + (∫ x in Set.Icc 0 1, m.u (x, 1)) -
      3 * ∫ v in bundlingSquare, m.u v := by
  have hsm : MeasurableSet bundlingSquare := measurableSet_Icc.prod measurableSet_Icc
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict bundlingSquare) := by
    rw [bundling_measure]
    infer_instance
  have hui : IntegrableOn m.u bundlingSquare :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hb : ∀ (q z : ℝ × ℝ → ℝ), (∀ v ∈ bundlingSquare, q v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v ∈ bundlingSquare, z v ∈ Set.Icc (0 : ℝ) 1) → Measurable z →
      AEStronglyMeasurable q (volume.restrict bundlingSquare) →
      IntegrableOn (fun v => z v * q v) bundlingSquare := by
    intro q z hq hz hzm hqm
    refine Integrable.of_bound (hzm.aestronglyMeasurable.mul hqm) 1 ?_
    refine (ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hz v hv).1 (hq v hv).1)]
    exact (mul_le_of_le_one_left (hq v hv).1 (hz v hv).2).trans (hq v hv).2
  have hAi := hb m.qA Prod.fst m.qA_mem (fun v hv => hv.1) measurable_fst m.qA_meas
  have hBi := hb m.qB Prod.snd m.qB_mem (fun v hv => hv.2) measurable_snd m.qB_meas
  have h0 : m.revenue = (∫ v in bundlingSquare, v.1 * m.qA v) +
      (∫ v in bundlingSquare, v.2 * m.qB v) - ∫ v in bundlingSquare, m.u v := by
    have hAB : IntegrableOn (fun v => v.1 * m.qA v + v.2 * m.qB v) bundlingSquare := hAi.add hBi
    rw [← integral_add hAi hBi, ← integral_sub hAB hui]
    refine setIntegral_congr_fun hsm fun v _ => ?_
    simp only [BundlingMechanism.u]
    ring
  have hrow : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc 0 1, x * m.qA (x, y) =
      m.u (1, y) - ∫ x in Set.Icc 0 1, m.u (x, y) := by
    intro y hy
    refine bundling_parts (p := fun x => m.qA (x, y)) (U := fun x => m.u (x, y)) ?_
      (fun x hx => (m.qA_mem _ ⟨hx, hy⟩).1) fun x hx x' hx' _ => h.slopeA hx hx' hy
    intro x hx x' hx' hxx
    rcases hxx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := h.slopeA hx hx' hy
      exact le_of_mul_le_mul_left (this.1.trans this.2) (sub_pos.2 hlt)
  have hcol : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc 0 1, y * m.qB (x, y) =
      m.u (x, 1) - ∫ y in Set.Icc 0 1, m.u (x, y) := by
    intro x hx
    refine bundling_parts (p := fun y => m.qB (x, y)) (U := fun y => m.u (x, y)) ?_
      (fun y hy => (m.qB_mem _ ⟨hx, hy⟩).1) fun y hy y' hy' _ => h.slopeB hx hy hy'
    intro y hy y' hy' hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := h.slopeB hx hy hy'
      exact le_of_mul_le_mul_left (this.1.trans this.2) (sub_pos.2 hlt)
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgA : IntegrableOn (fun y => m.u (1, y)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun y hy => ⟨h1m, hy⟩).integrableOn_compact isCompact_Icc
  have hgB : IntegrableOn (fun x => m.u (x, 1)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, h1m⟩).integrableOn_compact isCompact_Icc
  unfold IntegrableOn at hAi hBi hui
  rw [h0]
  rw [bundling_measure] at hAi hBi hui ⊢
  rw [integral_prod_symm _ hAi, integral_prod _ hBi]
  have h1 : ∫ y in Set.Icc 0 1, ∫ x in Set.Icc 0 1, x * m.qA (x, y) =
      (∫ y in Set.Icc 0 1, m.u (1, y)) - ∫ v, m.u v ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [integral_prod_symm _ hui, ← integral_sub hgA hui.integral_prod_right]
    exact setIntegral_congr_fun measurableSet_Icc hrow
  have h2 : ∫ x in Set.Icc 0 1, ∫ y in Set.Icc 0 1, y * m.qB (x, y) =
      (∫ x in Set.Icc 0 1, m.u (x, 1)) - ∫ v, m.u v ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [integral_prod _ hui, ← integral_sub hgB hui.integral_prod_left]
    exact setIntegral_congr_fun measurableSet_Icc hcol
  simp only at h1 h2 ⊢
  rw [h1, h2]
  ring

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bundling: the largest expected revenue

Börgers, Section 2.4, pp. 27-29. The book restricts the seller to three prices "only to make our
analysis easily tractable". This module shows that for the uniform distribution nothing is lost: no
incentive-compatible and individually rational direct mechanism, deterministic or random, earns more
than `(12 + 2√2)/27`, and a mechanism earns that much exactly when the buyer's utility is
`max(0, v_A - 2/3, v_B - 2/3, v_A + v_B - (4 - √2)/3)`, the utility from the prices (2.42).

The proof splits the square along the diagonal. In each half the revenue formula of
`BundlingMechanisms` is bounded row by row, using only that `u ≥ 0` and that `u` has slopes at most
one in each valuation; what remains is an integral of an explicit function of one variable.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The bundle price of (2.42), `(4 - √2)/3`. -/
noncomputable def bundlingBundlePrice : ℝ := (4 - √2) / 3

/-- Bounds on `√2` used for the comparisons of prices. -/
theorem bundling_sqrt_bounds : 1.4142 < √2 ∧ √2 < 1.4143 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The bundle price lies strictly between `0.8619` and `0.8620` (Börgers, p. 28: about `0.862`). -/
theorem bundlingBundlePrice_bounds :
    0.8619 < bundlingBundlePrice ∧ bundlingBundlePrice < 0.862 := by
  have := bundling_sqrt_bounds
  unfold bundlingBundlePrice
  constructor <;> linarith [this.1, this.2]

/-- The buyer's utility from the prices (2.42). -/
noncomputable def bundlingOptimalUtility (x y : ℝ) : ℝ :=
  max 0 (max (max (x - 2 / 3) (y - 2 / 3)) (x + y - bundlingBundlePrice))

/-- The threshold for the larger valuation above which a buyer with smaller valuation `y` buys. -/
noncomputable def bundlingCut (y : ℝ) : ℝ := min (2 / 3) (bundlingBundlePrice - y)

/-- The lower end of the part of a row on which the slope constraint is used. -/
noncomputable def bundlingLow (y : ℝ) : ℝ := max y (bundlingCut y)

/-- The utility from the prices (2.42) when `v_A = x` is at least `v_B = y`. -/
theorem bundlingOptimalUtility_eq {x y : ℝ} (hyx : y ≤ x) :
    bundlingOptimalUtility x y = max 0 (x - bundlingCut y) := by
  have hs := bundlingBundlePrice_bounds
  unfold bundlingOptimalUtility bundlingCut
  apply le_antisymm
  · refine max_le (le_max_left _ _) (max_le (max_le ?_ ?_) ?_)
    · exact le_max_of_le_right (by linarith [min_le_left (2 / 3) (bundlingBundlePrice - y)])
    · exact le_max_of_le_right (by linarith [min_le_left (2 / 3) (bundlingBundlePrice - y)])
    · exact le_max_of_le_right (by linarith [min_le_right (2 / 3) (bundlingBundlePrice - y)])
  · refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
    rcases min_choice (2 / 3) (bundlingBundlePrice - y) with h | h <;> rw [h]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (by linarith)

/-- The utility from the prices (2.42) is symmetric in the two goods. -/
theorem bundlingOptimalUtility_symm (x y : ℝ) :
    bundlingOptimalUtility x y = bundlingOptimalUtility y x := by
  unfold bundlingOptimalUtility
  rw [max_comm (x - 2 / 3), add_comm x y]

/-- The utility from the prices (2.42) where the buyer buys good `A` only. -/
theorem bundlingOptimalUtility_A {a b : ℝ} (h1 : 2 / 3 ≤ a) (h2 : b ≤ bundlingBundlePrice - 2 / 3) :
    bundlingOptimalUtility a b = a - 2 / 3 := by
  have hs := bundlingBundlePrice_bounds
  refine le_antisymm (max_le (by linarith) (max_le (max_le le_rfl (by linarith)) (by linarith))) ?_
  exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))

/-- The utility from the prices (2.42) where the buyer buys both goods. -/
theorem bundlingOptimalUtility_both {a b : ℝ} (h1 : bundlingBundlePrice - 2 / 3 ≤ a)
    (h2 : bundlingBundlePrice - 2 / 3 ≤ b) (h3 : bundlingBundlePrice ≤ a + b) :
    bundlingOptimalUtility a b = a + b - bundlingBundlePrice := by
  refine le_antisymm (max_le (by linarith) (max_le (max_le (by linarith) (by linarith)) le_rfl)) ?_
  exact le_max_of_le_right (le_max_right _ _)

/-- The utility from the prices (2.42) where the buyer buys nothing. -/
theorem bundlingOptimalUtility_none {a b : ℝ} (h1 : a ≤ 2 / 3) (h2 : b ≤ 2 / 3)
    (h3 : a + b ≤ bundlingBundlePrice) : bundlingOptimalUtility a b = 0 :=
  max_eq_left (max_le (max_le (by linarith) (by linarith)) (by linarith))

/-- The utility from the prices (2.42) is continuous. -/
theorem bundlingOptimalUtility_continuous :
    Continuous fun v : ℝ × ℝ => bundlingOptimalUtility v.1 v.2 := by
  unfold bundlingOptimalUtility
  fun_prop

/-- Position of the threshold in a row. -/
theorem bundlingLow_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bundlingLow y ∈ Set.Icc y 1 :=
  ⟨le_max_left _ _, max_le hy.2 ((min_le_left _ _).trans (by norm_num))⟩

/-- **The bound for one row.** For a nonnegative `V` on `[y, 1]` with slope at most one towards the
right end, `V(1) - 3 ∫_y^1 V` is at most its value when `V` is zero up to the threshold and has
slope one after it; and equality forces `V` to have that form. -/
theorem bundling_row {V : ℝ → ℝ} {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn V (Set.Icc y 1)) (h0 : ∀ x ∈ Set.Icc y 1, 0 ≤ V x)
    (h1 : ∀ x ∈ Set.Icc y 1, V 1 - V x ≤ 1 - x) :
    V 1 - 3 * ∫ x in y..1, V x ≤
        (1 - 3 * (1 - bundlingLow y)) * V 1 + 3 / 2 * (1 - bundlingLow y) ^ 2 ∧
    (V 1 - 3 * ∫ x in y..1, V x =
        (1 - 3 * (1 - bundlingLow y)) * V 1 + 3 / 2 * (1 - bundlingLow y) ^ 2 →
      (y < bundlingLow y → ∀ x ∈ Set.Icc y (bundlingLow y), V x = 0) ∧
      ∀ x ∈ Set.Icc (bundlingLow y) 1, V x = V 1 - (1 - x)) := by
  obtain ⟨hm1, hm2⟩ := bundlingLow_mem hy
  set m := bundlingLow y
  have c1 : ContinuousOn V (Set.Icc y m) := hc.mono (Set.Icc_subset_Icc_right hm2)
  have c2 : ContinuousOn V (Set.Icc m 1) := hc.mono (Set.Icc_subset_Icc_left hm1)
  have i1 : IntervalIntegrable V volume y m := c1.intervalIntegrable_of_Icc hm1
  have i2 : IntervalIntegrable V volume m 1 := c2.intervalIntegrable_of_Icc hm2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hcl : Continuous fun x : ℝ => V 1 - (1 - x) := by fun_prop
  have hlin : ∫ x in m..1, (V 1 - (1 - x)) = (1 - m) * V 1 - (1 - m) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hdi : ∫ x in m..1, (V x - (V 1 - (1 - x))) =
      (∫ x in m..1, V x) - ((1 - m) * V 1 - (1 - m) ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub i2 (hcl.intervalIntegrable _ _), hlin]
  have n1 : 0 ≤ ∫ x in y..m, V x :=
    intervalIntegral.integral_nonneg hm1 fun x hx => h0 x ⟨hx.1, hx.2.trans hm2⟩
  have n2 : 0 ≤ ∫ x in m..1, (V x - (V 1 - (1 - x))) :=
    intervalIntegral.integral_nonneg hm2 fun x hx => by
      have := h1 x ⟨hm1.trans hx.1, hx.2⟩
      linarith
  refine ⟨by rw [← hsplit]; linarith, fun he => ?_⟩
  rw [← hsplit] at he
  have z1 : ∫ x in y..m, V x = 0 := by linarith
  have z2 : ∫ x in m..1, (V x - (V 1 - (1 - x))) = 0 := by linarith
  constructor
  · intro hlt x hx
    by_contra hne
    have := intervalIntegral.integral_pos hlt c1
      (fun z hz => h0 z ⟨hz.1.le, hz.2.trans hm2⟩)
      ⟨x, hx, lt_of_le_of_ne (h0 x ⟨hx.1, hx.2.trans hm2⟩) (Ne.symm hne)⟩
    linarith
  · intro x hx
    rcases hm2.eq_or_lt with h | hlt
    · have : x = 1 := le_antisymm hx.2 (h ▸ hx.1)
      rw [this]
      ring
    · by_contra hne
      have h3 : ∀ z ∈ Set.Icc m 1, 0 ≤ V z - (V 1 - (1 - z)) := fun z hz => by
        have := h1 z ⟨hm1.trans hz.1, hz.2⟩
        linarith
      have := intervalIntegral.integral_pos hlt (c2.sub hcl.continuousOn)
        (fun z hz => h3 z ⟨hz.1.le, hz.2⟩)
        ⟨x, hx, lt_of_le_of_ne (h3 x hx) (Ne.symm (sub_ne_zero.2 hne))⟩
      simp only [Pi.sub_apply] at this
      linarith

/-- The upper bound for a row after the slope constraint along the edge has been used; `h` is a
constant to be chosen. -/
noncomputable def bundlingRowBound (h y : ℝ) : ℝ :=
  (1 - 3 * (1 - bundlingLow y)) * (y - h) + 3 / 2 * (1 - bundlingLow y) ^ 2

/-- The integral of a quadratic polynomial. -/
theorem bundling_integral_quadratic (A B C a b : ℝ) :
    ∫ y in a..b, (A + B * y + C * y ^ 2) =
      A * (b - a) + B * (b ^ 2 - a ^ 2) / 2 + C * (b ^ 3 - a ^ 3) / 3 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun y : ℝ => A * y + B * y ^ 2 / 2 + C * y ^ 3 / 3) (A + B * x + C * x ^ 2) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul A).add
      (((hasDerivAt_pow 2 x).const_mul B).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul C).div_const 3)
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The row bound is continuous. -/
theorem bundlingRowBound_continuous (h : ℝ) : Continuous (bundlingRowBound h) := by
  unfold bundlingRowBound bundlingLow bundlingCut
  fun_prop

/-- The integral of the row bound does not depend on the constant, and equals `(6 + √2)/27`. -/
theorem bundlingRowBound_integral (h : ℝ) :
    ∫ y in Set.Icc 0 1, bundlingRowBound h y = (6 + √2) / 27 := by
  have hs := bundlingBundlePrice_bounds
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := bundlingRowBound_continuous h
  set s := bundlingBundlePrice with hsdef
  have e1 : ∫ y in (0 : ℝ)..(s - 2 / 3), bundlingRowBound h y =
      ∫ y in (0 : ℝ)..(s - 2 / 3), (1 / 6 + 0 * y + 0 * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = 2 / 3 := by
      rw [bundlingLow, bundlingCut, min_eq_left (by linarith [hy.2]),
        max_eq_right (by linarith [hy.2])]
    simp only [bundlingRowBound]
    rw [h1]
    ring
  have e2 : ∫ y in (s - 2 / 3)..(s / 2), bundlingRowBound h y =
      ∫ y in (s - 2 / 3)..(s / 2), ((-(1 - 3 * (1 - s)) * h + 3 / 2 * (1 - s) ^ 2) +
        ((1 - 3 * (1 - s)) + 3 * h + 3 * (1 - s)) * y + (-3 + 3 / 2) * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = s - y := by
      rw [bundlingLow, bundlingCut, min_eq_right (by linarith [hy.1]),
        max_eq_right (by linarith [hy.2])]
    simp only [bundlingRowBound]
    rw [h1]
    ring
  have e3 : ∫ y in (s / 2)..1, bundlingRowBound h y =
      ∫ y in (s / 2)..1, ((2 * h + 3 / 2) + (-2 - 3 * h - 3) * y + (3 + 3 / 2) * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = y :=
      max_eq_left ((min_le_right _ _).trans (by linarith [hy.1]))
    simp only [bundlingRowBound]
    rw [h1]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s / 2))
      (hc.intervalIntegrable (s / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s - 2 / 3))
      (hc.intervalIntegrable (s - 2 / 3) (s / 2)), e1, e2, e3, bundling_integral_quadratic,
    bundling_integral_quadratic, bundling_integral_quadratic, hsdef, bundlingBundlePrice]
  linear_combination (√2 / 54 - 1 / 36 + h / 12) * hr

/-- The weight `1 - 3 (1 - bundlingLow y)` changes sign once, at `y = 2/3`. -/
theorem bundling_weight_sign (y : ℝ) :
    (y ≤ 2 / 3 → 1 - 3 * (1 - bundlingLow y) ≤ 0) ∧
      (2 / 3 ≤ y → 0 ≤ 1 - 3 * (1 - bundlingLow y)) := by
  constructor <;> intro h
  · have : bundlingLow y ≤ 2 / 3 := max_le h (min_le_left _ _)
    linarith
  · have : y ≤ bundlingLow y := le_max_left _ _
    linarith

/-- **The bound for one half of the square.** `U y x` is the buyer's utility when the smaller
valuation is `y` and the larger one is `x`. -/
theorem bundling_half {U : ℝ → ℝ → ℝ}
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U y x)
    (h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, U y 1 - U y x ≤ 1 - x)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, y ≤ y' → U y' 1 - U y 1 ≤ y' - y)
    (hc : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (U y) (Set.Icc 0 1))
    (hi : IntegrableOn (fun y => U y 1 - 3 * ∫ x in y..1, U y x) (Set.Icc 0 1)) :
    ∫ y in Set.Icc 0 1, (U y 1 - 3 * ∫ x in y..1, U y x) ≤ (6 + √2) / 27 ∧
    (∫ y in Set.Icc 0 1, (U y 1 - 3 * ∫ x in y..1, U y x) = (6 + √2) / 27 →
      ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ x ∈ Set.Icc y 1,
        U y x = bundlingOptimalUtility x y) := by
  have hs := bundlingBundlePrice_bounds
  have h23 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set h := 2 / 3 - U (2 / 3) 1 with hh
  have hrow := fun y (hy : y ∈ Set.Icc (0 : ℝ) 1) => bundling_row hy
    ((hc y hy).mono (Set.Icc_subset_Icc_left hy.1))
    (fun x hx => h0 y hy x ⟨hy.1.trans hx.1, hx.2⟩)
    (fun x hx => h1 y hy x ⟨hy.1.trans hx.1, hx.2⟩)
  have hk : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 - 3 * (1 - bundlingLow y)) * U y 1 ≤
      (1 - 3 * (1 - bundlingLow y)) * (y - h) := by
    intro y hy
    obtain ⟨w1, w2⟩ := bundling_weight_sign y
    rcases le_total y (2 / 3) with hle | hle
    · have := hg y hy _ h23 hle
      exact mul_le_mul_of_nonpos_left (by linarith) (w1 hle)
    · have := hg _ h23 y hy hle
      exact mul_le_mul_of_nonneg_left (by linarith) (w2 hle)
  have hle : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      U y 1 - 3 * ∫ x in y..1, U y x ≤ bundlingRowBound h y := fun y hy =>
    (hrow y hy).1.trans (add_le_add_left (hk y hy) _)
  have hBi : IntegrableOn (bundlingRowBound h) (Set.Icc 0 1) :=
    (bundlingRowBound_continuous h).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨(setIntegral_mono_on hi hBi measurableSet_Icc hle).trans
    (bundlingRowBound_integral h).le, fun he => ?_⟩
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hz0 : ∫ y in Set.Icc 0 1, (bundlingRowBound h y - (U y 1 - 3 * ∫ x in y..1, U y x)) = 0 := by
    rw [integral_sub hBi hi, he, bundlingRowBound_integral, sub_self]
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (hae fun y hy => sub_nonneg.2 (hle y hy)) (hBi.sub hi)).1 hz0
  -- in almost every row both estimates are equalities
  have hrows : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ∈ Set.Icc (0 : ℝ) 1 ∧
      (y < bundlingLow y → ∀ x ∈ Set.Icc y (bundlingLow y), U y x = 0) ∧
      (∀ x ∈ Set.Icc (bundlingLow y) 1, U y x = U y 1 - (1 - x)) ∧
      (1 - 3 * (1 - bundlingLow y)) * U y 1 = (1 - 3 * (1 - bundlingLow y)) * (y - h) := by
    filter_upwards [hz, hae fun y hy => hy] with y hy hy1
    simp only [Pi.zero_apply] at hy
    have e1 := (hrow y hy1).1
    have e2 := hk y hy1
    simp only [bundlingRowBound] at hy
    obtain ⟨r1, r2⟩ := (hrow y hy1).2 (by linarith)
    exact ⟨hy1, r1, r2, by linarith⟩
  -- the constant is determined by a row between `s - 2/3` and `s/2`
  have hconst : h = bundlingBundlePrice - 1 := by
    have hsub : Set.Ioo (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice / 2) ⊆
        Set.Icc (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hrows' := ae_restrict_of_ae_restrict_of_subset hsub hrows
    have hne : (ae (volume.restrict (Set.Ioo (bundlingBundlePrice - 2 / 3)
        (bundlingBundlePrice / 2)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith
    obtain ⟨y, ⟨hy, r1, r2, r3⟩, hy2⟩ :=
      (hrows'.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hl : bundlingLow y = bundlingBundlePrice - y := by
      rw [bundlingLow, bundlingCut, min_eq_right (by linarith [hy2.1]),
        max_eq_right (by linarith [hy2.2])]
    rw [hl] at r1 r2 r3
    have z := r1 (by linarith [hy2.2]) _ ⟨by linarith [hy2.2], le_rfl⟩
    have z2 := r2 _ ⟨le_rfl, by linarith [hy.1]⟩
    have hne : 1 - 3 * (1 - (bundlingBundlePrice - y)) ≠ 0 := by
      have := hy2.1
      intro h
      linarith
    have := mul_left_cancel₀ hne r3
    linarith
  have hn1 : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ≠ 2 / 3 :=
    ae_restrict_of_ae (Measure.ae_ne volume (2 / 3))
  filter_upwards [hrows, hn1] with y ⟨hy, r1, r2, r3⟩ hy23 x hx
  rw [bundlingOptimalUtility_eq hx.1]
  rcases lt_or_ge y (bundlingCut y) with hlt | hge
  · have hl : bundlingLow y = bundlingCut y := max_eq_right hlt.le
    rw [hl] at r1 r2 r3
    have hcut1 : bundlingCut y ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have z := r1 hlt _ ⟨hlt.le, le_rfl⟩
    have z2 := r2 _ ⟨le_rfl, hcut1⟩
    rcases le_total x (bundlingCut y) with hxc | hxc
    · rw [r1 hlt x ⟨hx.1, hxc⟩, max_eq_left (by linarith)]
    · rw [r2 x ⟨hxc, hx.2⟩, max_eq_right (by linarith)]
      linarith
  · have hl : bundlingLow y = y := max_eq_left hge
    have hcut : bundlingCut y = bundlingBundlePrice - y := by
      refine min_eq_right ?_
      by_contra hcon
      push Not at hcon
      have h2 : bundlingCut y = 2 / 3 := min_eq_left hcon.le
      linarith
    rw [hl] at r2 r3
    rw [hcut] at hge ⊢
    have hne : 1 - 3 * (1 - y) ≠ 0 := by
      intro h
      exact hy23 (by linarith)
    have := mul_left_cancel₀ hne r3
    rw [r2 x hx, max_eq_right (by linarith [hx.1])]
    linarith

/-- For the utility from the prices (2.42) the bound for one half of the square is attained. -/
theorem bundling_half_optimal :
    ∫ y in Set.Icc 0 1, (bundlingOptimalUtility 1 y -
      3 * ∫ x in y..1, bundlingOptimalUtility x y) = (6 + √2) / 27 := by
  have hs := bundlingBundlePrice_bounds
  rw [← bundlingRowBound_integral (bundlingBundlePrice - 1)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hg : bundlingOptimalUtility 1 y = 1 - bundlingCut y := by
    rw [bundlingOptimalUtility_eq hy.2]
    refine max_eq_right ?_
    linarith [min_le_left (2 / 3) (bundlingBundlePrice - y), show bundlingCut y ≤ 2 / 3 from
      min_le_left _ _]
  have hcV : Continuous fun x => bundlingOptimalUtility x y :=
    bundlingOptimalUtility_continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
  have hcut1 : bundlingCut y ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hupper : ∀ b, y ≤ b → bundlingCut y ≤ b → b ≤ 1 → ∫ x in b..1, bundlingOptimalUtility x y =
      -bundlingCut y * (1 - b) + (1 - b ^ 2) / 2 := by
    intro b hyb hb hb1
    have h1 : ∫ x in b..1, bundlingOptimalUtility x y =
        ∫ x in b..1, (-bundlingCut y + 1 * x + 0 * x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb1] at hx
      rw [bundlingOptimalUtility_eq (hyb.trans hx.1), max_eq_right (by linarith [hx.1])]
      ring
    rw [h1, bundling_integral_quadratic]
    ring
  rw [hg]
  rcases lt_or_ge y (bundlingCut y) with hlt | hge
  · have hl : bundlingLow y = bundlingCut y := max_eq_right hlt.le
    have h1 : ∫ x in y..bundlingCut y, bundlingOptimalUtility x y =
        ∫ _ in y..bundlingCut y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hlt.le] at hx
      rw [bundlingOptimalUtility_eq hx.1, max_eq_left (by linarith [hx.2])]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcV.intervalIntegrable y
      (bundlingCut y)) (hcV.intervalIntegrable (bundlingCut y) 1), h1,
      intervalIntegral.integral_zero, hupper _ hlt.le le_rfl hcut1, bundlingRowBound, hl]
    rcases min_choice (2 / 3) (bundlingBundlePrice - y) with h | h
    · rw [show bundlingCut y = 2 / 3 from h]
      ring
    · rw [show bundlingCut y = bundlingBundlePrice - y from h]
      ring
  · have hl : bundlingLow y = y := max_eq_left hge
    have hcut : bundlingCut y = bundlingBundlePrice - y := by
      refine min_eq_right ?_
      by_contra hcon
      push Not at hcon
      have h2 : bundlingCut y = 2 / 3 := min_eq_left hcon.le
      linarith
    rw [hupper y le_rfl hge hy.2, bundlingRowBound, hl, hcut]
    ring

/-- **Splitting the square along its diagonal.** Expected revenue is the sum
of the two half-square expressions bounded by `bundling_half`. -/
theorem bundling_revenue_split {m : BundlingMechanism} (h : m.IC) :
    IntegrableOn (fun y => m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y)) (Set.Icc 0 1) ∧
    IntegrableOn (fun x => m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) (Set.Icc 0 1) ∧
    m.revenue = (∫ y in Set.Icc 0 1, (m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y))) +
      ∫ x in Set.Icc 0 1, (m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) := by
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgA : IntegrableOn (fun y => m.u (1, y)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun y hy => ⟨h1m, hy⟩).integrableOn_compact isCompact_Icc
  have hgB : IntegrableOn (fun x => m.u (x, 1)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, h1m⟩).integrableOn_compact isCompact_Icc
  have hui : IntegrableOn m.u bundlingSquare :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hA : MeasurableSet {v : ℝ × ℝ | v.2 ≤ v.1} := measurableSet_le measurable_snd measurable_fst
  unfold IntegrableOn at hui
  have hadd := integral_add_compl hA hui
  rw [bundling_measure] at hui hadd
  rw [← integral_indicator hA, ← integral_indicator hA.compl] at hadd
  have j1 := hui.indicator hA
  have j2 := hui.indicator hA.compl
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have r1 : (fun y => ∫ x in Set.Icc 0 1, Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1} m.u (x, y))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun y => ∫ x in y..1, m.u (x, y) := by
    refine hae fun y hy => ?_
    have e : (fun x => Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1} m.u (x, y)) =
        Set.indicator (Set.Ici y) fun x => m.u (x, y) := by
      funext x
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
    have h2 : Set.Ici y ∩ Set.Icc 0 1 = Set.Icc y 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hy.1.trans hz.1, hz.2⟩⟩
    beta_reduce
    rw [e, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, h2,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2]
  have r2 : (fun x => ∫ y in Set.Icc 0 1, Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1}ᶜ m.u (x, y))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x => ∫ y in x..1, m.u (x, y) := by
    refine hae fun x hx => ?_
    have e : (fun y => Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1}ᶜ m.u (x, y)) =
        Set.indicator (Set.Ioi x) fun y => m.u (x, y) := by
      funext y
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Ioi, not_le]
    have h2 : Set.Ioi x ∩ Set.Icc 0 1 = Set.Ioc x 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hx.1.trans (le_of_lt hz.1), hz.2⟩⟩
    beta_reduce
    rw [e, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, h2,
      ← intervalIntegral.integral_of_le hx.2]
  have k1 : IntegrableOn (fun y => ∫ x in y..1, m.u (x, y)) (Set.Icc 0 1) :=
    j1.integral_prod_right.congr r1
  have k2 : IntegrableOn (fun x => ∫ y in x..1, m.u (x, y)) (Set.Icc 0 1) :=
    j2.integral_prod_left.congr r2
  refine ⟨hgA.sub (k1.const_mul 3), hgB.sub (k2.const_mul 3), ?_⟩
  rw [bundling_revenue_eq h, integral_sub hgA (k1.const_mul 3), integral_sub hgB (k2.const_mul 3),
    integral_const_mul, integral_const_mul, bundling_measure, ← hadd, integral_prod_symm _ j1,
    integral_prod _ j2, integral_congr_ae r1, integral_congr_ae r2]
  ring

/-- **The optimal revenue among all mechanisms** (compare Börgers, pp. 27-28, who restricts the
seller to three prices without claiming that this is without loss). Every incentive-compatible and
individually rational direct mechanism, random or not, has expected revenue at most
`(12 + 2√2)/27`, and it attains this value if and only if the buyer's utility is
`max(0, v_A - 2/3, v_B - 2/3, v_A + v_B - (4 - √2)/3)` at every valuation. -/
theorem claim_2_4_optimal_all_mechanisms {m : BundlingMechanism} (h : m.IC) (hIR : m.IR) :
    m.revenue ≤ (12 + 2 * √2) / 27 ∧
      (m.revenue = (12 + 2 * √2) / 27 ↔
        ∀ v ∈ bundlingSquare, m.u v = bundlingOptimalUtility v.1 v.2) := by
  have hs := bundlingBundlePrice_bounds
  obtain ⟨i1, i2, hsplit⟩ := bundling_revenue_split h
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have cA : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun x => m.u (x, y)) (Set.Icc 0 1) :=
    fun y hy => h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, hy⟩
  have cB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun y => m.u (x, y)) (Set.Icc 0 1) :=
    fun x hx => h.continuousOn.comp (by fun_prop) fun y hy => ⟨hx, hy⟩
  obtain ⟨b1, e1⟩ := bundling_half (U := fun y x => m.u (x, y))
    (fun y hy x hx => hIR _ ⟨hx, hy⟩) (fun y hy x hx => (h.lipA hx h1m hy hx.2).2)
    (fun y hy y' hy' hyy => (h.lipB h1m hy hy' hyy).2) cA i1
  obtain ⟨b2, e2⟩ := bundling_half (U := fun x y => m.u (x, y))
    (fun x hx y hy => hIR _ ⟨hx, hy⟩) (fun x hx y hy => (h.lipB hx hy h1m hy.2).2)
    (fun x hx x' hx' hxx => (h.lipA hx hx' h1m hxx).2) cB i2
  refine ⟨by rw [hsplit]; linarith, fun he => ?_, fun hu => ?_⟩
  · rw [hsplit] at he
    have f1 := e1 (by linarith)
    have f2 := e2 (by linarith)
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < x → ∀ y ∈ Set.Icc 0 x,
        m.u (x, y) = bundlingOptimalUtility x y := by
      intro x hx hx0 y hy
      have hsub : Set.Icc 0 x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2
      refine Measure.eqOn_Icc_of_ae_eq volume hx0.ne ?_ ((cB x hx).mono hsub)
        (bundlingOptimalUtility_continuous.comp
          (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn hy
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub f1,
        ae_restrict_mem measurableSet_Icc] with z hz hz2
      exact hz x ⟨hz2.2, hx.2⟩
    have hpos' : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < y → ∀ x ∈ Set.Icc 0 y,
        m.u (x, y) = bundlingOptimalUtility x y := by
      intro y hy hy0 x hx
      have hsub : Set.Icc 0 y ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hy.2
      refine Measure.eqOn_Icc_of_ae_eq volume hy0.ne ?_ ((cA y hy).mono hsub)
        (bundlingOptimalUtility_continuous.comp
          (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn hx
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub f2,
        ae_restrict_mem measurableSet_Icc] with z hz hz2
      exact (hz y ⟨hz2.2, hy.2⟩).trans (bundlingOptimalUtility_symm _ _)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only at hx hy ⊢
    rcases hx.1.eq_or_lt with rfl | hx0
    · rcases hy.1.eq_or_lt with rfl | hy0
      · have g1 := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num) 0 ⟨le_rfl, by norm_num⟩
        have g2 := (h.lipA hx (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hy
          (by norm_num)).1
        have g3 := hIR (0, 0) ⟨hx, hy⟩
        have g4 : bundlingOptimalUtility (1 / 2) 0 = 0 :=
          max_eq_left (max_le (max_le (by norm_num) (by norm_num)) (by linarith))
        have g5 : bundlingOptimalUtility 0 0 = 0 :=
          max_eq_left (max_le (max_le (by norm_num) (by norm_num)) (by linarith))
        rw [g5]
        linarith
      · exact hpos' y hy hy0 0 ⟨le_rfl, hy.1⟩
    · rcases le_total y x with hyx | hyx
      · exact hpos x hx hx0 y ⟨hy.1, hyx⟩
      · exact hpos' y hy (hx0.trans_le hyx) x ⟨hx.1, hyx⟩
  · have g1 : ∫ y in Set.Icc 0 1, (m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y)) =
        (6 + √2) / 27 := by
      rw [← bundling_half_optimal]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [hu (1, y) ⟨h1m, hy⟩]
      congr 2
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hy.2] at hx
      exact hu (x, y) ⟨⟨hy.1.trans hx.1, hx.2⟩, hy⟩
    have g2 : ∫ x in Set.Icc 0 1, (m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) =
        (6 + √2) / 27 := by
      rw [← bundling_half_optimal]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      rw [hu (x, 1) ⟨hx, h1m⟩, bundlingOptimalUtility_symm x 1]
      congr 2
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hx.2] at hy
      exact (hu (x, y) ⟨hx, ⟨hx.1.trans hy.1, hy.2⟩⟩).trans (bundlingOptimalUtility_symm _ _)
    rw [hsplit, g1, g2]
    ring

end Borgers.Screening

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bundling: the optimal prices

Börgers, Section 2.4, pp. 27-29 and Problem (f), p. 30. The seller quotes prices `pA`, `pB` for
the single goods and `pAB` for the bundle; the buyer can also buy the two goods separately. Any real
prices are allowed, so the bundle price may exceed the sum of the single prices or lie
below one of them.

The prices `pA = pB = 2/3`, `pAB = (4 - √2)/3` of (2.42) maximise expected revenue, and they are the
only maximisers. The proof does not use the calculus of the exercise: it compares with
the bound for all mechanisms in `BundlingBound`.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The price of each purchase; the components say whether good `A` and good `B` are bought. Both
goods cost `pAB` or `pA + pB`, whichever is less, because the seller cannot prevent the buyer from
buying them separately (Börgers, p. 28). -/
noncomputable def bundlingPrice (pA pB pAB : ℝ) : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, false) => pA
  | (false, true) => pB
  | (true, true) => min pAB (pA + pB)

/-- The buyer's utility (2.41) from a purchase at the quoted prices. -/
noncomputable def bundlingPayoff (pA pB pAB : ℝ) (v : ℝ × ℝ) (o : Bool × Bool) : ℝ :=
  (if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) - bundlingPrice pA pB pAB o

/-- An optimal (measurable) buying behaviour `d` at the quoted prices. Ties may be broken in
any way. -/
structure BundlingDemand (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) : Prop where
  meas : Measurable d
  best : ∀ v ∈ bundlingSquare, ∀ o, bundlingPayoff pA pB pAB v o ≤ bundlingPayoff pA pB pAB v (d v)

/-- Expected revenue from the quoted prices when the buyer behaves according to `d`. -/
noncomputable def bundlingMenuRevenue (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) : ℝ :=
  ∫ v in bundlingSquare, bundlingPrice pA pB pAB (d v)

/-- Optimal buying behaviour exists at every triple of prices. -/
theorem bundlingDemand_exists (pA pB pAB : ℝ) : ∃ d, BundlingDemand pA pB pAB d := by
  classical
  have hm : ∀ o, Measurable fun v => bundlingPayoff pA pB pAB v o := by
    rintro ⟨a, b⟩
    unfold bundlingPayoff
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  let P := bundlingPayoff pA pB pAB
  refine ⟨fun v => if P v (true, false) ≤ P v (true, true) ∧ P v (false, true) ≤ P v (true, true) ∧
      P v (false, false) ≤ P v (true, true) then (true, true)
    else if P v (false, true) ≤ P v (true, false) ∧ P v (false, false) ≤ P v (true, false) then
      (true, false)
    else if P v (false, false) ≤ P v (false, true) then (false, true) else (false, false), ?_, ?_⟩
  · refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
      (Measurable.ite ?_ measurable_const measurable_const))
    · exact (measurableSet_le (hm _) (hm _)).inter
        ((measurableSet_le (hm _) (hm _)).inter (measurableSet_le (hm _) (hm _)))
    · exact (measurableSet_le (hm _) (hm _)).inter (measurableSet_le (hm _) (hm _))
    · exact measurableSet_le (hm _) (hm _)
  · intro v _
    change ∀ o, P v o ≤ P v _
    have key : ∀ z : ℝ, P v (true, true) ≤ z → P v (true, false) ≤ z → P v (false, true) ≤ z →
        P v (false, false) ≤ z → ∀ o, P v o ≤ z := by
      rintro z h1 h2 h3 h4 ⟨a, b⟩
      cases a <;> cases b <;> assumption
    split_ifs with h1 h2 h3
    · exact key _ le_rfl h1.1 h1.2.1 h1.2.2
    · refine key _ ?_ le_rfl h2.1 h2.2
      by_contra hc
      push Not at hc
      exact h1 ⟨hc.le, h2.1.trans hc.le, h2.2.trans hc.le⟩
    · have h4 : P v (true, false) ≤ P v (false, true) := by
        by_contra hc
        push Not at hc
        exact h2 ⟨hc.le, h3.trans hc.le⟩
      refine key _ ?_ h4 le_rfl h3
      by_contra hc
      push Not at hc
      exact h1 ⟨h4.trans hc.le, hc.le, h3.trans hc.le⟩
    · push Not at h3
      have h4 : P v (true, false) ≤ P v (false, false) := by
        by_contra hc
        push Not at hc
        exact h2 ⟨(h3.trans hc).le, hc.le⟩
      refine key _ ?_ h4 h3.le le_rfl
      by_contra hc
      push Not at hc
      exact h1 ⟨h4.trans hc.le, (h3.trans hc).le, hc.le⟩

/-- The direct mechanism that the quoted prices and the behaviour `d` implement. -/
noncomputable def bundlingMenuMechanism (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool)
    (hd : Measurable d) : BundlingMechanism where
  qA v := if (d v).1 then 1 else 0
  qB v := if (d v).2 then 1 else 0
  t v := bundlingPrice pA pB pAB (d v)
  qA_mem v _ := by split_ifs <;> simp
  qB_mem v _ := by split_ifs <;> simp
  qA_meas := ((measurable_of_finite fun o : Bool × Bool => if o.1 then (1 : ℝ) else 0).comp
    hd).aestronglyMeasurable
  qB_meas := ((measurable_of_finite fun o : Bool × Bool => if o.2 then (1 : ℝ) else 0).comp
    hd).aestronglyMeasurable

/-- The buyer's utility in the implemented mechanism is the payoff from the purchase. -/
theorem bundlingMenuMechanism_u (pA pB pAB : ℝ) (d : ℝ × ℝ → Bool × Bool) (hd : Measurable d)
    (v : ℝ × ℝ) : (bundlingMenuMechanism pA pB pAB d hd).u v =
      bundlingPayoff pA pB pAB v (d v) := by
  simp [BundlingMechanism.u, bundlingMenuMechanism, bundlingPayoff]

/-- Quoting prices implements an incentive-compatible, individually rational direct mechanism. -/
theorem bundlingMenuMechanism_ic {pA pB pAB : ℝ} {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand pA pB pAB d) : (bundlingMenuMechanism pA pB pAB d hd.meas).IC ∧
      (bundlingMenuMechanism pA pB pAB d hd.meas).IR := by
  constructor
  · intro v hv v' _
    rw [bundlingMenuMechanism_u]
    refine le_trans (le_of_eq ?_) (hd.best v hv (d v'))
    simp [bundlingMenuMechanism, bundlingPayoff]
  · intro v hv
    rw [bundlingMenuMechanism_u]
    refine le_trans (le_of_eq ?_) (hd.best v hv (false, false))
    simp [bundlingPayoff, bundlingPrice]

/-- **Ties do not matter.** At given prices, all optimal behaviours of the buyer give the seller the
same expected revenue. -/
theorem claim_2_4_ties {pA pB pAB : ℝ} {d d' : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand pA pB pAB d) (hd' : BundlingDemand pA pB pAB d') :
    bundlingMenuRevenue pA pB pAB d = bundlingMenuRevenue pA pB pAB d' := by
  have hu : ∀ v ∈ bundlingSquare, (bundlingMenuMechanism pA pB pAB d hd.meas).u v =
      (bundlingMenuMechanism pA pB pAB d' hd'.meas).u v := fun v hv => by
    rw [bundlingMenuMechanism_u, bundlingMenuMechanism_u]
    exact le_antisymm (hd'.best v hv _) (hd.best v hv _)
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e3 : ∫ v in bundlingSquare, (bundlingMenuMechanism pA pB pAB d hd.meas).u v =
      ∫ v in bundlingSquare, (bundlingMenuMechanism pA pB pAB d' hd'.meas).u v :=
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hu
  have e1 := bundling_revenue_eq (bundlingMenuMechanism_ic hd).1
  have e2 := bundling_revenue_eq (bundlingMenuMechanism_ic hd').1
  rw [setIntegral_congr_fun measurableSet_Icc fun y hy => hu (1, y) ⟨h1m, hy⟩,
    setIntegral_congr_fun measurableSet_Icc fun x hx => hu (x, 1) ⟨hx, h1m⟩,
    e3, ← e2] at e1
  exact e1

/-- (Börgers, p. 28.) A bundle price above the sum of the single prices has no effect: every
purchase costs the same as with `pAB = pA + pB`. -/
theorem claim_2_4_no_effect {pA pB pAB : ℝ} (h : pA + pB ≤ pAB) :
    bundlingPrice pA pB pAB = bundlingPrice pA pB (pA + pB) := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [bundlingPrice, h]

/-- At the prices (2.42) both goods together cost the bundle price. -/
theorem bundlingPrice_optimal :
    bundlingPrice (2 / 3) (2 / 3) bundlingBundlePrice (true, true) = bundlingBundlePrice := by
  have := bundlingBundlePrice_bounds
  exact min_eq_left (by linarith)

/-- At the prices (2.42) every optimal behaviour gives the buyer the utility
`bundlingOptimalUtility`. -/
theorem bundlingDemand_optimal_utility {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) {v : ℝ × ℝ}
    (hv : v ∈ bundlingSquare) :
    bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (d v) =
      bundlingOptimalUtility v.1 v.2 := by
  have h4 := bundlingPrice_optimal
  have p0 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (false, false) = 0 := by
    simp [bundlingPayoff, bundlingPrice]
  have p1 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (true, false) =
      v.1 - 2 / 3 := by
    simp [bundlingPayoff, bundlingPrice]
  have p2 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (false, true) =
      v.2 - 2 / 3 := by
    simp [bundlingPayoff, bundlingPrice]
  have p3 : bundlingPayoff (2 / 3) (2 / 3) bundlingBundlePrice v (true, true) =
      v.1 + v.2 - bundlingBundlePrice := by
    rw [bundlingPayoff, h4]
    simp
  have hb := hd.best v hv
  unfold bundlingOptimalUtility
  apply le_antisymm
  · rcases hdv : d v with ⟨a, b⟩
    cases a <;> cases b
    · rw [p0]
      exact le_max_left _ _
    · rw [p2]
      exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [p1]
      exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    · rw [p3]
      exact le_max_of_le_right (le_max_right _ _)
  · refine max_le (p0 ▸ hb _) (max_le (max_le (p1 ▸ hb _) (p2 ▸ hb _)) (p3 ▸ hb _))

/-- The expected revenue at the prices (2.42) is `(12 + 2√2)/27`, about `0.549` (not stated in the
book), for every optimal behaviour of the buyer. -/
theorem claim_2_4_optimal_revenue {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) :
    bundlingMenuRevenue (2 / 3) (2 / 3) bundlingBundlePrice d = (12 + 2 * √2) / 27 := by
  obtain ⟨h1, h2⟩ := bundlingMenuMechanism_ic hd
  refine (claim_2_4_optimal_all_mechanisms h1 h2).2.2 fun v hv => ?_
  rw [bundlingMenuMechanism_u]
  exact bundlingDemand_optimal_utility hd hv

/-- **Equation (2.42)** (Börgers, p. 28, stated without proof). The prices `pA = pB = 2/3` and
`pAB = (4 - √2)/3` maximise the seller's expected revenue over all triples of real prices, and they
are the only maximisers. The buyer chooses optimally, with ties broken in any way. -/
theorem equation_2_42 {d₀ : ℝ × ℝ → Bool × Bool}
    (hd₀ : BundlingDemand (2 / 3) (2 / 3) ((4 - √2) / 3) d₀) {pA pB pAB : ℝ}
    {d : ℝ × ℝ → Bool × Bool} (hd : BundlingDemand pA pB pAB d) :
    bundlingMenuRevenue pA pB pAB d ≤ bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ ∧
    (bundlingMenuRevenue pA pB pAB d = bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ →
      pA = 2 / 3 ∧ pB = 2 / 3 ∧ pAB = (4 - √2) / 3) := by
  have hs := bundlingBundlePrice_bounds
  have hopt := claim_2_4_optimal_revenue hd₀
  change bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ = _ at hopt
  obtain ⟨h1, h2⟩ := bundlingMenuMechanism_ic hd
  obtain ⟨h3, h4⟩ := claim_2_4_optimal_all_mechanisms h1 h2
  rw [hopt]
  refine ⟨h3, fun he => ?_⟩
  have hu := h4.1 he
  change pA = 2 / 3 ∧ pB = 2 / 3 ∧ pAB = bundlingBundlePrice
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have u10 : bundlingOptimalUtility 1 0 = 1 / 3 := by
    rw [bundlingOptimalUtility_A (by norm_num) (by linarith)]
    norm_num
  have u01 : bundlingOptimalUtility 0 1 = 1 / 3 := by rw [bundlingOptimalUtility_symm, u10]
  have u11 : bundlingOptimalUtility 1 1 = 2 - bundlingBundlePrice := by
    rw [bundlingOptimalUtility_both (by linarith) (by linarith) (by linarith)]
    ring
  have key : ∀ v ∈ bundlingSquare, ∀ o, bundlingPayoff pA pB pAB v o ≤
      bundlingOptimalUtility v.1 v.2 := fun v hv o => by
    rw [← hu v hv, bundlingMenuMechanism_u]
    exact hd.best v hv o
  have key2 : ∀ v ∈ bundlingSquare, ∃ o, bundlingPayoff pA pB pAB v o =
      bundlingOptimalUtility v.1 v.2 := fun v hv => ⟨d v, by
    rw [← hu v hv, bundlingMenuMechanism_u]⟩
  have a1 := key (1, 0) ⟨m1, m0⟩ (true, false)
  have a2 := key (0, 1) ⟨m0, m1⟩ (false, true)
  have a3 := key (1, 1) ⟨m1, m1⟩ (true, true)
  simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u10, u01, u11]
    at a1 a2 a3
  have b1 : pA = 2 / 3 := by
    obtain ⟨⟨a, b⟩, h⟩ := key2 (1, 0) ⟨m1, m0⟩
    cases a <;> cases b <;>
      simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u10] at h <;>
      linarith
  have b2 : pB = 2 / 3 := by
    obtain ⟨⟨a, b⟩, h⟩ := key2 (0, 1) ⟨m0, m1⟩
    cases a <;> cases b <;>
      simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u01] at h <;>
      linarith
  refine ⟨b1, b2, ?_⟩
  obtain ⟨⟨a, b⟩, h⟩ := key2 (1, 1) ⟨m1, m1⟩
  cases a <;> cases b <;>
    simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, u11] at h
  · linarith
  · linarith
  · linarith
  · rcases min_choice pAB (pA + pB) with h5 | h5 <;> rw [h5] at h <;> linarith

/-- **Problem 2.6 (f)** (Börgers, p. 30): the prices (2.42) maximise the seller's expected profit,
as a maximum over all triples of prices together with any optimal behaviour of the buyer. -/
theorem problem_2_f :
    IsGreatest {r | ∃ pA pB pAB d, BundlingDemand pA pB pAB d ∧
      r = bundlingMenuRevenue pA pB pAB d} ((12 + 2 * √2) / 27) ∧
    ∃ d, BundlingDemand (2 / 3) (2 / 3) ((4 - √2) / 3) d ∧
      bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d = (12 + 2 * √2) / 27 := by
  obtain ⟨d, hd⟩ := bundlingDemand_exists (2 / 3) (2 / 3) ((4 - √2) / 3)
  have hopt : bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d = _ :=
    claim_2_4_optimal_revenue hd
  refine ⟨⟨⟨_, _, _, d, hd, hopt.symm⟩, ?_⟩, d, hd, hopt⟩
  rintro r ⟨pA, pB, pAB, d', hd', rfl⟩
  exact hopt ▸ (equation_2_42 hd hd').1

/-- **The bundle discount** (Börgers, p. 28). The optimal bundle price is strictly below the sum of
the optimal single prices, and it is `0.862` to three decimals. -/
theorem claim_2_4_discount :
    (4 - √2) / 3 < (2 / 3 : ℝ) + 2 / 3 ∧ |(4 - √2) / 3 - 0.862| < 0.0005 := by
  have h : 0.8619 < (4 - √2) / 3 ∧ (4 - √2) / 3 < 0.862 := bundlingBundlePrice_bounds
  refine ⟨by linarith [h.2], ?_⟩
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- (Börgers, p. 29.) Although the goods are unrelated for the buyer, offering no discount on the
bundle is strictly worse than the prices (2.42), whatever the single prices are. -/
theorem claim_2_4_no_discount_worse {pA pB pAB : ℝ} (h : pA + pB ≤ pAB)
    {d : ℝ × ℝ → Bool × Bool} (hd : BundlingDemand pA pB pAB d) :
    bundlingMenuRevenue pA pB pAB d < (12 + 2 * √2) / 27 := by
  obtain ⟨d₀, hd₀⟩ := bundlingDemand_exists (2 / 3) (2 / 3) ((4 - √2) / 3)
  obtain ⟨h1, h2⟩ := equation_2_42 hd₀ hd
  have hopt : bundlingMenuRevenue (2 / 3) (2 / 3) ((4 - √2) / 3) d₀ = _ :=
    claim_2_4_optimal_revenue hd₀
  rw [hopt] at h1 h2
  refine lt_of_le_of_ne h1 fun he => ?_
  obtain ⟨e1, e2, e3⟩ := h2 he
  have := claim_2_4_discount.1
  linarith

/-- **Figure 2.3** (Börgers, pp. 28-29): the buyer's demand at the prices (2.42), for any optimal
behaviour. Off the boundaries of the regions, the buyer buys only `A` if `v_A > 2/3` and
`v_B < pAB - 2/3`, only `B` in the symmetric case, both goods if both values exceed `pAB - 2/3` and
their sum exceeds `pAB`, and nothing if both values are below `2/3` and their sum is below `pAB`. -/
theorem claim_2_4_figure {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) {v : ℝ × ℝ}
    (hv : v ∈ bundlingSquare) :
    (2 / 3 < v.1 → v.2 < bundlingBundlePrice - 2 / 3 → d v = (true, false)) ∧
    (2 / 3 < v.2 → v.1 < bundlingBundlePrice - 2 / 3 → d v = (false, true)) ∧
    (bundlingBundlePrice - 2 / 3 < v.1 → bundlingBundlePrice - 2 / 3 < v.2 →
      bundlingBundlePrice < v.1 + v.2 → d v = (true, true)) ∧
    (v.1 < 2 / 3 → v.2 < 2 / 3 → v.1 + v.2 < bundlingBundlePrice → d v = (false, false)) := by
  have hs := bundlingBundlePrice_bounds
  have hb := hd.best v hv
  have p0 := hb (false, false)
  have p1 := hb (true, false)
  have p2 := hb (false, true)
  have p3 := hb (true, true)
  have hm : min bundlingBundlePrice (2 / 3 + 2 / 3) = bundlingBundlePrice :=
    min_eq_left (by linarith)
  rcases hdv : d v with ⟨a, b⟩
  rw [hdv] at p0 p1 p2 p3
  cases a <;> cases b <;>
    simp only [bundlingPayoff, bundlingPrice, ↓reduceIte, Bool.false_eq_true, hm]
      at p0 p1 p2 p3 <;>
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩ <;>
    first
      | rfl
      | (exfalso; linarith)

/-- **Efficiency** (Börgers, p. 28). The seller values the goods at zero, so the surplus from an
allocation is the value of the goods to the buyer. It is largest exactly when every good with a
positive value is transferred. -/
theorem claim_2_4_efficiency {v : ℝ × ℝ} (hv : v ∈ bundlingSquare) (o : Bool × Bool) :
    (if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) ≤ v.1 + v.2 ∧
    ((if o.1 then v.1 else 0) + (if o.2 then v.2 else 0) = v.1 + v.2 ↔
      (0 < v.1 → o.1 = true) ∧ (0 < v.2 → o.2 = true)) := by
  have h1 : 0 ≤ v.1 := hv.1.1
  have h2 : 0 ≤ v.2 := hv.2.1
  rcases o with ⟨a, b⟩
  refine ⟨?_, fun h => ?_, fun ⟨h3, h4⟩ => ?_⟩
  · cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;>
      first
        | rfl
        | (exfalso; linarith)
  · have e1 : (if (a, b).1 then v.1 else 0) = v.1 := by
      rcases h1.eq_or_lt with z | z
      · rw [← z, ite_self]
      · rw [h3 z]
        rfl
    have e2 : (if (a, b).2 then v.2 else 0) = v.2 := by
      rcases h2.eq_or_lt with z | z
      · rw [← z, ite_self]
      · rw [h4 z]
        rfl
    rw [e1, e2]

/-- **Distortions of efficiency** (Börgers, p. 28). At the optimal prices, all buyers with positive
values below `2/3` whose sum is below the bundle price get nothing, and buyers of a single
good do not get the other good even if its value is positive. -/
theorem claim_2_4_distortions {d : ℝ × ℝ → Bool × Bool}
    (hd : BundlingDemand (2 / 3) (2 / 3) bundlingBundlePrice d) :
    d (1 / 4, 1 / 4) = (false, false) ∧ d (3 / 4, 1 / 10) = (true, false) ∧
      d (1 / 10, 3 / 4) = (false, true) := by
  have hs := bundlingBundlePrice_bounds
  refine ⟨(claim_2_4_figure hd ?_).2.2.2 ?_ ?_ ?_, (claim_2_4_figure hd ?_).1 ?_ ?_,
    (claim_2_4_figure hd ?_).2.1 ?_ ?_⟩
  all_goals first
    | (simp only; linarith)
    | (constructor <;> constructor <;> norm_num)

/-- **The optimal allocation among all mechanisms.** In an incentive-compatible and individually
rational mechanism, random or not, with the largest expected revenue, the allocation and the
transfer are those of Figure 2.3 with the prices (2.42), at every valuation off the boundaries of
the regions. -/
theorem claim_2_4_optimal_allocation {m : BundlingMechanism} (h : m.IC) (hIR : m.IR)
    (hopt : m.revenue = (12 + 2 * √2) / 27) {v : ℝ × ℝ} (hv : v ∈ bundlingSquare) :
    (2 / 3 < v.1 → v.2 < bundlingBundlePrice - 2 / 3 →
      m.qA v = 1 ∧ m.qB v = 0 ∧ m.t v = 2 / 3) ∧
    (2 / 3 < v.2 → v.1 < bundlingBundlePrice - 2 / 3 →
      m.qA v = 0 ∧ m.qB v = 1 ∧ m.t v = 2 / 3) ∧
    (bundlingBundlePrice - 2 / 3 < v.1 → bundlingBundlePrice - 2 / 3 < v.2 →
      bundlingBundlePrice < v.1 + v.2 →
      m.qA v = 1 ∧ m.qB v = 1 ∧ m.t v = bundlingBundlePrice) ∧
    (v.1 < 2 / 3 → v.2 < 2 / 3 → v.1 + v.2 < bundlingBundlePrice →
      m.qA v = 0 ∧ m.qB v = 0 ∧ m.t v = 0) := by
  have hs := bundlingBundlePrice_bounds
  have hu := (claim_2_4_optimal_all_mechanisms h hIR).2.1 hopt
  obtain ⟨x, y⟩ := v
  obtain ⟨hx, hy⟩ := hv
  simp only at hx hy ⊢
  have hv : (x, y) ∈ bundlingSquare := ⟨hx, hy⟩
  obtain ⟨a0, a1⟩ := m.qA_mem _ hv
  obtain ⟨b0, b1⟩ := m.qB_mem _ hv
  have ht : m.t (x, y) = x * m.qA (x, y) + y * m.qB (x, y) - bundlingOptimalUtility x y := by
    rw [← hu _ hv]
    simp only [BundlingMechanism.u]
    ring
  -- comparisons with another valuation in the same row or column
  have A0 : ∀ x', x < x' → x' ≤ 1 →
      bundlingOptimalUtility x' y = bundlingOptimalUtility x y → m.qA (x, y) = 0 := by
    intro x' h1 h2 h3
    have hx' : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans h1.le, h2⟩
    have h4 := (h.slopeA hx hx' hy).1
    rw [hu (x', y) ⟨hx', hy⟩, hu _ hv, h3, sub_self] at h4
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 h1)) a0
  have A1 : ∀ x', x' < x → 0 ≤ x' →
      bundlingOptimalUtility x y - bundlingOptimalUtility x' y = x - x' → m.qA (x, y) = 1 := by
    intro x' h1 h2 h3
    have hx' : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨h2, h1.le.trans hx.2⟩
    have h4 := (h.slopeA hx' hx hy).2
    rw [hu (x', y) ⟨hx', hy⟩, hu _ hv, h3] at h4
    exact le_antisymm a1 (le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1))
  have B0 : ∀ y', y < y' → y' ≤ 1 →
      bundlingOptimalUtility x y' = bundlingOptimalUtility x y → m.qB (x, y) = 0 := by
    intro y' h1 h2 h3
    have hy' : y' ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans h1.le, h2⟩
    have h4 := (h.slopeB hx hy hy').1
    rw [hu (x, y') ⟨hx, hy'⟩, hu _ hv, h3, sub_self] at h4
    exact le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 h1)) b0
  have B1 : ∀ y', y' < y → 0 ≤ y' →
      bundlingOptimalUtility x y - bundlingOptimalUtility x y' = y - y' → m.qB (x, y) = 1 := by
    intro y' h1 h2 h3
    have hy' : y' ∈ Set.Icc (0 : ℝ) 1 := ⟨h2, h1.le.trans hy.2⟩
    have h4 := (h.slopeB hx hy' hy).2
    rw [hu (x, y') ⟨hx, hy'⟩, hu _ hv, h3] at h4
    exact le_antisymm b1 (le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1))
  -- the utility on the closed regions
  have rA : ∀ a b, 2 / 3 ≤ a → b ≤ bundlingBundlePrice - 2 / 3 →
      bundlingOptimalUtility a b = a - 2 / 3 := fun a b => bundlingOptimalUtility_A
  have rAB : ∀ a b, bundlingBundlePrice - 2 / 3 ≤ a → bundlingBundlePrice - 2 / 3 ≤ b →
      bundlingBundlePrice ≤ a + b → bundlingOptimalUtility a b = a + b - bundlingBundlePrice :=
    fun a b => bundlingOptimalUtility_both
  have rN : ∀ a b, a ≤ 2 / 3 → b ≤ 2 / 3 → a + b ≤ bundlingBundlePrice →
      bundlingOptimalUtility a b = 0 := fun a b => bundlingOptimalUtility_none
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · have e0 := rA x y h1.le h2.le
    have q1 := A1 ((x + 2 / 3) / 2) (by linarith) (by linarith) (by
      rw [e0, rA _ y (by linarith) h2.le]
      ring)
    have q2 := B0 ((y + (bundlingBundlePrice - 2 / 3)) / 2) (by linarith) (by linarith) (by
      rw [e0, rA x _ h1.le (by linarith)])
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 : bundlingOptimalUtility x y = y - 2 / 3 := by
      rw [bundlingOptimalUtility_symm, rA y x h1.le h2.le]
    have q1 := A0 ((x + (bundlingBundlePrice - 2 / 3)) / 2) (by linarith) (by linarith) (by
      rw [e0, bundlingOptimalUtility_symm, rA y _ h1.le (by linarith)])
    have q2 := B1 ((y + 2 / 3) / 2) (by linarith) (by linarith) (by
      rw [e0, bundlingOptimalUtility_symm x, rA _ x (by linarith) h2.le]
      ring)
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 := rAB x y h1.le h2.le h3.le
    have k1 := le_max_left (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y)
    have k2 := le_max_right (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y)
    have k3 : max (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - y) < x :=
      max_lt h1 (by linarith)
    have l1 := le_max_left (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x)
    have l2 := le_max_right (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x)
    have l3 : max (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice - x) < y :=
      max_lt h2 (by linarith)
    have q1 := A1 _ k3 (by linarith) (by
      rw [e0, rAB _ y k1 h2.le (by linarith)]
      ring)
    have q2 := B1 _ l3 (by linarith) (by
      rw [e0, rAB x _ h1.le l1 (by linarith)]
      ring)
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring
  · have e0 := rN x y h1.le h2.le h3.le
    have k1 := min_le_left (2 / 3) (bundlingBundlePrice - y)
    have k2 := min_le_right (2 / 3) (bundlingBundlePrice - y)
    have k3 : x < min (2 / 3) (bundlingBundlePrice - y) := lt_min h1 (by linarith)
    have l1 := min_le_left (2 / 3) (bundlingBundlePrice - x)
    have l2 := min_le_right (2 / 3) (bundlingBundlePrice - x)
    have l3 : y < min (2 / 3) (bundlingBundlePrice - x) := lt_min h2 (by linarith)
    have q1 := A0 _ k3 (by linarith) (by rw [e0, rN _ y k1 h2.le (by linarith)])
    have q2 := B0 _ l3 (by linarith) (by rw [e0, rN x _ h1.le l1 (by linarith)])
    refine ⟨q1, q2, ?_⟩
    rw [ht, q1, q2, e0]
    ring

/-- **Uniqueness of the optimal mechanism.** Two incentive-compatible and individually rational
mechanisms with the largest expected revenue have the same allocation and the same transfer at
almost every valuation. -/
theorem claim_2_4_optimal_unique {m m' : BundlingMechanism} (h : m.IC) (hIR : m.IR)
    (hopt : m.revenue = (12 + 2 * √2) / 27) (h' : m'.IC) (hIR' : m'.IR)
    (hopt' : m'.revenue = (12 + 2 * √2) / 27) :
    ∀ᵐ v ∂(volume.restrict bundlingSquare),
      m.qA v = m'.qA v ∧ m.qB v = m'.qB v ∧ m.t v = m'.t v := by
  have hs := bundlingBundlePrice_bounds
  have hne : ∀ᵐ v : ℝ × ℝ, v.1 ≠ 2 / 3 ∧ v.1 ≠ bundlingBundlePrice - 2 / 3 ∧ v.2 ≠ 2 / 3 ∧
      v.2 ≠ bundlingBundlePrice - 2 / 3 ∧ v.1 + v.2 ≠ bundlingBundlePrice := by
    rw [Measure.volume_eq_prod]
    have hf : ∀ c : ℝ, ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), v.1 ≠ c := fun c =>
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)
    have hg : ∀ c : ℝ, ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), v.2 ≠ c := fun c =>
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume c)
    have hd : ∀ᵐ v : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
        v.1 + v.2 ≠ bundlingBundlePrice := by
      have hms : MeasurableSet {v : ℝ × ℝ | v.1 + v.2 ≠ bundlingBundlePrice} :=
        (measurableSet_eq_fun (by fun_prop) measurable_const).compl
      refine (Measure.ae_prod_iff_ae_ae hms).2 (Filter.Eventually.of_forall fun x => ?_)
      filter_upwards [Measure.ae_ne volume (bundlingBundlePrice - x)] with y hy h
      exact hy (by linarith)
    filter_upwards [hf (2 / 3), hf (bundlingBundlePrice - 2 / 3), hg (2 / 3),
      hg (bundlingBundlePrice - 2 / 3), hd] with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [ae_restrict_of_ae hne,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with v ⟨n1, n2, n3, n4, n5⟩ hv
  obtain ⟨a1, a2, a3, a4⟩ := claim_2_4_optimal_allocation h hIR hopt hv
  obtain ⟨b1, b2, b3, b4⟩ := claim_2_4_optimal_allocation h' hIR' hopt' hv
  have fin : ∀ {x y z : ℝ}, (m.qA v = x ∧ m.qB v = y ∧ m.t v = z) →
      (m'.qA v = x ∧ m'.qB v = y ∧ m'.t v = z) →
      m.qA v = m'.qA v ∧ m.qB v = m'.qB v ∧ m.t v = m'.t v := fun p q =>
    ⟨p.1.trans q.1.symm, p.2.1.trans q.2.1.symm, p.2.2.trans q.2.2.symm⟩
  rcases lt_or_gt_of_ne n1 with c1 | c1
  · rcases lt_or_gt_of_ne n3 with c3 | c3
    · rcases lt_or_gt_of_ne n5 with c5 | c5
      · exact fin (a4 c1 c3 c5) (b4 c1 c3 c5)
      · exact fin (a3 (by linarith) (by linarith) c5) (b3 (by linarith) (by linarith) c5)
    · rcases lt_or_gt_of_ne n2 with c2 | c2
      · exact fin (a2 c3 c2) (b2 c3 c2)
      · exact fin (a3 c2 (by linarith) (by linarith)) (b3 c2 (by linarith) (by linarith))
  · rcases lt_or_gt_of_ne n4 with c4 | c4
    · exact fin (a1 c1 c4) (b1 c1 c4)
    · exact fin (a3 (by linarith) c4 (by linarith)) (b3 (by linarith) c4 (by linarith))

end Borgers.Screening

set_option linter.style.longLine false
#print axioms Borgers.Screening.DirectMechanism
#print axioms Borgers.Screening.DirectMechanism.mk
#print axioms Borgers.Screening.DirectMechanism.q
#print axioms Borgers.Screening.DirectMechanism.t
#print axioms Borgers.Screening.DirectMechanism.IsUnitAlloc
#print axioms Borgers.Screening.DirectMechanism.payoff
#print axioms Borgers.Screening.DirectMechanism.IsIC
#print axioms Borgers.Screening.DirectMechanism.IsIR
#print axioms Borgers.Screening.DirectMechanism.IsIC.mono
#print axioms Borgers.Screening.DirectMechanism.IsIC.payoff_slope_bounds
#print axioms Borgers.Screening.DirectMechanism.IsIC.monotoneOn_q
#print axioms Borgers.Screening.DirectMechanism.IsIC.monotoneOn_payoff
#print axioms Borgers.Screening.DirectMechanism.IsIC.monotoneOn_t
#print axioms Borgers.Screening.DirectMechanism.IsIC.isIR_iff
#print axioms Borgers.Screening.DirectMechanism.isIC_iff_linearIC
#print axioms Borgers.Screening.DirectMechanism.isIC_iff_payoff
#print axioms Borgers.Screening.DirectMechanism.isIC_iff
#print axioms Borgers.Screening.DirectMechanism.IsIC.payoff_eq
#print axioms Borgers.Screening.DirectMechanism.IsIC.t_eq
#print axioms Borgers.Screening.DirectMechanism.IsIC.convexOn_payoff
#print axioms Borgers.Screening.DirectMechanism.extendIcc
#print axioms Borgers.Screening.DirectMechanism.extendIcc_of_mem
#print axioms Borgers.Screening.DirectMechanism.monotone_extendIcc
#print axioms Borgers.Screening.DirectMechanism.extendIcc_mem
#print axioms Borgers.Screening.DirectMechanism.IsIC.payoff_eq_extend
#print axioms Borgers.Screening.DirectMechanism.IsIC.hasDerivAt_payoff
#print axioms Borgers.Screening.DirectMechanism.IsIC.exists_extension
#print axioms Borgers.Screening.lemma_2_1
#print axioms Borgers.Screening.lemma_2_2
#print axioms Borgers.Screening.lemma_2_2_lowest
#print axioms Borgers.Screening.lemma_2_2_highest
#print axioms Borgers.Screening.freeExceptZero
#print axioms Borgers.Screening.lemma_2_2_printed_false
#print axioms Borgers.Screening.lemma_2_3
#print axioms Borgers.Screening.lemma_2_4
#print axioms Borgers.Screening.proposition_2_2
#print axioms Borgers.Screening.proposition_2_3
#print axioms Borgers.Screening.claim_2_2_unique_payments
#print axioms Borgers.Screening.claim_2_2_same_payoffs
#print axioms Borgers.Screening.claim_2_2_same_payments
#print axioms Borgers.Screening.Lottery
#print axioms Borgers.Screening.Lottery.mk
#print axioms Borgers.Screening.Lottery.law
#print axioms Borgers.Screening.Lottery.prob
#print axioms Borgers.Screening.Lottery.integrable_pay
#print axioms Borgers.Screening.Lottery.win
#print axioms Borgers.Screening.Lottery.pay
#print axioms Borgers.Screening.Lottery.win_mem
#print axioms Borgers.Screening.Lottery.utility_eq
#print axioms Borgers.Screening.Lottery.sure
#print axioms Borgers.Screening.Lottery.sure_win
#print axioms Borgers.Screening.Lottery.sure_pay
#print axioms Borgers.Screening.SellingProcedure
#print axioms Borgers.Screening.SellingProcedure.mk
#print axioms Borgers.Screening.SellingProcedure.win
#print axioms Borgers.Screening.SellingProcedure.pay
#print axioms Borgers.Screening.SellingProcedure.win_mem
#print axioms Borgers.Screening.SellingProcedure.ofLotteries
#print axioms Borgers.Screening.SellingProcedure.payoff
#print axioms Borgers.Screening.SellingProcedure.IsBest
#print axioms Borgers.Screening.SellingProcedure.Mixed
#print axioms Borgers.Screening.SellingProcedure.randomise
#print axioms Borgers.Screening.SellingProcedure.IsBest.randomise_le
#print axioms Borgers.Screening.DirectMechanism.procedure
#print axioms Borgers.Screening.DirectMechanism.isIC_iff_isBest
#print axioms Borgers.Screening.proposition_2_1
#print axioms Borgers.Screening.proposition_2_1_randomised
#print axioms Borgers.Screening.DynamicProcedure
#print axioms Borgers.Screening.DynamicProcedure.mk
#print axioms Borgers.Screening.DynamicProcedure.P
#print axioms Borgers.Screening.DynamicProcedure.prob
#print axioms Borgers.Screening.DynamicProcedure.horizon
#print axioms Borgers.Screening.DynamicProcedure.signal
#print axioms Borgers.Screening.DynamicProcedure.outcome
#print axioms Borgers.Screening.DynamicProcedure.history
#print axioms Borgers.Screening.DynamicProcedure.reached
#print axioms Borgers.Screening.DynamicProcedure.Strategy
#print axioms Borgers.Screening.DynamicProcedure.toProcedure
#print axioms Borgers.Screening.proposition_2_1_dynamic
#print axioms Borgers.Screening.claim_2_2_payoff_equivalence_indirect
#print axioms Borgers.Screening.claim_2_2_revenue_equivalence_indirect
#print axioms Borgers.Screening.claim_2_2_no_participation
#print axioms Borgers.Screening.integrable_of_monotoneOn_Icc
#print axioms Borgers.Screening.DirectMechanism.revenue
#print axioms Borgers.Screening.DirectMechanism.IsFeasible
#print axioms Borgers.Screening.DirectMechanism.IsOptimal
#print axioms Borgers.Screening.DirectMechanism.revenue_congr
#print axioms Borgers.Screening.postedPrice
#print axioms Borgers.Screening.postedPrice_t
#print axioms Borgers.Screening.postedPrice_of_gt
#print axioms Borgers.Screening.postedPrice_of_lt
#print axioms Borgers.Screening.postedPrice_self
#print axioms Borgers.Screening.postedPrice_payoff
#print axioms Borgers.Screening.postedPrice_mem
#print axioms Borgers.Screening.postedPrice_isFeasible
#print axioms Borgers.Screening.postedPrice_revenue
#print axioms Borgers.Screening.postedPrice_one_revenue
#print axioms Borgers.Screening.postedPrice_revenue_of_noAtom
#print axioms Borgers.Screening.claim_2_2_posted_price_revenue
#print axioms Borgers.Screening.exists_optimal_price
#print axioms Borgers.Screening.claim_2_2_optimal_price_exists
#print axioms Borgers.Screening.lemma_2_5
#print axioms Borgers.Screening.ruleRevenue
#print axioms Borgers.Screening.rentMechanism
#print axioms Borgers.Screening.claim_2_2_equation_2_15
#print axioms Borgers.Screening.integrable_rent
#print axioms Borgers.Screening.revenue_eq_ruleRevenue
#print axioms Borgers.Screening.ruleRevenue_congr
#print axioms Borgers.Screening.rent_postedPrice
#print axioms Borgers.Screening.ruleRevenue_postedPrice
#print axioms Borgers.Screening.claim_2_2_nonstochastic
#print axioms Borgers.Screening.eq_postedPrice_of_threshold
#print axioms Borgers.Screening.ruleRevenue_nonstochastic_le
#print axioms Borgers.Screening.ruleRevenue_eq
#print axioms Borgers.Screening.IncreasingRules
#print axioms Borgers.Screening.helly_unitInterval
#print axioms Borgers.Screening.helly_Icc
#print axioms Borgers.Screening.convex_increasingRules
#print axioms Borgers.Screening.integrable_of_mem_increasingRules
#print axioms Borgers.Screening.lemma_2_6_functions
#print axioms Borgers.Screening.increasingClasses
#print axioms Borgers.Screening.dist_L1_eq_integral
#print axioms Borgers.Screening.exists_class_of_mem
#print axioms Borgers.Screening.lemma_2_6_general
#print axioms Borgers.Screening.lemma_2_6
#print axioms Borgers.Screening.definition_2_4
#print axioms Borgers.Screening.claim_2_2_triangle
#print axioms Borgers.Screening.claim_2_2_circle
#print axioms Borgers.Screening.proposition_2_4_general
#print axioms Borgers.Screening.proposition_2_4
#print axioms Borgers.Screening.claim_2_2_extreme_points_suffice
#print axioms Borgers.Screening.perturbation
#print axioms Borgers.Screening.perturbation_add
#print axioms Borgers.Screening.perturbation_sub
#print axioms Borgers.Screening.perturbation_eq_zero
#print axioms Borgers.Screening.perturbation_mem
#print axioms Borgers.Screening.eq_zero_of_add_sub_mem
#print axioms Borgers.Screening.lemma_2_7_general
#print axioms Borgers.Screening.lemma_2_7
#print axioms Borgers.Screening.increasingFunctions
#print axioms Borgers.Screening.convex_increasingFunctions
#print axioms Borgers.Screening.lemma_2_7_functions
#print axioms Borgers.Screening.lemma_2_7_printed_false
#print axioms Borgers.Screening.integrable_weight_mul
#print axioms Borgers.Screening.weightedIntegral
#print axioms Borgers.Screening.weightedIntegral_apply
#print axioms Borgers.Screening.referenceMeasure
#print axioms Borgers.Screening.law_le_referenceMeasure
#print axioms Borgers.Screening.lebesgue_le_referenceMeasure
#print axioms Borgers.Screening.referenceMeasure_compl
#print axioms Borgers.Screening.measurable_tail
#print axioms Borgers.Screening.abs_projIcc_le
#print axioms Borgers.Screening.abs_tail_le
#print axioms Borgers.Screening.revenueFunctional
#print axioms Borgers.Screening.revenueFunctional_apply
#print axioms Borgers.Screening.claim_2_2_revenue_linear
#print axioms Borgers.Screening.exists_nonstochastic_optimum
#print axioms Borgers.Screening.ruleRevenue_le
#print axioms Borgers.Screening.proposition_2_5_general
#print axioms Borgers.Screening.DirectMechanism.IsFeasible.congr
#print axioms Borgers.Screening.agrees_postedPrice
#print axioms Borgers.Screening.proposition_2_5
#print axioms Borgers.Screening.proposition_2_5_boundary_type
#print axioms Borgers.Screening.proposition_2_5_exists
#print axioms Borgers.Screening.proposition_2_5_all_mechanisms
#print axioms Borgers.Screening.levelRule
#print axioms Borgers.Screening.levelRule_mem
#print axioms Borgers.Screening.integral_level
#print axioms Borgers.Screening.layerCake
#print axioms Borgers.Screening.ruleRevenue_eq_mixture
#print axioms Borgers.Screening.ruleRevenue_le_elementary
#print axioms Borgers.Screening.proposition_2_5_unique
#print axioms Borgers.Screening.proposition_2_5_unique_density
#print axioms Borgers.Screening.claim_2_2_mixture_optimal
#print axioms Borgers.Screening.proposition_2_5_uniform
#print axioms Borgers.Screening.claim_2_2_revenue_continuous
#print axioms Borgers.Screening.claim_2_2_revenue_bounded_density
#print axioms Borgers.Screening.spikeDens
#print axioms Borgers.Screening.integral_spikeDens
#print axioms Borgers.Screening.spikeDensity
#print axioms Borgers.Screening.claim_2_2_revenue_continuous_printed_false
#print axioms Borgers.Screening.twoStage
#print axioms Borgers.Screening.BuysFirst
#print axioms Borgers.Screening.problem_2_a_cutoff
#print axioms Borgers.Screening.uniform_integral_below
#print axioms Borgers.Screening.twoStage_reached
#print axioms Borgers.Screening.twoStageRule
#print axioms Borgers.Screening.twoStageRule_reached
#print axioms Borgers.Screening.integrable_below
#print axioms Borgers.Screening.twoStageStrategy
#print axioms Borgers.Screening.twoStageDirect
#print axioms Borgers.Screening.twoStage_win_pay
#print axioms Borgers.Screening.twoStageDirect_payoff
#print axioms Borgers.Screening.problem_2_a_optimal
#print axioms Borgers.Screening.problem_2_a
#print axioms Borgers.Screening.problem_2_a_unit
#print axioms Borgers.Screening.twoTypes
#print axioms Borgers.Screening.twoTypes_isProbabilityMeasure
#print axioms Borgers.Screening.twoTypes_compl
#print axioms Borgers.Screening.integral_twoTypes
#print axioms Borgers.Screening.highOnly
#print axioms Borgers.Screening.problem_2_b
#print axioms Borgers.Screening.problem_2_c
#print axioms Borgers.Screening.problem_2_c_finite
#print axioms Borgers.Screening.twoTypes_real_Iic
#print axioms Borgers.Screening.problem_2_c_printed_price_fails
#print axioms Borgers.Screening.NonlinearUtility
#print axioms Borgers.Screening.NonlinearUtility.mk
#print axioms Borgers.Screening.NonlinearUtility.zero
#print axioms Borgers.Screening.NonlinearUtility.cont
#print axioms Borgers.Screening.NonlinearUtility.strictMono
#print axioms Borgers.Screening.NonlinearUtility.strictConcave
#print axioms Borgers.Screening.NonlinearUtility.diff
#print axioms Borgers.Screening.NonlinearSmoothUtility
#print axioms Borgers.Screening.NonlinearSmoothUtility.mk
#print axioms Borgers.Screening.NonlinearSmoothUtility.zero
#print axioms Borgers.Screening.NonlinearSmoothUtility.deriv₁
#print axioms Borgers.Screening.NonlinearSmoothUtility.deriv₂
#print axioms Borgers.Screening.NonlinearSmoothUtility.pos
#print axioms Borgers.Screening.NonlinearSmoothUtility.neg
#print axioms Borgers.Screening.NonlinearSmoothUtility.hasDerivAt
#print axioms Borgers.Screening.NonlinearSmoothUtility.continuousOn₁
#print axioms Borgers.Screening.NonlinearSmoothUtility.strictAntiOn₁
#print axioms Borgers.Screening.NonlinearSmoothUtility.toUtility
#print axioms Borgers.Screening.NonlinearUtility.nonneg
#print axioms Borgers.Screening.nonlinearSmoothUtility_instance
#print axioms Borgers.Screening.NonlinearTypeSet
#print axioms Borgers.Screening.NonlinearTypeSet.mk
#print axioms Borgers.Screening.NonlinearTypeSet.lo_mem
#print axioms Borgers.Screening.NonlinearTypeSet.lo_le
#print axioms Borgers.Screening.NonlinearTypeSet.ord
#print axioms Borgers.Screening.nonlinearTypeSet_Icc
#print axioms Borgers.Screening.nonlinearTypeSet_Ici
#print axioms Borgers.Screening.NonlinearTypeSet.Icc_subset
#print axioms Borgers.Screening.NonlinearMechanism
#print axioms Borgers.Screening.NonlinearMechanism.mk
#print axioms Borgers.Screening.NonlinearMechanism.q
#print axioms Borgers.Screening.NonlinearMechanism.t
#print axioms Borgers.Screening.NonlinearMechanism.q_nonneg
#print axioms Borgers.Screening.NonlinearIC
#print axioms Borgers.Screening.NonlinearIR
#print axioms Borgers.Screening.claim_2_3_revelation
#print axioms Borgers.Screening.nonlinear_ic_iff_aux
#print axioms Borgers.Screening.nonlinear_monotone_iff
#print axioms Borgers.Screening.equation_2_18
#print axioms Borgers.Screening.problem_2_e
#print axioms Borgers.Screening.equation_2_19
#print axioms Borgers.Screening.nonlinearSurplus
#print axioms Borgers.Screening.NonlinearFOC
#print axioms Borgers.Screening.nonlinearSurplus_strictConcaveOn
#print axioms Borgers.Screening.nonlinearSurplus_hasDerivAt
#print axioms Borgers.Screening.nonlinearSurplus_continuousOn
#print axioms Borgers.Screening.nonlinear_deriv_nonneg
#print axioms Borgers.Screening.claim_2_3_no_solution
#print axioms Borgers.Screening.claim_2_3_foc_iff_max
#print axioms Borgers.Screening.claim_2_3_max_strict
#print axioms Borgers.Screening.nonlinearFOC_unique
#print axioms Borgers.Screening.claim_2_3_monotone_in_weight
#print axioms Borgers.Screening.claim_2_3_foc_exists
#print axioms Borgers.Screening.claim_2_3_foc_printed
#print axioms Borgers.Screening.nonlinear_swap
#print axioms Borgers.Screening.NonlinearDensity
#print axioms Borgers.Screening.NonlinearDensity.mk
#print axioms Borgers.Screening.NonlinearDensity.typeSet
#print axioms Borgers.Screening.NonlinearDensity.integrable
#print axioms Borgers.Screening.NonlinearDensity.pos
#print axioms Borgers.Screening.NonlinearDensity.mass
#print axioms Borgers.Screening.nonlinearCDF
#print axioms Borgers.Screening.nonlinearVirtual
#print axioms Borgers.Screening.NonlinearTypeSet.measurableSet
#print axioms Borgers.Screening.nonlinear_survival
#print axioms Borgers.Screening.nonlinearCDF_le_one
#print axioms Borgers.Screening.nonlinearVirtual_le
#print axioms Borgers.Screening.nonlinear_integral_Iic
#print axioms Borgers.Screening.equation_2_23
#print axioms Borgers.Screening.equation_2_24
#print axioms Borgers.Screening.nonlinearProfit
#print axioms Borgers.Screening.NonlinearProfitIntegrable
#print axioms Borgers.Screening.nonlinear_utility_integrable
#print axioms Borgers.Screening.nonlinear_optimal
#print axioms Borgers.Screening.NonlinearModel
#print axioms Borgers.Screening.NonlinearModel.mk
#print axioms Borgers.Screening.NonlinearModel.cost_pos
#print axioms Borgers.Screening.NonlinearModel.lo_lt_hi
#print axioms Borgers.Screening.NonlinearModel.utility
#print axioms Borgers.Screening.NonlinearModel.density
#print axioms Borgers.Screening.NonlinearModel.top_trades
#print axioms Borgers.Screening.NonlinearModel.top_finite
#print axioms Borgers.Screening.NonlinearPrintedModel
#print axioms Borgers.Screening.NonlinearPrintedModel.mk
#print axioms Borgers.Screening.NonlinearPrintedModel.cost_pos
#print axioms Borgers.Screening.NonlinearPrintedModel.lo_lt_hi
#print axioms Borgers.Screening.NonlinearPrintedModel.utility
#print axioms Borgers.Screening.NonlinearPrintedModel.density
#print axioms Borgers.Screening.NonlinearPrintedModel.top_trades
#print axioms Borgers.Screening.NonlinearPrintedModel.top_finite
#print axioms Borgers.Screening.NonlinearPrintedModel.toModel
#print axioms Borgers.Screening.nonlinearCDF_Icc
#print axioms Borgers.Screening.nonlinearVirtual_Icc
#print axioms Borgers.Screening.NonlinearRegular
#print axioms Borgers.Screening.nonlinearRegular_iff
#print axioms Borgers.Screening.nonlinearCDF_top
#print axioms Borgers.Screening.nonlinearCDF_lt_one
#print axioms Borgers.Screening.claim_2_3_hazard_rate
#print axioms Borgers.Screening.nonlinear_mono_mul_integrable
#print axioms Borgers.Screening.nonlinear_profit_integrable
#print axioms Borgers.Screening.NonlinearModel.surplus_bound
#print axioms Borgers.Screening.claim_2_3_virtual_surplus
#print axioms Borgers.Screening.equation_2_20
#print axioms Borgers.Screening.proposition_2_6_general
#print axioms Borgers.Screening.proposition_2_6_exists
#print axioms Borgers.Screening.proposition_2_6
#print axioms Borgers.Screening.proposition_2_6_schedule
#print axioms Borgers.Screening.claim_2_3_observable
#print axioms Borgers.Screening.claim_2_3_no_distortion_top
#print axioms Borgers.Screening.claim_2_3_downward_distortion
#print axioms Borgers.Screening.claim_2_3_willingness_to_pay
#print axioms Borgers.Screening.claim_2_3_information_rent
#print axioms Borgers.Screening.nonlinearDensity_uniform
#print axioms Borgers.Screening.equation_2_34
#print axioms Borgers.Screening.nonlinearRegular_uniform
#print axioms Borgers.Screening.nonlinearPrintedModel_instance
#print axioms Borgers.Screening.NonlinearStochasticMechanism
#print axioms Borgers.Screening.NonlinearStochasticMechanism.mk
#print axioms Borgers.Screening.NonlinearStochasticMechanism.κ
#print axioms Borgers.Screening.NonlinearStochasticMechanism.t
#print axioms Borgers.Screening.NonlinearStochasticMechanism.prob
#print axioms Borgers.Screening.NonlinearStochasticMechanism.nonneg
#print axioms Borgers.Screening.NonlinearStochasticMechanism.mean
#print axioms Borgers.Screening.NonlinearStochasticIC
#print axioms Borgers.Screening.NonlinearStochasticIR
#print axioms Borgers.Screening.nonlinearStochasticProfit
#print axioms Borgers.Screening.nonlinear_utility_le_affine
#print axioms Borgers.Screening.nonlinear_certainty_equivalent
#print axioms Borgers.Screening.claim_2_3_deterministic
#print axioms Borgers.Screening.claim_2_3_note_7
#print axioms Borgers.Screening.nonlinearDirac
#print axioms Borgers.Screening.nonlinearDirac_spec
#print axioms Borgers.Screening.nonlinearUtility_sqrt
#print axioms Borgers.Screening.nonlinear_deriv_sqrt
#print axioms Borgers.Screening.example_2_1_outside_assumptions
#print axioms Borgers.Screening.nonlinearModel_sqrt
#print axioms Borgers.Screening.nonlinearSqrtMechanism
#print axioms Borgers.Screening.nonlinearSqrt_low
#print axioms Borgers.Screening.nonlinearSqrt_high
#print axioms Borgers.Screening.nonlinearSqrt_utility
#print axioms Borgers.Screening.nonlinearSqrt_integral
#print axioms Borgers.Screening.example_2_1_conditions
#print axioms Borgers.Screening.example_2_1
#print axioms Borgers.Screening.equation_2_35
#print axioms Borgers.Screening.example_2_1_profit
#print axioms Borgers.Screening.nonlinearSqrtTariff
#print axioms Borgers.Screening.equation_2_38
#print axioms Borgers.Screening.equation_2_39
#print axioms Borgers.Screening.claim_2_3_tariff
#print axioms Borgers.Screening.equation_2_40
#print axioms Borgers.Screening.nonlinearUtility_rpow
#print axioms Borgers.Screening.nonlinearPowerQuantity
#print axioms Borgers.Screening.nonlinearPowerQuantity_utility
#print axioms Borgers.Screening.nonlinearPowerQuantity_foc
#print axioms Borgers.Screening.nonlinearExpDensity
#print axioms Borgers.Screening.nonlinearExp_tail
#print axioms Borgers.Screening.nonlinearDensity_exp
#print axioms Borgers.Screening.nonlinearCDF_exp
#print axioms Borgers.Screening.nonlinearVirtual_exp
#print axioms Borgers.Screening.nonlinear_integral_max_rpow
#print axioms Borgers.Screening.nonlinearExpMechanism
#print axioms Borgers.Screening.problem_2_d_profit_bound
#print axioms Borgers.Screening.problem_2_d
#print axioms Borgers.Screening.problem_2_d_excluded
#print axioms Borgers.Screening.problem_2_d_half
#print axioms Borgers.Screening.bundlingSquare
#print axioms Borgers.Screening.BundlingMechanism
#print axioms Borgers.Screening.BundlingMechanism.mk
#print axioms Borgers.Screening.BundlingMechanism.qA
#print axioms Borgers.Screening.BundlingMechanism.qB
#print axioms Borgers.Screening.BundlingMechanism.t
#print axioms Borgers.Screening.BundlingMechanism.qA_mem
#print axioms Borgers.Screening.BundlingMechanism.qB_mem
#print axioms Borgers.Screening.BundlingMechanism.qA_meas
#print axioms Borgers.Screening.BundlingMechanism.qB_meas
#print axioms Borgers.Screening.BundlingMechanism.u
#print axioms Borgers.Screening.BundlingMechanism.IC
#print axioms Borgers.Screening.BundlingMechanism.IR
#print axioms Borgers.Screening.BundlingMechanism.revenue
#print axioms Borgers.Screening.bundling_measure
#print axioms Borgers.Screening.BundlingMechanism.IC.slopeA
#print axioms Borgers.Screening.BundlingMechanism.IC.slopeB
#print axioms Borgers.Screening.BundlingMechanism.IC.lipA
#print axioms Borgers.Screening.BundlingMechanism.IC.lipB
#print axioms Borgers.Screening.BundlingMechanism.IC.continuousOn
#print axioms Borgers.Screening.bundling_parts
#print axioms Borgers.Screening.bundling_revenue_eq
#print axioms Borgers.Screening.bundlingBundlePrice
#print axioms Borgers.Screening.bundling_sqrt_bounds
#print axioms Borgers.Screening.bundlingBundlePrice_bounds
#print axioms Borgers.Screening.bundlingOptimalUtility
#print axioms Borgers.Screening.bundlingCut
#print axioms Borgers.Screening.bundlingLow
#print axioms Borgers.Screening.bundlingOptimalUtility_eq
#print axioms Borgers.Screening.bundlingOptimalUtility_symm
#print axioms Borgers.Screening.bundlingOptimalUtility_A
#print axioms Borgers.Screening.bundlingOptimalUtility_both
#print axioms Borgers.Screening.bundlingOptimalUtility_none
#print axioms Borgers.Screening.bundlingOptimalUtility_continuous
#print axioms Borgers.Screening.bundlingLow_mem
#print axioms Borgers.Screening.bundling_row
#print axioms Borgers.Screening.bundlingRowBound
#print axioms Borgers.Screening.bundling_integral_quadratic
#print axioms Borgers.Screening.bundlingRowBound_continuous
#print axioms Borgers.Screening.bundlingRowBound_integral
#print axioms Borgers.Screening.bundling_weight_sign
#print axioms Borgers.Screening.bundling_half
#print axioms Borgers.Screening.bundling_half_optimal
#print axioms Borgers.Screening.bundling_revenue_split
#print axioms Borgers.Screening.claim_2_4_optimal_all_mechanisms
#print axioms Borgers.Screening.bundlingPrice
#print axioms Borgers.Screening.bundlingPayoff
#print axioms Borgers.Screening.BundlingDemand
#print axioms Borgers.Screening.BundlingDemand.mk
#print axioms Borgers.Screening.BundlingDemand.meas
#print axioms Borgers.Screening.BundlingDemand.best
#print axioms Borgers.Screening.bundlingMenuRevenue
#print axioms Borgers.Screening.bundlingDemand_exists
#print axioms Borgers.Screening.bundlingMenuMechanism
#print axioms Borgers.Screening.bundlingMenuMechanism_u
#print axioms Borgers.Screening.bundlingMenuMechanism_ic
#print axioms Borgers.Screening.claim_2_4_ties
#print axioms Borgers.Screening.claim_2_4_no_effect
#print axioms Borgers.Screening.bundlingPrice_optimal
#print axioms Borgers.Screening.bundlingDemand_optimal_utility
#print axioms Borgers.Screening.claim_2_4_optimal_revenue
#print axioms Borgers.Screening.equation_2_42
#print axioms Borgers.Screening.problem_2_f
#print axioms Borgers.Screening.claim_2_4_discount
#print axioms Borgers.Screening.claim_2_4_no_discount_worse
#print axioms Borgers.Screening.claim_2_4_figure
#print axioms Borgers.Screening.claim_2_4_efficiency
#print axioms Borgers.Screening.claim_2_4_distortions
#print axioms Borgers.Screening.claim_2_4_optimal_allocation
#print axioms Borgers.Screening.claim_2_4_optimal_unique
