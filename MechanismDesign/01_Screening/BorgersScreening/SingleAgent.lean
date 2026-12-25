/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.LinearBIC
import MWGMechanismDesign.TypeDensity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRightLim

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
