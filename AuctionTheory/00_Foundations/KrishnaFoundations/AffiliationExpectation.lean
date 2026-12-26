/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationConditional
import Mathlib.Probability.Moments.Covariance

/-!
# Conditional expectations of affiliated variables

Krishna, *Auction Theory*, Appendix D, p. 288, and equation (6.2), p. 88.

* `condMean`, `condMean_mono`: `E[γ(Y) | X = x]` is nondecreasing in `x`; `condMean_id_mono` is the
  regression line of the book. `X` and `Y` may be vectors.
* `condMeanOn`, `condMeanOn_mono`: `E[γ(X, Y) | X = x, Y ∈ S]`, nondecreasing in `x` and in the set
  `S` in the strong set order, such as `{y | y < b}` or a box. This is the form used for auctions:
  some variables are fixed at given values, others are in boxes.
* `boxMean`, `boxMean_mono`: `E[γ(X) | aᵢ ≤ Xᵢ ≤ bᵢ for all i]` for all endpoints in the extended
  reals with `aᵢ ≤ bᵢ`, nondecreasing in every endpoint. If `aᵢ = bᵢ` the event has probability
  zero and the conditional density given `Xᵢ = aᵢ` is used, so that a side of the box may shrink to
  a point or grow from one.
* `covariance_nonneg_of_affiliated`: affiliated variables are nonnegatively correlated.

Everywhere `γ` is measurable and integrable, not bounded, and need be nondecreasing only on a set
that carries the variables. The conditioning event must have positive probability (or positive
density): that is the hypothesis `0 < ...`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β ι : Type*}

/-! ### Means with respect to densities -/

/-- Means with respect to a density `p ≥ 0`, as integrals over the reference measure. -/
theorem integral_withDensity_ofReal_eq [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (γ : α → ℝ) :
    ∫ x, γ x ∂(μ.withDensity fun x => ENNReal.ofReal (p x)) = ∫ x, γ x * p x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hp0 x), mul_comm]

/-- Integrability with respect to a density `p ≥ 0`. -/
theorem integrable_withDensity_ofReal_iff [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (γ : α → ℝ) :
    Integrable γ (μ.withDensity fun x => ENNReal.ofReal (p x)) ↔
      Integrable (fun x => γ x * p x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hp0 x), mul_comm]

/-- **Ratios of integrals are ordered.** If `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`, `p` lives on `S`,
`q` lives on `T`, and `γ x ≤ δ (x ⊔ y)` for `x ∈ S` and `y ∈ T`, then the average of `γ` with the
weight `p` is at most the average of `δ` with the weight `q`. All the results below are cases of
this one. -/
theorem AffLE.weighted_mean_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hpS : ∀ᵐ x ∂μ, x ∉ S → p x = 0) (hqT : ∀ᵐ x ∂ν, x ∉ T → q x = 0) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγi : Integrable (fun x => γ x * p x) μ) (hδi : Integrable (fun x => δ x * q x) ν)
    (hp1 : 0 < ∫ x, p x ∂μ) (hq1 : 0 < ∫ x, q x ∂ν) :
    (∫ x, γ x * p x ∂μ) / ∫ x, p x ∂μ ≤ (∫ x, δ x * q x ∂ν) / ∫ x, q x ∂ν := by
  have ip : Integrable p μ := not_imp_comm.1 integral_undef hp1.ne'
  have iq : Integrable q ν := not_imp_comm.1 integral_undef hq1.ne'
  have f1 : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p x)) :=
    isFiniteMeasure_withDensity_ofReal ip.2
  have f2 : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (q x)) :=
    isFiniteMeasure_withDensity_ofReal iq.2
  have mass : ∀ (ρ : Measure α) (r : α → ℝ), Measurable r → (∀ x, 0 ≤ r x) →
      (ρ.withDensity fun x => ENNReal.ofReal (r x)).real Set.univ = ∫ x, r x ∂ρ := by
    intro ρ r hr hr0
    have := integral_withDensity_ofReal_eq (μ := ρ) hr hr0 fun _ => 1
    simpa using this
  have ne : ∀ (ρ : Measure α) (r : α → ℝ), Measurable r → (∀ x, 0 ≤ r x) → 0 < ∫ x, r x ∂ρ →
      ρ.withDensity (fun x => ENNReal.ofReal (r x)) ≠ 0 := by
    intro ρ r hr hr0 hpos h0
    have := mass ρ r hr hr0
    rw [h0] at this
    simp only [measureReal_zero, Pi.zero_apply] at this
    exact hpos.ne this
  have carry : ∀ (ρ : Measure α) (r : α → ℝ) (U : Set α), Measurable r →
      (∀ᵐ x ∂ρ, x ∉ U → r x = 0) →
      ∀ᵐ x ∂(ρ.withDensity fun x => ENNReal.ofReal (r x)), x ∈ U := by
    intro ρ r U hr hU
    rw [ae_withDensity_iff hr.ennreal_ofReal]
    filter_upwards [hU] with x hx hne
    by_contra hxU
    exact hne (by simp [hx hxU])
  have := (h.withDensity_ofReal hp hq hp0 hq0 hpq).integral_div_le_of_le hST hSm hTm
    (carry μ p S hp hpS) (carry ν q T hq hqT) hγδ hγm hδm
    ((integrable_withDensity_ofReal_iff hp hp0 γ).2 hγi)
    ((integrable_withDensity_ofReal_iff hq hq0 δ).2 hδi) (ne μ p hp hp0 hp1) (ne ν q hq hq0 hq1)
  rwa [integral_withDensity_ofReal_eq hp hp0, integral_withDensity_ofReal_eq hq hq0,
    mass μ p hp hp0, mass ν q hq hq0] at this

/-! ### Conditioning on the value of some variables -/

/-- Krishna, p. 288: `E[γ(Y) | X = x]`, through the conditional density. -/
noncomputable def condMean [MeasureSpace β] (f : α × β → ℝ) (γ : β → ℝ) (x : α) : ℝ :=
  ∫ y, γ y * condDensity f x y

/-- `E[γ(X, Y) | X = x, Y ∈ S]`, through the conditional density of `Y` given `X = x`: some
variables are fixed and the others are restricted to a set. -/
noncomputable def condMeanOn [MeasureSpace β] (f γ : α × β → ℝ) (x : α) (S : Set β) : ℝ :=
  (∫ y in S, γ (x, y) * f (x, y)) / ∫ y in S, f (x, y)

/-- `E[γ(Y) | X = x]` is the case of no restriction on `Y`. -/
theorem condMean_eq_condMeanOn [MeasureSpace β] (f : α × β → ℝ) (γ : β → ℝ) (x : α) :
    condMean f γ x = condMeanOn f (fun p => γ p.2) x Set.univ := by
  simp only [condMean, condMeanOn, condDensity, condMass, Measure.restrict_univ, mul_div_assoc']
  rw [integral_div]

/-- **Monotone conditional expectations, some variables fixed and the others in a set**
(Krishna, p. 288, and Chapters 6 and 7). If `(X, Y)` are affiliated and `γ` is nondecreasing on a
set `D` that carries them, then `E[γ(X, Y) | X = x, Y ∈ S]` is nondecreasing in `x` and in `S`: it
rises when `x ≤ x'` and `S` is below `S'` in the strong set order. Examples of such sets are
`{y | y < b}` and `{y | y < b'}` with `b ≤ b'`, the same sublattice twice, and boxes with ordered
endpoints. `X` and `Y` may be vectors. -/
theorem condMeanOn_mono [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f γ : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {D : Set (α × β)} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ p, p ∉ D → f p = 0) (hγ : MonotoneOn γ D)
    (hγm : Measurable γ) {x x' : α} (hx : x ≤ x') {S S' : Set β} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (hSS : StrongSetLE S S')
    (hi : IntegrableOn (fun y => γ (x, y) * f (x, y)) S)
    (hi' : IntegrableOn (fun y => γ (x', y) * f (x', y)) S')
    (hpos : 0 < ∫ y in S, f (x, y)) (hpos' : 0 < ∫ y in S', f (x', y)) :
    condMeanOn f γ x S ≤ condMeanOn f γ x' S' := by
  have hst : StrongSetLE {y | (x, y) ∈ D} {y | (x', y) ∈ D} := by
    intro y hy y' hy'
    have h1 := hD.supClosed hy hy'
    have h2 := hD.infClosed hy hy'
    rw [Prod.mk_sup_mk, sup_eq_right.2 hx] at h1
    rw [Prod.mk_inf_mk, inf_eq_left.2 hx] at h2
    exact ⟨h1, h2⟩
  refine (AffLE.restrict hβ hS hS' hSS).weighted_mean_le (S := {y | (x, y) ∈ D})
    (T := {y | (x', y) ∈ D}) (p := fun y => f (x, y)) (q := fun y => f (x', y))
    (γ := fun y => γ (x, y)) (δ := fun y => γ (x', y)) (hfm.comp measurable_prodMk_left)
    (hfm.comp measurable_prodMk_left) (fun _ => hf0 _) (fun _ => hf0 _) (hf.slice_le hx) hst
    (measurable_prodMk_left hDm) (measurable_prodMk_left hDm)
    (.of_forall fun y hy => hfD _ hy) (.of_forall fun y hy => hfD _ hy) ?_
    (hγm.comp measurable_prodMk_left) (hγm.comp measurable_prodMk_left) hi hi' hpos hpos'
  intro y hy y' hy'
  exact hγ hy (hst y hy y' hy').1 (Prod.mk_le_mk.2 ⟨hx, le_sup_left⟩)

/-- **`E[γ(Y) | X = x]` is nondecreasing in `x`** (Krishna, p. 288, and equation (6.2), p. 88), for
`γ` nondecreasing on a sublattice `S`, any set of reals when `Y` is one variable, that carries
`Y`. The conditioning variable may be a vector. -/
theorem condMean_mono [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {S : Set β} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hfS : ∀ x y, y ∉ S → f (x, y) = 0) {γ : β → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) {x x' : α} (hx : x ≤ x')
    (hi : Integrable fun y => γ y * f (x, y)) (hi' : Integrable fun y => γ y * f (x', y))
    (hm : 0 < condMass f x) (hm' : 0 < condMass f x') :
    condMean f γ x ≤ condMean f γ x' := by
  rw [condMean_eq_condMeanOn, condMean_eq_condMeanOn]
  refine condMeanOn_mono hβ hf hfm hf0 (D := Set.univ ×ˢ S)
    (isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ hS) (MeasurableSet.univ.prod hSm)
    (fun p hp => hfS p.1 p.2 fun h => hp ⟨trivial, h⟩) (fun p hp q hq hpq => hγ hp.2 hq.2 hpq.2)
    (hγm.comp measurable_snd) hx .univ .univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) ?_ ?_ ?_ ?_
  · simpa using hi
  · simpa using hi'
  · simpa [condMass] using hm
  · simpa [condMass] using hm'

/-- Two real variables: `E[γ(Y) | X = x]` is nondecreasing in `x` (Krishna, p. 288, and
(6.2), p. 88). -/
theorem condMean_mono_real [Lattice α] [MeasurableSpace α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {γ : ℝ → ℝ} (hγ : Monotone γ) {x x' : α}
    (hx : x ≤ x') (hi : Integrable fun y => γ y * f (x, y))
    (hi' : Integrable fun y => γ y * f (x', y)) (hm : 0 < condMass f x)
    (hm' : 0 < condMass f x') : condMean f γ x ≤ condMean f γ x' :=
  condMean_mono (affiliatedLaw_of_linearOrder volume) hf hfm hf0
    ⟨supClosed_univ, infClosed_univ⟩ .univ (fun _ _ h => absurd trivial h) (hγ.monotoneOn _)
    hγ.measurable hx hi hi' hm hm'

/-- **The regression line has a nonnegative slope** (Krishna, p. 288): `E[Y | X = x]` is
nondecreasing in `x`. -/
theorem condMean_id_mono [Lattice α] [MeasurableSpace α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x')
    (hi : Integrable fun y => y * f (x, y)) (hi' : Integrable fun y => y * f (x', y))
    (hm : 0 < condMass f x) (hm' : 0 < condMass f x') :
    condMean f id x ≤ condMean f id x' :=
  condMean_mono_real hf hfm hf0 monotone_id hx hi hi' hm hm'

/-- `E[γ(X, Y) | X = x, Y < b]` is nondecreasing in `(x, b)`, for one real variable `Y`, such as the
highest signal of the others. -/
theorem condMeanOn_Iio_mono [Lattice α] [MeasurableSpace α] {f γ : α × ℝ → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {D : Set (α × ℝ)}
    (hD : IsSublattice D) (hDm : MeasurableSet D) (hfD : ∀ p, p ∉ D → f p = 0)
    (hγ : MonotoneOn γ D) (hγm : Measurable γ) {x x' : α} (hx : x ≤ x') {b b' : ℝ} (hb : b ≤ b')
    (hi : IntegrableOn (fun y => γ (x, y) * f (x, y)) (Set.Iio b))
    (hi' : IntegrableOn (fun y => γ (x', y) * f (x', y)) (Set.Iio b'))
    (hpos : 0 < ∫ y in Set.Iio b, f (x, y)) (hpos' : 0 < ∫ y in Set.Iio b', f (x', y)) :
    condMeanOn f γ x (Set.Iio b) ≤ condMeanOn f γ x' (Set.Iio b') :=
  condMeanOn_mono (affiliatedLaw_of_linearOrder volume) hf hfm hf0 hD hDm hfD hγ hγm hx
    measurableSet_Iio measurableSet_Iio (strongSetLE_Iio hb) hi hi' hpos hpos'

/-! ### Conditioning on boxes, with endpoints that may coincide or be infinite -/

/-- The reference measure for the event `a ≤ Xᵢ ≤ b`: Lebesgue measure on the interval if
`a < b`, and the unit mass at the point if `a = b`. -/
noncomputable def sideMeasure (a b : EReal) : Measure ℝ :=
  if a = b then Measure.dirac a.toReal else volume.restrict {x : ℝ | a ≤ x ∧ (x : EReal) ≤ b}

/-- The reference measure for the event `aᵢ ≤ Xᵢ ≤ bᵢ` for all `i`. -/
noncomputable def boxMeasure [Fintype ι] (a b : ι → EReal) : Measure (ι → ℝ) :=
  Measure.pi fun i => sideMeasure (a i) (b i)

/-- Krishna, p. 288: `E[γ(X) | a₁ ≤ X₁ ≤ b₁, ..., aₙ ≤ Xₙ ≤ bₙ]` for variables with density `f`.
When `aᵢ = bᵢ` this is the conditional expectation given `Xᵢ = aᵢ`, through the conditional
density. -/
noncomputable def boxMean [Fintype ι] (f γ : (ι → ℝ) → ℝ) (a b : ι → EReal) : ℝ :=
  (∫ x, γ x * f x ∂(boxMeasure a b)) / ∫ x, f x ∂(boxMeasure a b)

/-- The two endpoints of an interval of real numbers, possibly unbounded, possibly one point. -/
def IsSide (a b : EReal) : Prop :=
  a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥

/-- Real endpoints in the right order are the endpoints of an interval. -/
theorem isSide_coe {a b : ℝ} (h : a ≤ b) : IsSide a b :=
  ⟨EReal.coe_le_coe_iff.2 h, EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- An interval with extended real endpoints is measurable. -/
theorem measurableSet_side (a b : EReal) :
    MeasurableSet {x : ℝ | a ≤ x ∧ (x : EReal) ≤ b} :=
  (measurableSet_le measurable_const measurable_coe_real_ereal).inter
    (measurableSet_le measurable_coe_real_ereal measurable_const)

/-- The reference measure of one side is σ-finite. -/
theorem sigmaFinite_sideMeasure (a b : EReal) : SigmaFinite (sideMeasure a b) := by
  unfold sideMeasure
  split_ifs <;> infer_instance

/-- **One side of the box**: the reference measures rise with both endpoints, including the
passage between a point and an interval. -/
theorem affLE_sideMeasure {a b a' b' : EReal} (h : IsSide a b) (h' : IsSide a' b') (ha : a ≤ a')
    (hb : b ≤ b') : AffLE (sideMeasure a b) (sideMeasure a' b') := by
  have real : ∀ c d : EReal, IsSide c d → c = d → ((c.toReal : ℝ) : EReal) = c := fun c d hc hcd =>
    EReal.coe_toReal hc.2.1 (hcd ▸ hc.2.2)
  have side : ∀ c d : EReal, c ≠ d →
      ∀ᵐ x ∂(sideMeasure c d), c ≤ ((x : ℝ) : EReal) ∧ ((x : ℝ) : EReal) ≤ d := by
    intro c d hcd
    simp only [sideMeasure, hcd, ↓reduceIte]
    exact ae_restrict_mem (measurableSet_side c d)
  by_cases e : a = b
  · have e1 : sideMeasure a b = Measure.dirac a.toReal := by simp [sideMeasure, e]
    rw [e1]
    refine AffLE.of_forall_le ?_
    rw [ae_dirac_eq, Filter.eventually_pure]
    by_cases e' : a' = b'
    · have e2 : sideMeasure a' b' = Measure.dirac a'.toReal := by simp [sideMeasure, e']
      rw [e2, ae_dirac_eq, Filter.eventually_pure, ← EReal.coe_le_coe_iff, real a b h e,
        real a' b' h' e']
      exact ha
    · filter_upwards [side a' b' e'] with y hy
      rw [← EReal.coe_le_coe_iff, real a b h e]
      exact ha.trans hy.1
  · by_cases e' : a' = b'
    · have e2 : sideMeasure a' b' = Measure.dirac a'.toReal := by simp [sideMeasure, e']
      rw [e2]
      refine AffLE.of_forall_le ?_
      filter_upwards [side a b e] with x hx
      rw [ae_dirac_eq, Filter.eventually_pure, ← EReal.coe_le_coe_iff, real a' b' h' e', e']
      exact hx.2.trans hb
    · simp only [sideMeasure, e, e', ↓reduceIte]
      refine AffLE.restrict (affiliatedLaw_of_linearOrder volume) (measurableSet_side _ _)
        (measurableSet_side _ _) fun x hx y hy => ?_
      rcases le_total x y with hxy | hxy
      · rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy]
        exact ⟨hy, hx⟩
      · have hxy' := EReal.coe_le_coe_iff.2 hxy
        rw [sup_eq_left.2 hxy, inf_eq_right.2 hxy]
        exact ⟨⟨hy.1.trans hxy', hx.2.trans hb⟩, ⟨ha.trans hy.1, hxy'.trans hx.2⟩⟩

/-- **The reference measures of boxes rise with every endpoint.** -/
theorem affLE_boxMeasure [Fintype ι] {a b a' b' : ι → EReal} (h : ∀ i, IsSide (a i) (b i))
    (h' : ∀ i, IsSide (a' i) (b' i)) (ha : a ≤ a') (hb : b ≤ b') :
    AffLE (boxMeasure a b) (boxMeasure a' b') := by
  have s1 : ∀ i, SigmaFinite (sideMeasure (a i) (b i)) := fun i => sigmaFinite_sideMeasure _ _
  have s2 : ∀ i, SigmaFinite (sideMeasure (a' i) (b' i)) := fun i => sigmaFinite_sideMeasure _ _
  exact AffLE.pi fun i => affLE_sideMeasure (h i) (h' i) (ha i) (hb i)

/-- **Conditional expectations given a box are nondecreasing in every endpoint** (Krishna, p. 288,
stated there without proof). If `X₁, ..., Xₙ` are affiliated with density `f` and `γ` is
nondecreasing on a product of intervals (or any sublattice) `D` that carries them, then
`E[γ(X) | aᵢ ≤ Xᵢ ≤ bᵢ for all i]` rises when any of the endpoints rises. Endpoints may be infinite,
and `aᵢ = bᵢ` is conditioning on the value of `Xᵢ`. Both conditioning events must have positive
probability (positive marginal density in the directions in which the box is a point). -/
theorem boxMean_mono [Fintype ι] {f γ : (ι → ℝ) → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {D : Set (ι → ℝ)} (hD : IsSublattice D) (hDm : MeasurableSet D)
    (hfD : ∀ x, x ∉ D → f x = 0) (hγ : MonotoneOn γ D) (hγm : Measurable γ)
    {a b a' b' : ι → EReal} (h : ∀ i, IsSide (a i) (b i)) (h' : ∀ i, IsSide (a' i) (b' i))
    (ha : a ≤ a') (hb : b ≤ b') (hi : Integrable (fun x => γ x * f x) (boxMeasure a b))
    (hi' : Integrable (fun x => γ x * f x) (boxMeasure a' b'))
    (hpos : 0 < ∫ x, f x ∂(boxMeasure a b)) (hpos' : 0 < ∫ x, f x ∂(boxMeasure a' b')) :
    boxMean f γ a b ≤ boxMean f γ a' b' :=
  (affLE_boxMeasure h h' ha hb).weighted_mean_le hfm hfm hf0 hf0 hf (strongSetLE_self_iff.2 hD)
    hDm hDm (.of_forall hfD) (.of_forall hfD)
    (fun _ hx _ hy => hγ hx (hD.supClosed hx hy) le_sup_left) hγm hγm hi hi' hpos hpos'

/-- The same statement as monotonicity of a function of the pair of endpoint vectors, on the set
of boxes that have positive probability and on which `γ` is integrable. -/
theorem boxMean_monotoneOn [Fintype ι] {f γ : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {D : Set (ι → ℝ)} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0) (hγ : MonotoneOn γ D)
    (hγm : Measurable γ) :
    MonotoneOn (fun p : (ι → EReal) × (ι → EReal) => boxMean f γ p.1 p.2)
      {p | (∀ i, IsSide (p.1 i) (p.2 i)) ∧ 0 < (∫ x, f x ∂(boxMeasure p.1 p.2)) ∧
        Integrable (fun x => γ x * f x) (boxMeasure p.1 p.2)} :=
  fun _ hp _ hq hpq => boxMean_mono hf hfm hf0 hD hDm hfD hγ hγm hp.1 hq.1 hpq.1 hpq.2 hp.2.2
    hq.2.2 hp.2.1 hq.2.1

/-- A box with `aᵢ < bᵢ` for all `i` has the restriction of Lebesgue measure as its reference
measure. -/
theorem boxMeasure_eq_restrict [Fintype ι] {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    boxMeasure (fun i => (a i : EReal)) (fun i => (b i : EReal)) =
      volume.restrict (Set.Icc a b) := by
  have e : ∀ i, sideMeasure (a i) (b i) = volume.restrict (Set.Icc (a i) (b i)) := by
    intro i
    have : (a i : EReal) ≠ b i := fun he => (h i).ne (EReal.coe_injective he)
    simp only [sideMeasure, this, ↓reduceIte, EReal.coe_le_coe_iff]
    rfl
  simp only [boxMeasure, e]
  rw [← Measure.restrict_pi_pi, Set.pi_univ_Icc, volume_pi]

/-- For a box with `aᵢ < bᵢ` for all `i`, `boxMean` is the elementary conditional expectation
`E[γ(X); X ∈ box] / P(X ∈ box)`. -/
theorem boxMean_eq [Fintype ι] (f γ : (ι → ℝ) → ℝ) {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    boxMean f γ (fun i => (a i : EReal)) (fun i => (b i : EReal)) =
      (∫ x in Set.Icc a b, γ x * f x) / ∫ x in Set.Icc a b, f x := by
  rw [boxMean, boxMeasure_eq_restrict h]

/-- A box that is a single point gives the value of `γ` there, where the density is positive. -/
theorem boxMean_point [Fintype ι] {f γ : (ι → ℝ) → ℝ} (a : ι → ℝ) (hfa : f a ≠ 0) :
    boxMean f γ (fun i => (a i : EReal)) (fun i => (a i : EReal)) = γ a := by
  have e : boxMeasure (fun i => (a i : EReal)) (fun i => (a i : EReal)) = Measure.dirac a := by
    simp only [boxMeasure, sideMeasure, ↓reduceIte, EReal.toReal_coe]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.dirac_apply' _ (hs _), Set.indicator, Pi.one_apply, Finset.prod_boole]
    congr 1
    simp
  rw [boxMean, e, integral_dirac, integral_dirac, mul_div_assoc, div_self hfa, mul_one]

open Classical in
/-- **The bullet of p. 288 with real endpoints** `xᵢ' < xᵢ''`: the density is nonnegative on
a product of intervals that contains both boxes and positive in its interior, and `γ` is
nondecreasing there and integrable against the density. Nothing is assumed about the boxes
themselves, and the density may vanish on the boundary. -/
theorem boxMean_mono_of_pos [Fintype ι] {f γ : (ι → ℝ) → ℝ} {I : ι → Set ℝ}
    (hI : ∀ i, MeasurableSet (I i)) (hf : AffiliatedOn (Set.univ.pi I) f) (hfm : Measurable f)
    (hfn : ∀ x ∈ Set.univ.pi I, 0 ≤ f x)
    (hfpos : ∀ x ∈ Set.univ.pi fun i => interior (I i), 0 < f x)
    (hfi : IntegrableOn f (Set.univ.pi I))
    (hγ : MonotoneOn γ (Set.univ.pi I)) (hγm : Measurable γ)
    (hγi : IntegrableOn (fun x => γ x * f x) (Set.univ.pi I)) {a b a' b' : ι → ℝ}
    (h : ∀ i, a i < b i) (h' : ∀ i, a' i < b' i) (hab : Set.Icc a b ⊆ Set.univ.pi I)
    (hab' : Set.Icc a' b' ⊆ Set.univ.pi I) (ha : a ≤ a') (hb : b ≤ b') :
    (∫ x in Set.Icc a b, γ x * f x) / ∫ x in Set.Icc a b, f x ≤
      (∫ x in Set.Icc a' b', γ x * f x) / ∫ x in Set.Icc a' b', f x := by
  have hL := isSublattice_pi_linearOrder Set.univ I
  have hDm : MeasurableSet (Set.univ.pi I) := .univ_pi hI
  set g := (Set.univ.pi I).indicator f with hg
  have hg0 : ∀ x, 0 ≤ g x := Set.indicator_nonneg hfn
  have e : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I → ∀ x ∈ Set.Icc c d, g x = f x :=
    fun hcd x hx => Set.indicator_of_mem (hcd hx) f
  have pos : ∀ {c d : ι → ℝ}, (∀ i, c i < d i) → Set.Icc c d ⊆ Set.univ.pi I →
      0 < ∫ x in Set.Icc c d, f x := by
    intro c d hcd hsub
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hfn x (hsub hx)) (hfi.mono_set hsub)]
    have hopen : IsOpen (Set.univ.pi fun i => Set.Ioo (c i) (d i)) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hne : (Set.univ.pi fun i => Set.Ioo (c i) (d i)).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i => Set.nonempty_Ioo.2 (hcd i)
    refine (hopen.measure_pos volume hne).trans_le (measure_mono fun x hx => ⟨?_, ?_⟩)
    · refine (hfpos x fun i _ => ?_).ne'
      refine interior_maximal (fun t ht => ?_) isOpen_Ioo (hx i trivial)
      have hmem : Function.update c i t ∈ Set.Icc c d := by
        refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases hk : k = i
        · subst hk
          simpa using ht.1.le
        · simp [hk]
        · subst hk
          simpa using ht.2.le
        · simpa [hk] using (hcd k).le
      simpa using hsub hmem i trivial
    · exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
  have key := boxMean_mono (hf.indicator hL hfn)
    (hfm.indicator hDm) hg0 hL hDm (fun x hx => Set.indicator_of_notMem hx f) hγ hγm
    (a := fun i => (a i : EReal)) (b := fun i => (b i : EReal)) (a' := fun i => (a' i : EReal))
    (b' := fun i => (b' i : EReal)) (fun i => isSide_coe (h i).le) (fun i => isSide_coe (h' i).le)
    (fun i => EReal.coe_le_coe_iff.2 (ha i)) (fun i => EReal.coe_le_coe_iff.2 (hb i))
  rw [boxMean_eq _ _ h, boxMean_eq _ _ h', boxMeasure_eq_restrict h, boxMeasure_eq_restrict h']
    at key
  have c1 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      ∫ x in Set.Icc c d, g x = ∫ x in Set.Icc c d, f x :=
    fun hcd => setIntegral_congr_fun measurableSet_Icc (e hcd)
  have c2 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      ∫ x in Set.Icc c d, γ x * g x = ∫ x in Set.Icc c d, γ x * f x :=
    fun hcd => setIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [e hcd x hx]
  have c3 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      IntegrableOn (fun x => γ x * g x) (Set.Icc c d) := fun hcd =>
    (hγi.mono_set hcd).congr_fun (fun x hx => by simp only [e hcd x hx]) measurableSet_Icc
  have := key (c3 hab) (c3 hab') (by rw [← hg, c1 hab]; exact pos h hab)
    (by rw [← hg, c1 hab']; exact pos h' hab')
  rwa [← hg, c1 hab, c1 hab', c2 hab, c2 hab'] at this

/-- The law with density `f`, conditioned on a set `S`: the conditional expectation is the ratio
of integrals. -/
theorem integral_cond_withDensity [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {S : Set α} (hS : MeasurableSet S) (γ : α → ℝ) :
    ∫ x, γ x ∂(ProbabilityTheory.cond (μ.withDensity fun x => ENNReal.ofReal (f x)) S) =
      (∫ x in S, γ x * f x ∂μ) / ∫ x in S, f x ∂μ := by
  have e1 := integral_withDensity_ofReal_eq (μ := μ.restrict S) hfm hf0 γ
  have e2 := integral_withDensity_ofReal_eq (μ := μ.restrict S) hfm hf0 fun _ => 1
  rw [← restrict_withDensity hS] at e1 e2
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at e2
  rw [ProbabilityTheory.cond, integral_smul_measure, e1, ← e2, smul_eq_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]
  simp [measureReal_def]

/-! ### Correlation -/

/-- **Nondecreasing functions of affiliated variables are nonnegatively correlated** (Krishna,
p. 288, and the notes, FKG inequality): for a law with affiliated density `f`,
`E[γ(X)] E[δ(X)] ≤ E[γ(X) δ(X)]`. -/
theorem affiliated_integral_mul_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    (hμ : AffiliatedLaw μ) {f : α → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂μ = 1) {D : Set α} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0) {γ δ : α → ℝ} (hγ : MonotoneOn γ D)
    (hδ : MonotoneOn δ D) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγi : Integrable (fun x => γ x * f x) μ) (hδi : Integrable (fun x => δ x * f x) μ)
    (hγδ : Integrable (fun x => γ x * δ x * f x) μ) :
    (∫ x, γ x * f x ∂μ) * ∫ x, δ x * f x ∂μ ≤ ∫ x, γ x * δ x * f x ∂μ := by
  have ip : Integrable f μ := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
  have f1 : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal ip.2
  have hae : ∀ᵐ x ∂(μ.withDensity fun x => ENNReal.ofReal (f x)), x ∈ D := by
    rw [ae_withDensity_iff hfm.ennreal_ofReal]
    refine .of_forall fun x hne => ?_
    by_contra hx
    exact hne (by simp [hfD x hx])
  have := (affiliatedLaw_withDensity hμ hf hfm hf0).integral_mul_integral_le hD hDm hae hγ hδ hγm
    hδm ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hγi)
    ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hδi)
    ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hγδ)
  have mass := integral_withDensity_ofReal_eq (μ := μ) hfm hf0 fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, hf1] at mass
  simpa only [integral_withDensity_ofReal_eq hfm hf0, mass, mul_one] using this

/-- **Affiliated random variables are nonnegatively correlated** (Krishna, p. 288): if `(X, Y)` has
an affiliated density `f` and finite second moments, then `Cov(X, Y) ≥ 0`. -/
theorem covariance_nonneg_of_affiliated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXm : Measurable X) (hYm : Measurable Y) {f : ℝ × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hlaw : P.map (fun ω => (X ω, Y ω)) = volume.withDensity fun p => ENNReal.ofReal (f p)) :
    0 ≤ ProbabilityTheory.covariance X Y P := by
  have hXY : Measurable fun ω => (X ω, Y ω) := hXm.prodMk hYm
  have h1 : AffiliatedLaw (P.map fun ω => (X ω, Y ω)) := by
    rw [hlaw]
    exact affiliatedLaw_withDensity affiliatedLaw_volume_prod hf hfm hf0
  have : IsProbabilityMeasure (P.map fun ω => (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).2 inferInstance
  have m : ∀ g : ℝ × ℝ → ℝ, Measurable g → (Integrable g (P.map fun ω => (X ω, Y ω)) ↔
      Integrable (fun ω => g (X ω, Y ω)) P) := fun g hg =>
    integrable_map_measure hg.aestronglyMeasurable hXY.aemeasurable
  have key := h1.integral_mul_integral_le (S := Set.univ) ⟨supClosed_univ, infClosed_univ⟩ .univ
    (by simp) (γ := Prod.fst) (δ := Prod.snd) (monotone_fst.monotoneOn _)
    (monotone_snd.monotoneOn _) measurable_fst measurable_snd
    ((m _ measurable_fst).2 (hX.integrable one_le_two))
    ((m _ measurable_snd).2 (hY.integrable one_le_two))
    ((m _ (measurable_fst.mul measurable_snd)).2 (hX.integrable_mul hY))
  rw [integral_map hXY.aemeasurable measurable_fst.aestronglyMeasurable,
    integral_map hXY.aemeasurable measurable_snd.aestronglyMeasurable,
    integral_map (f := fun p : ℝ × ℝ => p.1 * p.2) hXY.aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable] at key
  rw [ProbabilityTheory.covariance_eq_sub hX hY]
  simp only [probReal_univ, mul_one] at key
  simp only [Pi.mul_apply]
  linarith

end Krishna.Foundations
