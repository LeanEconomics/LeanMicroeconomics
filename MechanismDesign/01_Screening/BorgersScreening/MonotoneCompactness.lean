/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval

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
