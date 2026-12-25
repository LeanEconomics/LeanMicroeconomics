/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Basic

/-!
# Optional sampling in continuous time for processes with continuous paths

Tools for Strzalecki, *Stochastic Choice Theory*, Theorems 9.7 and 9.9 and Proposition 9.10
(pp. 126-130). Mathlib has optional stopping in discrete time and optional sampling at times with
countable range. Here a square-integrable variable `ξ` has conditional expectations
`Y t = E[ξ | F t]` with continuous paths, `τ` is a random time and `E` an event such that
`E ∩ {τ ≤ t}` is known at time `t`. Then `E[Y_τ; E] = E[ξ; E]` (`optional_sampling`). The proof
rounds `τ` up to the dyadic numbers and passes to the limit with a bound on second moments
(`tendsto_integral_of_sq_le`). `optional_sampling_upto` is the version for a martingale on a
bounded time interval.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A measurable function with a finite second moment is in `L²`. -/
theorem memLp_two_of_lintegral {h : Ω → ℝ} (hm : AEStronglyMeasurable h P)
    (hh : ∫⁻ ω, ‖h ω‖ₑ ^ 2 ∂P ≠ ∞) : MemLp h 2 P := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hm).2 ?_
  simpa using hh.lt_top

/-- A function in `L²` has a finite second moment. -/
theorem lintegral_sq_ne_top {h : Ω → ℝ} (hh : MemLp h 2 P) : ∫⁻ ω, ‖h ω‖ₑ ^ 2 ∂P ≠ ∞ := by
  have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hh.aestronglyMeasurable).1 hh
  simpa using h1.ne

/-- Convergence of integrals under a bound on second moments: if `f n → g` almost surely and the
second moments of the `f n` are bounded by a finite constant, then `g` is square integrable and
the integrals converge. -/
theorem tendsto_integral_of_sq_le [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hb : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ C)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    MemLp g 2 P ∧ Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hgm : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae _ hf hlim
  have hg2 : MemLp g 2 P := by
    refine memLp_two_of_lintegral hgm (ne_top_of_le_ne_top hC ?_)
    calc ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ∫⁻ ω, liminf (fun n => ‖f n ω‖ₑ ^ 2) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact ((ENNReal.continuous_pow 2).tendsto _ |>.comp hω.enorm).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P) atTop :=
          lintegral_liminf_le' fun n => ((hf n).enorm.pow_const 2)
      _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (hb n)
  have hf2 : ∀ n, MemLp (f n) 2 P := fun n =>
    memLp_two_of_lintegral (hf n) (ne_top_of_le_ne_top hC (hb n))
  refine ⟨hg2, ?_⟩
  have hui : UnifIntegrable f 1 P := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
    refine ⟨(C / ε).toNNReal + 1, fun n => ?_⟩
    set K : ℝ≥0 := (C / ε).toNNReal + 1
    have hK : (K : ℝ≥0∞) ≠ 0 := by simp [K]
    have hmK : AEStronglyMeasurable ({x | K ≤ ‖f n x‖₊}.indicator (f n)) P :=
      (hf n).indicator₀ (nullMeasurableSet_le aemeasurable_const (hf n).aemeasurable.nnnorm)
    rw [eLpNorm_one_eq_lintegral_enorm hmK]
    calc ∫⁻ ω, ‖{x | K ≤ ‖f n x‖₊}.indicator (f n) ω‖ₑ ∂P
        ≤ ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : K ≤ ‖f n ω‖₊
          · rw [Set.indicator_of_mem (by exact h)]
            have h' : (K : ℝ≥0∞) ≤ ‖f n ω‖ₑ := by exact_mod_cast h
            calc ‖f n ω‖ₑ = (K : ℝ≥0∞)⁻¹ * (K * ‖f n ω‖ₑ) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel hK ENNReal.coe_ne_top, one_mul]
              _ ≤ (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 := by
                  rw [sq]
                  gcongr
          · rw [Set.indicator_of_notMem (by exact h)]
            simp
      _ = (K : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK)
      _ ≤ (K : ℝ≥0∞)⁻¹ * C := by gcongr; exact hb n
      _ ≤ ε := by
          rw [mul_comm, ← div_eq_mul_inv]
          refine ENNReal.div_le_of_le_mul ?_
          have h1 : C / ε ≤ K := by
            rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top hC hε.ne')]
            exact_mod_cast le_self_add
          by_cases he : ε = ∞
          · rw [he, ENNReal.top_mul hK]
            exact le_top
          · rwa [mul_comm, ← ENNReal.div_le_iff hε.ne' he]
  have h1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (hg2.mono_exponent one_le_two) hui hlim
  exact tendsto_integral_of_L1' g
    (Eventually.of_forall fun n => (hf2 n).integrable one_le_two) h1

/-- The conditional expectation does not raise the second moment on an event of the smaller
σ-algebra. -/
theorem lintegral_sq_condExp_le [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ‖(P[ξ | m]) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in A, ‖ξ ω‖ₑ ^ 2 ∂P := by
  have key : ∀ h : Ω → ℝ, AEStronglyMeasurable[mΩ] h P →
      ∫⁻ ω in A, ‖h ω‖ₑ ^ 2 ∂P = (eLpNorm (A.indicator h) 2 P) ^ 2 := by
    intro h hh
    have e := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := A.indicator h) (p := 2) two_ne_zero
      (hh.indicator (hm _ hA))
    norm_num at e
    rw [e, ← lintegral_indicator (hm _ hA)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [key _ (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable,
    key _ hξ.aestronglyMeasurable]
  have h1 : eLpNorm (A.indicator (P[ξ | m])) 2 P = eLpNorm (P[A.indicator ξ | m]) 2 P :=
    eLpNorm_congr_ae (condExp_indicator hξ hA).symm
  rw [h1]
  gcongr
  exact eLpNorm_condExp_le_eLpNorm _ one_le_two

/-- The time `t` rounded up to a multiple of `2⁻ⁿ`. -/
noncomputable def dyadicUp (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

/-- Rounding up does not lower a time. -/
theorem le_dyadicUp (n : ℕ) (t : ℝ≥0) : t ≤ dyadicUp n t := by
  rw [dyadicUp, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- Rounding up raises a time by at most `2⁻ⁿ`. -/
theorem dyadicUp_le (n : ℕ) (t : ℝ≥0) : dyadicUp n t ≤ t + (1 / 2) ^ n := by
  rw [dyadicUp, div_le_iff₀ (by positivity), add_mul, one_div, inv_pow,
    inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The times rounded up converge to the time itself. -/
theorem tendsto_dyadicUp (t : ℝ≥0) : Tendsto (fun n => dyadicUp n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => le_dyadicUp n t) (fun n => dyadicUp_le n t)

/-- An event that is known by time `t` on `{τ ≤ t}`, for every `t`, is an event. -/
theorem measurableSet_of_forall_inter_le {F : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} {E : Set Ω}
    (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) : MeasurableSet E := by
  have h : E = ⋃ n : ℕ, E ∩ {ω | τ ω ≤ n} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left]
    exact ⟨fun h => ⟨h, exists_nat_ge (τ ω)⟩, fun h => h.1⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => F.le _ _ (hE n)

/-- The part of `E` where the rounded time is `k / 2ⁿ` is known at time `k / 2ⁿ`. -/
theorem measurableSet_ceil_eq {F : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} {E : Set Ω}
    (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) (n k : ℕ) :
    MeasurableSet[F ((k : ℝ≥0) / 2 ^ n)] (E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k}) := by
  have hle : ∀ (ω : Ω) (j : ℕ), ⌈τ ω * 2 ^ n⌉₊ ≤ j ↔ τ ω ≤ (j : ℝ≥0) / 2 ^ n := fun ω j => by
    rw [Nat.ceil_le, le_div_iff₀ (by positivity)]
  rcases k with _ | k
  · convert! hE ((0 : ℕ) / 2 ^ n) using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← hle, Nat.le_zero]
  · have : E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k + 1}
        = (E ∩ {ω | τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n}) \ (E ∩ {ω | τ ω ≤ (k : ℝ≥0) / 2 ^ n}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← hle, Set.mem_sdiff]
      grind
    rw [this]
    refine (hE _).diff (F.mono ?_ _ (hE _))
    gcongr
    simp

/-- **Optional sampling in continuous time.** Let `ξ` be square integrable, let `Y t` be adapted
versions of `E[ξ | F t]` with continuous paths, and let the event `E` and the random time `τ` be
such that `E ∩ {τ ≤ t}` is known at time `t`. Then `Y_τ` is square integrable on `E` and
`E[Y_τ; E] = E[ξ; E]`. -/
theorem optional_sampling [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) (hY : ∀ t, Y t =ᵐ[P] P[ξ | F t])
    (had : ∀ t, StronglyMeasurable[F t] (Y t)) (hc : ∀ ω, Continuous fun t => Y t ω)
    {τ : Ω → ℝ≥0} {E : Set Ω} (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t})) :
    MemLp (fun ω => Y (τ ω) ω) 2 (P.restrict E) ∧
      ∫ ω in E, Y (τ ω) ω ∂P = ∫ ω in E, ξ ω ∂P := by
  have hEm := measurableSet_of_forall_inter_le hE
  set A : ℕ → ℕ → Set Ω := fun n k => E ∩ {ω | ⌈τ ω * 2 ^ n⌉₊ = k} with hA
  have hAF : ∀ n k : ℕ, MeasurableSet[F ((k : ℝ≥0) / 2 ^ n)] (A n k) := measurableSet_ceil_eq hE
  have hAm : ∀ n k, MeasurableSet (A n k) := fun n k => F.le _ _ (hAF n k)
  have hAu : ∀ n, ⋃ k, A n k = E := fun n => by
    ext ω; simp [hA]
  have hAd : ∀ n, Pairwise (Function.onFun Disjoint (A n)) := fun n i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hij (h1.symm.trans h2)
  set f : ℕ → Ω → ℝ := fun n ω => Y (dyadicUp n (τ ω)) ω with hf
  have hfA : ∀ n k : ℕ, Set.EqOn (f n) (Y ((k : ℝ≥0) / 2 ^ n)) (A n k) := by
    rintro n k ω ⟨-, h⟩
    simp only [hf, dyadicUp]
    rw [h]
  have hfm : ∀ n, AEStronglyMeasurable (f n) (P.restrict E) := fun n => by
    rw [← hAu n, aestronglyMeasurable_iUnion_iff]
    exact fun k => (((had _).mono (F.le _)).aestronglyMeasurable).congr
      ((ae_restrict_iff' (hAm n k)).2 (Eventually.of_forall fun ω hω => (hfA n k hω).symm))
  have hsq : ∀ n, ∫⁻ ω in E, ‖f n ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in E, ‖ξ ω‖ₑ ^ 2 ∂P := fun n => by
    rw [← hAu n, lintegral_iUnion (hAm n) (hAd n), lintegral_iUnion (hAm n) (hAd n)]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ∫⁻ ω in A n k, ‖f n ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω in A n k, ‖(P[ξ | F ((k : ℝ≥0) / 2 ^ n)]) ω‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hAm n k), ae_restrict_of_ae (hY ((k : ℝ≥0) / 2 ^ n))]
            with ω h1 h2
          rw [hfA n k h1, h2]
      _ ≤ _ := lintegral_sq_condExp_le (F.le _) (hξ.integrable one_le_two) (hAF n k)
  have hfin : ∫⁻ ω in E, ‖ξ ω‖ₑ ^ 2 ∂P ≠ ∞ := lintegral_sq_ne_top (hξ.restrict E)
  have hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (Y (τ ω) ω)) := fun ω =>
    ((hc ω).tendsto (τ ω)).comp (tendsto_dyadicUp (τ ω))
  obtain ⟨h2, h3⟩ := tendsto_integral_of_sq_le hfin hfm hsq (Eventually.of_forall hlim)
  refine ⟨h2, tendsto_nhds_unique h3 ?_⟩
  have hint : ∀ n, ∫ ω in E, f n ω ∂P = ∫ ω in E, ξ ω ∂P := fun n => by
    have hi : IntegrableOn (f n) (⋃ k, A n k) P := by
      rw [hAu n]
      exact (memLp_two_of_lintegral (hfm n)
        (ne_top_of_le_ne_top hfin (hsq n))).integrable one_le_two
    rw [← hAu n, integral_iUnion (hAm n) (hAd n) hi,
      integral_iUnion (hAm n) (hAd n) (hξ.integrable one_le_two).integrableOn]
    refine tsum_congr fun k => ?_
    rw [← setIntegral_condExp (F.le _) (hξ.integrable one_le_two) (hAF n k)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hAm n k), ae_restrict_of_ae (hY ((k : ℝ≥0) / 2 ^ n))]
      with ω h1 h2
    rw [hfA n k h1, h2]
  simp only [hint, tendsto_const_nhds]

/-- Optional sampling for a martingale `Y` with continuous paths, square integrable at time `T`:
if `E ∩ {τ ≤ t}` is known at time `t` and `τ ≤ T` on `E`, then `E[Y_τ; E] = E[Y_T; E]`. -/
theorem optional_sampling_upto [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y F P) {T : ℝ≥0} (h2 : MemLp (Y T) 2 P) (hc : ∀ ω, Continuous fun t => Y t ω)
    {τ : Ω → ℝ≥0} {E : Set Ω} (hE : ∀ t, MeasurableSet[F t] (E ∩ {ω | τ ω ≤ t}))
    (hT : ∀ ω ∈ E, τ ω ≤ T) :
    MemLp (fun ω => Y (τ ω) ω) 2 (P.restrict E) ∧
      ∫ ω in E, Y (τ ω) ω ∂P = ∫ ω in E, Y T ω ∂P := by
  have hEm := measurableSet_of_forall_inter_le hE
  have h := optional_sampling (F := F) (Y := fun t => Y (min t T)) (ξ := Y T) h2 (fun t => ?_)
    (fun t => (hY.stronglyAdapted _).mono (F.mono (min_le_left t T)))
    (fun ω => (hc ω).comp (continuous_id.min continuous_const)) hE
  · have e : (fun ω => Y (min (τ ω) T) ω) =ᵐ[P.restrict E] fun ω => Y (τ ω) ω := by
      filter_upwards [ae_restrict_mem hEm] with ω hω
      rw [min_eq_left (hT ω hω)]
    exact ⟨(memLp_congr_ae e).1 h.1, (integral_congr_ae e).symm.trans h.2⟩
  · rcases le_total t T with ht | ht
    · rw [min_eq_left ht]
      exact (hY.condExp_ae_eq ht).symm
    · rw [min_eq_right ht, condExp_of_stronglyMeasurable (F.le t)
        ((hY.stronglyAdapted T).mono (F.mono ht)) (hY.integrable T)]

/-- **Averaging over an independent variable**: if `ξ` is independent of `Z`, the integral of a
function of `(ξ, Z)` may be computed by first averaging over `ξ`. -/
theorem lintegral_indep_step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [IsProbabilityMeasure P] {ξ : Ω → α} {Z : Ω → β}
    (hξ : Measurable ξ) (hZ : Measurable Z) (hind : IndepFun ξ Z P)
    {Φ : α × β → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (ξ ω, Z ω) ∂P = ∫⁻ ω, ∫⁻ y, Φ (y, Z ω) ∂P.map ξ ∂P := by
  have h1 : IsProbabilityMeasure (P.map ξ) := ⟨by
    rw [Measure.map_apply hξ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h2 : IsProbabilityMeasure (P.map Z) := ⟨by
    rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← lintegral_map hΦ (hξ.prodMk hZ),
    (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hZ.aemeasurable).1 hind,
    lintegral_prod_symm' _ hΦ, lintegral_map hΦ.lintegral_prod_left' hZ]

end Strzalecki.ResponseTimes
