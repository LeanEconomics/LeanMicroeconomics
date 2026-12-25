/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.UltrafilterDensity
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The integral for a finitely additive probability

Gilboa, Section 11.4.1, p. 152: the integral of a bounded function with respect to a finitely
additive probability on all subsets is defined much like the usual one and keeps many of its
properties, but Fubini's theorem fails.

* `simpleInt μ g` is the sum `∑ y * μ (g = y)` for functions with finitely many values, and
  `faIntegral μ f` is the supremum of these sums over the functions with finitely many values below
  `f`.
* For bounded functions the integral is monotone, additive and homogeneous, constants and indicators
  have the expected integrals, and uniformly close functions have close integrals.
* `claim_11_4_integral_agrees`: it is the usual integral of a bounded measurable function if `μ`
  extends a probability measure.
* `claim_11_4_fubini_fails`: for the density of sets of natural numbers and the function that is `1`
  for `m ≤ n` and `0` otherwise, the two iterated integrals are `1` and `0`.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology

variable {S : Type*} {μ : Set S → ℝ}

/-! ### Functions with finitely many values -/

/-- The integral of a function with finitely many values. -/
noncomputable def simpleInt (μ : Set S → ℝ) (g : S → ℝ) : ℝ := ∑ᶠ y, y * μ (g ⁻¹' {y})

/-- Change of variables: the integral of `k ∘ φ` is a sum over the values of `φ`. -/
theorem simpleInt_comp (h : IsFiniteProb Set.univ μ) {T : Type*} (φ : S → T) (k : T → ℝ)
    (F : Finset T) (hF : ∀ s, φ s ∈ F) :
    simpleInt μ (fun s => k (φ s)) = ∑ t ∈ F, k t * μ (φ ⁻¹' {t}) := by
  classical
  have h0 : μ ∅ = 0 := h.empty isSetAlgebra_univ
  unfold simpleInt
  rw [finsum_eq_sum_of_support_subset (s := F.image k)]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := F.image k)
      fun t ht => Finset.mem_image_of_mem k ht]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := h.biUnion isSetAlgebra_univ (F.filter fun t => k t = y) (fun t => φ ⁻¹' {t})
      (fun _ _ => Set.mem_univ _) fun i _ j _ hij =>
        Set.disjoint_left.2 fun s hs ht => hij (hs.symm.trans ht)
    have h2 : (⋃ t ∈ F.filter fun t => k t = y, φ ⁻¹' {t}) = (fun s => k (φ s)) ⁻¹' {y} := by
      ext s
      simp only [Finset.mem_filter, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun ⟨t, ht, hs⟩ => hs ▸ ht.2, fun hs => ⟨φ s, ⟨hF s, hs⟩, rfl⟩⟩
    rw [h2] at h1
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  · intro y hy
    by_contra hn
    refine hy ?_
    have : (fun s => k (φ s)) ⁻¹' {y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => hn ?_
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨φ s, hF s, hs⟩)
    simp only [this, h0, mul_zero]

theorem simpleInt_const (h : IsFiniteProb Set.univ μ) (c : ℝ) : simpleInt μ (fun _ => c) = c := by
  have h1 := simpleInt_comp h (fun _ : S => ()) (fun _ => c) {()} (by simp)
  have h2 : (fun _ : S => ()) ⁻¹' {()} = Set.univ := by
    ext
    simp
  rw [h1, Finset.sum_singleton, h2, h.univ_eq, mul_one]

theorem simpleInt_add (h : IsFiniteProb Set.univ μ) {g k : S → ℝ} (hg : (Set.range g).Finite)
    (hk : (Set.range k).Finite) :
    simpleInt μ (fun s => g s + k s) = simpleInt μ g + simpleInt μ k := by
  have hF : ∀ s, (g s, k s) ∈ hg.toFinset ×ˢ hk.toFinset := fun s => by simp
  have h1 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1 + p.2) _ hF
  have h2 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1) _ hF
  have h3 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.2) _ hF
  change simpleInt μ g = _ at h2
  change simpleInt μ k = _ at h3
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem simpleInt_mono (h : IsFiniteProb Set.univ μ) {g k : S → ℝ} (hg : (Set.range g).Finite)
    (hk : (Set.range k).Finite) (hle : ∀ s, g s ≤ k s) : simpleInt μ g ≤ simpleInt μ k := by
  have hF : ∀ s, (g s, k s) ∈ hg.toFinset ×ˢ hk.toFinset := fun s => by simp
  have h2 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.1) _ hF
  have h3 := simpleInt_comp h (fun s => (g s, k s)) (fun p => p.2) _ hF
  change simpleInt μ g = _ at h2
  change simpleInt μ k = _ at h3
  rw [h2, h3]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases Set.eq_empty_or_nonempty ((fun s => (g s, k s)) ⁻¹' {p}) with he | ⟨s, hs⟩
  · rw [he, h.empty isSetAlgebra_univ, mul_zero, mul_zero]
  · have hs' : (g s, k s) = p := hs
    rw [← hs']
    exact mul_le_mul_of_nonneg_right (hle s) (h.nonneg _ (Set.mem_univ _))

theorem simpleInt_mul (h : IsFiniteProb Set.univ μ) {g : S → ℝ} (hg : (Set.range g).Finite)
    (c : ℝ) : simpleInt μ (fun s => c * g s) = c * simpleInt μ g := by
  have hF : ∀ s, g s ∈ hg.toFinset := fun s => by simp
  have h1 := simpleInt_comp h g (fun y => c * y) _ hF
  have h2 := simpleInt_comp h g (fun y => y) _ hF
  change simpleInt μ g = _ at h2
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ### Bounded functions -/

/-- `f` is bounded. -/
def IsBoundedFn (f : S → ℝ) : Prop := ∃ C : ℝ, ∀ s, |f s| ≤ C

/-- **The integral with respect to a finitely additive probability** (Gilboa, p. 152): the supremum
of the integrals of the functions with finitely many values below `f`. -/
noncomputable def faIntegral (μ : Set S → ℝ) (f : S → ℝ) : ℝ :=
  sSup {x | ∃ g : S → ℝ, (Set.range g).Finite ∧ (∀ s, g s ≤ f s) ∧ simpleInt μ g = x}

theorem IsBoundedFn.of_finite {g : S → ℝ} (hg : (Set.range g).Finite) : IsBoundedFn g := by
  obtain ⟨C, hC⟩ := (hg.image abs).bddAbove
  exact ⟨C, fun s => hC ⟨g s, ⟨s, rfl⟩, rfl⟩⟩

theorem IsBoundedFn.add {f k : S → ℝ} (hf : IsBoundedFn f) (hk : IsBoundedFn k) :
    IsBoundedFn fun s => f s + k s := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hk
  exact ⟨C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

theorem IsBoundedFn.mul {f : S → ℝ} (hf : IsBoundedFn f) (c : ℝ) :
    IsBoundedFn fun s => c * f s := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun s => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)⟩

theorem range_add_finite {g k : S → ℝ} (hg : (Set.range g).Finite) (hk : (Set.range k).Finite) :
    (Set.range fun s => g s + k s).Finite :=
  ((hg.prod hk).image fun p => p.1 + p.2).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(g s, k s), ⟨⟨s, rfl⟩, ⟨s, rfl⟩⟩, rfl⟩)

theorem range_mul_finite {g : S → ℝ} (hg : (Set.range g).Finite) (c : ℝ) :
    (Set.range fun s => c * g s).Finite :=
  (hg.image fun y => c * y).subset (by
    rintro _ ⟨s, rfl⟩
    exact ⟨g s, ⟨s, rfl⟩, rfl⟩)

theorem range_const_finite (c : ℝ) : (Set.range fun _ : S => c).Finite :=
  (Set.finite_singleton c).subset (by
    rintro _ ⟨_, rfl⟩
    rfl)

/-- The integral lies between the integrals of functions with finitely many values below and
above. -/
theorem faIntegral_between (h : IsFiniteProb Set.univ μ) {f g k : S → ℝ}
    (hg : (Set.range g).Finite) (hk : (Set.range k).Finite) (hgf : ∀ s, g s ≤ f s)
    (hfk : ∀ s, f s ≤ k s) : simpleInt μ g ≤ faIntegral μ f ∧ faIntegral μ f ≤ simpleInt μ k := by
  have hb : ∀ x ∈ {x | ∃ g : S → ℝ, (Set.range g).Finite ∧ (∀ s, g s ≤ f s) ∧
      simpleInt μ g = x}, x ≤ simpleInt μ k := by
    rintro _ ⟨g', hg', hle, rfl⟩
    exact simpleInt_mono h hg' hk fun s => (hle s).trans (hfk s)
  exact ⟨le_csSup ⟨_, hb⟩ ⟨g, hg, hgf, rfl⟩, csSup_le ⟨_, g, hg, hgf, rfl⟩ hb⟩

/-- For functions with finitely many values the two definitions agree. -/
theorem faIntegral_eq_simpleInt (h : IsFiniteProb Set.univ μ) {g : S → ℝ}
    (hg : (Set.range g).Finite) : faIntegral μ g = simpleInt μ g :=
  have := faIntegral_between h hg hg (fun _ => le_rfl) fun _ => le_rfl
  le_antisymm this.2 this.1

/-- The staircase function `⌊(n + 1) f⌋ / (n + 1)`. -/
noncomputable def staircase (n : ℕ) (f : S → ℝ) (s : S) : ℝ := ⌊f s * (n + 1)⌋ / (n + 1)

theorem staircase_le (n : ℕ) (f : S → ℝ) (s : S) : staircase n f s ≤ f s :=
  (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

theorem le_staircase (n : ℕ) (f : S → ℝ) (s : S) : f s ≤ staircase n f s + 1 / (n + 1) := by
  unfold staircase
  rw [← add_div, le_div_iff₀ (by positivity)]
  exact (Int.lt_floor_add_one _).le

theorem staircase_finite (n : ℕ) {f : S → ℝ} (hf : IsBoundedFn f) :
    (Set.range (staircase n f)).Finite := by
  obtain ⟨C, hC⟩ := hf
  refine ((Set.finite_Icc ⌊-C * (n + 1)⌋ ⌊C * (n + 1)⌋).image
    fun z : ℤ => (z : ℝ) / (n + 1)).subset ?_
  rintro _ ⟨s, rfl⟩
  have h1 := abs_le.1 (hC s)
  have h2 : (0 : ℝ) ≤ n + 1 := by positivity
  exact ⟨_, ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.1 h2),
    Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.2 h2)⟩, rfl⟩

/-- The integral is approximated by the integrals of the staircase functions. -/
theorem faIntegral_staircase (h : IsFiniteProb Set.univ μ) {f : S → ℝ} (hf : IsBoundedFn f)
    (n : ℕ) : simpleInt μ (staircase n f) ≤ faIntegral μ f ∧
      faIntegral μ f ≤ simpleInt μ (staircase n f) + 1 / (n + 1) := by
  have h1 := staircase_finite n hf
  have h2 := range_const_finite (S := S) (1 / ((n : ℝ) + 1))
  have h3 := faIntegral_between h h1 (range_add_finite h1 h2) (staircase_le n f)
    (le_staircase n f)
  rwa [simpleInt_add h h1 h2, simpleInt_const h] at h3

/-- A real number that is within a constant times `1 / (n + 1)` of another for all `n` equals it. -/
theorem eq_of_forall_abs_le {a b C : ℝ} (h : ∀ n : ℕ, |a - b| ≤ C * (1 / ((n : ℝ) + 1))) :
    a = b := by
  have h1 : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at h1
  linarith [abs_nonpos_iff.1 (ge_of_tendsto' h1 h)]

/-- **Monotonicity.** -/
theorem faIntegral_mono (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) (hle : ∀ s, f s ≤ k s) : faIntegral μ f ≤ faIntegral μ k := by
  obtain ⟨C, hC⟩ := hk
  refine csSup_le ⟨_, staircase 0 f, staircase_finite 0 hf, staircase_le 0 f, rfl⟩ ?_
  rintro _ ⟨g, hg, hgf, rfl⟩
  exact (faIntegral_between h hg (range_const_finite C) (fun s => (hgf s).trans (hle s))
    fun s => (abs_le.1 (hC s)).2).1

/-- **Constants.** -/
theorem faIntegral_const (h : IsFiniteProb Set.univ μ) (c : ℝ) : faIntegral μ (fun _ => c) = c := by
  rw [faIntegral_eq_simpleInt h (range_const_finite c), simpleInt_const h]

/-- **Additivity.** -/
theorem faIntegral_add (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) :
    faIntegral μ (fun s => f s + k s) = faIntegral μ f + faIntegral μ k := by
  refine eq_of_forall_abs_le (C := 2) fun n => ?_
  have h1 := faIntegral_staircase h hf n
  have h2 := faIntegral_staircase h hk n
  have f1 := staircase_finite n hf
  have f2 := staircase_finite n hk
  have f3 := range_const_finite (S := S) (2 * (1 / ((n : ℝ) + 1)))
  have h3 := faIntegral_between h (f := fun s => f s + k s) (range_add_finite f1 f2)
    (range_add_finite (range_add_finite f1 f2) f3)
    (fun s => add_le_add (staircase_le n f s) (staircase_le n k s))
    (fun s => by linarith [le_staircase n f s, le_staircase n k s])
  rw [simpleInt_add h (range_add_finite f1 f2) f3, simpleInt_add h f1 f2, simpleInt_const h] at h3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Homogeneity.** -/
theorem faIntegral_mul (h : IsFiniteProb Set.univ μ) {f : S → ℝ} (hf : IsBoundedFn f) (c : ℝ) :
    faIntegral μ (fun s => c * f s) = c * faIntegral μ f := by
  have key : ∀ c : ℝ, 0 ≤ c → faIntegral μ (fun s => c * f s) = c * faIntegral μ f := by
    intro c hc
    refine eq_of_forall_abs_le (C := c) fun n => ?_
    have h1 := faIntegral_staircase h hf n
    have f1 := range_mul_finite (staircase_finite n hf) c
    have f3 := range_const_finite (S := S) (c * (1 / ((n : ℝ) + 1)))
    have h3 := faIntegral_between h (f := fun s => c * f s) f1 (range_add_finite f1 f3)
      (fun s => mul_le_mul_of_nonneg_left (staircase_le n f s) hc)
      (fun s => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_staircase n f s) hc)
    rw [simpleInt_add h f1 f3, simpleInt_const h, simpleInt_mul h (staircase_finite n hf)] at h3
    have h4 := mul_le_mul_of_nonneg_left h1.1 hc
    have h5 := mul_le_mul_of_nonneg_left h1.2 hc
    rw [mul_add] at h5
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  rcases le_total 0 c with hc | hc
  · exact key c hc
  · have h1 := faIntegral_add h (hf.mul c) (hf.mul (-c))
    have h2 : (fun s => c * f s + -c * f s) = fun _ => 0 := by
      funext s
      ring
    rw [h2, faIntegral_const h, key (-c) (by linarith)] at h1
    linarith

/-- **Indicators**: the integral of the indicator of an event is its probability. -/
theorem faIntegral_indicator (h : IsFiniteProb Set.univ μ) (A : Set S)
    [DecidablePred fun s => s ∈ A] :
    faIntegral μ (fun s => if s ∈ A then 1 else 0) = μ A := by
  have hfin : (Set.range fun s => if s ∈ A then (1 : ℝ) else 0).Finite :=
    (Set.toFinite {0, 1}).subset (by
      rintro _ ⟨s, rfl⟩
      by_cases hs : s ∈ A <;> simp [hs])
  rw [faIntegral_eq_simpleInt h hfin]
  have h1 := simpleInt_comp h (fun s => decide (s ∈ A)) (fun b => if b then (1 : ℝ) else 0)
    Finset.univ (fun _ => Finset.mem_univ _)
  have h2 : (fun s => decide (s ∈ A)) ⁻¹' {true} = A := by
    ext s
    simp
  simp only [decide_eq_true_eq] at h1
  rw [h1, Fintype.sum_bool, h2]
  simp

/-- **Continuity**: functions that differ by at most `ε` have integrals that differ by at most
`ε`. -/
theorem faIntegral_sub_le (h : IsFiniteProb Set.univ μ) {f k : S → ℝ} (hf : IsBoundedFn f)
    (hk : IsBoundedFn k) {ε : ℝ} (hε : ∀ s, |f s - k s| ≤ ε) :
    |faIntegral μ f - faIntegral μ k| ≤ ε := by
  have hc : IsBoundedFn fun _ : S => ε := IsBoundedFn.of_finite (range_const_finite ε)
  have h1 := faIntegral_mono h hf (hk.add hc) fun s => by linarith [(abs_le.1 (hε s)).2]
  have h2 := faIntegral_mono h hk (hf.add hc) fun s => by linarith [(abs_le.1 (hε s)).1]
  rw [faIntegral_add h hk hc, faIntegral_const h] at h1
  rw [faIntegral_add h hf hc, faIntegral_const h] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The usual integral is a special case** (Gilboa, p. 152): if `μ` extends a probability measure
`P` to all subsets, then the two integrals of a bounded measurable function are equal. -/
theorem claim_11_4_integral_agrees [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    (h : IsFiniteProb Set.univ μ) (he : ∀ A, MeasurableSet A → μ A = P.real A) {f : S → ℝ}
    (hf : IsBoundedFn f) (hm : Measurable f) : faIntegral μ f = ∫ s, f s ∂P := by
  refine eq_of_forall_abs_le (C := 1) fun n => ?_
  have h1 := faIntegral_staircase h hf n
  have hsm : Measurable (staircase n f) :=
    (measurable_from_top.comp (Int.measurable_floor.comp (hm.mul_const _))).div_const _
  let φ : SimpleFunc S ℝ :=
    ⟨staircase n f, fun y => hsm (measurableSet_singleton y), staircase_finite n hf⟩
  have hint : Integrable f P := by
    obtain ⟨C, hC⟩ := hf
    exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hφ : Integrable (staircase n f) P := φ.integrable_of_isFiniteMeasure
  have h2 : simpleInt μ (staircase n f) = ∫ s, staircase n f s ∂P := by
    have h3 := φ.integral_eq_integral hφ
    change _ = ∫ s, staircase n f s ∂P at h3
    rw [← h3, SimpleFunc.integral_eq]
    have h4 := simpleInt_comp h (staircase n f) (fun y => y) φ.range
      fun s => SimpleFunc.mem_range_self φ s
    change simpleInt μ (staircase n f) = _ at h4
    rw [h4]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [he _ (hsm (measurableSet_singleton y)), smul_eq_mul, mul_comm]
    rfl
  have h3 : ∫ s, staircase n f s ∂P ≤ ∫ s, f s ∂P :=
    integral_mono hφ hint (staircase_le n f)
  have h4 : ∫ s, f s ∂P ≤ ∫ s, staircase n f s ∂P + 1 / (n + 1) := by
    have h5 := integral_mono hint (hφ.add (integrable_const (1 / ((n : ℝ) + 1)))) (le_staircase n f)
    have h6 := integral_add hφ (integrable_const (μ := P) (1 / ((n : ℝ) + 1)))
    rw [integral_const, probReal_univ, one_smul] at h6
    exact h5.trans h6.le
  rw [h2] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-! ### Fubini's theorem fails -/

/-- Finite sets of natural numbers have density zero. -/
theorem density_finite {A : Set ℕ} (hA : A.Finite) : density A = 0 := by
  have h1 := density_isFiniteProb.biUnion isSetAlgebra_univ hA.toFinset (fun n => {n})
    (fun _ _ => Set.mem_univ _) fun i _ j _ hij => Set.disjoint_singleton.2 hij
  have h2 : (⋃ n ∈ hA.toFinset, ({n} : Set ℕ)) = A := by
    ext n
    simp
  rw [h2] at h1
  rw [h1]
  exact Finset.sum_eq_zero fun n _ => density_isNonAtomic.singleton density_isFiniteProb n

/-- **Fubini's theorem fails for finitely additive probabilities** (Gilboa, p. 152): for the density
of sets of natural numbers and the bounded function `1` if `m ≤ n`, `0` if `n < m`, integrating
first over `n` gives `1` and integrating first over `m` gives `0`. -/
theorem claim_11_4_fubini_fails :
    faIntegral density (fun m => faIntegral density fun n => if m ≤ n then 1 else 0) = 1 ∧
      faIntegral density (fun n => faIntegral density fun m => if m ≤ n then 1 else 0) = 0 := by
  have h := density_isFiniteProb
  constructor
  · have h1 : ∀ m : ℕ, faIntegral density (fun n => if m ≤ n then (1 : ℝ) else 0) = 1 := by
      intro m
      refine (faIntegral_indicator h {n | m ≤ n}).trans ?_
      have h3 : {n | m ≤ n} = {n | n < m}ᶜ := by
        ext n
        simp
      rw [h3, h.compl isSetAlgebra_univ (Set.mem_univ _), density_finite (Set.finite_lt_nat m),
        sub_zero]
    simp only [h1]
    exact faIntegral_const h 1
  · have h1 : ∀ n : ℕ, faIntegral density (fun m => if m ≤ n then (1 : ℝ) else 0) = 0 := by
      intro n
      exact (faIntegral_indicator h {m | m ≤ n}).trans (density_finite (Set.finite_le_nat n))
    simp only [h1]
    exact faIntegral_const h 0

end Gilboa.QualitativeProbability
