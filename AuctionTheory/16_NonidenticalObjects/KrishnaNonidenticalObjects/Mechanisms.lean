/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Packages
import MWGMechanismDesign.LinearBIC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Direct mechanisms and revenue equivalence

Krishna, *Auction Theory*, §16.1, p. 228.

The value vectors are independent, buyer `i`'s with an arbitrary law `μ i` on the space of value
vectors. A direct mechanism is an allocation rule with a payment rule. The probabilities
`qⁱ(S, zⁱ)`, the expected payments `mⁱ(zⁱ)` and the expected payoffs are integrals over the values
of the others, and the book's formula `qⁱ(zⁱ) · xⁱ - mⁱ(zⁱ)` is proved (`interimPayoff_eq`).

* `ray_envelope`: the formula (16.1) for any interim functions `(q, m)` satisfying the incentive
  constraints, including the existence of the integral.
* `equation_16_1`, `proposition_16_1`: the payoff formula and revenue equivalence.
* `footnote_16_1`: the same for randomised allocation rules.

The profile `Function.update ω i z` is the book's `(zⁱ, ω⁻ⁱ)`; the coordinate `ω i` is ignored.
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-! ### The payoff formula along rays -/

omit [Fintype K] [DecidableEq K] in
/-- If `g(s)` is a subgradient of `U` at every `s ∈ [0, 1]`, then `g` is integrable on `[0, 1]` and
`U(1) = U(0) + ∫₀¹ g`. No regularity of `U` or `g` is assumed. -/
theorem ray_integral {U g : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, U s + (t - s) * g s ≤ U t) :
    IntervalIntegrable g volume 0 1 ∧ U 1 = U 0 + ∫ t in (0 : ℝ)..1, g t := by
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := h s hs t ht
      have h2 := h t ht s hs
      have h3 : (t - s) * g s ≤ (t - s) * g t := by linarith
      exact le_of_mul_le_mul_left h3 (sub_pos.2 hlt)
  refine ⟨MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one]), ?_⟩
  refine MWG.MechanismDesign.integral_eq_of_slope_bounds hmono (fun s hs t ht _ => ?_) 1
    ⟨zero_le_one, le_rfl⟩
  have h1 := h s hs t ht
  have h2 := h t ht s hs
  constructor <;> linarith

/-- The inner product `q · x` of a vector of probabilities and a value vector. -/
def dot (q x : Finset K → ℝ) : ℝ := ∑ T, q T * x T

omit [DecidableEq K] in
/-- `q · (t x) = t (q · x)`. -/
theorem dot_smul (q x : Finset K → ℝ) (t : ℝ) : dot q (t • x) = t * dot q x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

omit [DecidableEq K] in
/-- `q · 0 = 0`. -/
theorem dot_zero (q : Finset K → ℝ) : dot q 0 = 0 := by simp [dot]

omit [DecidableEq K] in
/-- **Equation (16.1)** (Krishna, p. 228) for arbitrary interim functions: if `(q, m)` satisfies the
incentive constraints on a type set, then `t ↦ q(tx) · x` is integrable on `[0, 1]` and the
truthful payoff is `U(x) = U(0) + ∫₀¹ q(tx) · x dt`. -/
theorem ray_envelope {X : Set (PackageValue K)} (hX : IsTypeSet X)
    {q : PackageValue K → Finset K → ℝ} {m : PackageValue K → ℝ}
    (hIC : ∀ x ∈ X, ∀ z ∈ X, dot (q z) x - m z ≤ dot (q x) x - m x) {x : PackageValue K}
    (hx : x ∈ X) :
    IntervalIntegrable (fun t : ℝ => dot (q (t • x)) x) volume 0 1 ∧
      dot (q x) x - m x = (dot (q 0) 0 - m 0) + ∫ t in (0 : ℝ)..1, dot (q (t • x)) x := by
  have h := ray_integral (U := fun t : ℝ => dot (q (t • x)) (t • x) - m (t • x))
    (g := fun t : ℝ => dot (q (t • x)) x) fun s hs t ht => by
      have := hIC (t • x) (hX.smul_mem hx ht.1 ht.2) (s • x) (hX.smul_mem hx hs.1 hs.2)
      simp only [dot_smul] at this ⊢
      linarith
  simpa using h

/-! ### Direct mechanisms -/

variable (ι K) in
/-- Krishna, p. 228: a direct mechanism `(𝕊, M)`, an allocation rule with a payment rule. -/
structure DirectMechanism where
  alloc : AllocationRule ι K
  pay : (ι → PackageValue K) → ι → ℝ

/-- Krishna, p. 228: the probability `qⁱ(T, zⁱ)` that buyer `i` is allocated the package `T` when
he reports `zⁱ` and the others report truthfully. -/
noncomputable def allocProb (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) (i : ι)
    (z : PackageValue K) (T : Finset K) : ℝ :=
  (Measure.pi μ).real {ω | (M.alloc (Function.update ω i z)).1 i = T}

/-- Krishna, p. 228: buyer `i`'s expected payment `mⁱ(zⁱ)` when he reports `zⁱ`. -/
noncomputable def interimPay (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) (i : ι)
    (z : PackageValue K) : ℝ :=
  ∫ ω, M.pay (Function.update ω i z) i ∂(Measure.pi μ)

/-- Krishna, p. 228: buyer `i`'s expected payoff when his value vector is `x`, he reports `z` and
the others report truthfully. -/
noncomputable def interimPayoff (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K)
    (i : ι) (x z : PackageValue K) : ℝ :=
  ∫ ω, (x ((M.alloc (Function.update ω i z)).1 i) - M.pay (Function.update ω i z) i)
    ∂(Measure.pi μ)

variable (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) in
/-- The expectations of the model exist: the allocation rule is measurable, and the payments of
every buyer have an expectation for each of his reports. -/
structure IsRegular (M : DirectMechanism ι K) : Prop where
  meas : ∀ A, MeasurableSet {x | M.alloc x = A}
  integ : ∀ i, ∀ z ∈ X i,
    Integrable (fun ω => M.pay (Function.update ω i z) i) (Measure.pi μ)

/-- The laws of the value vectors are carried by the type sets. -/
def IsCarried (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) : Prop :=
  ∀ i, ∀ᵐ x ∂(μ i), x ∈ X i

/-- Krishna, p. 228: incentive compatibility, truth-telling is an equilibrium. -/
def IsIC (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : DirectMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, ∀ z ∈ X i, interimPayoff μ M i x z ≤ interimPayoff μ M i x x

/-- Krishna, p. 228: individual rationality, `Uⁱ(xⁱ) ≥ 0`. -/
def IsIR (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : DirectMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, 0 ≤ interimPayoff μ M i x x

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- Almost surely every value vector lies in its type set. -/
theorem IsCarried.ae_all {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (h : IsCarried μ X) :
    ∀ᵐ ω ∂(Measure.pi μ), ∀ i, ω i ∈ X i :=
  ae_all_iff.2 fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i)

omit [DecidableEq ι] in
/-- A function of the allocation chosen by a measurable rule is measurable. -/
theorem measurable_alloc_comp {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    {β : Type*} [MeasurableSpace β] (f : Allocation ι K → β) : Measurable fun x => f (S x) := by
  classical
  let _ : MeasurableSpace (Allocation ι K) := ⊤
  have h : Measurable S := measurable_to_countable' fun A => hS A
  exact (measurable_from_top (f := f)).comp h

/-- A real function of the allocation chosen after a report has an expectation. -/
theorem integrable_alloc_comp {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {S : AllocationRule ι K}
    (hS : ∀ A, MeasurableSet {x | S x = A}) (f : Allocation ι K → ℝ) (i : ι)
    (z : PackageValue K) :
    Integrable (fun ω => f (S (Function.update ω i z))) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun A => ‖f A‖).bddAbove
  exact Integrable.of_bound
    ((measurable_alloc_comp hS f).comp measurable_update_left).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC ⟨_, rfl⟩)

/-- The expected value `qⁱ(z) · x` of the package received after the report `z`. -/
theorem integral_value_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {M : DirectMechanism ι K} (hS : ∀ A, MeasurableSet {x | M.alloc x = A}) (i : ι)
    (x z : PackageValue K) :
    ∫ ω, x ((M.alloc (Function.update ω i z)).1 i) ∂(Measure.pi μ) =
      dot (allocProb μ M i z) x := by
  have hm : ∀ T, MeasurableSet {ω : ι → PackageValue K |
      (M.alloc (Function.update ω i z)).1 i = T} := fun T =>
    ((measurable_alloc_comp hS fun A => A.1 i = T).comp measurable_update_left).setOf
  have h : ∀ ω : ι → PackageValue K, x ((M.alloc (Function.update ω i z)).1 i) =
      ∑ T, {ω : ι → PackageValue K | (M.alloc (Function.update ω i z)).1 i = T}.indicator
        (fun _ => x T) ω := fun ω => by
    simp [Set.indicator_apply]
  simp only [h]
  rw [integral_finsetSum _ fun T _ => (integrable_const _).indicator (hm T)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_indicator_const _ (hm T)]
  rfl

/-- **Claim** (Krishna, p. 228): buyer `i`'s expected payoff from reporting `z` when his value
vector is `x` is `qⁱ(z) · x - mⁱ(z)`. -/
theorem interimPayoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} {M : DirectMechanism ι K} (hM : IsRegular μ X M) {i : ι}
    (x : PackageValue K) {z : PackageValue K} (hz : z ∈ X i) :
    interimPayoff μ M i x z = dot (allocProb μ M i z) x - interimPay μ M i z := by
  rw [interimPayoff, integral_sub (integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i z)
    (hM.integ i z hz), integral_value_eq hM.meas]
  rfl

/-- The allocation probabilities `qⁱ(·, z)` are nonnegative and add up to one. -/
theorem allocProb_nonneg_sum {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {M : DirectMechanism ι K}
    (hS : ∀ A, MeasurableSet {x | M.alloc x = A}) (i : ι) (z : PackageValue K) :
    (∀ T, 0 ≤ allocProb μ M i z T) ∧ ∑ T, allocProb μ M i z T = 1 := by
  refine ⟨fun T => measureReal_nonneg, ?_⟩
  have h := integral_value_eq (μ := μ) hS i (fun _ => 1) z
  simpa [dot] using h.symm

/-! ### Revenue equivalence -/

/-- **Equation (16.1)** (Krishna, p. 228): in an incentive compatible mechanism
`Uⁱ(xⁱ) = Uⁱ(0) + ∫₀¹ qⁱ(t xⁱ) · xⁱ dt` for every `xⁱ ∈ 𝒳ⁱ`. The integral exists. -/
theorem equation_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) {M : DirectMechanism ι K}
    (hM : IsRegular μ X M) (hIC : IsIC μ X M) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    IntervalIntegrable (fun t : ℝ => dot (allocProb μ M i (t • x)) x) volume 0 1 ∧
      interimPayoff μ M i x x =
        interimPayoff μ M i 0 0 + ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x := by
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hM 0 (hX i).zero_mem]
  refine ray_envelope (hX i) (m := interimPay μ M i) (fun y hy z hz => ?_) hx
  rw [← interimPayoff_eq hM y hz, ← interimPayoff_eq hM y hy]
  exact hIC i y hy z hz

/-- If two mechanisms have the same allocation rule on the type sets, the allocation probabilities
agree. -/
theorem allocProb_congr {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hμ : IsCarried μ X) {M M' : DirectMechanism ι K}
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.alloc x = M'.alloc x) {i : ι} {z : PackageValue K}
    (hz : z ∈ X i) : allocProb μ M i z = allocProb μ M' i z := by
  funext T
  refine measureReal_congr ?_
  filter_upwards [hμ.ae_all] with ω hω
  refine propext ?_
  rw [hMM' _ (update_mem hω hz)]

/-- **Proposition 16.1** (Krishna, p. 228): in any two incentive compatible mechanisms with the same
allocation rule, the expected payoff functions of a buyer differ by an additive constant, and so do
his expected payment functions. -/
theorem proposition_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M M' : DirectMechanism ι K} (hM : IsRegular μ X M) (hM' : IsRegular μ X M')
    (hIC : IsIC μ X M) (hIC' : IsIC μ X M')
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.alloc x = M'.alloc x) (i : ι) :
    ∃ c : ℝ, ∀ x ∈ X i,
      interimPayoff μ M' i x x = interimPayoff μ M i x x + c ∧
        interimPay μ M' i x = interimPay μ M i x - c := by
  refine ⟨interimPayoff μ M' i 0 0 - interimPayoff μ M i 0 0, fun x hx => ?_⟩
  have h1 := (equation_16_1 hX hM hIC hx).2
  have h2 := (equation_16_1 hX hM' hIC' hx).2
  have h3 : ∫ t in (0 : ℝ)..1, dot (allocProb μ M' i (t • x)) x =
      ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [allocProb_congr hμ hMM' ((hX i).smul_mem hx ht.1 ht.2)]
  have h4 : interimPayoff μ M' i x x = interimPayoff μ M i x x +
      (interimPayoff μ M' i 0 0 - interimPayoff μ M i 0 0) := by
    rw [h1, h2, h3]; ring
  refine ⟨h4, ?_⟩
  have h5 := interimPayoff_eq hM x hx
  have h6 := interimPayoff_eq hM' x hx
  rw [← allocProb_congr hμ hMM' hx] at h6
  linarith

/-! ### Randomised allocation rules -/

variable (ι K) in
/-- Krishna, footnote 1, p. 228: a direct mechanism with a randomised allocation rule. For each
profile `lottery x` is a probability distribution over the assignments of the objects to the buyers,
that is, over the allocations. -/
structure RandomMechanism where
  lottery : (ι → PackageValue K) → (K → ι) → ℝ
  pay : (ι → PackageValue K) → ι → ℝ
  nonneg : ∀ x σ, 0 ≤ lottery x σ
  sum_one : ∀ x, ∑ σ, lottery x σ = 1

/-- The expected value to buyer `i` with value vector `x` of the lottery chosen at the profile
`y`. -/
def RandomMechanism.value (M : RandomMechanism ι K) (y : ι → PackageValue K) (i : ι)
    (x : PackageValue K) : ℝ :=
  ∑ σ, M.lottery y σ * x ((ofAssign σ).1 i)

/-- The probability that buyer `i` is allocated `T` after the report `z`, with a randomised rule. -/
noncomputable def RandomMechanism.allocProb (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (z : PackageValue K) (T : Finset K) : ℝ :=
  ∫ ω, ∑ σ with (ofAssign σ).1 i = T, M.lottery (Function.update ω i z) σ ∂(Measure.pi μ)

/-- The expected payment after the report `z`. -/
noncomputable def RandomMechanism.interimPay (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (z : PackageValue K) : ℝ :=
  ∫ ω, M.pay (Function.update ω i z) i ∂(Measure.pi μ)

/-- The expected payoff of buyer `i` with value vector `x` after the report `z`. -/
noncomputable def RandomMechanism.interimPayoff (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (x z : PackageValue K) : ℝ :=
  ∫ ω, (M.value (Function.update ω i z) i x - M.pay (Function.update ω i z) i) ∂(Measure.pi μ)

variable (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) in
/-- The expectations of a randomised mechanism exist. -/
structure RandomMechanism.IsRegular (M : RandomMechanism ι K) : Prop where
  meas : ∀ σ, Measurable fun x => M.lottery x σ
  integ : ∀ i, ∀ z ∈ X i,
    Integrable (fun ω => M.pay (Function.update ω i z) i) (Measure.pi μ)

/-- Incentive compatibility of a randomised mechanism. -/
def RandomMechanism.IsIC (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : RandomMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, ∀ z ∈ X i, M.interimPayoff μ i x z ≤ M.interimPayoff μ i x x

/-- Probabilities in a lottery have expectations. -/
theorem RandomMechanism.integrable_lottery {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {M : RandomMechanism ι K}
    (hM : ∀ σ, Measurable fun x => M.lottery x σ) (i : ι) (z : PackageValue K) (σ : K → ι) :
    Integrable (fun ω => M.lottery (Function.update ω i z) σ) (Measure.pi μ) :=
  Integrable.of_bound ((hM σ).comp measurable_update_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.nonneg _ _), ← M.sum_one (Function.update ω i z)]
      exact Finset.single_le_sum (fun τ _ => M.nonneg _ τ) (Finset.mem_univ σ))

/-- With a randomised rule the expected payoff is again `qⁱ(z) · x - mⁱ(z)`. -/
theorem RandomMechanism.interimPayoff_eq {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)} {M : RandomMechanism ι K}
    (hM : M.IsRegular μ X) {i : ι} (x : PackageValue K) {z : PackageValue K} (hz : z ∈ X i) :
    (Integrable (fun ω => M.value (Function.update ω i z) i x) (Measure.pi μ) ∧
      ∫ ω, M.value (Function.update ω i z) i x ∂(Measure.pi μ) = dot (M.allocProb μ i z) x) ∧
    M.interimPayoff μ i x z = dot (M.allocProb μ i z) x - M.interimPay μ i z := by
  have hint := fun σ => RandomMechanism.integrable_lottery (μ := μ) hM.meas i z σ
  have h1 : Integrable (fun ω => M.value (Function.update ω i z) i x) (Measure.pi μ) :=
    integrable_finsetSum _ fun σ _ => (hint σ).mul_const _
  have h2 : ∫ ω, M.value (Function.update ω i z) i x ∂(Measure.pi μ) =
      dot (M.allocProb μ i z) x := by
    simp only [RandomMechanism.value]
    rw [integral_finsetSum _ fun σ _ => (hint σ).mul_const _, dot,
      ← Finset.sum_fiberwise Finset.univ fun σ : K → ι => (ofAssign σ).1 i]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [RandomMechanism.allocProb, integral_finsetSum _ fun σ _ => hint σ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [integral_mul_const, (Finset.mem_filter.1 hσ).2]
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [RandomMechanism.interimPayoff, integral_sub h1 (hM.integ i z hz), h2]
  rfl

/-- **Footnote 1** (Krishna, p. 228): the payoff formula (16.1) holds for randomised allocation
rules. -/
theorem footnote_16_1_payoff {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) {M : RandomMechanism ι K} (hM : M.IsRegular μ X)
    (hIC : M.IsIC μ X) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    IntervalIntegrable (fun t : ℝ => dot (M.allocProb μ i (t • x)) x) volume 0 1 ∧
      M.interimPayoff μ i x x =
        M.interimPayoff μ i 0 0 + ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x := by
  rw [(RandomMechanism.interimPayoff_eq hM x hx).2,
    (RandomMechanism.interimPayoff_eq hM 0 (hX i).zero_mem).2]
  refine ray_envelope (hX i) (m := M.interimPay μ i) (fun y hy z hz => ?_) hx
  rw [← (RandomMechanism.interimPayoff_eq hM y hz).2,
    ← (RandomMechanism.interimPayoff_eq hM y hy).2]
  exact hIC i y hy z hz

/-- **Footnote 1** (Krishna, p. 228): Proposition 16.1 holds for randomised allocation rules. -/
theorem footnote_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M M' : RandomMechanism ι K} (hM : M.IsRegular μ X) (hM' : M'.IsRegular μ X)
    (hIC : M.IsIC μ X) (hIC' : M'.IsIC μ X)
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.lottery x = M'.lottery x) (i : ι) :
    ∃ c : ℝ, ∀ x ∈ X i,
      M'.interimPayoff μ i x x = M.interimPayoff μ i x x + c ∧
        M'.interimPay μ i x = M.interimPay μ i x - c := by
  have hq : ∀ z ∈ X i, M'.allocProb μ i z = M.allocProb μ i z := fun z hz => by
    funext T
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_all] with ω hω
    rw [hMM' _ (update_mem hω hz)]
  refine ⟨M'.interimPayoff μ i 0 0 - M.interimPayoff μ i 0 0, fun x hx => ?_⟩
  have h1 := (footnote_16_1_payoff hX hM hIC hx).2
  have h2 := (footnote_16_1_payoff hX hM' hIC' hx).2
  have h3 : ∫ t in (0 : ℝ)..1, dot (M'.allocProb μ i (t • x)) x =
      ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hq _ ((hX i).smul_mem hx ht.1 ht.2)]
  have h4 : M'.interimPayoff μ i x x = M.interimPayoff μ i x x +
      (M'.interimPayoff μ i 0 0 - M.interimPayoff μ i 0 0) := by
    rw [h1, h2, h3]; ring
  refine ⟨h4, ?_⟩
  have h5 := (RandomMechanism.interimPayoff_eq hM x hx).2
  have h6 := (RandomMechanism.interimPayoff_eq hM' x hx).2
  rw [hq x hx] at h6
  linarith

end Krishna.NonidenticalObjects
