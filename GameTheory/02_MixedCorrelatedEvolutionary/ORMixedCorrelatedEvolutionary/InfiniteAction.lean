/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.MixedExtension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Mixed strategies on infinite action sets

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.1-3.1.2 (pp. 33-36): the
claims on games with infinite action sets and Exercise 35.2.

* **Mixed strategies as measures.** For measurable action sets `Aᵢ` a mixed strategy is a
  probability measure on `Aᵢ` (`MeasMixedProfile`); the product lottery is the product measure
  (`profileMeasure`), `Uᵢ(α) = ∫ uᵢ d(×ⱼ αⱼ)` (`measPayoff`), the mixed extension is
  `measMixedExtGame` and a mixed strategy Nash equilibrium is a Nash equilibrium of it
  (`IsMeasMixedNE`, `isMeasMixedNE_iff_update`). We assume bounded measurable payoffs
  (`IsBoundedMeasurablePayoff`). `measDev u α i x` is `Uᵢ(α₋ᵢ, e(x))`.
* **Fubini for a unilateral deviation.** `Uᵢ(α₋ᵢ, βᵢ) = ∫ Uᵢ(α₋ᵢ, e(x)) dβᵢ(x)`
  (`measPayoff_update_eq_integral`), from the product decomposition
  `×ⱼ (α₋ᵢ, βᵢ)ⱼ = (x, y) ↦ (y₋ᵢ, x)` pushed forward from `(×ⱼ αⱼ) ⊗ βᵢ`
  (`ia_pi_update_eq_map`).
* **Claim 3.1 (j)** (p. 34): `α*` is a mixed strategy Nash equilibrium iff for every player no
  action yields more than `Uᵢ(α*)` against `α*₋ᵢ` and the actions yielding less have
  `α*ᵢ`-measure zero (`claim_3_1_j`, via `claim_3_1_j_core`).
* **Claim 3.1 (f)** (p. 33): a game with no mixed strategy Nash equilibrium: one player,
  actions `ℕ`, payoff `n/(n+1)` (`claim_3_1_f`).
* **Exercise 35.2 (investment race).** Two players spend `xᵢ ∈ [0, 1]` (`unitInterval`); the
  one spending more wins the prize `1`, a tie splits it, and both lose what they spend
  (`irPayoff`, `irGame`, `exercise_35_2_payoff`). The unique mixed strategy Nash equilibrium is
  (uniform, uniform), with payoffs `0` (`exercise_35_2`, `exercise_35_2_isMeasMixedNE`,
  `exercise_35_2_unique`, `exercise_35_2_payoff_zero`). The payoffs are discontinuous
  (`exercise_35_2_discontinuous`), so Glicksberg's theorem does not apply. Uniqueness: with
  `Wν(x) = ν[0, x) + ν{x}/2`, equilibrium gives `Wν(x) - x ≤ v₁` everywhere; integrating
  against both players' strategies (`irW_cross`, `irW_self`) forces equality `ν`-a.e. and then
  Lebesgue-a.e. on `[0, 1]`, so `Wν(x) = x` and `ν` is uniform (`ir_eq_volume_of_bounds`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames OR.StrategicGames Function MeasureTheory

/-! ### Mixed strategies as probability measures -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Claim** (O&R, §3.1.1, pp. 32-33). For arbitrary (measurable) action sets, the mixed
strategies are the probability measures on `Aᵢ`; `MeasMixedProfile A` is `×ᵢ Δ(Aᵢ)`. -/
abbrev MeasMixedProfile (A : ι → Type*) [∀ i, MeasurableSpace (A i)] : Type _ :=
  Profile fun i => ProbabilityMeasure (A i)

/-- The probability distribution on `A` induced by independent randomizations: the product
measure `×ⱼ αⱼ`. -/
noncomputable abbrev profileMeasure (α : MeasMixedProfile A) : Measure ((i : ι) → A i) :=
  Measure.pi fun i => (α i : Measure (A i))

/-- Player `i`'s expected payoff `Uᵢ(α) = ∫ uᵢ d(×ⱼ αⱼ)`. -/
noncomputable def measPayoff (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) (i : ι) :
    ℝ :=
  ∫ a, u i a ∂profileMeasure α

/-- **Definition 32.1** (O&R, p. 32), for measurable action sets: the mixed extension, with
mixed strategies the probability measures on `Aᵢ` and payoffs `Uᵢ`. -/
noncomputable def measMixedExtGame (u : ι → ((i : ι) → A i) → ℝ) :
    StrategicGame ι fun i => ProbabilityMeasure (A i) :=
  StrategicGame.ofPayoff ⟨fun i α => measPayoff u α i⟩

/-- **Definition 32.3** (O&R, p. 32), for measurable action sets: a mixed strategy Nash
equilibrium is a Nash equilibrium of the mixed extension. -/
def IsMeasMixedNE (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) : Prop :=
  (measMixedExtGame u).IsNashEquilibrium α

/-- A mixed strategy Nash equilibrium in payoff form. -/
theorem isMeasMixedNE_iff_update (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) :
    IsMeasMixedNE u α ↔ ∀ i (β : ProbabilityMeasure (A i)),
      measPayoff u (update α i β) i ≤ measPayoff u α i := by
  rw [IsMeasMixedNE, StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- The degenerate mixed strategy `e(x)`: the Dirac measure at `x`. -/
noncomputable def diracPM {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

/-- `Uᵢ(α₋ᵢ, e(x))`: player `i`'s payoff from the action `x` against `α₋ᵢ`. -/
noncomputable def measDev (u : ι → ((i : ι) → A i) → ℝ) (α : MeasMixedProfile A) (i : ι)
    (x : A i) : ℝ :=
  measPayoff u (update α i (diracPM x)) i

/-- Payoff functions that are measurable and bounded (so that all expected payoffs exist). -/
def IsBoundedMeasurablePayoff (u : ι → ((i : ι) → A i) → ℝ) : Prop :=
  ∀ i, Measurable (u i) ∧ ∃ C, ∀ a, |u i a| ≤ C

/-! ### Fubini for unilateral deviations -/

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (A i)] in
/-- A bounded measurable function is integrable for a finite measure. -/
theorem ia_integrable_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- Replacing the `i`-th factor of a product of probability measures by `ρ`: the product
`×ⱼ (μ₋ᵢ, ρ)ⱼ` is the image of `(×ⱼ μⱼ) ⊗ ρ` under `(y, x) ↦ (y₋ᵢ, x)`. -/
theorem ia_pi_update_eq_map (μ : (j : ι) → Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) (ρ : Measure (A i)) [IsProbabilityMeasure ρ] :
    Measure.pi (update μ i ρ) =
      ((Measure.pi μ).prod ρ).map (fun p : ((j : ι) → A j) × A i => update p.1 i p.2) := by
  have hP : ∀ j, IsProbabilityMeasure (update μ i ρ j) := by
    intro j
    by_cases h : j = i
    · subst h
      rw [update_self]
      infer_instance
    · rw [update_of_ne h]
      infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ((j : ι) → A j) × A i => update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (update s i Set.univ) ×ˢ s i := by
    ext ⟨y, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact Set.mem_univ _
        · rw [update_of_ne hj]
          have := h j
          rwa [update_of_ne hj] at this
      · have := h i
        rwa [update_self] at this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
        exact h2
      · rw [update_of_ne hj]
        have := h1 j
        rwa [update_of_ne hj] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => update μ i ρ j (s j)) (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, μ j (update s i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, update μ i ρ j (s j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, update_self, update_self, measure_univ, one_mul, mul_comm]

/-- Fubini for a unilateral deviation:
`∫ f d(μ₋ᵢ, ρ) = ∫ (∫ f(y₋ᵢ, x) d(×ⱼ μⱼ)(y)) dρ(x)`. -/
theorem ia_integral_pi_update (μ : (j : ι) → Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) (ρ : Measure (A i)) [IsProbabilityMeasure ρ] (f : ((j : ι) → A j) → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    ∫ a, f a ∂Measure.pi (update μ i ρ) =
      ∫ x, (∫ y, f (update y i x) ∂Measure.pi μ) ∂ρ := by
  rw [ia_pi_update_eq_map μ i ρ,
    integral_map measurable_update'.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm (fun p : ((j : ι) → A j) × A i => f (update p.1 i p.2))
    (ia_integrable_of_abs_le (hf.comp measurable_update') fun p => hC _)

/-- The deviation payoff against a Dirac measure: `∫ f d(μ₋ᵢ, e(x)) = ∫ f(y₋ᵢ, x) d(×ⱼ μⱼ)`. -/
theorem ia_integral_pi_update_dirac (μ : (j : ι) → Measure (A j))
    [∀ j, IsProbabilityMeasure (μ j)] (i : ι) (f : ((j : ι) → A j) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ a, |f a| ≤ C) (x : A i) :
    ∫ a, f a ∂Measure.pi (update μ i (Measure.dirac x)) =
      ∫ y, f (update y i x) ∂Measure.pi μ := by
  rw [ia_integral_pi_update μ i _ f hf hC]
  exact integral_dirac' _ x
    ((hf.comp measurable_update').stronglyMeasurable.integral_prod_left' (μ := Measure.pi μ))

/-- The product measure of a unilateral deviation. -/
theorem profileMeasure_update (α : MeasMixedProfile A) (i : ι) (β : ProbabilityMeasure (A i)) :
    profileMeasure (update α i β) =
      Measure.pi (update (fun j => (α j : Measure (A j))) i (β : Measure (A i))) := by
  unfold profileMeasure
  congr 1
  funext j
  exact apply_update (fun j (m : ProbabilityMeasure (A j)) => (m : Measure (A j))) α i β j

/-- `Uᵢ(α₋ᵢ, e(x)) = ∫ uᵢ(y₋ᵢ, x) d(×ⱼ αⱼ)(y)`. -/
theorem measDev_eq (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) (x : A i) :
    measDev u α i x = ∫ y, u i (update y i x) ∂profileMeasure α := by
  obtain ⟨hm, C, hC⟩ := hu i
  rw [measDev, measPayoff, profileMeasure_update]
  exact ia_integral_pi_update_dirac _ i (u i) hm hC x

/-- The deviation payoffs `x ↦ Uᵢ(α₋ᵢ, e(x))` are measurable. -/
theorem measDev_measurable (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) : Measurable (measDev u α i) := by
  have h : measDev u α i = fun x => ∫ y, u i (update y i x) ∂profileMeasure α :=
    funext (measDev_eq u hu α i)
  rw [h]
  exact (((hu i).1.comp measurable_update').stronglyMeasurable.integral_prod_left'
    (μ := profileMeasure α)).measurable

/-- The deviation payoffs are bounded. -/
theorem measDev_abs_le (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) : ∃ C, ∀ x, |measDev u α i x| ≤ C := by
  obtain ⟨-, C, hC⟩ := hu i
  refine ⟨C, fun x => ?_⟩
  rw [measDev_eq u hu]
  have h := norm_integral_le_of_norm_le_const (μ := profileMeasure α)
    (f := fun y => u i (update y i x)) (C := C)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- Fubini (O&R, p. 34): `Uᵢ(α₋ᵢ, βᵢ) = ∫ Uᵢ(α₋ᵢ, e(x)) dβᵢ(x)`. -/
theorem measPayoff_update_eq_integral (u : ι → ((i : ι) → A i) → ℝ)
    (hu : IsBoundedMeasurablePayoff u) (α : MeasMixedProfile A) (i : ι)
    (β : ProbabilityMeasure (A i)) :
    measPayoff u (update α i β) i = ∫ x, measDev u α i x ∂(β : Measure (A i)) := by
  obtain ⟨hm, C, hC⟩ := hu i
  rw [measPayoff, profileMeasure_update, ia_integral_pi_update _ i _ (u i) hm hC]
  congr 1
  funext x
  rw [measDev_eq u hu]

/-- `Uᵢ(α) = ∫ Uᵢ(α₋ᵢ, e(x)) dαᵢ(x)`. -/
theorem measPayoff_eq_integral (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) (i : ι) :
    measPayoff u α i = ∫ x, measDev u α i x ∂(α i : Measure (A i)) := by
  have h := measPayoff_update_eq_integral u hu α i (α i)
  rwa [update_eq_self] at h

/-! ### Claim 3.1 (j) -/

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (A i)] in
/-- The measure-theoretic core of claim 3.1 (j): for bounded measurable `g` and a probability
measure `μ`, `μ` maximizes `ρ ↦ ∫ g dρ` over all probability measures iff `g ≤ ∫ g dμ`
everywhere and `μ{g < ∫ g dμ} = 0`. -/
theorem claim_3_1_j_core {X : Type*} [MeasurableSpace X] (g : X → ℝ) (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (μ : ProbabilityMeasure X) :
    (∀ ρ : ProbabilityMeasure X, ∫ x, g x ∂(ρ : Measure X) ≤ ∫ x, g x ∂(μ : Measure X)) ↔
      (∀ x, g x ≤ ∫ y, g y ∂(μ : Measure X)) ∧
        (μ : Measure X) {x | g x < ∫ y, g y ∂(μ : Measure X)} = 0 := by
  set c := ∫ y, g y ∂(μ : Measure X)
  constructor
  · intro h
    have hi : ∀ x, g x ≤ c := fun x => by
      have := h (diracPM x)
      rwa [show ((diracPM x : ProbabilityMeasure X) : Measure X) = Measure.dirac x from rfl,
        integral_dirac' g x hg.stronglyMeasurable] at this
    refine ⟨hi, ?_⟩
    have hint : Integrable g (μ : Measure X) := ia_integrable_of_abs_le hg hC
    have h0 : ∫ x, (c - g x) ∂(μ : Measure X) = 0 := by
      rw [integral_sub (integrable_const c) hint, integral_const, probReal_univ, one_smul,
        sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hi x))
      ((integrable_const c).sub hint)).mp h0
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro x hx h
    exact (sub_pos.mpr hx).ne' h
  · rintro ⟨hi, -⟩ ρ
    calc ∫ x, g x ∂(ρ : Measure X) ≤ ∫ _x, c ∂(ρ : Measure X) :=
          integral_mono (ia_integrable_of_abs_le hg hC) (integrable_const c) hi
      _ = c := by rw [integral_const, probReal_univ, one_smul]

/-- **Claim** (O&R, §3.1.1, p. 34). If action sets are not finite, `α*` is a mixed strategy
Nash equilibrium iff for every player `i` (i) no action `aᵢ ∈ Aᵢ` yields, against `α*₋ᵢ`, a
payoff exceeding the equilibrium payoff `Uᵢ(α*)`, and (ii) the set of actions yielding less has
`α*ᵢ`-measure zero (for bounded measurable payoffs). -/
theorem claim_3_1_j (u : ι → ((i : ι) → A i) → ℝ) (hu : IsBoundedMeasurablePayoff u)
    (α : MeasMixedProfile A) :
    IsMeasMixedNE u α ↔ ∀ i, (∀ x, measDev u α i x ≤ measPayoff u α i) ∧
      (α i : Measure (A i)) {x | measDev u α i x < measPayoff u α i} = 0 := by
  rw [isMeasMixedNE_iff_update]
  refine forall_congr' fun i => ?_
  obtain ⟨C, hC⟩ := measDev_abs_le u hu α i
  have hcore := claim_3_1_j_core (measDev u α i) (measDev_measurable u hu α i) hC (α i)
  rw [← measPayoff_eq_integral u hu α i] at hcore
  simp only [measPayoff_update_eq_integral u hu α i]
  exact hcore

/-! ### Claim 3.1 (f) -/

/-- One player with actions `ℕ` and payoff `n/(n+1)`. -/
noncomputable def natPayoff : Fin 1 → (Fin 1 → ℕ) → ℝ :=
  fun _ a => (a 0 : ℝ) / ((a 0 : ℝ) + 1)

/-- The payoff `n/(n+1)` is bounded and measurable. -/
theorem natPayoff_bounded : IsBoundedMeasurablePayoff natPayoff := by
  intro i
  refine ⟨(measurable_from_nat (f := fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1))).comp
    (measurable_pi_apply 0), 1, fun a => ?_⟩
  have h0 : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg _
  rw [natPayoff, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- **Claim** (O&R, §3.1.1, p. 33). There are games for which the set of mixed strategy Nash
equilibria is empty: one player choosing `n ∈ ℕ` with payoff `n/(n+1)` (bounded and
measurable); no probability measure on `ℕ` attains the supremum `1`. -/
theorem claim_3_1_f : ∃ u : Fin 1 → (Fin 1 → ℕ) → ℝ,
    IsBoundedMeasurablePayoff u ∧ ¬∃ α : MeasMixedProfile fun _ : Fin 1 => ℕ, IsMeasMixedNE u α
    := by
  refine ⟨natPayoff, natPayoff_bounded, ?_⟩
  rintro ⟨α, hα⟩
  obtain ⟨h1, -⟩ := (claim_3_1_j natPayoff natPayoff_bounded α).mp hα 0
  have hdev : ∀ n : ℕ, measDev natPayoff α 0 n = (n : ℝ) / ((n : ℝ) + 1) := by
    intro n
    rw [measDev_eq natPayoff natPayoff_bounded]
    simp only [natPayoff, update_self, integral_const, probReal_univ, one_smul]
  have hU : measPayoff natPayoff α 0 < 1 := by
    rw [measPayoff_eq_integral natPayoff natPayoff_bounded]
    simp only [hdev]
    have hint : Integrable (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) (α 0 : Measure ℕ) :=
      ia_integrable_of_abs_le measurable_from_nat (C := 1) fun n => by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith
    have hint2 : Integrable (fun n : ℕ => 1 - (n : ℝ) / ((n : ℝ) + 1)) (α 0 : Measure ℕ) :=
      (integrable_const 1).sub hint
    have hpos : 0 < ∫ n : ℕ, (1 - (n : ℝ) / ((n : ℝ) + 1)) ∂(α 0 : Measure ℕ) := by
      rw [integral_pos_iff_support_of_nonneg _ hint2]
      · have hsupp : Function.support (fun n : ℕ => 1 - (n : ℝ) / ((n : ℝ) + 1)) = Set.univ := by
          refine Set.eq_univ_of_forall fun n => ?_
          rw [Function.mem_support]
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
          have : (n : ℝ) / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        rw [hsupp, measure_univ]
        exact one_pos
      · intro n
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        simp only [Pi.zero_apply]
        linarith
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hU)
  have h := h1 n
  rw [hdev] at h
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by field_simp; ring
  linarith

/-! ### Exercise 35.2: the investment race -/

/-- The share of the prize won by spending `x` against `z`: `1` if `x > z`, `1/2` if `x = z`,
`0` if `x < z`. -/
noncomputable def irWin (x z : unitInterval) : ℝ :=
  if z < x then 1 else if x < z then 0 else 1 / 2

/-- **Exercise 35.2** (O&R, pp. 35-36). Payoffs of the investment race (all-pay reading: each
investor loses what she spends): `uᵢ(x) = 1 - xᵢ` if `xᵢ > xⱼ`, `1/2 - xᵢ` if `xᵢ = xⱼ`,
`-xᵢ` if `xᵢ < xⱼ`. -/
noncomputable def irPayoff (i : Fin 2) (a : Fin 2 → unitInterval) : ℝ :=
  irWin (a i) (a (i + 1)) - (a i : ℝ)

/-- **Exercise 35.2** (O&R, pp. 35-36). The investment race as a strategic game: two players,
action sets `[0, 1]`, payoffs `irPayoff`. -/
noncomputable def irGame : StrategicGame (Fin 2) fun _ => unitInterval :=
  StrategicGame.ofPayoff ⟨irPayoff⟩

/-- **Exercise 35.2** (O&R, pp. 35-36). The payoffs of the investment race case by case. -/
theorem exercise_35_2_payoff (a : Fin 2 → unitInterval) (i : Fin 2) :
    (a (i + 1) < a i → irPayoff i a = 1 - a i) ∧ (a i = a (i + 1) → irPayoff i a = 1 / 2 - a i) ∧
      (a i < a (i + 1) → irPayoff i a = -(a i : ℝ)) := by
  refine ⟨fun h => by simp [irPayoff, irWin, h], fun h => ?_, fun h => ?_⟩
  · simp [irPayoff, irWin, h]
  · simp [irPayoff, irWin, h, not_lt.mpr h.le]

/-- `Wν(x) = ν[0, x) + ν{x}/2`: the expected share of the prize won by spending `x` against an
opponent who randomizes according to `ν`. -/
noncomputable def irW (ν : Measure unitInterval) (x : unitInterval) : ℝ :=
  ν.real (Set.Iio x) + 1 / 2 * ν.real {x}

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def irUniform : ProbabilityMeasure unitInterval :=
  ⟨volume, inferInstance⟩

/-- Both investors randomize uniformly on `[0, 1]`. -/
noncomputable def irUniformProfile : MeasMixedProfile fun _ : Fin 2 => unitInterval :=
  fun _ => irUniform

theorem irWin_measurable : Measurable fun p : unitInterval × unitInterval => irWin p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

theorem irWin_abs_le (x z : unitInterval) : |irWin x z| ≤ 1 := by
  unfold irWin
  split_ifs <;> norm_num

/-- Exactly one unit of prize is shared: `irWin x z + irWin z x = 1`. -/
theorem irWin_add_swap (x z : unitInterval) : irWin x z + irWin z x = 1 := by
  rcases lt_trichotomy z x with h | h | h
  · simp [irWin, h, not_lt.mpr h.le]
  · subst h
    simp only [irWin, lt_irrefl, ↓reduceIte]
    norm_num
  · simp [irWin, h, not_lt.mpr h.le]

theorem irWin_integrable_right (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (x : unitInterval) : Integrable (fun z => irWin x z) ν :=
  ia_integrable_of_abs_le (irWin_measurable.comp (measurable_const.prodMk measurable_id))
    (irWin_abs_le x)

/-- `∫ irWin(x, ·) dν = Wν(x)`. -/
theorem integral_irWin (ν : Measure unitInterval) [IsProbabilityMeasure ν] (x : unitInterval) :
    ∫ z, irWin x z ∂ν = irW ν x := by
  have h : (fun z => irWin x z) =
      fun z => (Set.Iio x).indicator 1 z + 1 / 2 * ({x} : Set unitInterval).indicator 1 z := by
    funext z
    rcases lt_trichotomy z x with hz | hz | hz
    · have hne : z ∉ ({x} : Set unitInterval) := fun h => (ne_of_lt hz) h
      simp [irWin, hz, hne]
    · subst hz
      simp [irWin]
    · have h1 : z ∉ Set.Iio x := fun h => (lt_asymm hz) h
      have h2 : z ∉ ({x} : Set unitInterval) := fun h => (ne_of_gt hz) h
      simp [irWin, hz, not_lt.mpr hz.le, h1, h2]
  have i1 : Integrable ((Set.Iio x).indicator (1 : unitInterval → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have i2 : Integrable (({x} : Set unitInterval).indicator (1 : unitInterval → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)
  rw [h, integral_add i1 (i2.const_mul _),
    integral_const_mul, integral_indicator_one measurableSet_Iio,
    integral_indicator_one (measurableSet_singleton x)]
  rfl

theorem irW_abs_le (ν : Measure unitInterval) [IsProbabilityMeasure ν] (x : unitInterval) :
    |irW ν x| ≤ 1 := by
  rw [← integral_irWin]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => irWin x z) (C := 1)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact irWin_abs_le x z)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem irW_measurable (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    Measurable (irW ν) := by
  have h : irW ν = fun x => ∫ z, irWin x z ∂ν := funext fun x => (integral_irWin ν x).symm
  rw [h]
  exact (irWin_measurable.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem irW_integrable (ν ρ : Measure unitInterval) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : Integrable (irW ν) ρ :=
  ia_integrable_of_abs_le (irW_measurable ν) (irW_abs_le ν)

theorem coe_integrable (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
    Integrable (fun x : unitInterval => (x : ℝ)) ρ :=
  ia_integrable_of_abs_le measurable_subtype_coe fun x => by
    rw [abs_of_nonneg x.2.1]
    exact x.2.2

/-- Against the uniform distribution, `W(x) = x`. -/
theorem irW_volume (x : unitInterval) : irW volume x = x := by
  simp only [irW, Measure.real, unitInterval.volume_Iio, measure_singleton,
    ENNReal.toReal_ofReal x.2.1, ENNReal.toReal_zero, mul_zero, add_zero]

/-- `∫ Wν dμ + ∫ Wμ dν = 1`: the prize is always fully allocated. -/
theorem irW_cross (μ ν : Measure unitInterval) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ∫ x, irW ν x ∂μ + ∫ y, irW μ y ∂ν = 1 := by
  have hint : ∀ (ρ ρ' : Measure unitInterval) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'],
      Integrable (uncurry irWin) (ρ.prod ρ') := fun ρ ρ' _ _ =>
    ia_integrable_of_abs_le irWin_measurable fun p => irWin_abs_le p.1 p.2
  simp only [← integral_irWin]
  have i1 : Integrable (fun x => ∫ z, irWin x z ∂ν) μ := (hint μ ν).integral_prod_left
  have i2 : Integrable (fun y => ∫ x, irWin x y ∂ν) μ := (hint ν μ).integral_prod_right
  rw [integral_integral_swap (hint ν μ), ← integral_add i1 i2]
  have h : ∀ x, ∫ z, irWin x z ∂ν + ∫ z, irWin z x ∂ν = 1 := by
    intro x
    have i3 : Integrable (fun z => irWin z x) ν :=
      ia_integrable_of_abs_le (irWin_measurable.comp (measurable_id.prodMk measurable_const))
        fun z => irWin_abs_le z x
    rw [← integral_add (irWin_integrable_right ν x) i3]
    simp only [irWin_add_swap, integral_const, probReal_univ, one_smul]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- `∫ Wν dν = 1/2`. -/
theorem irW_self (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ∫ x, irW ν x ∂ν = 1 / 2 := by
  have := irW_cross ν ν
  linarith

/-- The investment race has bounded measurable payoffs. -/
theorem irPayoff_bounded : IsBoundedMeasurablePayoff irPayoff := by
  intro i
  have hA : Measurable fun a : Fin 2 → unitInterval => irWin (a i) (a (i + 1)) :=
    irWin_measurable.comp (f := fun a : Fin 2 → unitInterval => (a i, a (i + 1)))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
  have hB : Measurable fun a : Fin 2 → unitInterval => ((a i : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  refine ⟨hA.sub hB, 2, fun a => ?_⟩
  have h1 := irWin_abs_le (a i) (a (i + 1))
  have h2 : |((a i : unitInterval) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (a i).2.1]
    exact (a i).2.2
  calc |irPayoff i a| ≤ |irWin (a i) (a (i + 1))| + |((a i : unitInterval) : ℝ)| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- In the investment race, `Uᵢ(α₋ᵢ, e(x)) = Wαⱼ(x) - x`. -/
theorem measDev_ir (α : MeasMixedProfile fun _ : Fin 2 => unitInterval) (i : Fin 2)
    (x : unitInterval) : measDev irPayoff α i x = irW (α (i + 1)) x - x := by
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  have hupd : ∀ y : Fin 2 → unitInterval, irPayoff i (update y i x) = irWin x (y (i + 1)) - x := by
    intro y
    unfold irPayoff
    rw [update_self, update_of_ne hne]
  rw [measDev_eq irPayoff irPayoff_bounded]
  simp only [hupd]
  have hint : Integrable (fun y : Fin 2 → unitInterval => irWin x (y (i + 1)))
      (profileMeasure α) :=
    ia_integrable_of_abs_le ((irWin_measurable.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_pi_apply (i + 1))) fun y => irWin_abs_le _ _
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_comp_eval (μ := fun j => (α j : Measure unitInterval)) (i := i + 1)
      (f := fun z => irWin x z)
      (irWin_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    integral_irWin]

/-- Against the uniform distribution every expenditure yields `0`. -/
theorem measDev_ir_uniform (i : Fin 2) (x : unitInterval) :
    measDev irPayoff irUniformProfile i x = 0 := by
  rw [measDev_ir]
  exact sub_eq_zero.mpr (irW_volume x)

/-- **Exercise 35.2** (O&R, pp. 35-36), existence: (uniform, uniform) is a mixed strategy Nash
equilibrium of the investment race. -/
theorem exercise_35_2_isMeasMixedNE : IsMeasMixedNE irPayoff irUniformProfile := by
  rw [isMeasMixedNE_iff_update]
  intro i β
  rw [measPayoff_update_eq_integral irPayoff irPayoff_bounded,
    measPayoff_eq_integral irPayoff irPayoff_bounded]
  simp only [measDev_ir_uniform, integral_zero, le_refl]

/-- **Exercise 35.2** (O&R, pp. 35-36): in this equilibrium each investor's payoff is `0`. -/
theorem exercise_35_2_payoff_zero (i : Fin 2) : measPayoff irPayoff irUniformProfile i = 0 := by
  rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
  simp only [measDev_ir_uniform, integral_zero]

/-- If `Wν(x) ≤ v + x` for all `x ∈ [0, 1]`, with equality `ν`-almost everywhere, then `ν` is the
uniform distribution. -/
theorem ir_eq_volume_of_bounds (ν : Measure unitInterval) [IsProbabilityMeasure ν] (v : ℝ)
    (hle : ∀ x, irW ν x ≤ v + x) (hae : ∀ᵐ x ∂ν, irW ν x = v + x) : ν = volume := by
  have hvx : ∀ (ρ : Measure unitInterval) [IsProbabilityMeasure ρ],
      Integrable (fun x : unitInterval => v + (x : ℝ)) ρ := fun ρ _ =>
    (integrable_const v).add (coe_integrable ρ)
  -- `∫ Wν dν = 1/2 = v + E_ν`
  have hb : ∫ x, irW ν x ∂ν = v + ∫ x, (x : ℝ) ∂ν := by
    rw [integral_congr_ae hae, integral_add (integrable_const v) (coe_integrable ν),
      integral_const, probReal_univ, one_smul]
  have ha := irW_self ν
  -- `∫ Wν dλ = 1 - E_ν` and `∫ x dλ = 1/2`
  have hc : ∫ x, irW ν x ∂(volume : Measure unitInterval) = 1 - ∫ x, (x : ℝ) ∂ν := by
    have := irW_cross volume ν
    simp only [irW_volume] at this
    linarith
  have hd : ∫ x, (x : ℝ) ∂(volume : Measure unitInterval) = 1 / 2 := by
    have := irW_self (volume : Measure unitInterval)
    simp only [irW_volume] at this
    exact this
  -- hence `Wν(x) = v + x` Lebesgue-a.e.
  have he : ∀ᵐ x ∂(volume : Measure unitInterval), irW ν x = v + x := by
    have hi : Integrable (fun x : unitInterval => v + (x : ℝ) - irW ν x) volume :=
      (hvx volume).sub (irW_integrable ν volume)
    have h0 : ∫ x, (v + (x : ℝ) - irW ν x) ∂(volume : Measure unitInterval) = 0 := by
      rw [integral_sub (hvx volume) (irW_integrable ν volume),
        integral_add (integrable_const v) (coe_integrable volume), integral_const, probReal_univ,
        one_smul, hd, hc]
      linarith
    have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hle x)) hi).mp h0
    filter_upwards [this] with x hx
    have hx' : v + (x : ℝ) - irW ν x = 0 := hx
    linarith
  -- `ν[0, y] ≥ Wν(y)`
  have hIic : ∀ y : unitInterval, ν.real (Set.Iio y) + ν.real {y} = ν.real (Set.Iic y) := by
    intro y
    rw [← Set.Iio_union_right, measureReal_union (s₁ := Set.Iio y) (s₂ := {y})
      (Set.disjoint_singleton_right.mpr (lt_irrefl y)) (measurableSet_singleton y)]
  -- for `x₀ > 0`: `ν[0, x₀) ≥ v + x₀`
  have hf : ∀ x0 : unitInterval, 0 < (x0 : ℝ) → v + x0 ≤ ν.real (Set.Iio x0) := by
    intro x0 hx0
    by_contra hlt
    push Not at hlt
    set δ := v + x0 - ν.real (Set.Iio x0) with hδ
    have hδpos : 0 < δ := by linarith
    let a : unitInterval := ⟨max 0 ((x0 : ℝ) - δ), le_max_left _ _,
      max_le zero_le_one (by linarith [x0.2.2])⟩
    have hax : (a : ℝ) < x0 := max_lt hx0 (by linarith)
    have hsub : Set.Ioo a x0 ⊆ {x | ¬irW ν x = v + x} := by
      intro y hy hyeq
      have h1 : irW ν y ≤ ν.real (Set.Iic y) := by
        rw [← hIic]
        unfold irW
        linarith [measureReal_nonneg (μ := ν) (s := {y})]
      have h2 : ν.real (Set.Iic y) ≤ ν.real (Set.Iio x0) :=
        measureReal_mono (Set.Iic_subset_Iio.mpr hy.2)
      have h3 : (x0 : ℝ) - δ < y :=
        lt_of_le_of_lt (le_max_right _ _) (Subtype.coe_lt_coe.mpr hy.1)
      linarith
    have hnull : volume (Set.Ioo a x0) = 0 := measure_mono_null hsub (ae_iff.mp he)
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have hg : ∀ x0 : unitInterval, 0 < (x0 : ℝ) →
      ν.real {x0} = 0 ∧ ν.real (Set.Iio x0) = v + x0 := by
    intro x0 hx0
    have h1 := hf x0 hx0
    have h2 := hle x0
    have h3 : 0 ≤ ν.real {x0} := measureReal_nonneg
    unfold irW at h2
    constructor <;> linarith
  -- `v = 0`, from `x₀ = 1`
  have hv : v = 0 := by
    obtain ⟨h1, h2⟩ := hg 1 (by simp)
    have h3 := hIic 1
    have huniv : Set.Iic (1 : unitInterval) = Set.univ :=
      Set.eq_univ_of_forall fun x => unitInterval.le_one'
    rw [huniv, probReal_univ, h1, h2] at h3
    simp only [Set.Icc.coe_one] at h3
    linarith
  -- no atom at `0`
  have hI0 : Set.Iio (0 : unitInterval) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => not_lt.mpr unitInterval.nonneg' hx
  have h0 : ν.real {(0 : unitInterval)} = 0 := by
    have h := hle 0
    unfold irW at h
    rw [hI0, measureReal_empty, hv] at h
    simp only [Set.Icc.coe_zero, add_zero, zero_add] at h
    linarith [measureReal_nonneg (μ := ν) (s := {0})]
  -- the distribution function is `x ↦ x`
  refine Measure.ext_of_Iic ν volume fun x => ?_
  rw [unitInterval.volume_Iic, ← ofReal_measureReal (μ := ν) (s := Set.Iic x), ← hIic]
  congr 1
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx | hx
  · have hx0 : x = 0 := Subtype.ext hx.symm
    subst hx0
    rw [hI0, measureReal_empty, h0]
    simp
  · obtain ⟨h1, h2⟩ := hg x hx
    rw [h1, h2, hv]
    ring

/-- In an equilibrium of the investment race the inequality `Wν(x) - x ≤ v₁` holds with equality
`ν`-almost everywhere (`ν` the opponent's strategy). -/
theorem ir_ae_of_eqm (μ ν : Measure unitInterval) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (v0 v1 : ℝ) (h0 : ∀ x, irW ν x - x ≤ v0)
    (h1 : ∀ y, irW μ y - y ≤ v1) (hv0 : v0 = ∫ x, (irW ν x - x) ∂μ)
    (hv1 : v1 = ∫ y, (irW μ y - y) ∂ν) : ∀ᵐ x ∂ν, irW ν x = v0 + x := by
  have hs : ∀ (ρ ρ' : Measure unitInterval) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'],
      ∫ x, (irW ρ' x - x) ∂ρ = ∫ x, irW ρ' x ∂ρ - ∫ x, (x : ℝ) ∂ρ := fun ρ ρ' _ _ =>
    integral_sub (irW_integrable ρ' ρ) (coe_integrable ρ)
  have hcross := irW_cross μ ν
  have hselfν := irW_self ν
  have hselfμ := irW_self μ
  have hlow0 : ∫ x, (irW ν x - x) ∂ν ≤ v0 := by
    calc ∫ x, (irW ν x - x) ∂ν ≤ ∫ _x, v0 ∂ν :=
          integral_mono ((irW_integrable ν ν).sub (coe_integrable ν)) (integrable_const v0) h0
      _ = v0 := by rw [integral_const, probReal_univ, one_smul]
  have hlow1 : ∫ y, (irW μ y - y) ∂μ ≤ v1 := by
    calc ∫ y, (irW μ y - y) ∂μ ≤ ∫ _y, v1 ∂μ :=
          integral_mono ((irW_integrable μ μ).sub (coe_integrable μ)) (integrable_const v1) h1
      _ = v1 := by rw [integral_const, probReal_univ, one_smul]
  rw [hs] at hlow0 hlow1 hv0 hv1
  have hI1 : Integrable (fun x : unitInterval => irW ν x - x) ν :=
    (irW_integrable ν ν).sub (coe_integrable ν)
  have heq : ∫ x, (v0 - (irW ν x - x)) ∂ν = 0 := by
    rw [integral_sub (integrable_const v0) hI1, hs,
      integral_const, probReal_univ, one_smul]
    linarith
  have hi : Integrable (fun x : unitInterval => v0 - (irW ν x - x)) ν :=
    (integrable_const v0).sub ((irW_integrable ν ν).sub (coe_integrable ν))
  have := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (h0 x)) hi).mp heq
  filter_upwards [this] with x hx
  have hx' : v0 - (irW ν x - x) = 0 := hx
  linarith

/-- **Exercise 35.2** (O&R, pp. 35-36), uniqueness: every mixed strategy Nash equilibrium of the
investment race is (uniform, uniform). -/
theorem exercise_35_2_unique (α : MeasMixedProfile fun _ : Fin 2 => unitInterval)
    (hα : IsMeasMixedNE irPayoff α) : α = irUniformProfile := by
  have hj := (claim_3_1_j irPayoff irPayoff_bounded α).mp hα
  have hdev0 : ∀ x, measDev irPayoff α 0 x = irW (α 1) x - x := fun x => measDev_ir α 0 x
  have hdev1 : ∀ x, measDev irPayoff α 1 x = irW (α 0) x - x := fun x => measDev_ir α 1 x
  have hv0 : measPayoff irPayoff α 0 = ∫ x, (irW (α 1) x - x) ∂(α 0 : Measure unitInterval) := by
    rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
    simp only [hdev0]
  have hv1 : measPayoff irPayoff α 1 = ∫ x, (irW (α 0) x - x) ∂(α 1 : Measure unitInterval) := by
    rw [measPayoff_eq_integral irPayoff irPayoff_bounded]
    simp only [hdev1]
  have h0 : ∀ x, irW (α 1) x - x ≤ measPayoff irPayoff α 0 := fun x => by
    rw [← hdev0]
    exact (hj 0).1 x
  have h1 : ∀ x, irW (α 0) x - x ≤ measPayoff irPayoff α 1 := fun x => by
    rw [← hdev1]
    exact (hj 1).1 x
  have hν := ir_eq_volume_of_bounds (α 1) _ (fun x => by linarith [h0 x])
    (ir_ae_of_eqm (α 0) (α 1) _ _ h0 h1 hv0 hv1)
  have hμ := ir_eq_volume_of_bounds (α 0) _ (fun x => by linarith [h1 x])
    (ir_ae_of_eqm (α 1) (α 0) _ _ h1 h0 hv1 hv0)
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨ProbabilityMeasure.toMeasure_injective hμ, ProbabilityMeasure.toMeasure_injective hν⟩

/-- **Exercise 35.2** (O&R, pp. 35-36). The investment race has a unique mixed strategy Nash
equilibrium: both investors spend an amount uniformly distributed on `[0, 1]`; each investor's
equilibrium payoff is `0`. -/
theorem exercise_35_2 :
    (∃! α, IsMeasMixedNE irPayoff α) ∧ ∀ i, measPayoff irPayoff irUniformProfile i = 0 :=
  ⟨⟨irUniformProfile, exercise_35_2_isMeasMixedNE, exercise_35_2_unique⟩,
    exercise_35_2_payoff_zero⟩

/-- **Exercise 35.2** (O&R, p. 36), parenthetical: the payoff functions are discontinuous (so
Glicksberg's theorem does not apply), yet the game has a mixed strategy Nash equilibrium
(`exercise_35_2_isMeasMixedNE`). -/
theorem exercise_35_2_discontinuous : ¬Continuous (irPayoff 0) := by
  intro hc
  set p : unitInterval → Fin 2 → unitInterval := fun t => update (fun _ => 0) 0 t with hp
  have hpc : Continuous p := continuous_const.update 0 continuous_id
  have hval : ∀ t : unitInterval, irPayoff 0 (p t) + t = irWin t 0 := by
    intro t
    simp only [hp, irPayoff]
    rw [update_self, update_of_ne (by decide : (0 : Fin 2) + 1 ≠ 0)]
    ring
  have hopen : IsOpen ((fun t => irPayoff 0 (p t) + t) ⁻¹' Set.Iio (3 / 4)) :=
    isOpen_Iio.preimage ((hc.comp hpc).add continuous_subtype_val)
  have hset : (fun t => irPayoff 0 (p t) + t) ⁻¹' Set.Iio (3 / 4) = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff, hval]
    constructor
    · intro h
      by_contra ht
      have hpos : (0 : unitInterval) < t := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ht)
      simp only [irWin, hpos, ↓reduceIte] at h
      norm_num at h
    · intro ht
      subst ht
      simp only [irWin, lt_irrefl, ↓reduceIte]
      norm_num
  rw [hset, Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen 0 rfl
  let t : unitInterval := ⟨min (ε / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have htmem : t ∈ Metric.ball (0 : unitInterval) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero, t]
    rw [abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht0 := hball htmem
  have : (t : ℝ) = 0 := by rw [ht0]; rfl
  have hpos : 0 < (t : ℝ) := lt_min (by linarith) zero_lt_one
  linarith

end OR.MixedCorrelatedEvolutionary
