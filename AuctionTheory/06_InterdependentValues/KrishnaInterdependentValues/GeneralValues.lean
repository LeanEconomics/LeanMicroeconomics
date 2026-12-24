/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.SealedBidGames
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Values that are not determined by the signals

Krishna, *Auction Theory*, pp. 85-86. Suppose the value `V_i` of the object is a random variable
that the signals do not determine, and let `v_i(x) = E[V_i | X = x]`. The book says that this is the
effective value that bidders can use in their calculations.

* `effectiveValue_exists`: such a function `v_i` of the signals exists, for every integrable `V_i`.
* `claim_6_effective_value`: for every transaction that depends on the signals only, a bidder has
  the same expected payoff, before the signals are drawn and given his own signal (or any other
  information contained in the signals), with `V_i` and with `v_i(X)`.
* `claim_6_effective_value_auction`: hence in every sealed-bid auction and for all bidding
  strategies the payoffs are those of the game with the values `v_i(X)`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] in
/-- **`v` is the conditional expectation of `V` given all signals** (Krishna, p. 85):
`v(X) = E[V | X]` almost surely, for a measurable function `v` of the signals. -/
structure IsEffectiveValue (P : Measure Ω) (X : Ω → E) (V : Ω → ℝ) (v : E → ℝ) : Prop where
  meas : Measurable v
  eq_condExp : (fun a => v (X a)) =ᵐ[P] P[V | mE.comap X]

/-- The function `v(x) = E[V | X = x]` exists, for every random variable `V`. -/
theorem effectiveValue_exists {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (V : Ω → ℝ) : ∃ v : E → ℝ, IsEffectiveValue P X V v := by
  have h : StronglyMeasurable[mE.comap X] (P[V | mE.comap X]) := stronglyMeasurable_condExp
  obtain ⟨v, hv, he⟩ := h.exists_eq_measurable_comp
  exact ⟨v, hv.measurable, .of_forall fun a => (congrFun he a).symm⟩

/-- If the signals determine the value, `V = u(X)`, then `u` is the effective value. -/
theorem isEffectiveValue_self {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : Measurable X) {u : E → ℝ}
    (hu : Measurable u) (hi : Integrable (fun a => u (X a)) P) :
    IsEffectiveValue P X (fun a => u (X a)) u :=
  ⟨hu, (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hX.comap_le
    (f := fun a => u (X a)) (hu.comp (comap_measurable X)).stronglyMeasurable hi)).symm⟩

/-- **Bidders can use `v(X) = E[V | X]` in place of `V`** (Krishna, p. 86). Consider a transaction
in which a bidder gets the object with probability `q(X)` and pays `p(X)`; both can depend on all
signals. Then for every information `𝒢` contained in the signals, such as the own signal, the
conditional expectations of `q(X) V - p(X)` and of `q(X) v(X) - p(X)` are equal, and so are the
expectations. -/
theorem claim_6_effective_value {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X) {V : Ω → ℝ}
    (hV : Integrable V P) {v : E → ℝ} (hv : IsEffectiveValue P X V v) {q p : E → ℝ}
    (hq : Measurable q) {C : ℝ} (hqC : ∀ x, |q x| ≤ C)
    (hp : Integrable (fun a => p (X a)) P) :
    (∀ 𝒢 : MeasurableSpace Ω, 𝒢 ≤ mE.comap X → P[fun a => q (X a) * V a - p (X a) | 𝒢] =ᵐ[P]
        P[fun a => q (X a) * v (X a) - p (X a) | 𝒢]) ∧
      ∫ a, (q (X a) * V a - p (X a)) ∂P = ∫ a, (q (X a) * v (X a) - p (X a)) ∂P := by
  have hle := hX.comap_le
  have hqm : StronglyMeasurable[mE.comap X] fun a => q (X a) :=
    (hq.comp (comap_measurable X)).stronglyMeasurable
  have hvi : Integrable (fun a => v (X a)) P := integrable_condExp.congr hv.eq_condExp.symm
  have hqa : AEStronglyMeasurable (fun a => q (X a)) P := (hq.comp hX).aestronglyMeasurable
  have i1 : Integrable (fun a => q (X a) * V a) P := hV.bdd_mul hqa (.of_forall fun a => hqC _)
  have i2 : Integrable (fun a => q (X a) * v (X a)) P :=
    hvi.bdd_mul hqa (.of_forall fun a => hqC _)
  have key : P[fun a => q (X a) * V a | mE.comap X] =ᵐ[P] fun a => q (X a) * v (X a) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hqm i1 hV, hv.eq_condExp] with a h1 h2
    rw [h2]
    exact h1
  refine ⟨fun 𝒢 h𝒢 => ?_, ?_⟩
  · have h1 : P[fun a => q (X a) * V a | 𝒢] =ᵐ[P] P[fun a => q (X a) * v (X a) | 𝒢] :=
      (condExp_condExp_of_le h𝒢 hle).symm.trans (condExp_congr_ae key)
    exact ((condExp_sub i1 hp 𝒢).trans (h1.sub (ae_eq_refl _))).trans (condExp_sub i2 hp 𝒢).symm
  · rw [integral_sub i1 hp, integral_sub i2 hp, ← integral_condExp hle, integral_congr_ae key]

/-- **Effective values in auctions** (Krishna, p. 86). Let the bidders `j` follow arbitrary bidding
strategies `b_j` in the sealed-bid auction `A`. Bidder `i`'s conditional expected payoff given his
own signal, and his expected payoff, are the same if the object is worth `V_i` to him, and if it is
worth `v_i(X) = E[V_i | X]`. As the strategies are arbitrary, this includes all deviations, so the
two games have the same equilibria. -/
theorem claim_6_effective_value_auction {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Format ι}
    {X : Ω → ι → ℝ} (hX : Measurable X) (i : ι) {V : Ω → ℝ} (hV : Integrable V P)
    {v : (ι → ℝ) → ℝ} (hv : IsEffectiveValue P X V v) {b : ι → ℝ → ℝ} (hb : ∀ j, Measurable (b j))
    (hp : Integrable (fun a => A.payment (fun j => b j (X a j)) i) P) :
    P[fun a => A.payoff (fun j => b j (X a j)) i (V a) |
        (Real.measurableSpace).comap fun a => X a i] =ᵐ[P]
      P[fun a => A.payoff (fun j => b j (X a j)) i (v (X a)) |
        (Real.measurableSpace).comap fun a => X a i] ∧
    ∫ a, A.payoff (fun j => b j (X a j)) i (V a) ∂P =
      ∫ a, A.payoff (fun j => b j (X a j)) i (v (X a)) ∂P := by
  simp only [Format.payoff_eq]
  have hbm : Measurable fun x : ι → ℝ => fun j => b j (x j) :=
    measurable_pi_iff.2 fun j => (hb j).comp (measurable_pi_apply j)
  have key := claim_6_effective_value hX hV hv
    (q := fun x => winProb A.reserve (fun j => b j (x j)) i)
    (p := fun x => A.payment (fun j => b j (x j)) i)
    ((measurable_winProb _ i).comp hbm) (C := 1) (fun x => by
      rw [abs_of_nonneg (winProb_nonneg _ _ _)]; exact winProb_le_one _ _ _) hp
  refine ⟨key.1 _ ?_, key.2⟩
  · have : (fun a => X a i) = (fun x : ι → ℝ => x i) ∘ X := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

end Krishna.InterdependentValues
