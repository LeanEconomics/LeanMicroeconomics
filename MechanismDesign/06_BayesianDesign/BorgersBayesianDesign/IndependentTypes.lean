/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CommonPrior
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import BorgersIncentiveCompatibility.ParticipationConstraint
import BorgersIncentiveCompatibility.PaymentScheme
import BorgersIncentiveCompatibility.RevenueEquivalence

/-!
# Independent types: characterising Bayesian incentive compatibility

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.3 (pp. 116-118).

* `interimDecision` is the distribution `Qᵢ(θᵢ)` of (6.1); `interimPayment` with a truthful report
  is `Tᵢ(θᵢ)` of (6.2). With independent types the direct mechanism is Bayesian incentive-compatible
  if and only if each `(Qᵢ, Tᵢ)` is incentive-compatible in the sense of Chapter 5
  (`isBIC_iff_interim`), with the probability distributions over `A` as alternatives.
* `proposition_6_1`: Rochet's theorem for the interim rules.
* `claim_6_3_two_classes`, `claim_6_3_two_alternatives`, `claim_6_3_single_unit`: the cases in which
  the type sets are one-dimensional; a rule is then implementable if and only if it is monotone.
* `claim_6_3_participation`: individual rationality through the lowest type.
* `claim_6_3_deficit`: the argument of p. 118 against ex post budget balance.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open IncentiveCompatibility
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)]
  [MeasurableSpace A]

/-- **(6.1)** (Börgers, p. 116). The probability distribution over `A` which agent `i` with type `x`
expects from the report `r`. For `r = x` this is `Qᵢ(x)`. -/
noncomputable def interimDecision (β : (i : ι) → Θ i → Measure (Others Θ i))
    (q : ((i : ι) → Θ i) → A) (i : ι) (x r : Θ i) : Measure A :=
  (β i x).map fun o => q (glue i r o)

/-- The expected utility of a probability distribution `Q` over `A` for the type `x` of agent `i`:
the alternatives of Chapter 5 are now probability distributions (Börgers, p. 116). -/
noncomputable def lotteryUtility (u : (i : ι) → A → Θ i → ℝ) (i : ι) (Q : Measure A)
    (x : Θ i) : ℝ := ∫ a, u i a x ∂Q

variable (β : (i : ι) → Θ i → Measure (Others Θ i)) (u : (i : ι) → A → Θ i → ℝ)
  (q : ((i : ι) → Θ i) → A) in
/-- The decision rule and the utilities are measurable, and the expected utilities of all types and
all reports exist. The book does not discuss these questions. -/
structure IsRegularRule : Prop where
  measurable_q : Measurable q
  measurable_u : ∀ i x, Measurable fun a => u i a x
  integrable : HasInterimUtility β u q

variable {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
  {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}

omit [MeasurableSpace A] [DecidableEq ι] in
/-- If types are independent, the beliefs of two types of an agent are the same (Börgers,
pp. 116-117). -/
theorem TypesIndependent.belief_eq (hI : TypesIndependent μ β) (i : ι) (x x' : Θ i) :
    β i x = β i x' := (hI i x).trans (hI i x').symm

theorem measurable_section (hq : Measurable q) (i : ι) (r : Θ i) :
    Measurable fun o => q (glue i r o) := hq.comp (measurable_glue_right i r)

/-- (6.1) as printed (Börgers, p. 116): the probability of the set `B` of alternatives is the
integral of the indicator function of `q(r, θ₋ᵢ) ∈ B`. -/
theorem equation_6_1 (hq : Measurable q) (i : ι) (x r : Θ i) {B : Set A} (hB : MeasurableSet B) :
    interimDecision β q i x r B = ∫⁻ o, {o | q (glue i r o) ∈ B}.indicator 1 o ∂β i x := by
  rw [interimDecision, Measure.map_apply (measurable_section hq i r) hB]
  exact (lintegral_indicator_one (measurable_section hq i r hB)).symm

/-- The expected utility of the interim distribution is the interim expected utility. -/
theorem lotteryUtility_interimDecision (hq : IsRegularRule β u q) (i : ι) (x x' r : Θ i) :
    lotteryUtility u i (interimDecision β q i x r) x' = ∫ o, u i (q (glue i r o)) x' ∂β i x :=
  integral_map (measurable_section hq.measurable_q i r).aemeasurable
    (hq.measurable_u i x').aestronglyMeasurable

/-- With independent types the interim distribution and the interim payment depend on the report
only (Börgers, pp. 116-117). -/
theorem claim_6_3_beliefs (hI : TypesIndependent μ β) (i : ι) (x x' r : Θ i) :
    interimDecision β q i x r = interimDecision β q i x' r ∧
      interimPayment β t i x r = interimPayment β t i x' r := by
  simp only [interimDecision, interimPayment, hI.belief_eq i x x', and_self]

/-- With independent types, a type `x` who reports `r` gets the utility of the alternative `Qᵢ(r)`
at the price `Tᵢ(r)`. -/
theorem interimUtility_eq_of_independent (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (ht : HasInterimPayments β t) (i : ι) (x r : Θ i) : interimUtility β u q t i x r =
      lotteryUtility u i (interimDecision β q i r r) x - interimPayment β t i r r := by
  rw [interimUtility_eq hq.integrable ht, ← lotteryUtility_interimDecision hq,
    (claim_6_3_beliefs hI i x r r (q := q) (t := t)).1,
    (claim_6_3_beliefs hI i x r r (q := q) (t := t)).2]

/-- **The reduction to Chapter 5** (Börgers, p. 116): with independent types a direct mechanism is
Bayesian incentive-compatible if and only if for every agent the interim rules `(Qᵢ, Tᵢ)` are
incentive-compatible in the sense of Definition 5.2. -/
theorem isBIC_iff_interim (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (ht : HasInterimPayments β t) : IsBIC β u q t ↔ ∀ i, IsIncentiveCompatible (lotteryUtility u i)
      (fun r => interimDecision β q i r r) fun r => interimPayment β t i r r := by
  simp only [IsBIC, IsIncentiveCompatible, interimUtility_eq_of_independent hI hq ht]

/-- Interim payment rules `Tᵢ` can be chosen freely: agent `i` pays `Tᵢ(θᵢ)` whatever the types of
the others. -/
theorem ownPayment_interim (hβ : ∀ i x, IsProbabilityMeasure (β i x)) (T : (i : ι) → Θ i → ℝ) :
    HasInterimPayments β (fun i θ => T i (θ i)) ∧
      ∀ i x r, interimPayment β (fun i θ => T i (θ i)) i x r = T i r := by
  constructor
  · intro i x r
    simp only [glue_self]
    exact integrable_const _
  · intro i x r
    simp only [interimPayment, glue_self, integral_const, probReal_univ, one_smul]

/-- **Proposition 6.1** (Börgers, p. 116). Let types be independent. A decision rule `q` is part of
a Bayesian incentive-compatible direct mechanism if and only if it is interim cyclically monotone:
for every agent the rule `Qᵢ`, whose alternatives are probability distributions over `A`, is
cyclically monotone. Payments are required to have interim expectations. -/
theorem proposition_6_1 (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i, CyclicallyMonotone (lotteryUtility u i) fun r => interimDecision β q i r r := by
  constructor
  · rintro ⟨t, ht, h⟩ i
    exact (proposition_5_2 _ _).1 ⟨_, (isBIC_iff_interim hI hq ht).1 h i⟩
  · intro h
    choose T hT using fun i => (proposition_5_2 _ _).2 (h i)
    obtain ⟨h1, h2⟩ := ownPayment_interim hμ.prob T
    refine ⟨fun i θ => T i (θ i), h1, (isBIC_iff_interim hI hq h1).2 fun i => ?_⟩
    simp only [h2]
    exact hT i

/-- The condition of Proposition 6.1 written out as in the book (Börgers, p. 116): for every finite
sequence of types which ends where it starts, the sum of
`∫ uᵢ(a, θᵢ^{κ+1}) dQᵢ(θᵢ^κ) - ∫ uᵢ(a, θᵢ^κ) dQᵢ(θᵢ^κ)` is not positive. -/
theorem proposition_6_1_display (i : ι) :
    CyclicallyMonotone (lotteryUtility u i) (fun r => interimDecision β q i r r) ↔
      ∀ (k : ℕ) (θ : ℕ → Θ i), θ k = θ 0 → ∑ κ ∈ Finset.range k,
        (∫ a, u i a (θ (κ + 1)) ∂interimDecision β q i (θ κ) (θ κ) -
          ∫ a, u i a (θ κ) ∂interimDecision β q i (θ κ) (θ κ)) ≤ 0 := Iff.rfl

/-! ## One-dimensional type sets -/

/-- `Qᵢ(r)` as an element of the set `Δ(A)` of probability distributions. -/
noncomputable def interimLottery (hβ : ∀ i x, IsProbabilityMeasure (β i x)) (hq : Measurable q)
    (i : ι) (r : Θ i) : ProbabilityMeasure A :=
  ⟨interimDecision β q i r r, by
    have := hβ i r
    exact (Measure.isProbabilityMeasure_map_iff (measurable_section hq i r).aemeasurable).2 this⟩

/-- With independent types, a rule is implementable if and only if for each agent the rule with
values in `Δ(A)` is implementable in the sense of Chapter 5. -/
theorem implementable_iff_lotteries (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i, Implementable (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
        (interimLottery hμ.prob hq.measurable_q i) := by
  rw [proposition_6_1 hμ hI hq]
  exact forall_congr' fun i => (proposition_5_2 _ _).symm

omit [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] in
open Classical in
/-- **Two indifference classes** (Börgers, p. 117). Suppose that from the point of view of agent `i`
the alternatives form two indifference sets, `W` and its complement, whatever the type: `x` gets
`c x` outside `W` and `c x + w x` in `W`. If different types have different `w`, the type set is
one-dimensional with respect to the order of `Δ(A)` by the probability of `W`. -/
theorem claim_6_3_two_classes {i : ι} {W : Set A} (hW : MeasurableSet W) {c w : Θ i → ℝ}
    (hw : Function.Injective w) (hu : ∀ a x, u i a x = c x + if a ∈ W then w x else 0) :
    OneDimensional (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      fun Q Q' => (Q' : Measure A).real W ≤ (Q : Measure A).real W := by
  have key : ∀ (Q : ProbabilityMeasure A) x,
      lotteryUtility u i Q x = c x + (Q : Measure A).real W * w x := by
    intro Q x
    have h1 : ∀ a, u i a x = c x + W.indicator (fun _ => w x) a := fun a => by
      rw [hu, Set.indicator_apply]
    simp only [lotteryUtility, h1]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hW),
      integral_indicator_const _ hW]
    simp
  intro x x' hne
  have hh : ∀ y y', w y' < w y → HigherType (fun (Q : ProbabilityMeasure A) x =>
      lotteryUtility u i Q x) (fun Q Q' => (Q' : Measure A).real W ≤ (Q : Measure A).real W)
      y y' := by
    intro y y' h
    refine ⟨fun Q Q' hQ => ?_, fun Q Q' hQ => ?_⟩
    · have := lt_of_not_ge hQ.2
      simp only [key]
      nlinarith
    · have := le_antisymm hQ.1 hQ.2
      simp only [key, this]
      simp
  rcases lt_or_gt_of_ne (hw.ne hne) with h | h
  · exact Or.inr (hh _ _ h)
  · exact Or.inl (hh _ _ h)

open Classical in
/-- **Monotone rules are the implementable ones** (Börgers, p. 117) if every agent divides the
alternatives into two indifference sets: agent `i` with type `x` gains `w i x` if the alternative is
in `W i`. With independent types, `q` is part of a Bayesian incentive-compatible mechanism if and
only if for every agent the interim probability of `W i` is increasing in `w i`. -/
theorem claim_6_3_monotone_iff (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) {W : ι → Set A} (hW : ∀ i, MeasurableSet (W i))
    {c w : (i : ι) → Θ i → ℝ} (hw : ∀ i, Function.Injective (w i))
    (hu : ∀ i a x, u i a x = c i x + if a ∈ W i then w i x else 0) (hA : ∀ i, (W i).Nonempty)
    (hA' : ∀ i, (W i)ᶜ.Nonempty) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i x x', w i x' < w i x →
        (interimDecision β q i x' x').real (W i) ≤ (interimDecision β q i x x).real (W i) := by
  rw [implementable_iff_lotteries hμ hI hq]
  refine forall_congr' fun i => ?_
  have h1 := claim_6_3_two_classes (hW i) (hw i) (hu i)
  rw [(claim_5_6_equivalences (isCompleteTransitive_of_function
    fun Q : ProbabilityMeasure A => (Q : Measure A).real (W i)) h1 _).1]
  obtain ⟨a, ha⟩ := hA i
  obtain ⟨b, hb⟩ := hA' i
  let Qa : ProbabilityMeasure A := ⟨Measure.dirac a, inferInstance⟩
  let Qb : ProbabilityMeasure A := ⟨Measure.dirac b, inferInstance⟩
  have ea : (Qa : Measure A).real (W i) = 1 := by
    change (Measure.dirac a).real (W i) = 1
    simp [Measure.real, Measure.dirac_apply' a (hW i), ha]
  have eb : (Qb : Measure A).real (W i) = 0 := by
    change (Measure.dirac b).real (W i) = 0
    have : b ∉ W i := hb
    simp [Measure.real, Measure.dirac_apply' b (hW i), this]
  have hs : StrictPart (fun Q Q' : ProbabilityMeasure A =>
      (Q' : Measure A).real (W i) ≤ (Q : Measure A).real (W i)) Qa Qb := by
    refine ⟨?_, ?_⟩
    · change (Qb : Measure A).real (W i) ≤ (Qa : Measure A).real (W i)
      rw [ea, eb]; exact zero_le_one
    · change ¬ (Qa : Measure A).real (W i) ≤ (Qb : Measure A).real (W i)
      rw [ea, eb]; norm_num
  have hd : ∀ x, lotteryUtility u i Qa x - lotteryUtility u i Qb x = w i x := by
    intro x
    have m1 : Measurable fun a => u i a x := hq.measurable_u i x
    have hb' : b ∉ W i := hb
    change ∫ a, u i a x ∂Measure.dirac a - ∫ a, u i a x ∂Measure.dirac b = w i x
    rw [integral_dirac' _ _ m1.stronglyMeasurable, integral_dirac' _ _ m1.stronglyMeasurable, hu,
      hu]
    simp [ha, hb']
  have h2 : ∀ x x', HigherType (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      (fun Q Q' => (Q' : Measure A).real (W i) ≤ (Q : Measure A).real (W i)) x x' ↔
      w i x' < w i x := by
    intro x x'
    rw [claim_5_6_marginal_utility_order h1 hs x x', hd, hd]
  exact forall₂_congr fun x x' => by rw [h2]; rfl

/-- **Two alternatives** (Börgers, p. 117): with `A = {false, true}` the hypotheses of
`claim_6_3_monotone_iff` hold as soon as different types of an agent have different utility
differences between the alternatives. -/
theorem claim_6_3_two_alternatives {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]
    {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {u : (i : ι) → Bool → Θ i → ℝ} {q : ((i : ι) → Θ i) → Bool} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hq : IsRegularRule β u q)
    (hw : ∀ i, Function.Injective fun x => u i true x - u i false x) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧ IsBIC β u q t) ↔
      ∀ i x x', u i true x' - u i false x' < u i true x - u i false x →
        (interimDecision β q i x' x').real {true} ≤ (interimDecision β q i x x).real {true} :=
  claim_6_3_monotone_iff hμ hI hq (W := fun _ => {true}) (c := fun i x => u i false x)
    (fun _ => measurableSet_singleton _) hw (fun i a x => by cases a <;> simp)
    (fun _ => ⟨true, rfl⟩) fun _ => ⟨false, by simp⟩

/-- **The single unit auction** (Börgers, p. 117): an alternative is the agent who gets the good, or
`none`. Agent `i` with valuation `v i x` cares only whether `i` gets the good. A rule is part of a
Bayesian incentive-compatible mechanism if and only if every agent's interim probability of getting
the good is increasing in the valuation. -/
theorem claim_6_3_single_unit [Finite ι] {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}
    {v : (i : ι) → Θ i → ℝ} {q : ((i : ι) → Θ i) → Option ι} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hq : Measurable q) (hv : ∀ i, Function.Injective (v i)) :
    (∃ t : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t ∧
        IsBIC β (fun i a x => if a = some i then v i x else 0) q t) ↔
      ∀ i x x', v i x' < v i x → (interimDecision β q i x' x').real {some i} ≤
        (interimDecision β q i x x).real {some i} := by
  have hreg : IsRegularRule β (fun i a x => if a = some i then v i x else 0) q := by
    refine ⟨hq, fun i x => measurable_of_finite _, fun i x r => ?_⟩
    have := hμ.prob i x
    refine Integrable.of_bound ((measurable_of_finite fun a : Option ι =>
      if a = some i then v i x else 0).comp (measurable_section hq i r)).aestronglyMeasurable
      |v i x| (Filter.Eventually.of_forall fun o => ?_)
    split_ifs <;> simp
  refine claim_6_3_monotone_iff hμ hI hreg (W := fun i => {some i}) (c := fun _ _ => 0)
    (fun i => measurableSet_singleton _) hv (fun i a x => ?_) (fun i => ⟨some i, rfl⟩)
    fun i => ⟨none, by simp⟩
  simp only [Set.mem_singleton_iff, zero_add]

/-! ## Individual rationality and deficits -/

/-- **Individual rationality through the lowest type** (Börgers, p. 118; Proposition 5.9). Let types
be independent, let `Δ(A)` be ordered by `R`, let `low` be the lowest type of agent `i` and let the
outside option `αᵢ` be the worst element of `Δ(A)`. Then all types of agent `i` participate if and
only if the type `low` does. -/
theorem claim_6_3_participation (hμ : IsConditional μ β) (hI : TypesIndependent μ β)
    (hq : IsRegularRule β u q) (ht : HasInterimPayments β t) (hB : IsBIC β u q t) {i : ι}
    {R : ProbabilityMeasure A → ProbabilityMeasure A → Prop} {low : Θ i} {α : ProbabilityMeasure A}
    (hlow : ∀ x, x ≠ low →
      HigherType (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x) R x low)
    (hworst : ∀ Q, Q ≠ α → R Q α) :
    (∀ x, ∫ a, u i a x ∂(α : Measure A) ≤ interimUtility β u q t i x x) ↔
      ∫ a, u i a low ∂(α : Measure A) ≤ interimUtility β u q t i low low := by
  have h1 : IsIncentiveCompatible (fun (Q : ProbabilityMeasure A) x => lotteryUtility u i Q x)
      (interimLottery hμ.prob hq.measurable_q i) (fun r => interimPayment β t i r r) :=
    (isBIC_iff_interim hI hq ht).1 hB i
  have h2 := proposition_5_9 hlow hworst h1
  simp only [interimUtility_eq_of_independent hI hq ht]
  exact h2

/-- **The argument against budget balance** (Börgers, p. 118, the logic of Propositions 3.7 and
3.12), for the decision rule `q`. Suppose that revenue equivalence holds for `q` (the conclusion of
Proposition 6.2), that `(q, t)` is Bayesian incentive-compatible, that every agent has a type for
which the participation constraint binds in `(q, t)`, and that `(q, t)` has an expected deficit.
Then every Bayesian incentive-compatible and individually rational mechanism with the rule `q` has
an expected deficit; so none is ex ante or ex post budget balanced. The book asks for "either a zero
surplus or a deficit in all states"; the deficit must have positive probability. -/
theorem claim_6_3_deficit [Fintype ι] [IsProbabilityMeasure μ] (hμ : IsConditional μ β)
    (hq : IsRegularRule β u q) (ht : HasInterimPayments β t) (hB : IsBIC β u q t)
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ)
    {α : ι → ProbabilityMeasure A} {low : (i : ι) → Θ i}
    (hbind : ∀ i, interimUtility β u q t i (low i) (low i) = ∫ a, u i a (low i) ∂(α i : Measure A))
    (hdef : ∫ θ, ∑ i, t i θ ∂μ < 0)
    (hRE : ∀ t₁ t₂ : ι → ((i : ι) → Θ i) → ℝ, HasInterimPayments β t₁ → HasInterimPayments β t₂ →
      IsBIC β u q t₁ → IsBIC β u q t₂ → ∀ i, ∃ τ : ℝ, ∀ x,
        interimPayment β t₂ i x x = interimPayment β t₁ i x x + τ)
    {t' : ι → ((i : ι) → Θ i) → ℝ} (ht' : HasInterimPayments β t') (hB' : IsBIC β u q t')
    (hIR : IsIR β u q t' α) (htm' : ∀ i, Measurable (t' i)) (hti' : ∀ i, Integrable (t' i) μ) :
    ∫ θ, ∑ i, t' i θ ∂μ < 0 ∧ ¬ IsExAnteBB μ t' ∧ ¬ IsExPostBB t' := by
  have hle : ∀ i, ∫ θ, t' i θ ∂μ ≤ ∫ θ, t i θ ∂μ := by
    intro i
    obtain ⟨τ, hτ⟩ := hRE t t' ht ht' hB hB' i
    have h1 := hIR i (low i)
    rw [← hbind i, interimUtility_eq hq.integrable ht, interimUtility_eq hq.integrable ht',
      hτ] at h1
    have h2 : τ ≤ 0 := by linarith
    obtain ⟨-, h3, h4⟩ := hμ.integral_eq i (htm i) (hti i)
    obtain ⟨-, h5, h6⟩ := hμ.integral_eq i (htm' i) (hti' i)
    rw [h4, h6]
    refine integral_mono h5 h3 fun x => ?_
    have := hτ x
    unfold interimPayment at this
    simp only
    linarith
  have h1 : ∫ θ, ∑ i, t' i θ ∂μ < 0 := by
    rw [integral_finsetSum _ fun i _ => hti' i]
    rw [integral_finsetSum _ fun i _ => hti i] at hdef
    exact (Finset.sum_le_sum fun i _ => hle i).trans_lt hdef
  refine ⟨h1, fun h => h1.ne h, fun h => h1.ne ?_⟩
  simp only [show ∀ θ, ∑ i, t' i θ = 0 from h, integral_zero]

end Borgers.BayesianDesign
