/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.BeliefRevelation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Selling a good to two buyers with correlated types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.2 (pp. 166-169, Figures
10.1-10.5) and the return to this example after Proposition 10.1 (p. 175).

Buyer 1 has the value 1, 4 or 5 and buyer 2 the value 0 or 2, with the joint distribution of Figure
10.1. The types 4 and 5 of buyer 1 have the same beliefs. The example is written as a type space
`sellerSpace` in the sense of Definition 10.2, with common prior `sellerPrior`.

* `claim_10_2_beliefs`, `claim_10_2_cremer_mclean`: the Crémer-McLean condition fails for buyer 1
  and holds for buyer 2; condition (i) of Proposition 10.6 holds, so the example is an instance of
  that proposition (`claim_10_2_proposition_10_6`).
* `claim_10_2_two_types`, `claim_10_2_probabilities`: the seller's problem for the types 4 and 5.
* `claim_10_2_figure_3`: the payments of Figure 10.3 violate exactly two incentive constraints.
* `claim_10_2_figure_4`, `claim_10_2_figure_5`: the payments which reveal the beliefs of buyer 1.
* `claim_10_2_optimal`: the rule of Figure 10.2 with the payments of Figure 10.5 is Bayesian
  incentive-compatible and individually rational, and maximises the expected revenue among all such
  mechanisms, also random ones. The maximum is `37/11`. `claim_10_2_unique`: every optimal mechanism
  has the allocation rule of Figure 10.2.
* `claim_10_3_example`: Proposition 10.1 in the example (p. 175).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-! ## The type space of Figure 10.1 -/

/-- The sets of types: three types of buyer 1 and two types of buyer 2. -/
abbrev SellerType : Fin 2 → Type
  | 0 => Fin 3
  | 1 => Fin 2

/-- The type vector with the type `x` of buyer 1 and the type `y` of buyer 2. -/
def sellerPair (x : Fin 3) (y : Fin 2) : (i : Fin 2) → SellerType i
  | 0 => x
  | 1 => y

theorem sellerPair_self (τ : (i : Fin 2) → SellerType i) : sellerPair (τ 0) (τ 1) = τ := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

theorem combine_sellerPair_zero (x x' : Fin 3) (y : Fin 2) :
    combine (T := SellerType) 0 x (others 0 (sellerPair x' y)) = sellerPair x y := by
  rw [combine_others]
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

theorem combine_sellerPair_one (x : Fin 3) (y y' : Fin 2) :
    combine (T := SellerType) 1 y (others 1 (sellerPair x y')) = sellerPair x y := by
  rw [combine_others]
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

theorem finite_sellerType (i : Fin 2) : Finite (SellerType i) :=
  match i with
  | 0 => inferInstanceAs (Finite (Fin 3))
  | 1 => inferInstanceAs (Finite (Fin 2))

/-- The values of buyer 1. -/
def firstValue : Fin 3 → ℝ := ![1, 4, 5]

/-- The values of buyer 2. -/
def secondValue : Fin 2 → ℝ := ![0, 2]

/-- **Figure 10.1** (Börgers, p. 166): the joint distribution of the values. -/
noncomputable def figure_10_1 : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 11, 2 / 11], ![2 / 11, 2 / 11], ![2 / 11, 2 / 11]]

/-- The conditional probabilities of the types of buyer 2 given the type of buyer 1. -/
noncomputable def firstBelief (x : Fin 3) : Lottery (Fin 2) :=
  lotteryOf (![![1 / 3, 2 / 3], ![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] x)
    (by intro y; fin_cases x <;> fin_cases y <;> norm_num)
    (by fin_cases x <;> norm_num [Fin.sum_univ_succ])

/-- The conditional probabilities of the types of buyer 1 given the type of buyer 2. -/
noncomputable def secondBelief (y : Fin 2) : Lottery (Fin 3) :=
  lotteryOf (![![1 / 5, 2 / 5, 2 / 5], ![1 / 3, 1 / 3, 1 / 3]] y)
    (by intro x; fin_cases y <;> fin_cases x <;> norm_num)
    (by fin_cases y <;> norm_num [Fin.sum_univ_succ])

/-- The type space of Section 10.2; the payoff types are the values. -/
noncomputable def sellerSpace : TypeSpace (fun _ : Fin 2 => ℝ) SellerType where
  nonempty i := match i with
    | 0 => ⟨(0 : Fin 3)⟩
    | 1 => ⟨(0 : Fin 2)⟩
  payoffType i := match i with
    | 0 => firstValue
    | 1 => secondValue
  belief i := match i with
    | 0 => fun x => (firstBelief x).map fun y => others 0 (sellerPair 0 y)
    | 1 => fun y => (secondBelief y).map fun x => others 1 (sellerPair x 0)

/-- The common prior: the distribution of Figure 10.1. -/
noncomputable def sellerPrior : Lottery ((i : Fin 2) → SellerType i) :=
  (lotteryOf (fun p : Fin 3 × Fin 2 => figure_10_1 p.1 p.2)
    (by rintro ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [figure_10_1])
    (by norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, figure_10_1])).map
      fun p => sellerPair p.1 p.2

/-- Expected values under the prior. -/
theorem expect_sellerPrior (f : ((i : Fin 2) → SellerType i) → ℝ) :
    expect sellerPrior f = ∑ x, ∑ y, figure_10_1 x y * f (sellerPair x y) := by
  rw [sellerPrior, expect_map, expect_lotteryOf, Fintype.sum_prod_type]

theorem expect_belief_zero (x x' : Fin 3) (f : ((i : Fin 2) → SellerType i) → ℝ) :
    expect (sellerSpace.belief 0 x) (fun η => f (combine (T := SellerType) 0 x' η)) =
      ∑ y, (firstBelief x).weights y * f (sellerPair x' y) := by
  change expect ((firstBelief x).map _) _ = _
  rw [expect_map, expect_eq_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [combine_sellerPair_zero]

theorem expect_belief_one (y y' : Fin 2) (f : ((i : Fin 2) → SellerType i) → ℝ) :
    expect (sellerSpace.belief 1 y) (fun η => f (combine (T := SellerType) 1 y' η)) =
      ∑ x, (secondBelief y).weights x * f (sellerPair x y') := by
  change expect ((secondBelief y).map _) _ = _
  rw [expect_map, expect_eq_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [combine_sellerPair_one]

/-- The marginal probabilities of the types of buyer 1 and buyer 2. -/
theorem marginal_sellerPrior :
    (∀ x : Fin 3, TypeSpace.marginal sellerPrior 0 x = (![3 / 11, 4 / 11, 4 / 11] : _ → ℝ) x) ∧
      ∀ y : Fin 2, TypeSpace.marginal sellerPrior 1 y = (![5 / 11, 6 / 11] : _ → ℝ) y := by
  constructor
  · intro x
    have h : TypeSpace.marginal sellerPrior 0 x =
        ∑ a, ∑ b, figure_10_1 a b * if a = x then 1 else 0 := by
      unfold TypeSpace.marginal prob
      rw [expect_sellerPrior]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
      exact @Set.indicator_apply _ _ _ {τ : (i : Fin 2) → SellerType i | τ 0 = x} (fun _ => 1)
        (sellerPair a b) (inferInstanceAs (Decidable (a = x)))
    rw [h]
    simp only [mul_ite, mul_one, mul_zero, Fin.sum_univ_two, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    fin_cases x <;> norm_num [figure_10_1]
  · intro y
    have h : TypeSpace.marginal sellerPrior 1 y =
        ∑ a, ∑ b, figure_10_1 a b * if b = y then 1 else 0 := by
      unfold TypeSpace.marginal prob
      rw [expect_sellerPrior]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
      exact @Set.indicator_apply _ _ _ {τ : (i : Fin 2) → SellerType i | τ 1 = y} (fun _ => 1)
        (sellerPair a b) (inferInstanceAs (Decidable (b = y)))
    rw [h]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    fin_cases y <;> norm_num [Fin.sum_univ_succ, figure_10_1]

theorem sellerPrior_weights (x : Fin 3) (y : Fin 2) :
    sellerPrior.weights (sellerPair x y) = figure_10_1 x y := by
  have hinj : Function.Injective fun p : Fin 3 × Fin 2 => sellerPair p.1 p.2 :=
    fun p p' h => Prod.ext (congrFun h 0) (congrFun h 1)
  exact Finsupp.mapDomain_apply_of_injective hinj _ (x, y)

theorem belief_weights_zero (x x' : Fin 3) (y : Fin 2) :
    (sellerSpace.belief 0 x).weights (others 0 (sellerPair x' y)) = (firstBelief x).weights y := by
  have hinj : Function.Injective fun y : Fin 2 => others (Θ := SellerType) 0 (sellerPair 0 y) :=
    fun y y' h => congrFun h ⟨1, by decide⟩
  have h1 : others 0 (sellerPair x' y) = others (Θ := SellerType) 0 (sellerPair 0 y) := by
    rw [← combine_sellerPair_zero x' 0 y, others_combine]
  rw [h1]
  exact Finsupp.mapDomain_apply_of_injective hinj _ y

theorem belief_weights_one (y y' : Fin 2) (x : Fin 3) :
    (sellerSpace.belief 1 y).weights (others 1 (sellerPair x y')) = (secondBelief y).weights x := by
  have hinj : Function.Injective fun x : Fin 3 => others (Θ := SellerType) 1 (sellerPair x 0) :=
    fun x x' h => congrFun h ⟨0, by decide⟩
  have h1 : others 1 (sellerPair x y') = others (Θ := SellerType) 1 (sellerPair x 0) := by
    rw [← combine_sellerPair_one x y' 0, others_combine]
  rw [h1]
  exact Finsupp.mapDomain_apply_of_injective hinj _ x

/-- The beliefs in the example are the conditional distributions of Figure 10.1: the type space has
a common prior with full support. -/
theorem sellerSpace_isCommonPrior :
    sellerSpace.IsCommonPrior sellerPrior ∧ ∀ τ, 0 < sellerPrior.weights τ := by
  refine ⟨⟨fun i => ?_, fun i τ => ?_⟩, fun τ => ?_⟩
  · match i with
    | 0 =>
      intro x
      rw [marginal_sellerPrior.1]
      revert x
      change ∀ x : Fin 3, _
      intro x
      fin_cases x <;> norm_num
    | 1 =>
      intro y
      rw [marginal_sellerPrior.2]
      revert y
      change ∀ y : Fin 2, _
      intro y
      fin_cases y <;> norm_num
  · rw [← sellerPair_self τ]
    generalize (τ 0 : Fin 3) = x
    generalize (τ 1 : Fin 2) = y
    match i with
    | 0 =>
      change (sellerSpace.belief 0 x).weights _ = _ / TypeSpace.marginal sellerPrior 0 x
      rw [belief_weights_zero, sellerPrior_weights, marginal_sellerPrior.1]
      fin_cases x <;> fin_cases y <;> norm_num [firstBelief, figure_10_1]
    | 1 =>
      change (sellerSpace.belief 1 y).weights _ = _ / TypeSpace.marginal sellerPrior 1 y
      rw [belief_weights_one, sellerPrior_weights, marginal_sellerPrior.2]
      fin_cases x <;> fin_cases y <;> norm_num [secondBelief, figure_10_1]
  · rw [← sellerPair_self τ, sellerPrior_weights]
    generalize (τ 0 : Fin 3) = x
    generalize (τ 1 : Fin 2) = y
    fin_cases x <;> fin_cases y <;> norm_num [figure_10_1]

/-! ## Beliefs -/

/-- If every agent has at most two different beliefs, condition (i) of Proposition 10.6 holds. -/
theorem beliefsConvexlyIndependent_of_two {ι : Type*} {Θ T : ι → Type*} {𝒯 : TypeSpace Θ T}
    (h : ∀ i x y z, 𝒯.belief i y ≠ 𝒯.belief i x → 𝒯.belief i z ≠ 𝒯.belief i x →
      𝒯.belief i y = 𝒯.belief i z) : 𝒯.BeliefsConvexlyIndependent := by
  rintro i x ⟨w, hw, hb⟩
  obtain ⟨y, hy⟩ := w.support_weights_nonempty
  refine hw y hy (Eq.trans ?_ hb.symm)
  refine lottery_ext_expect fun f => ?_
  have hk : expect w (fun z => expect (𝒯.belief i z) f) =
      expect w fun _ => expect (𝒯.belief i y) f :=
    expect_congr fun z hz => by rw [h i x z y (hw z hz) (hw y hy)]
  rw [expect_bind, hk, expect_const]

/-- The types 4 and 5 of buyer 1 have the same belief, which differs from the belief of the type 1;
the two types of buyer 2 have different beliefs (Börgers, p. 166). -/
theorem claim_10_2_beliefs :
    (∀ x x' : Fin 3, sellerSpace.belief 0 x = sellerSpace.belief 0 x' ↔ (x = 0 ↔ x' = 0)) ∧
      ∀ y y' : Fin 2, sellerSpace.belief 1 y = sellerSpace.belief 1 y' ↔ y = y' := by
  have h0 : ∀ x x' : Fin 3, sellerSpace.belief 0 x = sellerSpace.belief 0 x' →
      (firstBelief x).weights 0 = (firstBelief x').weights 0 := fun x x' h => by
    rw [← belief_weights_zero x 0 0, ← belief_weights_zero x' 0 0, h]
  have h1 : ∀ y y' : Fin 2, sellerSpace.belief 1 y = sellerSpace.belief 1 y' →
      (secondBelief y).weights 0 = (secondBelief y').weights 0 := fun y y' h => by
    rw [← belief_weights_one y 0 0, ← belief_weights_one y' 0 0, h]
  have h12 : firstBelief 1 = firstBelief 2 := by
    refine Convexity.StdSimplex.ext (Finsupp.ext fun y => ?_)
    simp [firstBelief]
  have h12' : sellerSpace.belief 0 (1 : Fin 3) = sellerSpace.belief 0 (2 : Fin 3) :=
    congrArg (Convexity.StdSimplex.map _) h12
  constructor
  · intro x x'
    constructor
    · intro h
      have := h0 x x' h
      revert this
      fin_cases x <;> fin_cases x' <;> norm_num [firstBelief]
    · fin_cases x <;> fin_cases x' <;> simp [h12']
  · intro y y'
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := h1 y y' h
    revert this
    fin_cases y <;> fin_cases y' <;> norm_num [secondBelief]

/-- The Crémer-McLean condition is violated for buyer 1 and satisfied for buyer 2; condition (i) of
Proposition 10.6 is satisfied for both (Börgers, p. 166). -/
theorem claim_10_2_cremer_mclean :
    (∃ x : Fin 3, ∃ w : Lottery (Fin 3), x ∉ w.weights.support ∧
      sellerSpace.belief 0 x = bind w (sellerSpace.belief 0)) ∧
    (∀ y : Fin 2, ¬ ∃ w : Lottery (Fin 2), y ∉ w.weights.support ∧
      sellerSpace.belief 1 y = bind w (sellerSpace.belief 1)) ∧
    ¬ sellerSpace.CremerMcLean ∧ sellerSpace.BeliefsConvexlyIndependent := by
  have hsame : sellerSpace.belief 0 (1 : Fin 3) = sellerSpace.belief 0 (2 : Fin 3) :=
    (claim_10_2_beliefs.1 1 2).2 (by decide)
  have hmem : (1 : Fin 3) ∉ (dirac (2 : Fin 3)).weights.support := fun h =>
    absurd (mem_support_dirac.1 h) (by decide)
  have hviol : sellerSpace.belief 0 (1 : Fin 3) =
      bind (dirac (2 : Fin 3)) (sellerSpace.belief 0) := hsame.trans (dirac_bind _ _).symm
  have hci : sellerSpace.BeliefsConvexlyIndependent := by
    refine beliefsConvexlyIndependent_of_two fun i => ?_
    match i with
    | 0 =>
      change ∀ x y z : Fin 3, _
      intro x y z
      rw [ne_eq, ne_eq, claim_10_2_beliefs.1, claim_10_2_beliefs.1, claim_10_2_beliefs.1]
      tauto
    | 1 =>
      change ∀ x y z : Fin 2, _
      intro x y z
      rw [ne_eq, ne_eq, claim_10_2_beliefs.2, claim_10_2_beliefs.2, claim_10_2_beliefs.2]
      revert x y z
      decide
  refine ⟨⟨1, dirac 2, hmem, hviol⟩, ?_, fun h => h 0 (1 : Fin 3) ⟨dirac (2 : Fin 3), hmem, hviol⟩,
    hci⟩
  rintro y ⟨w, hy, hw⟩
  exact hci 1 y ⟨w, fun y' hy' h => hy ((claim_10_2_beliefs.2 y' y).1 h ▸ hy'), hw⟩

/-- The types of the two buyers are not independent (Börgers, p. 166). -/
theorem claim_10_2_not_independent : ¬ ∀ τ, sellerPrior.weights τ =
    ∏ i, TypeSpace.marginal sellerPrior i (τ i) := by
  intro h
  have h1 := h (sellerPair 0 0)
  rw [sellerPrior_weights, Fin.prod_univ_two] at h1
  change _ = TypeSpace.marginal sellerPrior 0 (0 : Fin 3) *
    TypeSpace.marginal sellerPrior 1 (0 : Fin 2) at h1
  rw [marginal_sellerPrior.1, marginal_sellerPrior.2] at h1
  norm_num [figure_10_1] at h1

/-! ## Mechanisms -/

/-- The utility of a buyer: his value times the probability `a i` with which he gets the good. -/
def buyerUtility (i : Fin 2) (a : Fin 2 → ℝ) (θ : Fin 2 → ℝ) : ℝ := θ i * a i

/-- An allocation rule for one good: nonnegative probabilities with a sum of at most one. -/
def IsSaleRule {X : Type*} (q : X → Fin 2 → ℝ) : Prop :=
  ∀ τ, (∀ i, 0 ≤ q τ i) ∧ ∑ i, q τ i ≤ 1

/-- The expected revenue of the seller. -/
noncomputable def sellerRevenue (t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ) : ℝ :=
  expect sellerPrior fun τ => ∑ i, t i τ

/-- A rule or payments given by a table. -/
def ofTable (f : Fin 3 → Fin 2 → Fin 2 → ℝ) (τ : (i : Fin 2) → SellerType i) : Fin 2 → ℝ :=
  f (τ 0) (τ 1)

/-- Payments given by a table. -/
def payTable (f : Fin 3 → Fin 2 → Fin 2 → ℝ) (i : Fin 2) (τ : (i : Fin 2) → SellerType i) : ℝ :=
  f (τ 0) (τ 1) i

/-- **Figure 10.2** (Börgers, p. 167): the probabilities with which the buyers get the good. -/
def figure_10_2 : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![1, 0], ![0, 1]], ![![1, 0], ![1, 0]], ![![1, 0], ![1, 0]]]

/-- **Figure 10.3** (Börgers, p. 168): the payments before beliefs are elicited. -/
def figure_10_3 : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![1, 0], ![0, 2]], ![![4, 0], ![4, 0]], ![![4, 0], ![4, 0]]]

/-- **Figure 10.4** (Börgers, p. 168): the payments of buyer 1 which reveal his belief. -/
def figure_10_4 : Fin 3 → Fin 2 → ℝ := ![![8, -4], ![-4, 4], ![-4, 4]]

/-- **Figure 10.5** (Börgers, p. 168): the payments of the optimal mechanism. -/
def figure_10_5 : Fin 3 → Fin 2 → Fin 2 → ℝ :=
  ![![![9, 0], ![-4, 2]], ![![0, 0], ![8, 0]], ![![0, 0], ![8, 0]]]

/-- The utility of buyer 1 as an explicit sum. -/
theorem reportUtility_first (q : ((i : Fin 2) → SellerType i) → Fin 2 → ℝ)
    (t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ) (x x' : Fin 3) :
    reportUtility buyerUtility sellerSpace q t 0 x x' = ∑ y, (firstBelief x).weights y *
      (firstValue x * q (sellerPair x' y) 0 - t 0 (sellerPair x' y)) := by
  rw [← expect_belief_zero x x' fun τ => firstValue x * q τ 0 - t 0 τ]
  refine congrArg (expect _) (funext fun η => ?_)
  simp only [buyerUtility, TypeSpace.payoffTypes_apply, combine_same]
  rfl

/-- The utility of buyer 2 as an explicit sum. -/
theorem reportUtility_second (q : ((i : Fin 2) → SellerType i) → Fin 2 → ℝ)
    (t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ) (y y' : Fin 2) :
    reportUtility buyerUtility sellerSpace q t 1 y y' = ∑ x, (secondBelief y).weights x *
      (secondValue y * q (sellerPair x y') 1 - t 1 (sellerPair x y')) := by
  rw [← expect_belief_one y y' fun τ => secondValue y * q τ 1 - t 1 τ]
  refine congrArg (expect _) (funext fun η => ?_)
  simp only [buyerUtility, TypeSpace.payoffTypes_apply, combine_same]
  rfl

theorem sellerRevenue_eq (t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ) : sellerRevenue t =
    ∑ x, ∑ y, figure_10_1 x y * ∑ i, t i (sellerPair x y) := expect_sellerPrior _

/-! ## The types 4 and 5 of buyer 1 -/

/-- The problem for the types 4 and 5 of buyer 1 (Börgers, p. 167). Here `p₄, p₅` are the interim
probabilities of getting the good and `t₄, t₅` the interim payments. The incentive constraints imply
`p₅ ≥ p₄`; if this holds, the payments `4 p₄` and `5 p₅ - p₄` satisfy the four constraints, and no
other payments which satisfy them are larger. -/
theorem claim_10_2_two_types (p₄ p₅ : ℝ) (h₄ : 0 ≤ p₄) :
    (∀ t₄ t₅ : ℝ, 4 * p₅ - t₅ ≤ 4 * p₄ - t₄ → 5 * p₄ - t₄ ≤ 5 * p₅ - t₅ → p₄ ≤ p₅) ∧
    (p₄ ≤ p₅ → 0 ≤ 4 * p₄ - 4 * p₄ ∧ 0 ≤ 5 * p₅ - (5 * p₅ - p₄) ∧
      4 * p₅ - (5 * p₅ - p₄) ≤ 4 * p₄ - 4 * p₄ ∧ 5 * p₄ - 4 * p₄ ≤ 5 * p₅ - (5 * p₅ - p₄)) ∧
    ∀ t₄ t₅ : ℝ, 0 ≤ 4 * p₄ - t₄ → 5 * p₄ - t₄ ≤ 5 * p₅ - t₅ →
      t₄ ≤ 4 * p₄ ∧ t₅ ≤ 5 * p₅ - p₄ := by
  refine ⟨fun t₄ t₅ h1 h2 => by linarith, fun h => ⟨?_, ?_, ?_, ?_⟩,
    fun t₄ t₅ h1 h2 => ⟨?_, ?_⟩⟩ <;> linarith

/-- The optimal probabilities (Börgers, p. 167). If the good is not sold to buyer 1 the seller gets
at most 2 from buyer 2. With the payments `4 p₄` and `5 p₅ - p₄` of the two equally likely types 4
and 5 the revenue is largest at `p₄ = p₅ = 1`, and only there. -/
theorem claim_10_2_probabilities {p₄ p₅ : ℝ} (h₄ : p₄ ≤ 1) (h₅ : p₅ ≤ 1) :
    (4 * p₄ + 2 * (1 - p₄)) + (5 * p₅ - p₄ + 2 * (1 - p₅)) ≤ 4 * 1 + (5 * 1 - 1) ∧
      ((4 * p₄ + 2 * (1 - p₄)) + (5 * p₅ - p₄ + 2 * (1 - p₅)) = 4 * 1 + (5 * 1 - 1) →
        p₄ = 1 ∧ p₅ = 1) :=
  ⟨by linarith, fun h => ⟨by linarith, by linarith⟩⟩

/-! ## The payments of Figures 10.3-10.5 -/

/-- With the payments of Figure 10.3 exactly two incentive constraints are violated: the types 4 and
5 of buyer 1 gain by pretending to be the type 1 (Börgers, p. 168). All types are individually
rational. -/
theorem claim_10_2_figure_3 :
    (∀ x x' : Fin 3, reportUtility buyerUtility sellerSpace (ofTable figure_10_2)
        (payTable figure_10_3) 0 x x' ≤ reportUtility buyerUtility sellerSpace (ofTable figure_10_2)
        (payTable figure_10_3) 0 x x ↔ ¬ (x ≠ 0 ∧ x' = 0)) ∧
    (∀ y y' : Fin 2, reportUtility buyerUtility sellerSpace (ofTable figure_10_2)
        (payTable figure_10_3) 1 y y' ≤ reportUtility buyerUtility sellerSpace (ofTable figure_10_2)
        (payTable figure_10_3) 1 y y) ∧
    IsInterimIR buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_3) := by
  refine ⟨fun x x' => ?_, fun y y' => ?_, fun i => ?_⟩
  · rw [reportUtility_first, reportUtility_first]
    fin_cases x <;> fin_cases x' <;> norm_num [Fin.sum_univ_succ, firstBelief, firstValue, ofTable,
      payTable, sellerPair, figure_10_2, figure_10_3]
  · rw [reportUtility_second, reportUtility_second]
    fin_cases y <;> fin_cases y' <;> norm_num [Fin.sum_univ_succ, secondBelief, secondValue,
      ofTable, payTable, sellerPair, figure_10_2, figure_10_3]
  · match i with
    | 0 =>
      change ∀ x : Fin 3, _
      intro x
      rw [reportUtility_first]
      fin_cases x <;> norm_num [Fin.sum_univ_succ, firstBelief, firstValue, ofTable, payTable,
        sellerPair, figure_10_2, figure_10_3]
    | 1 =>
      change ∀ y : Fin 2, _
      intro y
      rw [reportUtility_second]
      fin_cases y <;> norm_num [Fin.sum_univ_succ, secondBelief, secondValue, ofTable, payTable,
        sellerPair, figure_10_2, figure_10_3]

/-- The payments of Figure 10.4 have expected value zero for every type of buyer 1 who reports
truthfully, and positive expected value for a type who reports a type with another belief (Börgers,
p. 168). -/
theorem claim_10_2_figure_4 :
    (∀ x : Fin 3, ∑ y, (firstBelief x).weights y * figure_10_4 x y = 0) ∧
      ∀ x x' : Fin 3, 0 ≤ ∑ y, (firstBelief x).weights y * figure_10_4 x' y ∧
        (sellerSpace.belief 0 x ≠ sellerSpace.belief 0 x' →
          0 < ∑ y, (firstBelief x).weights y * figure_10_4 x' y) := by
  refine ⟨fun x => ?_, fun x x' => ?_⟩
  · fin_cases x <;> norm_num [Fin.sum_univ_succ, firstBelief, figure_10_4]
  · rw [ne_eq, claim_10_2_beliefs.1]
    fin_cases x <;> fin_cases x' <;> norm_num [Fin.sum_univ_succ, firstBelief, figure_10_4]

/-- Figure 10.5 is the sum of Figures 10.3 and 10.4; buyer 1 gets the good for nothing in some cases
and pays more than his value in others, but his interim expected payments are those of Figure 10.3
(Börgers, pp. 168-169). -/
theorem claim_10_2_figure_5 :
    (∀ x y, figure_10_5 x y 0 = figure_10_3 x y 0 + figure_10_4 x y ∧
      figure_10_5 x y 1 = figure_10_3 x y 1) ∧
    (figure_10_2 1 0 0 = 1 ∧ figure_10_5 1 0 0 = 0) ∧ firstValue 2 < figure_10_5 2 1 0 ∧
    ∀ x, ∑ y, (firstBelief x).weights y * figure_10_5 x y 0 =
      ∑ y, (firstBelief x).weights y * figure_10_3 x y 0 := by
  refine ⟨fun x y => ?_, ?_, ?_, fun x => ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [figure_10_3, figure_10_4, figure_10_5]
  · norm_num [figure_10_2, figure_10_5]
  · norm_num [firstValue, figure_10_5]
  · fin_cases x <;> norm_num [Fin.sum_univ_succ, firstBelief, figure_10_3, figure_10_5]

/-- The rule of Figure 10.2 with the payments of Figure 10.5 is feasible, Bayesian
incentive-compatible and individually rational, with expected revenue `37/11`. -/
theorem claim_10_2_feasible : IsSaleRule (ofTable figure_10_2) ∧
    IsBayesianIC buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_5) ∧
    IsInterimIR buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_5) ∧
    sellerRevenue (payTable figure_10_5) = 37 / 11 := by
  refine ⟨fun τ => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold ofTable
    generalize (τ 0 : Fin 3) = x
    generalize (τ 1 : Fin 2) = y
    rw [Fin.forall_fin_two, Fin.sum_univ_two]
    fin_cases x <;> fin_cases y <;> norm_num [figure_10_2]
  · match i with
    | 0 =>
      change ∀ x x' : Fin 3, _
      intro x x'
      rw [reportUtility_first, reportUtility_first]
      fin_cases x <;> fin_cases x' <;> norm_num [Fin.sum_univ_succ, firstBelief, firstValue,
        ofTable, payTable, sellerPair, figure_10_2, figure_10_5]
    | 1 =>
      change ∀ y y' : Fin 2, _
      intro y y'
      rw [reportUtility_second, reportUtility_second]
      fin_cases y <;> fin_cases y' <;> norm_num [Fin.sum_univ_succ, secondBelief, secondValue,
        ofTable, payTable, sellerPair, figure_10_2, figure_10_5]
  · match i with
    | 0 =>
      change ∀ x : Fin 3, _
      intro x
      rw [reportUtility_first]
      fin_cases x <;> norm_num [Fin.sum_univ_succ, firstBelief, firstValue, ofTable, payTable,
        sellerPair, figure_10_2, figure_10_5]
    | 1 =>
      change ∀ y : Fin 2, _
      intro y
      rw [reportUtility_second]
      fin_cases y <;> norm_num [Fin.sum_univ_succ, secondBelief, secondValue, ofTable, payTable,
        sellerPair, figure_10_2, figure_10_5]
  · rw [sellerRevenue_eq]
    norm_num [Fin.sum_univ_succ, figure_10_1, payTable, sellerPair, figure_10_5]

/-- The bound on the revenue: eleven times the revenue is at most 37 minus nonnegative terms which
vanish only for the rule of Figure 10.2. Only the individual rationality constraints and the
constraint that type 5 of buyer 1 does not imitate type 4 are used. -/
theorem sellerRevenue_bound {q : ((i : Fin 2) → SellerType i) → Fin 2 → ℝ}
    {t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ}
    (hIC : reportUtility buyerUtility sellerSpace q t 0 (2 : Fin 3) (1 : Fin 3) ≤
      reportUtility buyerUtility sellerSpace q t 0 (2 : Fin 3) (2 : Fin 3))
    (hIR : IsInterimIR buyerUtility sellerSpace q t) :
    11 * sellerRevenue t ≤ q (sellerPair 0 0) 0 +
      (2 * q (sellerPair 0 1) 0 + 4 * q (sellerPair 0 1) 1) + 6 * q (sellerPair 1 0) 0 +
      (6 * q (sellerPair 1 1) 0 + 4 * q (sellerPair 1 1) 1) + 10 * q (sellerPair 2 0) 0 +
      (10 * q (sellerPair 2 1) 0 + 4 * q (sellerPair 2 1) 1) := by
  have h0 := hIR 0 (0 : Fin 3)
  have h1 := hIR 0 (1 : Fin 3)
  have h3 := hIR 1 (0 : Fin 2)
  have h4 := hIR 1 (1 : Fin 2)
  rw [reportUtility_first] at h0 h1
  rw [reportUtility_first, reportUtility_first] at hIC
  rw [reportUtility_second] at h3 h4
  rw [sellerRevenue_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, firstBelief, firstValue, secondBelief,
    secondValue, lotteryOf_weights, figure_10_1, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_one, Matrix.cons_val, add_zero] at *
  linarith

/-- **The optimal mechanism** (Börgers, pp. 167-169). The rule of Figure 10.2 with the payments of
Figure 10.5 is a feasible, Bayesian incentive-compatible and individually rational mechanism, and no
other such mechanism, deterministic or random, has a larger expected revenue. -/
theorem claim_10_2_optimal :
    (IsSaleRule (ofTable figure_10_2) ∧
      IsBayesianIC buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_5) ∧
      IsInterimIR buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_5)) ∧
    ∀ (q : ((i : Fin 2) → SellerType i) → Fin 2 → ℝ)
      (t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ), IsSaleRule q →
      IsBayesianIC buyerUtility sellerSpace q t → IsInterimIR buyerUtility sellerSpace q t →
      sellerRevenue t ≤ sellerRevenue (payTable figure_10_5) := by
  obtain ⟨h1, h2, h3, h4⟩ := claim_10_2_feasible
  refine ⟨⟨h1, h2, h3⟩, fun q t hq hIC hIR => ?_⟩
  have hb := sellerRevenue_bound (hIC 0 (2 : Fin 3) (1 : Fin 3)) hIR
  have hq' : ∀ x y, 0 ≤ q (sellerPair x y) 0 ∧ 0 ≤ q (sellerPair x y) 1 ∧
      q (sellerPair x y) 0 + q (sellerPair x y) 1 ≤ 1 := fun x y =>
    ⟨(hq _).1 0, (hq _).1 1, by simpa [Fin.sum_univ_two] using (hq (sellerPair x y)).2⟩
  rw [h4]
  linarith [hq' 0 0, hq' 0 1, hq' 1 0, hq' 1 1, hq' 2 0, hq' 2 1, (hq' 0 0).2.1, (hq' 0 1).1,
    (hq' 1 0).2.1, (hq' 1 1).2.1, (hq' 2 0).2.1, (hq' 2 1).2.1, (hq' 0 0).2.2, (hq' 0 1).2.2,
    (hq' 1 0).2.2, (hq' 1 1).2.2, (hq' 2 0).2.2, (hq' 2 1).2.2]

/-- Every optimal mechanism has the allocation rule of Figure 10.2. -/
theorem claim_10_2_unique {q : ((i : Fin 2) → SellerType i) → Fin 2 → ℝ}
    {t : Fin 2 → ((i : Fin 2) → SellerType i) → ℝ} (hq : IsSaleRule q)
    (hIC : IsBayesianIC buyerUtility sellerSpace q t)
    (hIR : IsInterimIR buyerUtility sellerSpace q t)
    (hopt : sellerRevenue (payTable figure_10_5) ≤ sellerRevenue t) :
    q = ofTable figure_10_2 := by
  have hb := sellerRevenue_bound (hIC 0 (2 : Fin 3) (1 : Fin 3)) hIR
  rw [claim_10_2_feasible.2.2.2] at hopt
  have hq' : ∀ x y, 0 ≤ q (sellerPair x y) 0 ∧ 0 ≤ q (sellerPair x y) 1 ∧
      q (sellerPair x y) 0 + q (sellerPair x y) 1 ≤ 1 := fun x y =>
    ⟨(hq _).1 0, (hq _).1 1, by simpa [Fin.sum_univ_two] using (hq (sellerPair x y)).2⟩
  obtain ⟨a1, a2, a3⟩ := hq' 0 0
  obtain ⟨b1, b2, b3⟩ := hq' 0 1
  obtain ⟨c1, c2, c3⟩ := hq' 1 0
  obtain ⟨d1, d2, d3⟩ := hq' 1 1
  obtain ⟨e1, e2, e3⟩ := hq' 2 0
  obtain ⟨f1, f2, f3⟩ := hq' 2 1
  have key : ∀ x y i, q (sellerPair x y) i = figure_10_2 x y i := by
    intro x y i
    fin_cases x <;> fin_cases y <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, figure_10_2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> linarith
  funext τ i
  rw [← sellerPair_self τ]
  exact key _ _ i

/-- **The example is an instance of Proposition 10.6** (Börgers, pp. 167-169, 183-184): with the
payments of Figure 10.3 no type gains by imitating a type with the same belief, but the mechanism is
not Bayesian incentive-compatible. -/
theorem claim_10_2_proposition_10_6 : sellerSpace.BeliefsConvexlyIndependent ∧
    IsPayoffTypeIC buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_3) ∧
    ¬ IsBayesianIC buyerUtility sellerSpace (ofTable figure_10_2) (payTable figure_10_3) := by
  obtain ⟨h1, h2, -⟩ := claim_10_2_figure_3
  refine ⟨claim_10_2_cremer_mclean.2.2.2, fun i => ?_, fun h => ?_⟩
  · match i with
    | 0 => exact fun x x' hb => (h1 x x').2 fun h =>
        h.1 (((claim_10_2_beliefs.1 x x').1 hb).2 h.2)
    | 1 => exact fun y y' _ => h2 y y'
  · exact (h1 1 0).1 (h 0 (1 : Fin 3) (0 : Fin 3)) ⟨by decide, rfl⟩

/-! ## Proposition 10.1 in the example -/

/-- **The example after Proposition 10.1** (Börgers, p. 175). Given a pair of belief types, the
payoff type of buyer 2 is certain. If the belief type of buyer 1 is that of the first row of Figure
10.1, his payoff type is certain too; if it is that of the other two rows, he has the value 4 or the
value 5 with probability 1/2 each. -/
theorem claim_10_3_example (x : Fin 3) (y : Fin 2) :
    condProb sellerPrior (sellerSpace.payoffEventAt 1 (secondValue y))
      (sellerSpace.beliefEvent fun i => sellerSpace.belief i (sellerPair x y i)) = 1 ∧
    (x = 0 → condProb sellerPrior (sellerSpace.payoffEventAt 0 1)
      (sellerSpace.beliefEvent fun i => sellerSpace.belief i (sellerPair x y i)) = 1) ∧
    (x ≠ 0 → condProb sellerPrior (sellerSpace.payoffEventAt 0 4)
        (sellerSpace.beliefEvent fun i => sellerSpace.belief i (sellerPair x y i)) = 1 / 2 ∧
      condProb sellerPrior (sellerSpace.payoffEventAt 0 5)
        (sellerSpace.beliefEvent fun i => sellerSpace.belief i (sellerPair x y i)) = 1 / 2) := by
  classical
  have hmem : ∀ x' y', sellerPair x' y' ∈ (sellerSpace.beliefEvent fun i =>
      sellerSpace.belief i (sellerPair x y i)) ↔ ((x' = 0 ↔ x = 0) ∧ y' = y) := by
    intro x' y'
    unfold TypeSpace.beliefEvent
    rw [Set.mem_ofPred_eq, Fin.forall_fin_two]
    exact and_congr (claim_10_2_beliefs.1 x' x) (claim_10_2_beliefs.2 y' y)
  have h0 : ∀ v x' y', sellerPair x' y' ∈ sellerSpace.payoffEventAt 0 v ↔ firstValue x' = v :=
    fun _ _ _ => Iff.rfl
  have h1 : ∀ v x' y', sellerPair x' y' ∈ sellerSpace.payoffEventAt 1 v ↔ secondValue y' = v :=
    fun _ _ _ => Iff.rfl
  unfold condProb prob
  simp only [expect_sellerPrior, Set.indicator_apply, Set.mem_inter_iff, hmem, h0, h1]
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_succ, figure_10_1, firstValue, secondValue]

end Borgers.RobustDesign
