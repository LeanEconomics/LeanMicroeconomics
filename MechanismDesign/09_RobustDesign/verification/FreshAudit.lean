import BorgersDominantDesign.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import BorgersVotingInterdependence.ExPostIncentives
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import MWGSimultaneousMoveGames.Existence
import Mathlib.Order.Zorn
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Positivity
import BorgersVotingInterdependence.ExPostWithoutMoney
import BorgersRobertsHylland.HyllandMechanism
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries with finite support

Tools for Börgers, *An Introduction to the Theory of Mechanism Design*, Chapter 10 (pp. 164-203).

The book writes `Δ(X)` for the set of probability measures on `X` and leaves out all measurability
questions (pp. 170, 179). Here `Δ(X)` is the set `Lottery X` of the probability distributions on `X`
with finite support, which is Mathlib's `Convexity.StdSimplex ℝ X`. Expected values of arbitrary
real functions are then finite sums (`expect`), so no result of the chapter needs a σ-algebra, an
integrability condition or bounded utility. Nothing is lost for finite type spaces and for the space
of finite types (Definition 10.6), on which the chapter relies: all beliefs of finite types have
finite support.

* `dirac x`, `Lottery.map`, `bind`, `prob`: point masses, images, compound lotteries, probabilities.
* `independent m`: the joint distribution of independent choices from the lotteries `m i`.
* `combine i x η`: the vector with coordinate `x` for agent `i` and `η` for the others.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {X Y Z : Type*}

/-- `Δ(X)` (Börgers, p. 170): the probability distributions with finite support on `X`. The
probability of the point `x` is `μ.weights x`. -/
abbrev Lottery (X : Type*) := Convexity.StdSimplex ℝ X

/-- The lottery which gives `x` for sure. -/
noncomputable abbrev dirac (x : X) : Lottery X := Convexity.StdSimplex.single x

/-- The expected value of `f` under the lottery `μ`. -/
noncomputable def expect (μ : Lottery X) (f : X → ℝ) : ℝ := μ.weights.sum fun x w => w * f x

/-- The compound lottery: first draw `x` from `μ`, then draw from `k x`. -/
noncomputable def bind (μ : Lottery X) (k : X → Lottery Y) : Lottery Y := (μ.map k).join

/-- The probability of the event `E` under `μ`. -/
noncomputable def prob (μ : Lottery X) (E : Set X) : ℝ := expect μ (E.indicator fun _ => 1)

/-! ## Expected values -/

/-- The expected value as a sum over the support. -/
theorem expect_eq_support (μ : Lottery X) (f : X → ℝ) :
    expect μ f = ∑ x ∈ μ.weights.support, μ.weights x * f x := rfl

/-- The expected value as a sum over a finite set `X`. -/
theorem expect_eq_sum [Fintype X] (μ : Lottery X) (f : X → ℝ) :
    expect μ f = ∑ x, μ.weights x * f x :=
  Finsupp.sum_fintype _ _ fun _ => zero_mul _

/-- The expected value as a sum over any finite set which contains the support. -/
theorem expect_eq_sum_of_subset (μ : Lottery X) (f : X → ℝ) {K : Finset X}
    (hK : μ.weights.support ⊆ K) : expect μ f = ∑ x ∈ K, μ.weights x * f x :=
  Finsupp.sum_of_support_subset _ hK _ fun _ _ => zero_mul _

theorem weights_pos_iff {μ : Lottery X} {x : X} : 0 < μ.weights x ↔ x ∈ μ.weights.support := by
  rw [Finsupp.mem_support_iff]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (Convexity.StdSimplex.weights_nonneg x) h.symm⟩

/-- Functions which agree on the support have the same expected value. -/
theorem expect_congr {μ : Lottery X} {f g : X → ℝ} (h : ∀ x ∈ μ.weights.support, f x = g x) :
    expect μ f = expect μ g :=
  Finset.sum_congr rfl fun x hx => by simp only [h x hx]

theorem expect_mono {μ : Lottery X} {f g : X → ℝ} (h : ∀ x ∈ μ.weights.support, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (h x hx) (Convexity.StdSimplex.weights_nonneg x)

@[simp]
theorem expect_const (μ : Lottery X) (c : ℝ) : expect μ (fun _ => c) = c := by
  have h : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
  rw [expect_eq_support, ← Finset.sum_mul, h, one_mul]

theorem expect_add (μ : Lottery X) (f g : X → ℝ) :
    expect μ (fun x => f x + g x) = expect μ f + expect μ g := by
  simp only [expect_eq_support, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : Lottery X) (f g : X → ℝ) :
    expect μ (fun x => f x - g x) = expect μ f - expect μ g := by
  simp only [expect_eq_support, mul_sub, Finset.sum_sub_distrib]

theorem expect_neg (μ : Lottery X) (f : X → ℝ) : expect μ (fun x => -f x) = -expect μ f := by
  simp only [expect_eq_support, mul_neg, Finset.sum_neg_distrib]

theorem expect_const_mul (μ : Lottery X) (c : ℝ) (f : X → ℝ) :
    expect μ (fun x => c * f x) = c * expect μ f := by
  simp only [expect_eq_support, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sum {K : Type*} (s : Finset K) (μ : Lottery X) (f : K → X → ℝ) :
    expect μ (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, expect μ (f k) := by
  simp only [expect_eq_support, Finset.mul_sum]
  exact Finset.sum_comm

/-- The order of two expectations can be exchanged. -/
theorem expect_comm (μ : Lottery X) (ν : Lottery Y) (f : X → Y → ℝ) :
    expect μ (fun x => expect ν (f x)) = expect ν (fun y => expect μ fun x => f x y) := by
  simp only [expect_eq_support, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem expect_dirac (x : X) (f : X → ℝ) : expect (dirac x) f = f x := by
  simp [expect]

/-- The expected value is strictly monotone if the functions differ somewhere on the support. -/
theorem expect_lt {μ : Lottery X} {f g : X → ℝ} (h : ∀ x ∈ μ.weights.support, f x ≤ g x)
    {x : X} (hx : x ∈ μ.weights.support) (hlt : f x < g x) : expect μ f < expect μ g :=
  Finset.sum_lt_sum
    (fun y hy => mul_le_mul_of_nonneg_left (h y hy) (Convexity.StdSimplex.weights_nonneg y))
    ⟨x, hx, mul_lt_mul_of_pos_left hlt (weights_pos_iff.2 hx)⟩

/-- Some point of the support is at least as good as the average. -/
theorem exists_expect_le (μ : Lottery X) (f : X → ℝ) :
    ∃ x ∈ μ.weights.support, expect μ f ≤ f x := by
  by_contra! h
  obtain ⟨x, hx⟩ := μ.support_weights_nonempty
  have h1 := expect_lt (g := fun _ => expect μ f) (fun y hy => (h y hy).le) hx (h x hx)
  rw [expect_const] at h1
  exact lt_irrefl _ h1

theorem expect_map (μ : Lottery X) (g : X → Y) (f : Y → ℝ) :
    expect (μ.map g) f = expect μ fun x => f (g x) := by
  unfold expect
  rw [Convexity.StdSimplex.weights_map]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem expect_join (μ : Lottery (Lottery X)) (f : X → ℝ) :
    expect μ.join f = expect μ fun ν => expect ν f := by
  unfold expect
  rw [Convexity.StdSimplex.weights_join,
    Finsupp.sum_sum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  refine Finset.sum_congr rfl fun ν _ => ?_
  dsimp only
  rw [Finsupp.sum_smul_index fun _ => zero_mul _, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The expected value under a compound lottery. -/
@[simp]
theorem expect_bind (μ : Lottery X) (k : X → Lottery Y) (f : Y → ℝ) :
    expect (bind μ k) f = expect μ fun x => expect (k x) f := by
  rw [bind, expect_join, expect_map]

/-- The probability of a point as an expected value. -/
theorem expect_single [DecidableEq X] (μ : Lottery X) (x : X) :
    expect μ (fun y => if y = x then 1 else 0) = μ.weights x := by
  rw [expect_eq_support]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq,
    ite_not, ite_eq_right_iff]
  exact fun h => h.symm

/-- Two lotteries with the same expected values are equal. -/
theorem lottery_ext_expect {μ ν : Lottery X} (h : ∀ f, expect μ f = expect ν f) : μ = ν := by
  classical
  refine Convexity.StdSimplex.ext (Finsupp.ext fun x => ?_)
  rw [← expect_single μ x, ← expect_single ν x, h]

theorem bind_dirac (μ : Lottery X) : bind μ dirac = μ :=
  lottery_ext_expect fun f => by simp

@[simp]
theorem dirac_bind (x : X) (k : X → Lottery Y) : bind (dirac x) k = k x :=
  lottery_ext_expect fun f => by simp

/-! ## Probabilities of events -/

theorem prob_nonneg (μ : Lottery X) (E : Set X) : 0 ≤ prob μ E := by
  have h := expect_mono (μ := μ) (f := fun _ => 0) (g := E.indicator fun _ => 1)
    fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  rwa [expect_const] at h

theorem prob_le_one (μ : Lottery X) (E : Set X) : prob μ E ≤ 1 := by
  have h := expect_mono (μ := μ) (f := E.indicator fun _ => 1) (g := fun _ => 1)
    fun x _ => Set.indicator_le_self' (fun _ _ => zero_le_one) x
  rwa [expect_const] at h

/-- An event has probability one exactly if it contains the support. -/
theorem prob_eq_one_iff {μ : Lottery X} {E : Set X} :
    prob μ E = 1 ↔ ∀ x ∈ μ.weights.support, x ∈ E := by
  constructor
  · intro h x hx
    by_contra hE
    have h1 := expect_lt (μ := μ) (f := E.indicator fun _ => 1) (g := fun _ => 1)
      (fun y _ => Set.indicator_le_self' (fun _ _ => zero_le_one) y) hx (by simp [hE])
    rw [expect_const] at h1
    exact h1.ne h
  · intro h
    unfold prob
    rw [expect_congr (g := fun _ => 1) fun x hx => by simp [h x hx], expect_const]

/-- An event has positive probability exactly if it meets the support. -/
theorem prob_pos_iff {μ : Lottery X} {E : Set X} :
    0 < prob μ E ↔ ∃ x ∈ μ.weights.support, x ∈ E := by
  constructor
  · intro h
    by_contra! hE
    unfold prob at h
    rw [expect_congr (g := fun _ => 0) fun x hx => by simp [hE x hx], expect_const] at h
    exact lt_irrefl _ h
  · rintro ⟨x, hx, hE⟩
    have h1 := expect_lt (μ := μ) (f := fun _ => 0) (g := E.indicator fun _ => 1)
      (fun y _ => Set.indicator_nonneg (fun _ _ => zero_le_one) y) hx (by simp [hE])
    rwa [expect_const] at h1

theorem mem_support_dirac {x y : X} : y ∈ (dirac x).weights.support ↔ y = x := by
  classical
  simp [eq_comm]

/-- A lottery which is concentrated on one point is the point mass. -/
theorem eq_dirac_of_support {μ : Lottery X} {x : X} (h : ∀ y ∈ μ.weights.support, y = x) :
    μ = dirac x :=
  lottery_ext_expect fun f => by
    rw [expect_congr (g := fun _ => f x) fun y hy => by rw [h y hy], expect_const, expect_dirac]

theorem mem_support_bind {μ : Lottery X} {k : X → Lottery Y} {y : Y} :
    y ∈ (bind μ k).weights.support ↔ ∃ x ∈ μ.weights.support, y ∈ (k x).weights.support := by
  classical
  have hp : ∀ {W : Type _} (ν : Lottery W) (w : W), w ∈ ν.weights.support ↔ 0 < prob ν {w} := by
    intro W ν w
    rw [prob_pos_iff]
    exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨v, h, hv⟩ => hv ▸ h⟩
  have h1 : prob (bind μ k) {y} = expect μ fun x => prob (k x) {y} := expect_bind _ _ _
  rw [hp, h1]
  constructor
  · intro h
    by_contra! hc
    rw [expect_congr (g := fun _ => 0) fun x hx => ?_, expect_const] at h
    · exact lt_irrefl _ h
    · exact le_antisymm (not_lt.1 fun h' => hc x hx ((hp _ _).2 h')) (prob_nonneg _ _)
  · rintro ⟨x, hx, hy⟩
    have h2 := expect_lt (μ := μ) (f := fun _ => 0) (g := fun x => prob (k x) {y})
      (fun _ _ => prob_nonneg _ _) hx ((hp _ _).1 hy)
    rwa [expect_const] at h2

theorem mem_support_map {μ : Lottery X} {g : X → Y} {y : Y} :
    y ∈ (μ.map g).weights.support ↔ ∃ x ∈ μ.weights.support, g x = y := by
  have h : μ.map g = bind μ fun x => dirac (g x) :=
    lottery_ext_expect fun f => by rw [expect_map, expect_bind]; simp
  rw [h, mem_support_bind]
  exact exists_congr fun x => and_congr_right fun _ => mem_support_dirac.trans eq_comm

/-- A lottery on a finite set from a vector of probabilities. -/
noncomputable def lotteryOf [Fintype X] (w : X → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    Lottery X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg x := h0 x
  total := by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact h1

@[simp]
theorem lotteryOf_weights [Fintype X] (w : X → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (x : X) :
    (lotteryOf w h0 h1).weights x = w x := rfl

theorem expect_lotteryOf [Fintype X] (w : X → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (f : X → ℝ) : expect (lotteryOf w h0 h1) f = ∑ x, w x * f x := expect_eq_sum _ _

/-! ## Vectors with a distinguished coordinate -/

variable {ι : Type*} [DecidableEq ι] {T : ι → Type*}

/-- The vector `(x, η)` with coordinate `x` for agent `i` and `η` for the other agents. -/
def combine (i : ι) (x : T i) (η : Others T i) : (j : ι) → T j := (Equiv.piSplitAt i T).symm (x, η)

@[simp]
theorem combine_same (i : ι) (x : T i) (η : Others T i) : combine i x η i = x := by
  simp [combine]

theorem combine_ne (i : ι) (x : T i) (η : Others T i) {j : ι} (h : j ≠ i) :
    combine i x η j = η ⟨j, h⟩ := by
  simp [combine, h]

@[simp]
theorem others_combine (i : ι) (x : T i) (η : Others T i) : others i (combine i x η) = η :=
  funext fun j => combine_ne i x η j.2

@[simp]
theorem combine_others (i : ι) (x : T i) (τ : (j : ι) → T j) :
    combine i x (others i τ) = Function.update τ i x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [combine_ne _ _ _ h, Function.update_of_ne h, others_apply]

@[simp]
theorem update_combine (i : ι) (x y : T i) (η : Others T i) :
    Function.update (combine i x η) i y = combine i y η := by
  rw [← combine_others, others_combine]

/-- Every vector is `(τᵢ, τ₋ᵢ)`. -/
theorem combine_self (i : ι) (τ : (j : ι) → T j) : combine i (τ i) (others i τ) = τ := by
  rw [combine_others, Function.update_eq_self]

/-- Applying a function to every coordinate commutes with `combine`. -/
theorem map_combine {S : ι → Type*} (f : (j : ι) → T j → S j) (i : ι) (x : T i)
    (η : Others T i) :
    (fun j => f j (combine i x η j)) = combine i (f i x) fun j => f j (η j) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [combine_ne _ _ _ h, combine_ne _ _ _ h]

/-! ## Independent choices -/

variable {S : ι → Type*}

/-- The joint distribution of independent draws from the lotteries `m i`: the probability of the
vector `s` is the product of the probabilities of its coordinates. -/
noncomputable def independent [Fintype ι] (m : (i : ι) → Lottery (S i)) :
    Lottery ((i : ι) → S i) where
  weights := Finsupp.onFinset (Fintype.piFinset fun i => (m i).weights.support)
    (fun s => ∏ i, (m i).weights (s i)) fun s hs => Fintype.mem_piFinset.2 fun i =>
      Finsupp.mem_support_iff.2 (Finset.prod_ne_zero_iff.1 hs i (Finset.mem_univ i))
  nonneg s := Finset.prod_nonneg fun i _ => Convexity.StdSimplex.weights_nonneg _
  total := by
    rw [Finsupp.onFinset_sum _ fun _ => rfl,
      ← Finset.prod_univ_sum (fun i => (m i).weights.support) fun i x => (m i).weights x]
    exact Finset.prod_eq_one fun i _ => (m i).total

@[simp]
theorem independent_weights [Fintype ι] (m : (i : ι) → Lottery (S i)) (s : (i : ι) → S i) :
    (independent m).weights s = ∏ i, (m i).weights (s i) := rfl

theorem expect_independent [Fintype ι] (m : (i : ι) → Lottery (S i)) (f : ((i : ι) → S i) → ℝ) :
    expect (independent m) f =
      ∑ s ∈ Fintype.piFinset fun i => (m i).weights.support, (∏ i, (m i).weights (s i)) * f s := by
  refine expect_eq_sum_of_subset _ _ fun s hs => Fintype.mem_piFinset.2 fun i => ?_
  rw [Finsupp.mem_support_iff, independent_weights] at hs
  exact Finsupp.mem_support_iff.2 (Finset.prod_ne_zero_iff.1 hs i (Finset.mem_univ i))

theorem mem_support_independent [Fintype ι] {m : (i : ι) → Lottery (S i)} {s : (i : ι) → S i} :
    s ∈ (independent m).weights.support ↔ ∀ i, s i ∈ (m i).weights.support := by
  simp only [Finsupp.mem_support_iff, independent_weights, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

/-- Independent draws can be made in two steps: first the coordinate `i`, then the others. -/
theorem expect_independent_combine [Fintype ι] (i : ι) (ν : Lottery (S i))
    (m : Others (fun j => Lottery (S j)) i) (f : ((i : ι) → S i) → ℝ) :
    expect (independent (combine i ν m)) f =
      expect ν fun x => expect (independent m) fun η => f (combine i x η) := by
  rw [expect_independent]
  simp only [expect_independent, expect_eq_support ν, Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => combine i p.1 p.2) (fun s => (s i, others i s)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, η⟩ h
    rw [Finset.mem_product, Fintype.mem_piFinset] at h
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using h.1
    · rw [combine_ne _ _ _ hj, combine_ne _ _ _ hj]; exact h.2 ⟨j, hj⟩
  · intro s h
    rw [Fintype.mem_piFinset] at h
    rw [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨by simpa using h i, fun j => ?_⟩
    have := h j
    rwa [combine_ne _ _ _ j.2] at this
  · rintro ⟨x, η⟩ _
    simp
  · intro s _
    exact combine_self i s
  · rintro ⟨x, η⟩ _
    dsimp only
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, combine_same, combine_same, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j _ => by rw [combine_ne _ _ _ j.2, combine_ne _ _ _ j.2]

/-- Independent draws from point masses. -/
@[simp]
theorem independent_dirac [Fintype ι] (s : (i : ι) → S i) :
    independent (fun i => dirac (s i)) = dirac s :=
  eq_dirac_of_support fun _ hs' =>
    funext fun i => mem_support_dirac.1 (mem_support_independent.1 hs' i)

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Type spaces, mechanisms and Bayesian equilibria

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 10.3-10.6 (pp. 169-181):
the definitions used in all of Chapter 10.

Agents `ι` (finitely many), payoff types `Θ i`, utilities `u i a θ` which may depend on the payoff
types of all agents. A type space `𝒯 : TypeSpace Θ T` (Definition 10.2) has the sets of types `T i`,
the maps `𝒯.payoffType i : T i → Θ i` (the book's `θ̂ᵢ`) and
`𝒯.belief i : T i → Lottery (Others T i)` (the book's `β̂ᵢ`), where `Others T i` is `T₋ᵢ`.

**Level of generality.** Beliefs and mixed strategies are lotteries with finite support (see
`Lotteries`); the sets of types, strategies and alternatives are arbitrary, also uncountable, and
utilities need not be bounded or measurable. The book leaves its measure theory open (pp. 170, 179).

**The universal type space** (Definition 10.5) is not constructed. Each result assumes the property
of the type space which its proof uses:

* `EveryPayoffType`: every payoff type occurs;
* `LargeVarietyOfCertainties` (Definition 10.7);
* `PayoffTypesFree`: every belief that occurs is held together with every payoff type;
* `IsBeliefComplete`: every payoff type is combined with every belief (of finite support);
* `IsLocallyFinite`: every type vector lies in a finite belief-closed subset.

The space of finite types (Definition 10.6) is constructed in the module `FiniteTypes`, for any
nonempty sets of payoff types, and has all five. The universal type space has the first three, the
fourth for all beliefs (not only those of finite support), and not the last.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*}

/-! ## Type spaces -/

/-- **Definition 10.2** (Börgers, p. 172). A type space with payoff types `Θ i`: nonempty sets `T i`
of types, a payoff type for each type, and for each type of `i` a belief about the types of the
other agents. -/
structure TypeSpace (Θ T : ι → Type*) where
  /-- Every agent has a type. -/
  nonempty : ∀ i, Nonempty (T i)
  /-- The payoff type `θ̂ᵢ(τᵢ)`. -/
  payoffType : (i : ι) → T i → Θ i
  /-- The belief type `β̂ᵢ(τᵢ)`. -/
  belief : (i : ι) → T i → Lottery (Others T i)

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T)

/-- The vector `θ̂(τ)` of the payoff types of all agents. -/
def payoffTypes (τ : (i : ι) → T i) : (i : ι) → Θ i := fun i => 𝒯.payoffType i (τ i)

/-- The payoff types `θ̂₋ᵢ(τ₋ᵢ)` of the agents other than `i`. -/
def payoffTypesOthers (i : ι) (η : Others T i) : Others Θ i := fun j => 𝒯.payoffType j (η j)

@[simp]
theorem payoffTypes_apply (τ : (i : ι) → T i) (i : ι) :
    𝒯.payoffTypes τ i = 𝒯.payoffType i (τ i) := rfl

@[simp]
theorem payoffTypes_combine [DecidableEq ι] (i : ι) (x : T i) (η : Others T i) :
    𝒯.payoffTypes (combine i x η) = combine i (𝒯.payoffType i x) (𝒯.payoffTypesOthers i η) :=
  map_combine (fun j => 𝒯.payoffType j) i x η

theorem payoffTypes_update [DecidableEq ι] (τ : (i : ι) → T i) (i : ι) (x : T i) :
    𝒯.payoffTypes (Function.update τ i x) =
      Function.update (𝒯.payoffTypes τ) i (𝒯.payoffType i x) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-! ### Belief-closed subsets -/

/-- **Definition 10.3** (Börgers, p. 173). The sets `C i ⊆ T i` form a belief-closed subset: every
type in `C i` attaches probability one to the event that the types of the others are in `C`. -/
def IsBeliefClosed (C : (i : ι) → Set (T i)) : Prop :=
  ∀ i, ∀ x ∈ C i, prob (𝒯.belief i x) {η | ∀ j : {j // j ≠ i}, η j ∈ C j} = 1

/-- Belief-closed subsets in terms of the supports of the beliefs. -/
theorem isBeliefClosed_iff {C : (i : ι) → Set (T i)} :
    𝒯.IsBeliefClosed C ↔
      ∀ i, ∀ x ∈ C i, ∀ η ∈ (𝒯.belief i x).weights.support,
        ∀ j : {j // j ≠ i}, η j ∈ C j :=
  forall_congr' fun _ => forall₂_congr fun _ _ => prob_eq_one_iff

/-! ### Common priors -/

/-- The probability of the type `x` of agent `i` under the distribution `μ` of type vectors. -/
noncomputable def marginal (μ : Lottery ((i : ι) → T i)) (i : ι) (x : T i) : ℝ :=
  prob μ {τ | τ i = x}

/-- **Definition 10.4** (Börgers, p. 173). The distribution `μ` of type vectors is a common prior:
every type `x` of every agent `i` has positive probability, and his belief is the conditional
distribution of `τ₋ᵢ` given `τᵢ = x`. -/
def IsCommonPrior (μ : Lottery ((i : ι) → T i)) : Prop :=
  (∀ i x, 0 < marginal μ i x) ∧
    ∀ i τ, (𝒯.belief i (τ i)).weights (others i τ) = μ.weights τ / marginal μ i (τ i)

/-- **Definition 10.4** (Börgers, p. 173): common prior type spaces. -/
def HasCommonPrior : Prop := ∃ μ, 𝒯.IsCommonPrior μ

/-! ### Large type spaces -/

/-- Every payoff type of every agent is the payoff type of some type. -/
def EveryPayoffType : Prop := ∀ i, Function.Surjective (𝒯.payoffType i)

/-- **Definition 10.7** (Börgers, p. 177). The type space has a large variety of certainties: for
every agent `i` and all payoff types `θᵢ` and `θ₋ᵢ` there is a type of `i` with payoff type `θᵢ`
who is certain that the payoff types of the others are `θ₋ᵢ`. -/
def LargeVarietyOfCertainties : Prop :=
  ∀ i (x : Θ i) (η : Others Θ i), ∃ y : T i, 𝒯.payoffType i y = x ∧
    prob (𝒯.belief i y) {ζ | 𝒯.payoffTypesOthers i ζ = η} = 1

/-- Every belief that occurs is held together with every payoff type. -/
def PayoffTypesFree : Prop :=
  ∀ i (y : T i) (x : Θ i), ∃ y' : T i, 𝒯.payoffType i y' = x ∧ 𝒯.belief i y' = 𝒯.belief i y

/-- Every payoff type is combined with every belief of finite support. In the universal type space
(Definition 10.5) every belief occurs with every payoff type. -/
def IsBeliefComplete : Prop :=
  ∀ i (x : Θ i) (β : Lottery (Others T i)), ∃ y : T i, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = β

/-- Every type vector lies in a finite belief-closed subset: the property of the space of finite
types (Definition 10.6) which the proof of Proposition 10.5 uses (Börgers, p. 181). -/
def IsLocallyFinite : Prop :=
  ∀ τ : (i : ι) → T i, ∃ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C ∧ (∀ i, (C i).Finite) ∧
    ∀ i, τ i ∈ C i

end TypeSpace

/-! ## Mechanisms -/

/-- **Definition 10.8** (Börgers, p. 177). A mechanism: nonempty strategy sets `S i` and a function
which assigns to every strategy vector a lottery over the set `A` of alternatives. A *finite*
mechanism is one with `[∀ i, Finite (S i)]`. -/
structure Mechanism (S : ι → Type*) (A : Type*) where
  /-- Every agent has a strategy. -/
  nonempty : ∀ i, Nonempty (S i)
  /-- The lottery `g(s)`. -/
  outcome : ((i : ι) → S i) → Lottery A

/-- **Definition 10.9** (Börgers, p. 177). A direct mechanism for types `T`: the strategies are the
types. -/
abbrev DirectMechanism (T : ι → Type*) (A : Type*) := Mechanism T A

/-- **Definition 10.10** (Börgers, p. 178). A reduced direct mechanism: the strategies are the
payoff types. -/
abbrev ReducedMechanism (Θ : ι → Type*) (A : Type*) := Mechanism Θ A

/-- A strategy vector `σ` (Definition 10.11): a mixed strategy for every type of every agent. -/
abbrev StrategyProfile (T S : ι → Type*) := (i : ι) → T i → Lottery (S i)

/-- The mixed strategies chosen by the types `τ`. -/
def StrategyProfile.at (σ : StrategyProfile T S) (τ : (i : ι) → T i) : (i : ι) → Lottery (S i) :=
  fun i => σ i (τ i)

/-- The mixed strategies chosen by the types `τ₋ᵢ` of the agents other than `i`. -/
def StrategyProfile.atOthers (σ : StrategyProfile T S) (i : ι) (η : Others T i) :
    Others (fun j => Lottery (S j)) i := fun j => σ j (η j)

variable [Fintype ι] [DecidableEq ι]

/-- The lottery `g(m₁, …, m_N)` over alternatives if the agents play the mixed strategies `m i`
(Börgers, p. 179). -/
noncomputable def Mechanism.mixedOutcome (M : Mechanism S A) (m : (i : ι) → Lottery (S i)) :
    Lottery A := bind (independent m) M.outcome

/-- The lottery over alternatives if the types are `τ` and the strategies are `σ`. -/
noncomputable def Mechanism.outcomeAt (M : Mechanism S A) (σ : StrategyProfile T S)
    (τ : (i : ι) → T i) : Lottery A := M.mixedOutcome (σ.at τ)

/-! ## Bayesian equilibria -/

/-- The expected utility of type `x` of agent `i` if he plays the mixed strategy `ν` and the others
play according to `σ`. -/
noncomputable def interimUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) : ℝ :=
  expect (𝒯.belief i x) fun η =>
    expect (M.mixedOutcome (combine i ν (σ.atOthers i η))) fun a =>
      u i a (𝒯.payoffTypes (combine i x η))

/-- The strategies `σ` are optimal for all types in the sets `C i`. If `C` is belief-closed this
says that the restriction of `σ` to `C` is a Bayesian equilibrium of the mechanism on `C`. -/
def IsBayesianEquilibriumOn (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (C : (i : ι) → Set (T i)) : Prop :=
  ∀ i, ∀ x ∈ C i, ∀ ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)

/-- **Definition 10.11** (Börgers, p. 178). The strategies `σ` are a Bayesian equilibrium: the
choice of every type of every agent maximises his expected utility, computed with his own belief. -/
def IsBayesianEquilibrium (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) : Prop :=
  ∀ i x ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.12** (Börgers, p. 179), the condition on the strategies: types with the same
payoff type choose the same strategy. -/
def IsBeliefIndependent (𝒯 : TypeSpace Θ T) (σ : StrategyProfile T S) : Prop :=
  ∀ i x y, 𝒯.payoffType i x = 𝒯.payoffType i y → σ i x = σ i y

/-- The expected utility of agent `i` at the type vector `τ` if he plays `ν` and the other types
play according to `σ`: his utility if he knew the types of all agents. -/
noncomputable def exPostUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) : ℝ :=
  expect (M.mixedOutcome (Function.update (σ.at τ) i ν)) fun a => u i a (𝒯.payoffTypes τ)

/-- **Definition 10.13** (Börgers, p. 180). A Bayesian equilibrium is an ex post Bayesian
equilibrium if every choice remains optimal when the agent is certain of the types of the others,
whatever they are. -/
def IsExPostEquilibrium (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) : Prop :=
  IsBayesianEquilibrium u 𝒯 M σ ∧
    ∀ i τ ν, exPostUtility u 𝒯 M σ i τ ν ≤ exPostUtility u 𝒯 M σ i τ (σ i (τ i))

/-! ### First properties -/

omit [Fintype ι] in
theorem StrategyProfile.at_combine (σ : StrategyProfile T S) (i : ι) (x : T i) (η : Others T i) :
    σ.at (combine i x η) = combine i (σ i x) (σ.atOthers i η) := map_combine σ i x η

omit [Fintype ι] in
theorem StrategyProfile.update_at (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) :
    Function.update (σ.at τ) i ν = combine i ν (σ.atOthers i (others i τ)) := by
  rw [← combine_others]; rfl

/-- Interim utility is the expected value of ex post utility. -/
theorem interimUtility_eq_expect (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν =
      expect (𝒯.belief i x) fun η => exPostUtility u 𝒯 M σ i (combine i x η) ν := by
  simp only [interimUtility, exPostUtility, StrategyProfile.update_at, others_combine]

/-- The expected value of a function of the alternative if agent `i` plays `ν`: first draw his
strategy, then the strategies of the others. -/
theorem expect_mixedOutcome_combine (M : Mechanism S A) (i : ι) (ν : Lottery (S i))
    (m : Others (fun j => Lottery (S j)) i) (f : A → ℝ) :
    expect (M.mixedOutcome (combine i ν m)) f =
      expect ν fun s => expect (M.mixedOutcome (combine i (dirac s) m)) f := by
  simp only [Mechanism.mixedOutcome, expect_bind, expect_independent_combine, expect_dirac]

/-- Expected utility is linear in the own mixed strategy. -/
theorem interimUtility_eq_pure (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν =
      expect ν fun s => interimUtility u 𝒯 M σ i x (dirac s) := by
  unfold interimUtility
  rw [← expect_comm]
  exact congrArg _ (funext fun η => expect_mixedOutcome_combine M i ν _ _)

/-- Ex post utility is linear in the own mixed strategy. -/
theorem exPostUtility_eq_pure (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S A) (σ : StrategyProfile T S) (i : ι) (τ : (i : ι) → T i)
    (ν : Lottery (S i)) :
    exPostUtility u 𝒯 M σ i τ ν = expect ν fun s => exPostUtility u 𝒯 M σ i τ (dirac s) := by
  simp only [exPostUtility, StrategyProfile.update_at]
  exact expect_mixedOutcome_combine M i ν _ _

/-- Only deviations to pure strategies have to be checked. -/
theorem isBayesianEquilibriumOn_iff_pure {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} {C : (i : ι) → Set (T i)} :
    IsBayesianEquilibriumOn u 𝒯 M σ C ↔ ∀ i, ∀ x ∈ C i, ∀ s,
      interimUtility u 𝒯 M σ i x (dirac s) ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  refine ⟨fun h i x hx s => h i x hx _, fun h i x hx ν => ?_⟩
  rw [interimUtility_eq_pure]
  exact (expect_mono fun s _ => h i x hx s).trans_eq (expect_const ν _)

theorem isBayesianEquilibriumOn_univ {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsBayesianEquilibriumOn u 𝒯 M σ (fun _ => Set.univ) ↔ IsBayesianEquilibrium u 𝒯 M σ :=
  ⟨fun h i x ν => h i x trivial ν, fun h i x _ ν => h i x ν⟩

/-- Only deviations to pure strategies have to be checked. -/
theorem isBayesianEquilibrium_iff_pure {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsBayesianEquilibrium u 𝒯 M σ ↔ ∀ i x s,
      interimUtility u 𝒯 M σ i x (dirac s) ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  rw [← isBayesianEquilibriumOn_univ, isBayesianEquilibriumOn_iff_pure]
  exact ⟨fun h i x s => h i x trivial s, fun h i x _ s => h i x s⟩

/-- Strategies which are optimal ex post, for all types of the others, are optimal at the interim
stage, for all beliefs. So the second condition of Definition 10.13 implies the first. -/
theorem isExPostEquilibrium_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} :
    IsExPostEquilibrium u 𝒯 M σ ↔
      ∀ i τ ν, exPostUtility u 𝒯 M σ i τ ν ≤ exPostUtility u 𝒯 M σ i τ (σ i (τ i)) := by
  refine ⟨fun h => h.2, fun h => ⟨fun i x ν => ?_, h⟩⟩
  rw [interimUtility_eq_expect, interimUtility_eq_expect]
  refine expect_mono fun η _ => ?_
  simpa using h i (combine i x η) ν

/-! ## Direct mechanisms with transfers

In the quasi-linear case (Börgers, pp. 183-194) an outcome is an alternative `a` with payments
`t₁, …, t_N` of the agents, and utilities are `uᵢ(a, θ) - tᵢ`. A direct mechanism on a type space is
`(q, t)` with `q : (∀ i, T i) → A` and `t : ι → (∀ i, T i) → ℝ`. -/

omit [Fintype ι] in
/-- The interim expected utility of type `x` of agent `i` who reports the type `y` in the direct
mechanism `(q, t)`, if the others are truthful. -/
noncomputable def reportUtility (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) (i : ι) (x y : T i) : ℝ :=
  expect (𝒯.belief i x) fun η =>
    u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)

omit [Fintype ι] in
/-- The interim expected payment of type `x` of agent `i` who reports `y`. -/
noncomputable def interimPayment (𝒯 : TypeSpace Θ T) (t : ι → ((i : ι) → T i) → ℝ) (i : ι)
    (x y : T i) : ℝ := expect (𝒯.belief i x) fun η => t i (combine i y η)

omit [Fintype ι] in
/-- The interim expected utility from the alternative, without the payment. -/
noncomputable def reportValue (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (i : ι) (x y : T i) : ℝ :=
  expect (𝒯.belief i x) fun η => u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η))

omit [Fintype ι] in
/-- The direct mechanism `(q, t)` is Bayesian incentive-compatible on the type space: truth-telling
is a Bayesian equilibrium (see `isBayesianIC_iff`). -/
def IsBayesianIC (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x y, reportUtility u 𝒯 q t i x y ≤ reportUtility u 𝒯 q t i x x

omit [Fintype ι] in
/-- The direct mechanism `(q, t)` is interim individually rational: every type expects at least the
utility zero of not participating. -/
def IsInterimIR (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x, 0 ≤ reportUtility u 𝒯 q t i x x

omit [Fintype ι] in
theorem reportUtility_eq (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) (i : ι) (x y : T i) :
    reportUtility u 𝒯 q t i x y = reportValue u 𝒯 q i x y - interimPayment 𝒯 t i x y :=
  expect_sub _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The quasi-linear utility of an alternative with payments. -/
def quasiLinear (u : ι → A → ((i : ι) → Θ i) → ℝ) (i : ι) (o : A × (ι → ℝ))
    (θ : (i : ι) → Θ i) : ℝ := u i o.1 θ - o.2 i

omit [Fintype ι] [DecidableEq ι] in
/-- The direct mechanism `(q, t)` as a mechanism whose outcomes are alternatives with payments. -/
noncomputable def transferMechanism (hT : ∀ i, Nonempty (T i)) (q : ((i : ι) → T i) → A)
    (t : ι → ((i : ι) → T i) → ℝ) : DirectMechanism T (A × (ι → ℝ)) where
  nonempty := hT
  outcome τ := dirac (q τ, fun i => t i τ)

omit [Fintype ι] [DecidableEq ι] in
/-- Truth-telling in a direct mechanism (Börgers, p. 179). -/
noncomputable def truthful (T : ι → Type*) : StrategyProfile T T := fun _ x => dirac x

omit [Fintype ι] [DecidableEq ι] in
/-- Truthful reports of the payoff types in a reduced direct mechanism (Börgers, p. 180). -/
noncomputable def truthfulReduced (𝒯 : TypeSpace Θ T) : StrategyProfile T Θ :=
  fun i x => dirac (𝒯.payoffType i x)

/-- The outcome of a profile of pure strategies. -/
theorem mixedOutcome_dirac (M : Mechanism S A) (s : (i : ι) → S i) :
    M.mixedOutcome (fun i => dirac (s i)) = M.outcome s := by
  rw [Mechanism.mixedOutcome, independent_dirac, dirac_bind]

/-- The outcome if the others play pure strategies and `i` plays the pure strategy `s`. -/
theorem mixedOutcome_combine_dirac (M : Mechanism S A) (i : ι) (s : S i) (η : Others S i) :
    M.mixedOutcome (combine i (dirac s) fun j => dirac (η j)) = M.outcome (combine i s η) := by
  rw [← mixedOutcome_dirac]
  exact congrArg _ (map_combine (fun _ => dirac) i s η).symm

/-- The expected utility of a report in a direct mechanism if the others are truthful. -/
theorem interimUtility_truthful (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (M : DirectMechanism T A) (i : ι) (x y : T i) :
    interimUtility u 𝒯 M (truthful T) i x (dirac y) = expect (𝒯.belief i x) fun η =>
      expect (M.outcome (combine i y η)) fun a => u i a (𝒯.payoffTypes (combine i x η)) := by
  unfold interimUtility
  exact congrArg _ (funext fun η => by rw [← mixedOutcome_combine_dirac M i y η]; rfl)

/-- Bayesian incentive compatibility of `(q, t)` says that truth-telling is a Bayesian equilibrium
(Definition 10.11) of the direct mechanism. -/
theorem isBayesianIC_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} :
    IsBayesianIC u 𝒯 q t ↔ IsBayesianEquilibrium (quasiLinear u) 𝒯
      (transferMechanism 𝒯.nonempty q t) (truthful T) := by
  rw [isBayesianEquilibrium_iff_pure]
  have h : ∀ i x y, interimUtility (quasiLinear u) 𝒯 (transferMechanism 𝒯.nonempty q t)
      (truthful T) i x (dirac y) = reportUtility u 𝒯 q t i x y := by
    intro i x y
    rw [interimUtility_truthful]
    simp only [transferMechanism, expect_dirac, quasiLinear, reportUtility]
  refine forall₃_congr fun i x y => ?_
  rw [h, show truthful T i x = dirac x from rfl, h]

/-- If every payoff type occurs, truth-telling is an ex post Bayesian equilibrium of the reduced
direct mechanism `(q, t)` exactly if `(q, t)` is ex post incentive-compatible in the sense of
Chapter 9 (p. 162). -/
theorem isExPostEquilibrium_reduced_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.EveryPayoffType) (hΘ : ∀ i, Nonempty (Θ i)) {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsExPostEquilibrium (quasiLinear u) 𝒯 (transferMechanism hΘ q t) (truthfulReduced 𝒯) ↔
      VotingInterdependence.IsExPostIC u q t := by
  have h : ∀ i τ y, exPostUtility (quasiLinear u) 𝒯 (transferMechanism hΘ q t)
      (truthfulReduced 𝒯) i τ (dirac y) = VotingInterdependence.expostPayoff u q t i
        (𝒯.payoffTypes τ) (Function.update (𝒯.payoffTypes τ) i y) := by
    intro i τ y
    have h1 : Function.update ((truthfulReduced 𝒯).at τ) i (dirac y) =
        fun j => dirac (Function.update (𝒯.payoffTypes τ) i y j) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    unfold exPostUtility
    rw [h1, mixedOutcome_dirac]
    simp only [transferMechanism, expect_dirac, quasiLinear, VotingInterdependence.expostPayoff]
  rw [isExPostEquilibrium_iff]
  constructor
  · intro H i θ y
    choose τ hτ using fun j => h𝒯 j (θ j)
    have hθ : 𝒯.payoffTypes τ = θ := funext hτ
    have h1 := H i τ (dirac y)
    rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h, h, hθ,
      Function.update_eq_self] at h1
    exact h1
  · intro H i τ ν
    rw [exPostUtility_eq_pure]
    refine (expect_mono fun y _ => ?_).trans_eq (expect_const ν _)
    rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h, h,
      Function.update_eq_self]
    exact H i _ y

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hierarchies of beliefs

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.3.1 and pp. 172-173.

* `stage Θ n` contains the sets `ℬ_{i,n+1}` of coherent hierarchies of the first `n + 1` beliefs, by
  recursion as in (10.1)-(10.4): a hierarchy with one more level is a hierarchy `h` together with a
  belief about the payoff types and the hierarchies of the others whose marginal distribution on one
  level less is the last belief in `h`.
* `Hierarchy Θ i` is the set `ℬᵢ` of infinite hierarchies (**Definition 10.1**).
* `TypeSpace.hierarchy` is the map `b̂ᵢ : Tᵢ → ℬᵢ` which gives the hierarchy of beliefs of each type
  (pp. 172-173). It is preserved by maps of type spaces which preserve payoff types and beliefs
  (`hierarchy_eq_of_morphism`).
* `lottery_eq_of_levels`: a belief about payoff types and infinite hierarchies is determined by the
  beliefs about the finite levels (the claim on p. 172 that no further beliefs have to be specified,
  for beliefs with finite support).
* `claim_10_3_common_certainty`: in a belief-closed subset it is common certainty that the types are
  in the subset (p. 173).

As in all of the chapter, beliefs have finite support. The first-order belief is about
`∏_{j ≠ i} (Θ_j × {*})` in place of `∏_{j ≠ i} Θ_j`, which makes all levels have the same form.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} {Θ : ι → Type u}

/-! ## Images of lotteries and of vectors -/

/-- Applies the functions `f j` to the entries of the agents `j ≠ i`. -/
def mapOthers {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι) (η : Others X i) :
    Others Y i := fun j => f j (η j)

@[simp]
theorem mapOthers_apply {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι) (η : Others X i)
    (j : {j // j ≠ i}) : mapOthers f i η j = f j (η j) := rfl

theorem map_congr_support {X Y : Type*} {μ : Lottery X} {f g : X → Y}
    (h : ∀ x ∈ μ.weights.support, f x = g x) : μ.map f = μ.map g :=
  lottery_ext_expect fun k => by
    rw [expect_map, expect_map]
    exact expect_congr fun x hx => by rw [h x hx]

/-- A map which is injective on the supports determines the lottery. -/
theorem lottery_eq_of_map_injOn {X Y : Type*} {μ ν : Lottery X} {f : X → Y}
    (hf : Set.InjOn f (↑μ.weights.support ∪ ↑ν.weights.support : Set X))
    (h : μ.map f = ν.map f) : μ = ν := by
  refine Convexity.StdSimplex.ext (Finsupp.mapDomain_injOn _ hf Set.subset_union_left
    Set.subset_union_right ?_)
  exact congrArg Convexity.StdSimplex.weights h

/-! ## Coherent hierarchies -/

/-- One stage of the construction (10.1)-(10.4) (Börgers, pp. 170-171): the sets `Upto i` of
coherent hierarchies up to some level `n`, the sets `Below i` of those up to level `n - 1`, the
map which leaves out the last belief, and the last belief, which is about the payoff types of the
others and their hierarchies up to level `n - 1`. -/
structure BeliefStage {ι : Type v} (Θ : ι → Type u) where
  /-- The coherent hierarchies up to this level. -/
  Upto : ι → Type (max u v)
  /-- The coherent hierarchies with one level less. -/
  Below : ι → Type (max u v)
  /-- Leaves out the last belief. -/
  restrict : (i : ι) → Upto i → Below i
  /-- The last belief. -/
  last : (i : ι) → Upto i → Lottery (Others (fun j => Θ j × Below j) i)

/-- **Display (10.1)** (Börgers, p. 170): the first-order beliefs are the distributions of the
payoff types of the others. -/
noncomputable def firstStage (Θ : ι → Type u) : BeliefStage Θ where
  Upto i := Lottery (Others (fun j => Θ j × PUnit.{max u v + 1}) i)
  Below _ := PUnit
  restrict _ _ := PUnit.unit
  last _ b := b

/-- Applies a function to the second component of the entry of every other agent. -/
def mapSecond {X Y : ι → Type*} (f : (j : ι) → X j → Y j) (i : ι)
    (h : Others (fun j => Θ j × X j) i) : Others (fun j => Θ j × Y j) i :=
  mapOthers (fun j (p : Θ j × X j) => (p.1, f j p.2)) i h

/-- **Displays (10.2)-(10.4)** (Börgers, p. 171): the next level. A hierarchy with one more level
is a hierarchy `h` with a belief about the payoff types and the hierarchies of the others; it is
coherent if the marginal distribution on one level less is the last belief in `h`. -/
noncomputable def BeliefStage.next (s : BeliefStage Θ) : BeliefStage Θ where
  Upto i := {p : s.Upto i × Lottery (Others (fun j => Θ j × s.Upto j) i) //
    p.2.map (mapSecond s.restrict i) = s.last i p.1}
  Below := s.Upto
  restrict _ p := p.1.1
  last _ p := p.1.2

/-- The sets `ℬ_{i,n+1}` of coherent hierarchies with `n + 1` levels (Börgers, p. 171). -/
noncomputable def stage (Θ : ι → Type u) : ℕ → BeliefStage Θ
  | 0 => firstStage Θ
  | n + 1 => (stage Θ n).next

/-- Leaves out the last belief of a hierarchy. -/
def truncate (n : ℕ) (i : ι) (h : (stage Θ (n + 1)).Upto i) : (stage Θ n).Upto i := h.1.1

/-- **Definition 10.1** (Börgers, p. 171). The set `ℬᵢ` of the infinite hierarchies of beliefs of
agent `i`: sequences of beliefs whose first `n` elements are a coherent hierarchy, for every `n`. -/
def Hierarchy (Θ : ι → Type u) (i : ι) : Type (max u v) :=
  {h : (n : ℕ) → (stage Θ n).Upto i // ∀ n, truncate n i (h (n + 1)) = h n}

/-- Two hierarchies which agree up to level `m` agree up to every lower level. -/
theorem Hierarchy.eq_of_le {i : ι} {h k : Hierarchy Θ i} {n m : ℕ} (hnm : n ≤ m)
    (hm : h.1 m = k.1 m) : h.1 n = k.1 n := by
  induction m, hnm using Nat.le_induction with
  | base => exact hm
  | succ m _ ih =>
    refine ih ?_
    rw [← h.2 m, ← k.2 m, hm]

/-- A belief about payoff types and infinite hierarchies of the others is determined by the induced
beliefs about payoff types and hierarchies up to level `n`, for all `n` (Börgers, pp. 171-172). -/
theorem lottery_eq_of_levels {i : ι}
    {μ ν : Lottery (Others (fun j => Θ j × Hierarchy Θ j) i)}
    (h : ∀ n, μ.map (mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i) =
      ν.map (mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i)) : μ = ν := by
  classical
  set F := μ.weights.support ∪ ν.weights.support with hF
  let p : (n : ℕ) → Others (fun j => Θ j × Hierarchy Θ j) i →
      Others (fun j => Θ j × (stage Θ n).Upto j) i :=
    fun n => mapSecond (fun _ (b : Hierarchy Θ _) => b.1 n) i
  have hmono : ∀ {n m : ℕ} (a b), n ≤ m → p m a = p m b → p n a = p n b := by
    intro n m a b hnm hab
    funext j
    have h1 := congrFun hab j
    have h2 : (a j).1 = (b j).1 := by have := congrArg Prod.fst h1; exact this
    have h3 : (a j).2.1 m = (b j).2.1 m := by have := congrArg Prod.snd h1; exact this
    exact Prod.ext h2 (Hierarchy.eq_of_le hnm h3)
  have hsep : ∀ a b, (∀ n, p n a = p n b) → a = b := by
    intro a b hab
    funext j
    have h2 : (a j).1 = (b j).1 := by
      have := congrArg Prod.fst (congrFun (hab 0) j); exact this
    have h3 : ∀ n, (a j).2.1 n = (b j).2.1 n := fun n => by
      have := congrArg Prod.snd (congrFun (hab n) j); exact this
    exact Prod.ext h2 (Subtype.ext (funext h3))
  have hsep' : ∀ a b, ∃ n, p n a = p n b → a = b := by
    intro a b
    by_contra! hc
    exact (hc 0).2 (hsep a b fun n => (hc n).1)
  choose N hN using hsep'
  set M := (F ×ˢ F).sup fun q => N q.1 q.2 with hM
  refine lottery_eq_of_map_injOn (f := p M) ?_ (h M)
  rw [← Finset.coe_union]
  intro a ha b hb hab
  exact hN a b (hmono a b (Finset.le_sup (f := fun q => N q.1 q.2)
    (Finset.mem_product.2 ⟨ha, hb⟩ : (a, b) ∈ F ×ˢ F)) hab)

/-! ## The hierarchy of a type -/

namespace TypeSpace

variable {T T' : ι → Type*}

/-- The coherent hierarchies up to level `n + 1` of all types of a type space (Börgers,
pp. 172-173), with the property that the last belief is the distribution of the payoff types and
lower-order hierarchies of the others under the belief of the type. -/
noncomputable def hierarchyUpto (𝒯 : TypeSpace Θ T) : (n : ℕ) →
    {e : (i : ι) → T i → (stage Θ n).Upto i // ∀ i x, (stage Θ n).last i (e i x) =
      (𝒯.belief i x).map (mapOthers (fun j y =>
        (𝒯.payoffType j y, (stage Θ n).restrict j (e j y))) i)}
  | 0 => ⟨fun i x => (𝒯.belief i x).map
      (mapOthers (fun j y => (𝒯.payoffType j y, PUnit.unit)) i), fun _ _ => rfl⟩
  | n + 1 => ⟨fun i x => ⟨((𝒯.hierarchyUpto n).1 i x, (𝒯.belief i x).map
        (mapOthers (fun j y => (𝒯.payoffType j y, (𝒯.hierarchyUpto n).1 j y)) i)), by
          rw [Convexity.StdSimplex.map_map]
          exact ((𝒯.hierarchyUpto n).2 i x).symm⟩, fun _ _ => rfl⟩

/-- The map `b̂ᵢ : Tᵢ → ℬᵢ` (Börgers, p. 173): the infinite hierarchy of beliefs of a type. -/
noncomputable def hierarchy (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) : Hierarchy Θ i :=
  ⟨fun n => (𝒯.hierarchyUpto n).1 i x, fun _ => rfl⟩

/-- The first-order belief of a type is the distribution of the payoff types of the others under his
belief (Börgers, pp. 172-173). -/
theorem claim_10_3_first_order (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    ((stage Θ 0).last i ((𝒯.hierarchy i x).1 0)).map (fun h j => (h j).1) =
      (𝒯.belief i x).map (𝒯.payoffTypesOthers i) :=
  Convexity.StdSimplex.map_map _ _ _

/-- The belief of order `n + 2` of a type is the distribution of the payoff types and of the
hierarchies up to order `n + 1` of the others under his belief (Börgers, p. 173). -/
theorem claim_10_3_higher_order (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (n : ℕ) :
    (stage Θ (n + 1)).last i ((𝒯.hierarchy i x).1 (n + 1)) =
      (𝒯.belief i x).map
        (mapOthers (fun j y => (𝒯.payoffType j y, (𝒯.hierarchy j y).1 n)) i) := rfl

/-- A map between type spaces which preserves payoff types and beliefs on a belief-closed subset
preserves the hierarchies of beliefs of the types in this subset. -/
theorem hierarchy_eq_of_morphism {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'}
    {D : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D) (f : (i : ι) → T i → T' i)
    (hp : ∀ i, ∀ x ∈ D i, 𝒯'.payoffType i (f i x) = 𝒯.payoffType i x)
    (hb : ∀ i, ∀ x ∈ D i, 𝒯'.belief i (f i x) = (𝒯.belief i x).map (mapOthers f i))
    {i : ι} {x : T i} (hx : x ∈ D i) : 𝒯'.hierarchy i (f i x) = 𝒯.hierarchy i x := by
  rw [isBeliefClosed_iff] at hD
  have h : ∀ n, ∀ i, ∀ x ∈ D i, (𝒯'.hierarchyUpto n).1 i (f i x) = (𝒯.hierarchyUpto n).1 i x := by
    intro n
    induction n with
    | zero =>
      intro i x hx
      change (𝒯'.belief i (f i x)).map _ = (𝒯.belief i x).map _
      rw [hb i x hx, Convexity.StdSimplex.map_map]
      exact map_congr_support fun η hη => funext fun j => by
        simp only [mapOthers_apply]
        rw [hp _ _ (hD i x hx η hη j)]
    | succ n ih =>
      intro i x hx
      refine Subtype.ext (Prod.ext (ih i x hx) ?_)
      change (𝒯'.belief i (f i x)).map _ = (𝒯.belief i x).map _
      rw [hb i x hx, Convexity.StdSimplex.map_map]
      exact map_congr_support fun η hη => funext fun j => by
        simp only [mapOthers_apply]
        rw [hp _ _ (hD i x hx η hη j), ih _ _ (hD i x hx η hη j)]
  exact Subtype.ext (funext fun n => h n i x hx)

/-- The belief of a type about the payoff types and the infinite hierarchies of the others. -/
noncomputable def typeBelief (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    Lottery (Others (fun j => Θ j × Hierarchy Θ j) i) :=
  (𝒯.belief i x).map (mapOthers (fun j y => (𝒯.payoffType j y, 𝒯.hierarchy j y)) i)

/-- The hierarchy of beliefs of a type determines his belief about the payoff types and the infinite
hierarchies of the others (Börgers, p. 172): no further beliefs need to be specified. -/
theorem claim_10_3_hierarchy_determines {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'} {i : ι} {x : T i}
    {x' : T' i} (h : 𝒯.hierarchy i x = 𝒯'.hierarchy i x') :
    𝒯.typeBelief i x = 𝒯'.typeBelief i x' := by
  refine lottery_eq_of_levels fun n => ?_
  unfold typeBelief
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  have h1 : (stage Θ (n + 1)).last i ((𝒯.hierarchy i x).1 (n + 1)) =
    (stage Θ (n + 1)).last i ((𝒯'.hierarchy i x').1 (n + 1)) := by rw [h]
  exact h1

/-! ## Belief-closed subsets and common certainty -/

/-- The event that every agent is certain of the event `E`. -/
def Certain [DecidableEq ι] (𝒯 : TypeSpace Θ T) (E : Set ((i : ι) → T i)) :
    Set ((i : ι) → T i) :=
  {τ | ∀ i, prob (𝒯.belief i (τ i)) {η | combine i (τ i) η ∈ E} = 1}

/-- If the types are in a belief-closed subset, then everyone is certain that all types are in this
subset, everyone is certain that everyone is certain of this, and so on (Börgers, p. 173). -/
theorem claim_10_3_common_certainty [DecidableEq ι] {𝒯 : TypeSpace Θ T}
    {C : (i : ι) → Set (T i)} (hC : 𝒯.IsBeliefClosed C) (n : ℕ) :
    {τ | ∀ i, τ i ∈ C i} ⊆ 𝒯.Certain^[n] {τ | ∀ i, τ i ∈ C i} := by
  rw [isBeliefClosed_iff] at hC
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    intro τ hτ
    rw [Function.iterate_succ_apply']
    refine fun i => prob_eq_one_iff.2 fun η hη => ih fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hτ j
    · rw [combine_ne _ _ _ hj]
      exact hC i _ (hτ i) η hη ⟨j, hj⟩

/-- Conversely, a set of type vectors of the form `∏ᵢ Cᵢ` with nonempty factors on which everyone is
certain of the set is belief-closed. -/
theorem isBeliefClosed_of_certain [DecidableEq ι] {𝒯 : TypeSpace Θ T} {C : (i : ι) → Set (T i)}
    (hne : ∀ i, (C i).Nonempty) (h : {τ | ∀ i, τ i ∈ C i} ⊆ 𝒯.Certain {τ | ∀ i, τ i ∈ C i}) :
    𝒯.IsBeliefClosed C := by
  rw [isBeliefClosed_iff]
  intro i x hx η hη j
  choose τ hτ using hne
  have h1 : Function.update τ i x ∈ {τ | ∀ i, τ i ∈ C i} := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa using hx
    · rw [Function.update_of_ne hk]; exact hτ k
  have h2 := h h1 i
  rw [Function.update_self] at h2
  have h3 := prob_eq_one_iff.1 h2 η hη j
  rwa [combine_ne _ _ _ j.2] at h3

end TypeSpace

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The space of finite types

Börgers, *An Introduction to the Theory of Mechanism Design*, Definition 10.6 (pp. 176-177).

A payoff type with a hierarchy of beliefs is a *finite type* if it is the payoff type and the
hierarchy of a type in a finite type space (`IsFiniteType`). For all nonempty sets of payoff types,
`finiteTypes` is the type space `𝒯⁺` of all finite types: the belief of a finite type is the image
of the belief of any type which realises it, and this does not depend on the realisation
(`finiteTypes_belief`). The hierarchy of beliefs of the type `(θᵢ, bᵢ)` is `bᵢ`
(`finiteTypes_hierarchy`), as Definition 10.6 and the definition of the universal type space ask.

The space of finite types has all the properties which the chapter uses:
every type vector lies in a finite belief-closed subset (`finiteTypes_isLocallyFinite`, p. 181), and
every belief of finite support is held together with every payoff type
(`finiteTypes_isBeliefComplete`), hence it has a large variety of certainties
(`finiteTypes_largeVariety`, p. 177). It contains an image of every finite type space
(`toFiniteType`).

**Departure.** The book defines `𝒯⁺` as a subset of the universal type space, which is not available
here. The definition by hierarchies gives the same types, since the hierarchies of finite types have
finite support at every level.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} {Θ : ι → Type u}

/-! ## Consequences of belief completeness -/

namespace TypeSpace

variable {T : ι → Type*} {𝒯 : TypeSpace Θ T}

/-- There is a belief about the types of the others. -/
theorem nonempty_lottery (𝒯 : TypeSpace Θ T) (i : ι) : Nonempty (Lottery (Others T i)) :=
  ⟨dirac fun j => (𝒯.nonempty j).some⟩

theorem IsBeliefComplete.everyPayoffType (h : 𝒯.IsBeliefComplete) : 𝒯.EveryPayoffType :=
  fun i x => (h i x (𝒯.nonempty_lottery i).some).imp fun _ hy => hy.1

theorem IsBeliefComplete.payoffTypesFree (h : 𝒯.IsBeliefComplete) : 𝒯.PayoffTypesFree :=
  fun i y x => h i x (𝒯.belief i y)

/-- In a belief-complete type space every payoff type of `i` is combined with certainty about the
payoff types of the others: such a space has a large variety of certainties (Börgers, p. 177). -/
theorem IsBeliefComplete.largeVariety (h : 𝒯.IsBeliefComplete) :
    𝒯.LargeVarietyOfCertainties := by
  intro i x η
  choose ζ hζ using fun j : {j // j ≠ i} => h.everyPayoffType j (η j)
  obtain ⟨y, hy, hb⟩ := h i x (dirac ζ)
  refine ⟨y, hy, prob_eq_one_iff.2 fun ζ' hζ' => ?_⟩
  rw [hb, mem_support_dirac] at hζ'
  subst hζ'
  exact funext hζ

/-- With a large variety of certainties every payoff type occurs. -/
theorem LargeVarietyOfCertainties.everyPayoffType (h : 𝒯.LargeVarietyOfCertainties) :
    𝒯.EveryPayoffType := fun i x =>
  (h i x fun j => 𝒯.payoffType j (𝒯.nonempty j).some).imp fun _ hy => hy.1

/-- Finitely many belief-closed subsets can be united. -/
theorem isBeliefClosed_iUnion {K : Type*} {C : K → (i : ι) → Set (T i)}
    (h : ∀ k, 𝒯.IsBeliefClosed (C k)) : 𝒯.IsBeliefClosed fun i => ⋃ k, C k i := by
  simp only [isBeliefClosed_iff] at h ⊢
  intro i x hx η hη j
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨k, h k i x hk η hη j⟩

theorem isBeliefClosed_univ (𝒯 : TypeSpace Θ T) : 𝒯.IsBeliefClosed fun _ => Set.univ :=
  𝒯.isBeliefClosed_iff.2 fun _ _ _ _ _ _ => trivial

/-- A finite type space is locally finite. -/
theorem isLocallyFinite_of_finite [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) : 𝒯.IsLocallyFinite :=
  fun _ => ⟨fun _ => Set.univ, 𝒯.isBeliefClosed_univ, fun _ => Set.finite_univ, fun _ => trivial⟩

/-- The image of a type space under bijections of the sets of types. -/
noncomputable def relabel {T' : ι → Type*} (𝒯 : TypeSpace Θ T) (e : (i : ι) → T i ≃ T' i) :
    TypeSpace Θ T' where
  nonempty i := (𝒯.nonempty i).map (e i)
  payoffType i y := 𝒯.payoffType i ((e i).symm y)
  belief i y := (𝒯.belief i ((e i).symm y)).map (mapOthers (fun j => e j) i)

theorem hierarchy_relabel {T' : ι → Type*} (𝒯 : TypeSpace Θ T) (e : (i : ι) → T i ≃ T' i)
    (i : ι) (x : T i) : (𝒯.relabel e).hierarchy i (e i x) = 𝒯.hierarchy i x :=
  hierarchy_eq_of_morphism 𝒯.isBeliefClosed_univ (fun j => e j)
    (fun i x _ => by simp [relabel]) (fun i x _ => by simp [relabel]) (Set.mem_univ x)

end TypeSpace

/-! ## Finite types -/

/-- **Definition 10.6** (Börgers, p. 177), first part. The payoff type `p.1` with the hierarchy of
beliefs `p.2` is a finite type: it occurs in a finite type space. (Finite sets of types are
represented by `Fin n`; see `isFiniteType_of_finite` for the general case.) -/
def IsFiniteType (i : ι) (p : Θ i × Hierarchy Θ i) : Prop :=
  ∃ (n : ι → ℕ) (𝒯 : TypeSpace Θ fun j => Fin (n j)) (x : Fin (n i)),
    𝒯.payoffType i x = p.1 ∧ 𝒯.hierarchy i x = p.2

/-- Every type of a finite type space is a finite type. -/
theorem isFiniteType_of_finite {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : IsFiniteType i (𝒯.payoffType i x, 𝒯.hierarchy i x) := by
  choose n e using fun j => Finite.exists_equiv_fin (T j)
  exact ⟨n, 𝒯.relabel fun j => (e j).some, (e i).some x, by simp [TypeSpace.relabel],
    𝒯.hierarchy_relabel _ i x⟩

/-- The set `Tᵢ⁺` of the finite types of agent `i` (Börgers, p. 177). -/
def FiniteType (Θ : ι → Type u) (i : ι) : Type (max u v) :=
  {p : Θ i × Hierarchy Θ i // IsFiniteType i p}

/-- The finite type given by a type of a finite type space. -/
noncomputable def toFiniteType {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : FiniteType Θ i :=
  ⟨(𝒯.payoffType i x, 𝒯.hierarchy i x), isFiniteType_of_finite 𝒯 i x⟩

/-- The belief about the finite types of the others does not depend on the finite type space in
which a type is realised. -/
theorem map_toFiniteType_eq {T T' : ι → Type*} [∀ i, Finite (T i)] [∀ i, Finite (T' i)]
    {𝒯 : TypeSpace Θ T} {𝒯' : TypeSpace Θ T'} {i : ι} {x : T i} {x' : T' i}
    (h : 𝒯.hierarchy i x = 𝒯'.hierarchy i x') :
    (𝒯.belief i x).map (mapOthers (toFiniteType 𝒯) i) =
      (𝒯'.belief i x').map (mapOthers (toFiniteType 𝒯') i) := by
  refine lottery_eq_of_map_injOn (f := mapOthers (fun j (p : FiniteType Θ j) => p.1) i)
    (fun a _ b _ hab => funext fun j => Subtype.ext (congrFun hab j)) ?_
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  exact TypeSpace.claim_10_3_hierarchy_determines h

/-- A type space with one type for every agent. -/
noncomputable def singletonSpace (θ : (i : ι) → Θ i) : TypeSpace Θ fun _ => Fin 1 where
  nonempty _ := ⟨0⟩
  payoffType i _ := θ i
  belief _ _ := dirac fun _ => 0

/-- **Definition 10.6** (Börgers, p. 177). The space `𝒯⁺` of finite types: the payoff type of
`(θᵢ, bᵢ)` is `θᵢ`, and its belief is the one which it has in a finite type space. -/
noncomputable def finiteTypes (hΘ : ∀ i, Nonempty (Θ i)) : TypeSpace Θ (FiniteType Θ) where
  nonempty i := ⟨toFiniteType (singletonSpace fun j => (hΘ j).some) i 0⟩
  payoffType _ p := p.1.1
  belief i p := (p.2.choose_spec.choose.belief i p.2.choose_spec.choose_spec.choose).map
    (mapOthers (toFiniteType p.2.choose_spec.choose) i)

variable {hΘ : ∀ i, Nonempty (Θ i)}

/-- The belief of a finite type is the image of the belief of every type which realises it. -/
theorem finiteTypes_belief {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : (finiteTypes hΘ).belief i (toFiniteType 𝒯 i x) =
      (𝒯.belief i x).map (mapOthers (toFiniteType 𝒯) i) :=
  map_toFiniteType_eq (toFiniteType 𝒯 i x).2.choose_spec.choose_spec.choose_spec.2

/-- Every finite type comes from a type of a finite type space. -/
theorem exists_toFiniteType {i : ι} (p : FiniteType Θ i) :
    ∃ (n : ι → ℕ) (𝒯 : TypeSpace Θ fun j => Fin (n j)) (x : Fin (n i)),
      toFiniteType 𝒯 i x = p := by
  obtain ⟨n, 𝒯, x, h1, h2⟩ := p.2
  exact ⟨n, 𝒯, x, Subtype.ext (Prod.ext h1 h2)⟩

/-- The hierarchy of beliefs of the finite type `(θᵢ, bᵢ)` in the space of finite types is `bᵢ`
(Börgers, pp. 176-177). -/
theorem finiteTypes_hierarchy {i : ι} (p : FiniteType Θ i) :
    (finiteTypes hΘ).hierarchy i p = p.1.2 := by
  obtain ⟨n, 𝒯, x, rfl⟩ := exists_toFiniteType p
  exact TypeSpace.hierarchy_eq_of_morphism 𝒯.isBeliefClosed_univ (toFiniteType 𝒯)
    (fun _ _ _ => rfl) (fun i x _ => finiteTypes_belief 𝒯 i x) (Set.mem_univ x)

/-- The image of a finite type space is a belief-closed subset of the space of finite types. -/
theorem isBeliefClosed_range {T : ι → Type*} [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T) :
    (finiteTypes hΘ).IsBeliefClosed fun i => Set.range (toFiniteType 𝒯 i) := by
  rw [TypeSpace.isBeliefClosed_iff]
  rintro i _ ⟨x, rfl⟩ η hη j
  rw [finiteTypes_belief, mem_support_map] at hη
  obtain ⟨ζ, _, rfl⟩ := hη
  exact ⟨ζ j, rfl⟩

/-- Every finite type lies in a finite belief-closed subset. -/
theorem exists_finite_closed {i : ι} (p : FiniteType Θ i) :
    ∃ C : (j : ι) → Set (FiniteType Θ j), (finiteTypes hΘ).IsBeliefClosed C ∧
      (∀ j, (C j).Finite) ∧ p ∈ C i := by
  obtain ⟨n, 𝒯, x, rfl⟩ := exists_toFiniteType p
  exact ⟨_, isBeliefClosed_range 𝒯, fun j => Set.finite_range _, x, rfl⟩

/-- Every vector of finite types lies in a finite belief-closed subset (Börgers, p. 181). -/
theorem finiteTypes_isLocallyFinite [Finite ι] : (finiteTypes hΘ).IsLocallyFinite := by
  intro τ
  choose C hC hfin hmem using fun i => exists_finite_closed (hΘ := hΘ) (τ i)
  exact ⟨fun i => ⋃ k, C k i, TypeSpace.isBeliefClosed_iUnion hC,
    fun i => Set.finite_iUnion fun k => hfin k i, fun i => Set.mem_iUnion.2 ⟨i, hmem i⟩⟩

/-- Extends a belief-closed subset `C` by one new type `none` for every agent. For agent `i` the new
type has payoff type `x` and the belief `β`. -/
noncomputable def adjoin [DecidableEq ι] {T : ι → Type*} (𝒯 : TypeSpace Θ T)
    (C : (j : ι) → Set (T j)) (i : ι) (x : Θ i) (β : Lottery (Others T i)) :
    TypeSpace Θ fun j => Option (C j) := by
  classical
  exact
  { nonempty := fun _ => ⟨none⟩
    payoffType := fun j y => y.elim
      (if h : i = j then h ▸ x else 𝒯.payoffType j (𝒯.nonempty j).some)
      fun y => 𝒯.payoffType j y
    belief := fun j y => y.elim
      (if h : i = j then (h ▸ β : Lottery (Others T j)).map
        (mapOthers (fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none) j)
        else dirac fun _ => none)
      fun y => (𝒯.belief j y).map
        (mapOthers (fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none) j) }

/-- In the space of finite types every belief of finite support is held together with every payoff
type. -/
theorem finiteTypes_isBeliefComplete [Finite ι] : (finiteTypes hΘ).IsBeliefComplete := by
  classical
  intro i x β
  -- a finite belief-closed subset which contains the support of `β`
  obtain ⟨C, hC, hfin, hβ⟩ : ∃ C : (j : ι) → Set (FiniteType Θ j),
      (finiteTypes hΘ).IsBeliefClosed C ∧ (∀ j, (C j).Finite) ∧
      ∀ η ∈ β.weights.support, ∀ j : {j // j ≠ i}, η j ∈ C j := by
    choose D hD hfin hmem using
      fun q : β.weights.support × {j // j ≠ i} => exists_finite_closed (hΘ := hΘ) (q.1.1 q.2)
    exact ⟨fun j => ⋃ q, D q j, TypeSpace.isBeliefClosed_iUnion hD,
      fun j => Set.finite_iUnion fun q => hfin q j,
      fun η hη j => Set.mem_iUnion.2 ⟨(⟨η, hη⟩, j), hmem (⟨η, hη⟩, j)⟩⟩
  have : ∀ j, Finite (C j) := hfin
  set 𝒯 := adjoin (finiteTypes hΘ) C i x β with h𝒯
  let f : (k : ι) → FiniteType Θ k → Option (C k) :=
    fun k z => if hz : z ∈ C k then some ⟨z, hz⟩ else none
  have hf : ∀ k z (hz : z ∈ C k), f k z = some ⟨z, hz⟩ := fun k z hz => by
    simp only [f, hz, ↓reduceDIte]
  have hpay : ∀ k, ∀ z ∈ C k, 𝒯.payoffType k (f k z) = z.1.1 := by
    intro k z hz
    rw [hf k z hz]; rfl
  have hhier : ∀ k, ∀ z ∈ C k, 𝒯.hierarchy k (f k z) = z.1.2 := by
    intro k z hz
    rw [← finiteTypes_hierarchy (hΘ := hΘ) z]
    refine TypeSpace.hierarchy_eq_of_morphism hC f hpay (fun k z hz => ?_) hz
    rw [hf k z hz]; rfl
  refine ⟨toFiniteType 𝒯 i none, by simp [toFiniteType, finiteTypes, h𝒯, adjoin], ?_⟩
  have hb : 𝒯.belief i none = β.map (mapOthers f i) := by simp [h𝒯, adjoin, f]
  rw [finiteTypes_belief, hb, Convexity.StdSimplex.map_map]
  refine (map_congr_support (g := id) fun η hη => funext fun j => ?_).trans β.map_id
  exact Subtype.ext (Prod.ext (hpay j _ (hβ η hη j)) (hhier j _ (hβ η hη j)))

/-- The space of finite types has a large variety of certainties (Börgers, p. 177). -/
theorem finiteTypes_largeVariety [Finite ι] : (finiteTypes hΘ).LargeVarietyOfCertainties :=
  finiteTypes_isBeliefComplete.largeVariety

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Common prior type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.3.3 (pp. 173-176) and the
remarks on common priors in Section 10.4 (p. 177).

* `proposition_10_1`: conditional on the belief types of all agents, the payoff types are
  independent. The proof shows more (`types_independent`): the *types* are independent conditional
  on the belief types, and full support is not needed, only that the vector of belief types has
  positive probability.
* `equation_10_6`: the first step of the book's proof, for every agent.
* `equation_10_8`: the conditional distribution of `θ₋ᵢ` given the type `τᵢ` depends only on the
  belief type of `τᵢ`. The book writes the condition with the vector `τ` in place of `τ₁`; with this
  condition the claim is false (`equation_10_8_printed_false`).
* `claim_10_3_independent`, `claim_10_3_one_belief`: independent types are the case of one belief
  type per agent (p. 175).
* `claim_10_3_deterministic`, `claim_10_3_different`: under the Crémer-McLean condition the payoff
  types are deterministic conditional on the belief types, and different for different belief types
  if types are identical to payoff types (pp. 175-176).
* `claim_10_4_no_common_prior`: the space of finite types has no common prior (p. 177), not even an
  improper one, if there are two agents and one of them has two payoff types.
* `commonKnowledgeSpace`: a common prior type space with a large variety of certainties (p. 177).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*}

/-! ## Conditional probabilities -/

/-- The conditional probability of the event `E` given the event `F`. -/
noncomputable def condProb {X : Type*} (μ : Lottery X) (E F : Set X) : ℝ :=
  prob μ (E ∩ F) / prob μ F

/-- The probability of an event as a sum over a finite set. -/
theorem prob_eq_sum {X : Type*} [Fintype X] (μ : Lottery X) (E : Set X) [DecidablePred (· ∈ E)] :
    prob μ E = ∑ x with x ∈ E, μ.weights x := by
  rw [prob, expect_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ E <;> simp [h]

theorem prob_singleton {X : Type*} (μ : Lottery X) (x : X) : prob μ {x} = μ.weights x := by
  classical
  rw [← expect_single μ x]
  exact expect_congr fun y _ => by by_cases h : y = x <;> simp [h]

theorem prob_univ {X : Type*} (μ : Lottery X) : prob μ Set.univ = 1 :=
  prob_eq_one_iff.2 fun _ _ => trivial

theorem prob_congr {X : Type*} {μ : Lottery X} {E F : Set X}
    (h : ∀ x ∈ μ.weights.support, x ∈ E ↔ x ∈ F) : prob μ E = prob μ F :=
  expect_congr fun x hx => by
    by_cases hE : x ∈ E
    · simp [hE, (h x hx).1 hE]
    · have hF : x ∉ F := fun hF => hE ((h x hx).2 hF)
      simp [hE, hF]

/-- Conditional on one point of positive probability an event has probability one or zero. -/
theorem condProb_singleton {X : Type*} {μ : Lottery X} {x : X} (hx : 0 < μ.weights x) (E : Set X)
    [Decidable (x ∈ E)] : condProb μ E {x} = if x ∈ E then 1 else 0 := by
  unfold condProb
  split_ifs with h
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h), prob_singleton,
      div_self hx.ne']
  · rw [Set.inter_singleton_eq_empty.2 h]
    simp [prob]

/-- The uniform distribution on a nonempty finite set. -/
noncomputable def uniform (X : Type*) [Fintype X] [Nonempty X] : Lottery X :=
  lotteryOf (fun _ => (Fintype.card X : ℝ)⁻¹) (fun _ => by positivity) (by simp)

namespace TypeSpace

variable {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}

/-- The probability of a type vector is the probability of the type of `i` times the probability
which this type attaches to the types of the others. -/
theorem IsCommonPrior.weights_eq (h : 𝒯.IsCommonPrior μ) (i : ι) (τ : (i : ι) → T i) :
    μ.weights τ = marginal μ i (τ i) * (𝒯.belief i (τ i)).weights (others i τ) := by
  rw [h.2, mul_div_cancel₀ _ (h.1 i _).ne']

/-- The event that the belief types are `b`. -/
def beliefEvent (𝒯 : TypeSpace Θ T) (b : (i : ι) → Lottery (Others T i)) : Set ((i : ι) → T i) :=
  {τ | ∀ i, 𝒯.belief i (τ i) = b i}

/-- The event that the payoff types are `θ`. -/
def payoffEvent (𝒯 : TypeSpace Θ T) (θ : (i : ι) → Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffTypes τ = θ}

/-- The event that the payoff type of agent `i` is `x`. -/
def payoffEventAt (𝒯 : TypeSpace Θ T) (i : ι) (x : Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffType i (τ i) = x}

/-- The event that the payoff types of the agents other than `i` are `η`. -/
def payoffEventOthers (𝒯 : TypeSpace Θ T) (i : ι) (η : Others Θ i) : Set ((i : ι) → T i) :=
  {τ | 𝒯.payoffTypesOthers i (others i τ) = η}

/-! ## Proposition 10.1 -/

/-- Replacing the type of one agent by a type with the same belief changes the prior probability in
proportion to the probabilities of the two types. -/
theorem IsCommonPrior.update_eq [DecidableEq ι] (h : 𝒯.IsCommonPrior μ) (τ : (i : ι) → T i)
    {i : ι} {x : T i} (hx : 𝒯.belief i x = 𝒯.belief i (τ i)) :
    μ.weights (Function.update τ i x) * marginal μ i (τ i) = μ.weights τ * marginal μ i x := by
  rw [h.weights_eq i τ, h.weights_eq i (Function.update τ i x), Function.update_self,
    others_update, hx]
  ring

variable [Fintype ι]

/-- For two type vectors with the same belief types the prior probabilities are in proportion to the
products of the probabilities of the types. -/
theorem IsCommonPrior.product_form (h : 𝒯.IsCommonPrior μ) {σ τ : (i : ι) → T i}
    (hb : ∀ i, 𝒯.belief i (τ i) = 𝒯.belief i (σ i)) :
    μ.weights τ * ∏ i, marginal μ i (σ i) = μ.weights σ * ∏ i, marginal μ i (τ i) := by
  classical
  have key : ∀ s : Finset ι, μ.weights (s.piecewise τ σ) * ∏ i ∈ s, marginal μ i (σ i) =
      μ.weights σ * ∏ i ∈ s, marginal μ i (τ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : s.piecewise τ σ j = σ j := by simp [hj]
      have h2 := h.update_eq (s.piecewise τ σ) (i := j) (x := τ j) (by rw [h1, hb])
      rw [h1] at h2
      rw [Finset.piecewise_insert, Finset.prod_insert hj, Finset.prod_insert hj, ← mul_assoc, h2]
      linear_combination marginal μ j (τ j) * ih
  simpa using key Finset.univ

/-- **Proposition 10.1**, the stronger statement which the proof gives. Conditional on belief types
`b` of positive probability the *types* of the agents are independent: the conditional probability
of `∏ᵢ Aᵢ` is the product of the conditional probabilities of the sets `Aᵢ`. -/
theorem types_independent [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b))
    (A : (i : ι) → Set (T i)) :
    condProb μ {τ | ∀ i, τ i ∈ A i} (𝒯.beliefEvent b) =
      ∏ i, condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) := by
  classical
  have := fun i => Fintype.ofFinite (T i)
  obtain ⟨σ, hσ, hσb⟩ := prob_pos_iff.1 hb
  set m : (i : ι) → T i → ℝ := fun i => marginal μ i with hm
  have hmpos : 0 < ∏ i, m i (σ i) := Finset.prod_pos fun i _ => h.1 i _
  set c := μ.weights σ / ∏ i, m i (σ i) with hc
  -- the prior is a product on the event `b`
  have hprod : ∀ τ ∈ 𝒯.beliefEvent b, μ.weights τ = c * ∏ i, m i (τ i) := by
    intro τ hτ
    have := h.product_form (σ := σ) (τ := τ) fun i => (hτ i).trans (hσb i).symm
    rw [hc, div_mul_eq_mul_div, eq_div_iff hmpos.ne']
    exact this
  let Q : ((i : ι) → Set (T i)) → ι → ℝ :=
    fun B i => ∑ x with x ∈ B i ∧ 𝒯.belief i x = b i, m i x
  have hsum : ∀ B : (i : ι) → Set (T i),
      prob μ ({τ | ∀ i, τ i ∈ B i} ∩ 𝒯.beliefEvent b) = c * ∏ i, Q B i := by
    intro B
    rw [prob_eq_sum, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun τ hτ => hprod τ fun i => ?_
    · ext τ
      simp [beliefEvent, Fintype.mem_piFinset, forall_and]
    · exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hτ i)).2.2
  have huniv : prob μ (𝒯.beliefEvent b) = c * ∏ i, Q (fun _ => Set.univ) i := by
    rw [← hsum]
    congr 1
    ext τ
    simp
  have hQ : c * ∏ i, Q (fun _ => Set.univ) i ≠ 0 := huniv ▸ hb.ne'
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hQ
  have hQ0 : ∀ i, Q (fun _ => Set.univ) i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hQ) i (Finset.mem_univ i)
  have hone : ∀ i, condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) =
      Q A i / Q (fun _ => Set.univ) i := by
    intro i
    have h1 : ({τ | τ i ∈ A i} : Set ((i : ι) → T i)) =
        {τ | ∀ j, τ j ∈ Function.update (fun _ => Set.univ) i (A i) j} := by
      ext τ
      constructor
      · intro hτ j
        by_cases hj : j = i
        · subst hj; simpa using hτ
        · simp [Function.update_of_ne hj]
      · intro hτ
        simpa using hτ i
    have h2 : ∏ j, Q (Function.update (fun _ => Set.univ) i (A i)) j =
        Q A i * ∏ j ∈ Finset.univ.erase i, Q (fun _ => Set.univ) j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [Q]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp [Q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : ∏ j ∈ Finset.univ.erase i, Q (fun _ => Set.univ) j ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j
    rw [condProb, h1, hsum, huniv, h2, ← Finset.mul_prod_erase _ (Q fun _ => Set.univ)
      (Finset.mem_univ i)]
    have := hQ0 i
    field_simp
  rw [condProb, hsum, huniv, mul_div_mul_left _ _ hc0, ← Finset.prod_div_distrib]
  exact (Finset.prod_congr rfl fun i _ => hone i).symm

/-- Proposition 10.1 without the assumption of full support: the vector `b` of belief types only
needs to have positive probability. -/
theorem proposition_10_1_general [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b))
    (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      ∏ i, condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) := by
  have h1 := types_independent h hb fun i => {x | 𝒯.payoffType i x = θ i}
  have h2 : 𝒯.payoffEvent θ = {τ | ∀ i, τ i ∈ {x | 𝒯.payoffType i x = θ i}} :=
    Set.ext fun τ => funext_iff
  rw [h2]
  exact h1

omit [Fintype ι] in
/-- If the prior has full support, every vector of belief types has positive probability. -/
theorem beliefEvent_pos (hfull : ∀ τ, 0 < μ.weights τ) {b : (i : ι) → Lottery (Others T i)}
    (hb : ∀ i, b i ∈ Set.range (𝒯.belief i)) : 0 < prob μ (𝒯.beliefEvent b) := by
  choose τ hτ using hb
  exact prob_pos_iff.2 ⟨τ, weights_pos_iff.1 (hfull τ), hτ⟩

/-- **Proposition 10.1** (Börgers, p. 174). Let the type space be finite, with beliefs derived from
a common prior `μ` with full support. Then for every vector `b` of belief types the payoff types are
independent conditional on `b`: `μ(θ | b) = ∏ᵢ μ(θᵢ | b)`. -/
theorem proposition_10_1 [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    (hfull : ∀ τ, 0 < μ.weights τ) {b : (i : ι) → Lottery (Others T i)}
    (hb : ∀ i, b i ∈ Set.range (𝒯.belief i)) (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      ∏ i, condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) :=
  proposition_10_1_general h (beliefEvent_pos hfull hb) θ

omit [Fintype ι] in
/-- **Display (10.6)** (Börgers, p. 174), for every agent `i`: conditional on the belief types the
payoff type of `i` is independent of the payoff types of the others. -/
theorem equation_10_6 [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    {b : (i : ι) → Lottery (Others T i)} (hb : 0 < prob μ (𝒯.beliefEvent b)) (i : ι)
    (θ : (i : ι) → Θ i) :
    condProb μ (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
      condProb μ (𝒯.payoffEventAt i (θ i)) (𝒯.beliefEvent b) *
        condProb μ (𝒯.payoffEventOthers i (others i θ)) (𝒯.beliefEvent b) := by
  classical
  have := Fintype.ofFinite ι
  let A : (j : ι) → Set (T j) := fun j => {x | j ≠ i → 𝒯.payoffType j x = θ j}
  have h1 := types_independent h hb A
  have h2 : 𝒯.payoffEventOthers i (others i θ) = {τ | ∀ j, τ j ∈ A j} := by
    ext τ
    exact ⟨fun hτ j hj => congrFun hτ ⟨j, hj⟩, fun hτ => funext fun j => hτ j j.2⟩
  have h3 : condProb μ {τ | τ i ∈ A i} (𝒯.beliefEvent b) = 1 := by
    have : ({τ | τ i ∈ A i} : Set ((i : ι) → T i)) = Set.univ :=
      Set.eq_univ_of_forall fun τ hi => absurd rfl hi
    rw [condProb, this, Set.univ_inter, div_self hb.ne']
  rw [proposition_10_1_general h hb, h2, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => condProb μ {τ | τ j ∈ A j} _)
      (Finset.mem_univ i), h3, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h4 : 𝒯.payoffEventAt j (θ j) = {τ | τ j ∈ A j} :=
    Set.ext fun τ => ⟨fun hτ _ => hτ, fun hτ => hτ (Finset.ne_of_mem_erase hj)⟩
  rw [h4]

omit [Fintype ι] in
/-- The conditional distribution of the types of the others given the type `x` of agent `i` is the
belief of `x`, as Definition 10.4 says, for all events. -/
theorem IsCommonPrior.condProb_type (h : 𝒯.IsCommonPrior μ) (i : ι) (x : T i)
    (E : Set (Others T i)) :
    condProb μ {τ | others i τ ∈ E} {τ | τ i = x} = prob (𝒯.belief i x) E := by
  classical
  have h1 : prob μ ({τ | others i τ ∈ E} ∩ {τ | τ i = x}) =
      marginal μ i x * prob (𝒯.belief i x) E := by
    unfold prob
    rw [← expect_const_mul, expect_eq_support]
    set S := μ.weights.support ∪
      (𝒯.belief i x).weights.support.image (combine i x) with hS
    rw [← expect_eq_support, expect_eq_sum_of_subset _ _ (Finset.subset_union_left :
      μ.weights.support ⊆ S), expect_eq_support]
    symm
    refine Finset.sum_of_injOn (combine i x) ?_ ?_ ?_ ?_
    · intro η _ η' _ hh
      simpa using congrArg (others i) hh
    · intro η hη
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hη))
    · intro τ _ hτ
      by_cases hx : τ i = x
      · subst hx
        have h0 : (𝒯.belief i (τ i)).weights (others i τ) = 0 := by
          by_contra hne
          exact hτ ⟨others i τ, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne),
            combine_self i τ⟩
        rw [h.weights_eq i τ, h0]
        simp
      · simp [hx]
    · intro η _
      have h2 := h.weights_eq i (combine i x η)
      rw [combine_same, others_combine] at h2
      rw [h2]
      by_cases hη : η ∈ E <;> simp [hη]
      ring
  rw [condProb, h1]
  exact mul_div_cancel_left₀ _ (h.1 i x).ne'

omit [Fintype ι] in
/-- **Display (10.8)** (Börgers, p. 175), corrected: two types of agent `i` with the same belief
type give the same conditional distribution of the payoff types of the others. -/
theorem equation_10_8 (h : 𝒯.IsCommonPrior μ) {i : ι} {x x' : T i}
    (hx : 𝒯.belief i x = 𝒯.belief i x') (η : Others Θ i) :
    condProb μ (𝒯.payoffEventOthers i η) {τ | τ i = x} =
      condProb μ (𝒯.payoffEventOthers i η) {τ | τ i = x'} := by
  have h1 := h.condProb_type i x {ζ | 𝒯.payoffTypesOthers i ζ = η}
  have h2 := h.condProb_type i x' {ζ | 𝒯.payoffTypesOthers i ζ = η}
  rw [hx] at h1
  exact h1.trans h2.symm

/-! ## Independent types -/

/-- The type space in which types are payoff types, drawn independently from the lotteries `m i`
(the model of most earlier chapters of the book). -/
noncomputable def independentSpace [DecidableEq ι] (m : (i : ι) → Lottery (Θ i)) :
    TypeSpace Θ Θ where
  nonempty i := (m i).nonempty
  payoffType _ x := x
  belief i _ := independent (others i m)

/-- The probability of the type `x` when types are drawn independently. -/
theorem marginal_independent [DecidableEq ι] (m : (i : ι) → Lottery (T i)) (i : ι) (x : T i) :
    marginal (independent m) i x = (m i).weights x := by
  classical
  unfold marginal prob
  rw [← combine_self i m, expect_independent_combine, combine_same, ← expect_single (m i) x]
  refine congrArg _ (funext fun y => ?_)
  by_cases h : y = x <;> simp [h]

theorem independent_weights_eq [DecidableEq ι] (m : (i : ι) → Lottery (T i)) (i : ι)
    (τ : (i : ι) → T i) : (independent m).weights τ =
      (m i).weights (τ i) * (independent (others i m)).weights (others i τ) := by
  rw [independent_weights, Fintype.prod_eq_mul_prod_subtype_ne _ i]; rfl

/-- If the types are drawn independently, with positive probabilities, then beliefs come from this
common prior exactly if the belief of every type of `i` is the distribution of the types of the
others. So every agent has only one belief type (Börgers, p. 175). -/
theorem claim_10_3_independent [DecidableEq ι] {m : (i : ι) → Lottery (T i)}
    (hm : ∀ i x, 0 < (m i).weights x) :
    𝒯.IsCommonPrior (independent m) ↔ ∀ i x, 𝒯.belief i x = independent (others i m) := by
  constructor
  · intro h i x
    refine Convexity.StdSimplex.ext (Finsupp.ext fun η => ?_)
    have h1 := h.weights_eq i (combine i x η)
    rw [independent_weights_eq m i, marginal_independent, combine_same, others_combine] at h1
    exact (mul_left_cancel₀ (hm i x).ne' h1).symm
  · intro h
    refine ⟨fun i x => (marginal_independent m i x).symm ▸ hm i x, fun i τ => ?_⟩
    rw [h, marginal_independent, independent_weights_eq m i,
      mul_div_cancel_left₀ _ (hm i _).ne']

theorem independentSpace_isCommonPrior [DecidableEq ι] {m : (i : ι) → Lottery (Θ i)}
    (hm : ∀ i x, 0 < (m i).weights x) : (independentSpace m).IsCommonPrior (independent m) :=
  (claim_10_3_independent hm).2 fun _ _ => rfl

/-- Conversely, if every agent has only one belief type, then the types are independent under the
common prior (Börgers, p. 175; a case of Proposition 10.1). -/
theorem claim_10_3_one_belief [∀ i, Finite (T i)] (h : 𝒯.IsCommonPrior μ)
    (hb : ∀ i x y, 𝒯.belief i x = 𝒯.belief i y) (τ : (i : ι) → T i) :
    μ.weights τ = ∏ i, marginal μ i (τ i) := by
  have huniv : 𝒯.beliefEvent (fun i => 𝒯.belief i (τ i)) = Set.univ :=
    Set.eq_univ_of_forall fun σ i => hb i _ _
  have h1 := types_independent (b := fun i => 𝒯.belief i (τ i)) h
    (by rw [huniv, prob_univ]; exact one_pos) fun i => {τ i}
  rw [huniv] at h1
  simp only [condProb, Set.inter_univ, prob_univ, div_one, Set.mem_singleton_iff] at h1
  rw [← prob_singleton]
  refine Eq.trans (congrArg (prob μ) (Set.ext fun σ => ?_)) h1
  exact funext_iff

/-! ## The conditions of Crémer and McLean -/

omit [Fintype ι] in
/-- The Crémer-McLean condition (Definition 6.7, p. 120): the belief of no type is a convex
combination of the beliefs of the other types of the same agent. -/
def CremerMcLean (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i x, ¬ ∃ w : Lottery (T i), x ∉ w.weights.support ∧ 𝒯.belief i x = bind w (𝒯.belief i)

omit [Fintype ι] in
/-- Condition (i) of Proposition 10.6 (p. 183): in the set of the beliefs which agent `i` may hold
no element is a convex combination of the other elements. -/
def BeliefsConvexlyIndependent (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i x, ¬ ∃ w : Lottery (T i), (∀ y ∈ w.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) ∧
    𝒯.belief i x = bind w (𝒯.belief i)

omit [Fintype ι] in
/-- Under the Crémer-McLean condition no two types of an agent have the same belief (Börgers,
pp. 183-184). -/
theorem CremerMcLean.injective (h : 𝒯.CremerMcLean) (i : ι) :
    Function.Injective (𝒯.belief i) := by
  intro x y hxy
  by_contra hne
  exact h i x ⟨dirac y, fun hx => hne (mem_support_dirac.1 hx), by rw [dirac_bind, hxy]⟩

omit [Fintype ι] in
/-- The Crémer-McLean condition is condition (i) of Proposition 10.6 together with the requirement
that no two types have the same belief (Börgers, pp. 183-184). -/
theorem claim_10_7_cremer_mclean_iff : 𝒯.CremerMcLean ↔
    𝒯.BeliefsConvexlyIndependent ∧ ∀ i, Function.Injective (𝒯.belief i) := by
  constructor
  · refine fun h => ⟨fun i x hw => ?_, h.injective⟩
    obtain ⟨w, hw, hb⟩ := hw
    exact h i x ⟨w, fun hx => hw x hx rfl, hb⟩
  · rintro ⟨h, hinj⟩ i x ⟨w, hw, hb⟩
    exact h i x ⟨w, fun y hy hyx => hw (hinj i hyx ▸ hy), hb⟩

omit [Fintype ι] in
/-- If no two types have the same belief, in particular under the Crémer-McLean condition, the
payoff types are deterministic conditional on the belief types (Börgers, pp. 175-176). -/
theorem claim_10_3_deterministic (hinj : ∀ i, Function.Injective (𝒯.belief i))
    (τ : (i : ι) → T i) (hτ : 0 < μ.weights τ) :
    condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (τ i)) = 1 := by
  classical
  have h1 : 𝒯.beliefEvent (fun i => 𝒯.belief i (τ i)) = {τ} :=
    Set.ext fun σ => ⟨fun h => funext fun i => hinj i (h i), fun h i => by rw [h]⟩
  rw [h1, condProb_singleton hτ]
  simp [payoffEvent]

omit [Fintype ι] in
/-- If, in addition, types are identified by their payoff types, then different belief types have
different conditional distributions of payoff types (Börgers, p. 175). -/
theorem claim_10_3_different (hinj : ∀ i, Function.Injective (𝒯.belief i))
    (hpay : ∀ i, Function.Injective (𝒯.payoffType i)) {τ σ : (i : ι) → T i}
    (hτ : 0 < μ.weights τ) (hσ : 0 < μ.weights σ) (hne : τ ≠ σ) :
    condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (τ i)) ≠
      condProb μ (𝒯.payoffEvent (𝒯.payoffTypes τ)) (𝒯.beliefEvent fun i => 𝒯.belief i (σ i)) := by
  classical
  have h1 : 𝒯.beliefEvent (fun i => 𝒯.belief i (σ i)) = {σ} :=
    Set.ext fun σ' => ⟨fun h => funext fun i => hinj i (h i), fun h i => by rw [h]⟩
  rw [claim_10_3_deterministic hinj τ hτ, h1, condProb_singleton hσ]
  have h2 : σ ∉ 𝒯.payoffEvent (𝒯.payoffTypes τ) := fun h =>
    hne (funext fun i => (hpay i (congrFun h i)).symm)
  simp [h2]

/-! ## Common priors and large type spaces -/

omit [Fintype ι] in
/-- In a type space in which every belief is combined with every payoff type there is no common
prior, if there are two agents and one of them has two payoff types (Börgers, p. 177, for the
universal type space and the space of finite types). This holds for arbitrary weights `μ` with
positive weights `m i x` of the types, also if they are not finitely supported or have no finite
sum. -/
theorem claim_10_4_no_common_prior (h : 𝒯.IsBeliefComplete) {i j : ι} (hij : i ≠ j)
    {x x' : Θ i} (hx : x ≠ x') : ¬ ∃ (μ : ((i : ι) → T i) → ℝ) (m : (i : ι) → T i → ℝ),
      (∀ i y, 0 < m i y) ∧
        ∀ i τ, μ τ = m i (τ i) * (𝒯.belief i (τ i)).weights (others i τ) := by
  classical
  rintro ⟨μ, m, hm, hμ⟩
  obtain ⟨a₀, ha₀, -⟩ := h i x (𝒯.nonempty_lottery i).some
  let a : (k : ι) → T k := Function.update (fun k => (𝒯.nonempty k).some) i a₀
  -- `y` is certain that `i` has the type `a i`, whose payoff type is `x`
  obtain ⟨y, -, hy⟩ := h j (𝒯.payoffType j (a j)) (dirac (others j a))
  -- `z` has payoff type `x'` and is certain that `j` has the type `y`
  obtain ⟨z, hz, hzb⟩ := h i x' (dirac (others i (Function.update a j y)))
  set τ := Function.update (Function.update a j y) i z with hτ
  have h1 := hμ i τ
  have h2 := hμ j τ
  have hτi : τ i = z := by simp [hτ]
  have hτj : τ j = y := by simp [hτ, Function.update_of_ne hij.symm]
  rw [hτi, hzb, hτ, others_update, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
    mul_one] at h1
  have h3 : others j τ ≠ others j a := by
    intro he
    have h4 := congrFun he ⟨i, hij⟩
    rw [others_apply, others_apply] at h4
    have h5 : a i = a₀ := by simp [a]
    dsimp only at h4
    rw [hτi, h5] at h4
    exact hx (by rw [← ha₀, ← hz, h4])
  rw [hτj, hy, Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne h3, mul_zero] at h2
  have := hm i z
  rw [← hτ] at h1
  linarith

omit [Fintype ι] in
/-- The space of finite types has no common prior (Börgers, p. 177). -/
theorem claim_10_4_finite_types [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {x x' : Θ i} (hx : x ≠ x') : ¬ (finiteTypes hΘ).HasCommonPrior := by
  classical
  rintro ⟨μ, hμ⟩
  exact claim_10_4_no_common_prior finiteTypes_isBeliefComplete hij hx
    ⟨_, _, hμ.1, hμ.weights_eq⟩

end TypeSpace

/-- **Display (10.8)** (Börgers, p. 175) as printed, with the vector `τ` of all types in the
condition, is false: with two agents whose types are independent and uniform, two type vectors can
have the same belief types and different distributions of `θ₋₁` given the type vector. -/
theorem equation_10_8_printed_false :
    ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool) fun _ => Bool) (μ : Lottery (Fin 2 → Bool)),
      𝒯.IsCommonPrior μ ∧ (∀ τ, 0 < μ.weights τ) ∧ ∃ (τ τ' : Fin 2 → Bool) (η : Others _ 0),
        (∀ i, 𝒯.belief i (τ i) = 𝒯.belief i (τ' i)) ∧
        condProb μ (𝒯.payoffEventOthers 0 η) {τ} ≠ condProb μ (𝒯.payoffEventOthers 0 η) {τ'} := by
  classical
  have hm : ∀ x : Bool, 0 < (uniform Bool).weights x := fun x => by simp [uniform]
  have hfull : ∀ τ : Fin 2 → Bool, 0 < (independent fun _ : Fin 2 => uniform Bool).weights τ :=
    fun τ => by
      rw [independent_weights]
      exact Finset.prod_pos fun i _ => hm _
  refine ⟨TypeSpace.independentSpace fun _ => uniform Bool, independent fun _ => uniform Bool,
    TypeSpace.independentSpace_isCommonPrior fun _ => hm, hfull,
    fun _ => true, fun _ => false, fun _ => true, fun _ => rfl, ?_⟩
  rw [condProb_singleton (hfull _), condProb_singleton (hfull _)]
  have h1 : (fun _ => true : Fin 2 → Bool) ∈ (TypeSpace.independentSpace (Θ := fun _ => Bool)
      fun _ : Fin 2 => uniform Bool).payoffEventOthers 0 fun _ => true := rfl
  have h2 : (fun _ => false : Fin 2 → Bool) ∉ (TypeSpace.independentSpace (Θ := fun _ => Bool)
      fun _ : Fin 2 => uniform Bool).payoffEventOthers 0 fun _ => true := fun h =>
    Bool.false_ne_true (congrFun h ⟨1, by decide⟩)
  simp [h1, h2]

/-- The type space in which the payoff types of all agents are common knowledge (Börgers, p. 177):
the type of every agent is the vector of all payoff types, and he is certain that the others have
the same type. -/
noncomputable def commonKnowledgeSpace (hΘ : ∀ i, Nonempty (Θ i)) :
    TypeSpace Θ fun _ => (i : ι) → Θ i where
  nonempty _ := ⟨fun i => (hΘ i).some⟩
  payoffType i θ := θ i
  belief _ θ := dirac fun _ => θ

/-- With common knowledge of the payoff types there is a large variety of certainties (Börgers,
p. 177). -/
theorem commonKnowledgeSpace_largeVariety {hΘ : ∀ i, Nonempty (Θ i)} :
    (commonKnowledgeSpace hΘ).LargeVarietyOfCertainties := by
  classical
  intro i x η
  refine ⟨combine i x η, combine_same i x η, prob_eq_one_iff.2 fun ζ hζ => ?_⟩
  rw [show (commonKnowledgeSpace hΘ).belief i (combine i x η) = dirac fun _ => combine i x η
    from rfl, mem_support_dirac] at hζ
  subst hζ
  exact funext fun j => combine_ne i x η j.2

/-- The type space with common knowledge of the payoff types has a common prior: payoff types are
uniformly distributed (Börgers, p. 177). So common prior type spaces can have a large variety of
certainties. -/
theorem claim_10_4_common_knowledge {hΘ : ∀ i, Nonempty (Θ i)} [Finite ι] [Nonempty ι]
    [∀ i, Finite (Θ i)] : (commonKnowledgeSpace hΘ).HasCommonPrior := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Θ i)
  have : Nonempty ((i : ι) → Θ i) := ⟨fun i => (hΘ i).some⟩
  set X := (i : ι) → Θ i
  let d : X → ι → X := fun θ _ => θ
  have hd : Function.Injective d := fun θ θ' h => congrFun h (Classical.arbitrary ι)
  have hw : ∀ θ, ((uniform X).map d).weights (d θ) = (Fintype.card X : ℝ)⁻¹ := fun θ => by
    rw [Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective hd (uniform X).weights θ
  have hw0 : ∀ τ, τ ∉ Set.range d → ((uniform X).map d).weights τ = 0 := fun τ hτ => by
    rw [Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_of_notMem_range _ _ hτ
  have hm : ∀ i θ, TypeSpace.marginal ((uniform X).map d) i θ = (Fintype.card X : ℝ)⁻¹ := by
    intro i θ
    rw [← show (uniform X).weights θ = (Fintype.card X : ℝ)⁻¹ from rfl, ← prob_singleton]
    unfold TypeSpace.marginal prob
    rw [expect_map]
    refine expect_congr fun θ' _ => ?_
    by_cases h : θ' = θ <;> simp [d, h]
  have hpos : 0 < (Fintype.card X : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine ⟨(uniform X).map d, fun i θ => (hm i θ).symm ▸ hpos, fun i τ => ?_⟩
  rw [hm]
  by_cases hτ : τ ∈ Set.range d
  · obtain ⟨θ, rfl⟩ := hτ
    rw [hw, div_self hpos.ne']
    exact Finsupp.single_eq_same
  · rw [hw0 τ hτ, zero_div]
    refine Finsupp.single_eq_of_ne fun h => hτ ⟨τ i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; rfl
    · exact (congrFun h ⟨j, hj⟩).symm

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The revelation principle on type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.6 (pp. 178-181). The book
omits the proofs of the three propositions.

* `proposition_10_2`: the revelation principle for Bayesian equilibria on a type space.
* `proposition_10_3`: for belief-independent equilibria a reduced direct mechanism suffices. The
  construction chooses a type `r i θᵢ` with payoff type `θᵢ` for every payoff type, so it needs that
  every payoff type occurs (`claim_10_6_choice_iff`); the choice does not matter
  (`claim_10_6_choice_irrelevant`).
* `proposition_10_4`: if the type space has a large variety of certainties, belief-independent
  equilibria are ex post equilibria, and so is truth-telling in the reduced direct mechanism.
* `claim_10_6_guessing`, `claim_10_6_own_type`: a mechanism without a belief-independent equilibrium
  on any type space with a large variety of certainties (p. 180), and one with such an equilibrium.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*} [Fintype ι] [DecidableEq ι]
  {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T} {M : Mechanism S A}
  {σ : StrategyProfile T S}

/-! ## The revelation principle -/

/-- The direct mechanism of **Proposition 10.2** (Börgers, p. 179): the outcome for the reports `τ`
is the lottery which results if the types `τ` play the strategies `σ` in the mechanism `M`. -/
noncomputable def directOf (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S) :
    DirectMechanism T A where
  nonempty := 𝒯.nonempty
  outcome := M.outcomeAt σ

/-- Reporting `y` in the direct mechanism gives the same as playing the strategy of `y` in the
original mechanism. -/
theorem interimUtility_directOf (i : ι) (x y : T i) :
    interimUtility u 𝒯 (directOf 𝒯 M σ) (truthful T) i x (dirac y) =
      interimUtility u 𝒯 M σ i x (σ i y) := by
  rw [interimUtility_truthful]
  simp only [directOf, Mechanism.outcomeAt, StrategyProfile.at_combine, interimUtility]

/-- **Proposition 10.2** (Börgers, p. 179), the revelation principle. If `σ` is a Bayesian
equilibrium of the mechanism `M`, then truth-telling is a Bayesian equilibrium of the direct
mechanism `g̃(τ) = g(σ₁(τ₁), …, σ_N(τ_N))`, and for every type vector the two equilibria give the
same lottery over alternatives. -/
theorem proposition_10_2 (h : IsBayesianEquilibrium u 𝒯 M σ) :
    IsBayesianEquilibrium u 𝒯 (directOf 𝒯 M σ) (truthful T) ∧
      ∀ τ, (directOf 𝒯 M σ).outcomeAt (truthful T) τ = M.outcomeAt σ τ := by
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, fun τ => mixedOutcome_dirac _ τ⟩
  rw [show truthful T i x = dirac x from rfl, interimUtility_directOf, interimUtility_directOf]
  exact h i x _

/-! ## Belief-independent equilibria -/

/-- The reduced direct mechanism of **Propositions 10.3 and 10.4** (Börgers, pp. 180-181): for every
payoff type `θᵢ` a type `r i θᵢ` with this payoff type is chosen, and the outcome for the reports
`θ` is the one of the types `r i θᵢ`. -/
noncomputable def reducedOf (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S)
    (r : (i : ι) → Θ i → T i) : ReducedMechanism Θ A where
  nonempty i := (𝒯.nonempty i).map (𝒯.payoffType i)
  outcome θ := M.outcomeAt σ fun i => r i (θ i)

omit [Fintype ι] [DecidableEq ι] in
/-- Types with every payoff type can be chosen exactly if every payoff type occurs. -/
theorem claim_10_6_choice_iff (𝒯 : TypeSpace Θ T) :
    (∃ r : (i : ι) → Θ i → T i, ∀ i x, 𝒯.payoffType i (r i x) = x) ↔ 𝒯.EveryPayoffType := by
  constructor
  · rintro ⟨r, hr⟩ i x
    exact ⟨r i x, hr i x⟩
  · intro h
    choose r hr using h
    exact ⟨r, hr⟩

/-- For belief-independent strategies the reduced direct mechanism does not depend on the choice of
the types `r i θᵢ` (Börgers, p. 180). -/
theorem claim_10_6_choice_irrelevant (hσ : IsBeliefIndependent 𝒯 σ) {r r' : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (hr' : ∀ i x, 𝒯.payoffType i (r' i x) = x) :
    reducedOf 𝒯 M σ r = reducedOf 𝒯 M σ r' := by
  have h : ∀ θ : (i : ι) → Θ i,
      M.outcomeAt σ (fun i => r i (θ i)) = M.outcomeAt σ fun i => r' i (θ i) :=
    fun θ => congrArg M.mixedOutcome
      (funext fun i => hσ i _ _ ((hr i (θ i)).trans (hr' i (θ i)).symm))
  unfold reducedOf
  simp only [h]

/-- Reporting `y` in the reduced direct mechanism, while the others report their payoff types, gives
the outcome of the strategy of the type `r i y`. -/
theorem mixedOutcome_reducedOf (hσ : IsBeliefIndependent 𝒯 σ) {r : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (i : ι) (y : Θ i) (η : Others T i) :
    (reducedOf 𝒯 M σ r).mixedOutcome
        (combine i (dirac y) ((truthfulReduced 𝒯).atOthers i η)) =
      M.mixedOutcome (combine i (σ i (r i y)) (σ.atOthers i η)) := by
  refine (mixedOutcome_combine_dirac _ i y (𝒯.payoffTypesOthers i η)).trans ?_
  refine congrArg M.mixedOutcome (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [StrategyProfile.at]
  · rw [combine_ne _ _ _ hj]
    simp only [StrategyProfile.at, combine_ne _ _ _ hj]
    exact hσ j _ _ (hr j _)

theorem outcomeAt_reducedOf (hσ : IsBeliefIndependent 𝒯 σ) {r : (i : ι) → Θ i → T i}
    (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) (τ : (i : ι) → T i) :
    (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  refine (mixedOutcome_dirac _ (𝒯.payoffTypes τ)).trans ?_
  exact congrArg M.mixedOutcome (funext fun i => hσ i _ _ (hr i _))

/-- **Proposition 10.3** (Börgers, p. 180). Let `σ` be a belief-independent Bayesian equilibrium of
the mechanism `M`, and let `r i θᵢ` be some type with payoff type `θᵢ`, for every payoff type. Then
reporting the payoff type truthfully is a Bayesian equilibrium of the reduced direct mechanism, and
for every type vector the two equilibria give the same lottery over alternatives. -/
theorem proposition_10_3 (h : IsBayesianEquilibrium u 𝒯 M σ) (hσ : IsBeliefIndependent 𝒯 σ)
    {r : (i : ι) → Θ i → T i} (hr : ∀ i x, 𝒯.payoffType i (r i x) = x) :
    IsBayesianEquilibrium u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) ∧
      ∀ τ, (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, outcomeAt_reducedOf hσ hr⟩
  have key : ∀ y, interimUtility u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) i x (dirac y) =
      interimUtility u 𝒯 M σ i x (σ i (r i y)) := fun y => by
    unfold interimUtility
    simp only [mixedOutcome_reducedOf hσ hr]
  rw [show truthfulReduced 𝒯 i x = dirac (𝒯.payoffType i x) from rfl, key, key,
    hσ i (r i (𝒯.payoffType i x)) x (hr i _)]
  exact h i x _

/-! ## Ex post equilibria -/

/-- For belief-independent strategies the interim utility of a type which is certain of the payoff
types of the others is the ex post utility. -/
theorem interimUtility_of_certain (hσ : IsBeliefIndependent 𝒯 σ) {i : ι} {τ : (i : ι) → T i}
    {y : T i} (hy : 𝒯.payoffType i y = 𝒯.payoffType i (τ i))
    (hb : prob (𝒯.belief i y)
      {ζ | 𝒯.payoffTypesOthers i ζ = 𝒯.payoffTypesOthers i (others i τ)} = 1)
    (ν : Lottery (S i)) : interimUtility u 𝒯 M σ i y ν = exPostUtility u 𝒯 M σ i τ ν := by
  rw [prob_eq_one_iff] at hb
  unfold interimUtility exPostUtility
  rw [expect_congr (g := fun _ => expect (M.mixedOutcome (Function.update (σ.at τ) i ν)) fun a =>
    u i a (𝒯.payoffTypes τ)) fun ζ hζ => ?_, expect_const]
  have h1 := hb ζ hζ
  have h2 : σ.atOthers i ζ = σ.atOthers i (others i τ) :=
    funext fun j => hσ j _ _ (congrFun h1 j)
  have h3 : 𝒯.payoffTypes (combine i y ζ) = 𝒯.payoffTypes τ := by
    rw [𝒯.payoffTypes_combine, h1, hy, ← 𝒯.payoffTypes_combine, combine_self]
  rw [h2, h3, StrategyProfile.update_at]

/-- **Proposition 10.4** (Börgers, pp. 180-181). Let `σ` be a belief-independent Bayesian
equilibrium of the mechanism `M` on a type space with a large variety of certainties. Then `σ` is an
ex post Bayesian equilibrium; truthful reports are an ex post Bayesian equilibrium of the reduced
direct mechanism of Proposition 10.3; and the two equilibria give the same lottery for every type
vector. -/
theorem proposition_10_4 (h : IsBayesianEquilibrium u 𝒯 M σ) (hσ : IsBeliefIndependent 𝒯 σ)
    (hv : 𝒯.LargeVarietyOfCertainties) :
    IsExPostEquilibrium u 𝒯 M σ ∧
      ∀ r : (i : ι) → Θ i → T i, (∀ i x, 𝒯.payoffType i (r i x) = x) →
        IsExPostEquilibrium u 𝒯 (reducedOf 𝒯 M σ r) (truthfulReduced 𝒯) ∧
          ∀ τ, (reducedOf 𝒯 M σ r).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  have key : ∀ {S' : ι → Type _} {M' : Mechanism S' A} {σ' : StrategyProfile T S'},
      IsBayesianEquilibrium u 𝒯 M' σ' → IsBeliefIndependent 𝒯 σ' →
        IsExPostEquilibrium u 𝒯 M' σ' := by
    intro S' M' σ' h' hσ'
    refine ⟨h', fun i τ ν => ?_⟩
    obtain ⟨y, hy, hb⟩ := hv i (𝒯.payoffType i (τ i)) (𝒯.payoffTypesOthers i (others i τ))
    rw [← interimUtility_of_certain hσ' hy hb, ← interimUtility_of_certain hσ' hy hb,
      ← hσ' i y (τ i) hy]
    exact h' i y ν
  refine ⟨key h hσ, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := proposition_10_3 h hσ hr
  refine ⟨?_, h2⟩
  refine isExPostEquilibrium_iff.2 fun i τ ν => ?_
  obtain ⟨y, hy, hb⟩ := hv i (𝒯.payoffType i (τ i)) (𝒯.payoffTypesOthers i (others i τ))
  have hσ' : IsBeliefIndependent 𝒯 (truthfulReduced 𝒯) := fun i x y hxy => by
    simp only [truthfulReduced, hxy]
  rw [← interimUtility_of_certain hσ' hy hb, ← interimUtility_of_certain hσ' hy hb,
    ← hσ' i y (τ i) hy]
  exact h1 i y ν

/-- Propositions 10.3 and 10.4 for the space of finite types: there the construction is always
possible. -/
theorem proposition_10_4_finite_types {hΘ : ∀ i, Nonempty (Θ i)}
    {σ : StrategyProfile (FiniteType Θ) S}
    (h : IsBayesianEquilibrium u (finiteTypes hΘ) M σ)
    (hσ : IsBeliefIndependent (finiteTypes hΘ) σ) :
    IsExPostEquilibrium u (finiteTypes hΘ) M σ ∧ ∃ G : ReducedMechanism Θ A,
      IsExPostEquilibrium u (finiteTypes hΘ) G (truthfulReduced (finiteTypes hΘ)) ∧
        ∀ τ, G.outcomeAt (truthfulReduced (finiteTypes hΘ)) τ = M.outcomeAt σ τ := by
  obtain ⟨r, hr⟩ := (claim_10_6_choice_iff (finiteTypes hΘ)).2
    finiteTypes_isBeliefComplete.everyPayoffType
  have h1 := proposition_10_4 h hσ finiteTypes_largeVariety
  exact ⟨h1.1, _, h1.2 r hr⟩

/-! ## Mechanisms with and without belief-independent equilibria -/

/-- The mechanism for two agents in which the first agent chooses one of two alternatives. -/
noncomputable def firstChooses : Mechanism (fun _ : Fin 2 => Bool) Bool where
  nonempty _ := ⟨true⟩
  outcome s := dirac (s 0)

theorem expect_firstChooses (m : Fin 2 → Lottery Bool) (f : Bool → ℝ) :
    expect (firstChooses.mixedOutcome m) f = expect (m 0) f := by
  have h := expect_independent_combine 0 (m 0) (others 0 m) fun s => expect (dirac (s 0)) f
  rw [combine_self] at h
  rw [Mechanism.mixedOutcome, expect_bind]
  refine h.trans ?_
  simp

/-- The utility of the first agent is one if the alternative is the payoff type of the agent `k`,
and zero otherwise; the second agent does not care. -/
noncomputable def matchUtility (k i : Fin 2) (a : Bool) (θ : Fin 2 → Bool) : ℝ :=
  if i = 0 then if a = θ k then 1 else 0 else 0

/-- Most mechanisms have no belief-independent equilibrium (Börgers, p. 180). An example: if the
first agent wants to choose the alternative which is the payoff type of the *second* agent, then the
mechanism `firstChooses` has no belief-independent Bayesian equilibrium on any type space with a
large variety of certainties, although it is a finite mechanism, for which equilibria exist on the
space of finite types by Proposition 10.5. -/
theorem claim_10_6_guessing {T : Fin 2 → Type*} {𝒯 : TypeSpace (fun _ => Bool) T}
    (hv : 𝒯.LargeVarietyOfCertainties) : ¬ ∃ σ : StrategyProfile T fun _ => Bool,
      IsBayesianEquilibrium (matchUtility 1) 𝒯 firstChooses σ ∧ IsBeliefIndependent 𝒯 σ := by
  rintro ⟨σ, h, hσ⟩
  have h1 := (proposition_10_4 h hσ hv).1.2
  have h2 : ∀ b : Bool, ∃ τ : (i : Fin 2) → T i, 𝒯.payoffTypes τ = fun _ => b := fun b => by
    choose τ hτ using fun i => hv.everyPayoffType i b
    exact ⟨τ, funext hτ⟩
  have h3 : ∀ b : Bool, ∀ τ : (i : Fin 2) → T i, 𝒯.payoffTypes τ = (fun _ => b) →
      1 ≤ (σ 0 (τ 0)).weights b := by
    intro b τ hτ
    have h4 := h1 0 τ (dirac b)
    unfold exPostUtility at h4
    rw [expect_firstChooses, expect_firstChooses, hτ, Function.update_self,
      Function.update_self, expect_dirac] at h4
    simp only [matchUtility, ↓reduceIte] at h4
    rwa [expect_single] at h4
  obtain ⟨τ, hτ⟩ := h2 true
  -- the first agent has the same type as in `τ`, the second one has the payoff type `false`
  obtain ⟨y, hy⟩ := hv.everyPayoffType 1 false
  have h5 := h1 0 (Function.update τ 1 y) (dirac false)
  unfold exPostUtility at h5
  rw [expect_firstChooses, expect_firstChooses, 𝒯.payoffTypes_update, hτ, hy,
    Function.update_self, Function.update_self, expect_dirac] at h5
  simp only [matchUtility, ↓reduceIte, Function.update_self] at h5
  rw [expect_single, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h5
  have h6 := h3 true τ hτ
  have h7 := (σ 0 (τ 0)).total_of_fintype
  rw [Fintype.sum_bool] at h7
  linarith

/-- If the first agent wants to choose his *own* payoff type, then the choice of the own payoff type
is a belief-independent Bayesian equilibrium of `firstChooses` on every type space. So the
hypotheses of Propositions 10.3 and 10.4 can be satisfied by an equilibrium in which behaviour
varies with the payoff type. -/
theorem claim_10_6_own_type {T : Fin 2 → Type*} (𝒯 : TypeSpace (fun _ => Bool) T) :
    IsBayesianEquilibrium (matchUtility 0) 𝒯 firstChooses (truthfulReduced 𝒯) ∧
      IsBeliefIndependent 𝒯 (truthfulReduced 𝒯) := by
  refine ⟨(isExPostEquilibrium_iff.2 fun i τ ν => ?_).1, fun i x y hxy => by
    simp only [truthfulReduced, hxy]⟩
  unfold exPostUtility
  by_cases hi : i = 0
  · subst hi
    rw [expect_firstChooses, expect_firstChooses, Function.update_self, Function.update_self]
    refine (expect_mono (g := fun _ => 1) fun a _ => ?_).trans ?_
    · unfold matchUtility
      split_ifs <;> norm_num
    · rw [expect_const]
      simp [truthfulReduced, matchUtility]
  · simp [matchUtility, hi]

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of Bayesian equilibria of finite mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.5 (pp. 181-182) and
Problem 10.13 (a) (p. 203), which asks for a formal version of the book's proof.

* `exists_equilibrium_extension`: the step of the book's induction. Let `σ₀` be an equilibrium on a
  belief-closed subset `D`, and let `C` be a finite belief-closed subset. Keep the choices of the
  types in `D` fixed. Nash's theorem, applied to the finite game whose players are the types in `C`,
  gives an equilibrium on `D ∪ C`.
* `proposition_10_5_general`: every finite mechanism has a Bayesian equilibrium on every type space
  in which each type vector lies in a finite belief-closed subset.
* `proposition_10_5`: the case of the space of finite types. `problem_10_a` is the same statement.
* `claim_10_6_smallest`: the facts about smallest belief-closed subsets with which the book starts.

The book proceeds by induction on the number of elements of the smallest belief-closed subset. This
is right, also for uncountably many types: in every step the choices for the different smallest
subsets do not interfere, and can be made at the same time with the axiom of choice. Here Zorn's
lemma replaces the induction: a maximal pair of a belief-closed subset and an equilibrium on it must
be an equilibrium for all types.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-! ## Compound independent choices -/

theorem bind_weights {X Y : Type*} (μ : Lottery X) (k : X → Lottery Y) (y : Y) :
    (bind μ k).weights y = expect μ fun x => (k x).weights y := by
  classical
  rw [← expect_single, expect_bind]
  simp only [expect_single]

theorem bind_const {X Y : Type*} (μ : Lottery X) (ν : Lottery Y) : bind μ (fun _ => ν) = ν :=
  lottery_ext_expect fun f => by rw [expect_bind, expect_const]

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*} [Fintype ι] [DecidableEq ι]

/-- For every agent `j` and every type `x` in the finite set `K j` a strategy is drawn from
`m (j, x)`, independently. If only the strategies of the types `τ j` are used, and are transformed
with the kernels `κ`, the result is a vector of independent draws. -/
theorem independent_bind {K : ι → Type*} [∀ j, Fintype (K j)] [DecidableEq (Σ j, K j)]
    [∀ j, Finite (S j)] (m : (p : Σ j, K j) → Lottery (S p.1))
    (κ : (p : Σ j, K j) → S p.1 → Lottery (S p.1)) (τ : (j : ι) → K j) :
    independent (fun j => bind (m ⟨j, τ j⟩) (κ ⟨j, τ j⟩)) =
      bind (independent m) fun s => independent fun j => κ ⟨j, τ j⟩ (s ⟨j, τ j⟩) := by
  classical
  have := fun j => Fintype.ofFinite (S j)
  refine Convexity.StdSimplex.ext (Finsupp.ext fun t => ?_)
  let φ : (p : Σ j, K j) → S p.1 → ℝ :=
    fun p y => if p.2 = τ p.1 then (κ p y).weights (t p.1) else 1
  have h1 : ∀ s : (p : Σ j, K j) → S p.1,
      ∏ j, (κ ⟨j, τ j⟩ (s ⟨j, τ j⟩)).weights (t j) = ∏ p, φ p (s p) := by
    intro s
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [φ]
    rw [Finset.prod_ite_eq' Finset.univ (τ j) fun x => (κ ⟨j, x⟩ (s ⟨j, x⟩)).weights (t j)]
    simp
  rw [bind_weights, expect_eq_sum]
  simp only [independent_weights, h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (p : Σ j, K j) y => (m p).weights y * φ p y, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_single (τ j)]
  · rw [bind_weights, expect_eq_sum]
    simp [φ]
  · intro x _ hx
    simp [φ, hx]
  · simp

/-! ## Expected utility depends only on the types which are considered possible -/

variable {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T} {M : Mechanism S A}

/-- On a belief-closed subset expected utility depends only on the strategies of the types in this
subset. -/
theorem interimUtility_congr {D : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D)
    {σ σ' : StrategyProfile T S} (h : ∀ i, ∀ x ∈ D i, σ i x = σ' i x) {i : ι} {x : T i}
    (hx : x ∈ D i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν = interimUtility u 𝒯 M σ' i x ν := by
  rw [TypeSpace.isBeliefClosed_iff] at hD
  refine expect_congr fun η hη => ?_
  have : σ.atOthers i η = σ'.atOthers i η := funext fun j => h j _ (hD i x hx η hη j)
  rw [this]

/-- Expected utility from a strategy does not depend on the strategies of the own types. -/
theorem interimUtility_congr_others {σ σ' : StrategyProfile T S} {i : ι}
    (h : ∀ j, j ≠ i → σ j = σ' j) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν = interimUtility u 𝒯 M σ' i x ν := by
  have : σ.atOthers i = σ'.atOthers i :=
    funext fun η => funext fun j => congrFun (h j j.2) (η j)
  unfold interimUtility
  rw [this]

/-- The expected utility of a type which plays his own strategy. -/
theorem interimUtility_self (σ : StrategyProfile T S) (i : ι) (x : T i) :
    interimUtility u 𝒯 M σ i x (σ i x) = expect (𝒯.belief i x) fun η =>
      expect (independent (σ.at (combine i x η))) fun s =>
        expect (M.outcome s) fun a => u i a (𝒯.payoffTypes (combine i x η)) := by
  unfold interimUtility
  simp only [← StrategyProfile.at_combine, Mechanism.mixedOutcome, expect_bind]

/-! ## The game played by the types of a finite belief-closed subset -/

omit [Fintype ι] [DecidableEq ι] in
/-- The strategies used in the step of the proof: the types in `C` which are not in `D` play
according to `m`, all other types according to `σ₀`. -/
noncomputable def patch (σ₀ : StrategyProfile T S) (D C : (i : ι) → Set (T i))
    (m : (p : Σ i, C i) → Lottery (S p.1)) : StrategyProfile T S := by
  classical
  exact fun i x => if h : x ∈ C i then
    bind (m ⟨i, x, h⟩) (if x ∈ D i then fun _ => σ₀ i x else dirac) else σ₀ i x

omit [Fintype ι] [DecidableEq ι] in
theorem patch_of_mem {σ₀ : StrategyProfile T S} {D C : (i : ι) → Set (T i)}
    {m : (p : Σ i, C i) → Lottery (S p.1)} {i : ι} {x : T i} (hx : x ∈ D i) :
    patch σ₀ D C m i x = σ₀ i x := by
  unfold patch
  by_cases h : x ∈ C i
  · simp only [h, hx, ↓reduceDIte, ↓reduceIte, bind_const]
  · simp only [h, ↓reduceDIte]

omit [Fintype ι] [DecidableEq ι] in
theorem patch_of_notMem {σ₀ : StrategyProfile T S} {D C : (i : ι) → Set (T i)}
    {m : (p : Σ i, C i) → Lottery (S p.1)} {i : ι} {x : T i} (hx : x ∉ D i) (hC : x ∈ C i) :
    patch σ₀ D C m i x = m ⟨i, x, hC⟩ := by
  unfold patch
  simp only [hC, hx, ↓reduceDIte, ↓reduceIte, bind_dirac]

/-- Expected utility in the finite game: the types in `C` draw their strategies independently. -/
theorem interimUtility_patch {D C : (i : ι) → Set (T i)} (hC : 𝒯.IsBeliefClosed C)
    [∀ i, Fintype (C i)] [DecidableEq (Σ i, C i)] [∀ i, Finite (S i)] (σ₀ : StrategyProfile T S)
    (m : (p : Σ i, C i) → Lottery (S p.1)) (i : ι) (x : C i) :
    interimUtility u 𝒯 M (patch σ₀ D C m) i x (patch σ₀ D C m i x) =
      expect (independent m) fun s =>
        interimUtility u 𝒯 M (patch σ₀ D C fun p => dirac (s p)) i x
          (patch σ₀ D C (fun p => dirac (s p)) i x) := by
  classical
  rw [TypeSpace.isBeliefClosed_iff] at hC
  simp only [interimUtility_self]
  rw [expect_comm]
  refine expect_congr fun η hη => ?_
  -- all types which occur are in `C`
  have hτ : ∀ j, combine i (x : T i) η j ∈ C j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · rw [combine_ne _ _ _ hj]; exact hC i x x.2 η hη ⟨j, hj⟩
  let κ : (p : Σ j, C j) → S p.1 → Lottery (S p.1) :=
    fun p => if (p.2 : T p.1) ∈ D p.1 then fun _ => σ₀ p.1 p.2 else dirac
  have h1 : ∀ m' : (p : Σ j, C j) → Lottery (S p.1), (patch σ₀ D C m').at (combine i x η) =
      fun j => bind (m' ⟨j, _, hτ j⟩) (κ ⟨j, _, hτ j⟩) := by
    intro m'
    funext j
    simp only [StrategyProfile.at, patch, hτ j, ↓reduceDIte, κ]
  have h2 := independent_bind m κ fun j => ⟨_, hτ j⟩
  simp only [h1, dirac_bind]
  rw [h2, expect_bind]

/-- **The induction step of the proof of Proposition 10.5** (Börgers, p. 182). Let the strategies
`σ₀` be an equilibrium on the belief-closed subset `D`, and let `C` be a finite belief-closed
subset. Then there is an equilibrium on `D ∪ C` in which the types in `D` play according to `σ₀`. -/
theorem exists_equilibrium_extension [∀ i, Finite (S i)] {σ₀ : StrategyProfile T S}
    {D C : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D)
    (h₀ : IsBayesianEquilibriumOn u 𝒯 M σ₀ D) (hC : 𝒯.IsBeliefClosed C)
    (hfin : ∀ i, (C i).Finite) :
    ∃ σ : StrategyProfile T S, (∀ i, ∀ x ∈ D i, σ i x = σ₀ i x) ∧
      IsBayesianEquilibriumOn u 𝒯 M σ fun i => D i ∪ C i := by
  classical
  have := fun i => Fintype.ofFinite (S i)
  have := fun i => (hfin i).fintype
  have := M.nonempty
  -- the game in which every type in `C` is a player
  let N : MWG.NoncooperativeGames.NormalForm (Σ i, C i) fun p => S p.1 :=
    { payoff := fun p s => interimUtility u 𝒯 M (patch σ₀ D C fun q => dirac (s q)) p.1 p.2
        (patch σ₀ D C (fun q => dirac (s q)) p.1 p.2) }
  have hN : ∀ (m : (p : Σ i, C i) → Lottery (S p.1)) (p : Σ i, C i),
      N.mixedPayoff (fun q => (m q).weights) p =
        interimUtility u 𝒯 M (patch σ₀ D C m) p.1 p.2 (patch σ₀ D C m p.1 p.2) := by
    intro m p
    rw [interimUtility_patch hC, expect_eq_sum]
    rfl
  obtain ⟨w, hw, hnash⟩ := MWG.SimultaneousMoveGames.proposition_8_D_2 N
  let m : (p : Σ i, C i) → Lottery (S p.1) := fun p => lotteryOf (w p) (hw p).1 (hw p).2
  refine ⟨patch σ₀ D C m, fun i x hx => patch_of_mem hx,
    isBayesianEquilibriumOn_iff_pure.2 fun i x hx s => ?_⟩
  by_cases hxD : x ∈ D i
  · have hcongr : ∀ i, ∀ x ∈ D i, patch σ₀ D C m i x = σ₀ i x := fun i x hx => patch_of_mem hx
    rw [interimUtility_congr hD hcongr hxD, interimUtility_congr hD hcongr hxD, hcongr i x hxD]
    exact h₀ i x hxD _
  · have hxC : x ∈ C i := hx.resolve_left hxD
    let p : Σ i, C i := ⟨i, x, hxC⟩
    have h1 := hnash p (dirac s).weights
      ⟨fun _ => Convexity.StdSimplex.weights_nonneg _, (dirac s).total_of_fintype⟩
    have h2 : Function.update w p ⇑(dirac s).weights =
        fun q => ⇑(Function.update m p (dirac s) q).weights := by
      funext q
      by_cases hq : q = p
      · subst hq; simp
      · rw [Function.update_of_ne hq, Function.update_of_ne hq]; rfl
    rw [h2, hN, show w = fun q => ⇑(m q).weights from rfl, hN] at h1
    have h3 : patch σ₀ D C (Function.update m p (dirac s)) i x = dirac s := by
      rw [patch_of_notMem hxD hxC]
      exact Function.update_self p (dirac s) m
    have h4 : ∀ j, j ≠ i →
        patch σ₀ D C (Function.update m p (dirac s)) j = patch σ₀ D C m j := by
      intro j hj
      funext y
      unfold patch
      by_cases hy : y ∈ C j
      · have hne : (⟨j, y, hy⟩ : Σ i, C i) ≠ p := fun h => hj (congrArg Sigma.fst h)
        simp only [hy, ↓reduceDIte, Function.update_of_ne hne]
      · simp only [hy, ↓reduceDIte]
    change interimUtility u 𝒯 M _ i x (patch σ₀ D C (Function.update m p (dirac s)) i x) ≤ _ at h1
    rw [h3, interimUtility_congr_others h4] at h1
    exact h1

/-! ## Proposition 10.5 -/

/-- **Proposition 10.5** (Börgers, pp. 181-182) for every type space with the property which the
proof uses: if every type vector lies in a finite belief-closed subset, then every finite mechanism
has a Bayesian equilibrium in mixed strategies. The sets of types may be infinite, also
uncountable. -/
theorem proposition_10_5_general [∀ i, Finite (S i)] (h𝒯 : 𝒯.IsLocallyFinite)
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile T S, IsBayesianEquilibrium u 𝒯 M σ := by
  classical
  -- equilibria on belief-closed subsets, ordered by extension
  let P := {p : ((i : ι) → Set (T i)) × StrategyProfile T S //
    𝒯.IsBeliefClosed p.1 ∧ IsBayesianEquilibriumOn u 𝒯 M p.2 p.1}
  let r : P → P → Prop := fun p q =>
    (∀ i, p.1.1 i ⊆ q.1.1 i) ∧ ∀ i, ∀ x ∈ p.1.1 i, q.1.2 i x = p.1.2 i x
  let σ₁ : StrategyProfile T S := fun i _ => dirac (M.nonempty i).some
  obtain ⟨p, hp⟩ : ∃ p : P, ∀ q, r p q → r q p := by
    refine exists_maximal_of_chains_bounded (r := r) (fun c hc => ?_) fun {p q s} hpq hqs =>
      ⟨fun i => (hpq.1 i).trans (hqs.1 i), fun i x hx =>
        (hqs.2 i x (hpq.1 i hx)).trans (hpq.2 i x hx)⟩
    -- the union of a chain
    let D : (i : ι) → Set (T i) := fun i => ⋃ p : c, p.1.1.1 i
    let σ : StrategyProfile T S := fun i x =>
      if h : ∃ p : c, x ∈ p.1.1.1 i then h.choose.1.1.2 i x else σ₁ i x
    have hσ : ∀ p ∈ c, ∀ i, ∀ x ∈ p.1.1 i, σ i x = p.1.2 i x := by
      intro p hpc i x hx
      have h : ∃ p : c, x ∈ p.1.1.1 i := ⟨⟨p, hpc⟩, hx⟩
      have h1 : σ i x = h.choose.1.1.2 i x := by simp only [σ, h, ↓reduceDIte]
      rw [h1]
      by_cases heq : h.choose.1 = p
      · rw [heq]
      · rcases hc h.choose.2 hpc heq with h2 | h2
        · exact (h2.2 i x h.choose_spec).symm
        · exact h2.2 i x hx
    refine ⟨⟨(D, σ), TypeSpace.isBeliefClosed_iUnion fun p : c => p.1.2.1, ?_⟩, fun p hpc =>
      ⟨fun i x hx => Set.mem_iUnion.2 ⟨⟨p, hpc⟩, hx⟩, hσ p hpc⟩⟩
    intro i x hx ν
    obtain ⟨⟨p, hpc⟩, hx⟩ := Set.mem_iUnion.1 hx
    change interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)
    rw [interimUtility_congr p.2.1 (hσ p hpc) hx, interimUtility_congr p.2.1 (hσ p hpc) hx,
      hσ p hpc i x hx]
    exact p.2.2 i x hx ν
  -- a maximal equilibrium is an equilibrium for all types
  refine ⟨p.1.2, fun i x ν => ?_⟩
  obtain ⟨C, hC, hfin, hmem⟩ := h𝒯 (Function.update (fun j => (𝒯.nonempty j).some) i x)
  obtain ⟨σ, hσ, heq⟩ := exists_equilibrium_extension p.2.1 p.2.2 hC hfin
  have hclosed : 𝒯.IsBeliefClosed fun i => p.1.1 i ∪ C i := by
    have h1 := p.2.1
    rw [TypeSpace.isBeliefClosed_iff] at h1 hC ⊢
    rintro i x (hx | hx) η hη j
    exacts [Or.inl (h1 i x hx η hη j), Or.inr (hC i x hx η hη j)]
  have h1 := (hp ⟨(_, σ), hclosed, heq⟩ ⟨fun i => Set.subset_union_left, hσ⟩).1 i
  have hx : x ∈ C i := by simpa using hmem i
  exact p.2.2 i x (h1 (Or.inr hx)) ν

/-- **Proposition 10.5** (Börgers, p. 181). Every finite mechanism has at least one Bayesian
equilibrium in mixed strategies on the space of finite types. -/
theorem proposition_10_5 [∀ i, Finite (S i)] (hΘ : ∀ i, Nonempty (Θ i))
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile (FiniteType Θ) S, IsBayesianEquilibrium u (finiteTypes hΘ) M σ :=
  proposition_10_5_general finiteTypes_isLocallyFinite u M

/-- Every finite mechanism has a Bayesian equilibrium on every finite type space. -/
theorem proposition_10_5_finite [∀ i, Finite (S i)] [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T)
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile T S, IsBayesianEquilibrium u 𝒯 M σ :=
  proposition_10_5_general 𝒯.isLocallyFinite_of_finite u M

/-- **Problem 10.13 (a)** (Börgers, p. 203): a complete proof of Proposition 10.5, for the space of
finite types. -/
theorem problem_10_a [∀ i, Finite (S i)] (hΘ : ∀ i, Nonempty (Θ i))
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile (FiniteType Θ) S, IsBayesianEquilibrium u (finiteTypes hΘ) M σ :=
  proposition_10_5 hΘ u M

/-! ## Smallest belief-closed subsets -/

omit [Fintype ι] [DecidableEq ι] in
/-- The intersection of belief-closed subsets is belief-closed (Börgers, p. 181). -/
theorem isBeliefClosed_iInter {K : Type*} {C : K → (i : ι) → Set (T i)}
    (h : ∀ k, 𝒯.IsBeliefClosed (C k)) : 𝒯.IsBeliefClosed fun i => ⋂ k, C k i := by
  simp only [TypeSpace.isBeliefClosed_iff] at h ⊢
  exact fun i x hx η hη j => Set.mem_iInter.2 fun k => h k i x (Set.mem_iInter.1 hx k) η hη j

omit [Fintype ι] [DecidableEq ι] in
/-- The intersection of all belief-closed subsets which contain the type vector `τ`. -/
def smallestClosed (𝒯 : TypeSpace Θ T) (τ : (i : ι) → T i) (i : ι) : Set (T i) :=
  ⋂ C : {C : (i : ι) → Set (T i) // 𝒯.IsBeliefClosed C ∧ ∀ i, τ i ∈ C i}, C.1 i

omit [Fintype ι] [DecidableEq ι] in
/-- There is a smallest belief-closed subset which contains the type vector `τ`; it is finite if `τ`
lies in some finite belief-closed subset (Börgers, p. 181). -/
theorem claim_10_6_smallest (𝒯 : TypeSpace Θ T) (τ : (i : ι) → T i) :
    𝒯.IsBeliefClosed (smallestClosed 𝒯 τ) ∧ (∀ i, τ i ∈ smallestClosed 𝒯 τ i) ∧
      (∀ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C → (∀ i, τ i ∈ C i) →
        ∀ i, smallestClosed 𝒯 τ i ⊆ C i) ∧
      (𝒯.IsLocallyFinite → ∀ i, (smallestClosed 𝒯 τ i).Finite) := by
  have hmin : ∀ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C → (∀ i, τ i ∈ C i) →
      ∀ i, smallestClosed 𝒯 τ i ⊆ C i := fun C hC hτ i => Set.iInter_subset_of_subset
    ⟨C, hC, hτ⟩ subset_rfl
  refine ⟨isBeliefClosed_iInter fun C => C.2.1, fun i => Set.mem_iInter.2 fun C => C.2.2 i, hmin,
    fun h i => ?_⟩
  obtain ⟨C, hC, hfin, hτ⟩ := h τ
  exact (hfin i).subset (hmin C hC hτ i)

/-- Strategies are a Bayesian equilibrium if and only if for every type vector they are an
equilibrium on the smallest belief-closed subset which contains it (Börgers, pp. 181-182). -/
theorem claim_10_6_equilibrium_iff (𝒯 : TypeSpace Θ T) (σ : StrategyProfile T S) :
    IsBayesianEquilibrium u 𝒯 M σ ↔
      ∀ τ, IsBayesianEquilibriumOn u 𝒯 M σ (smallestClosed 𝒯 τ) := by
  refine ⟨fun h τ i x _ => h i x, fun h i x => ?_⟩
  refine h (Function.update (fun j => (𝒯.nonempty j).some) i x) i x ?_
  simpa using (claim_10_6_smallest 𝒯 (Function.update (fun j => (𝒯.nonempty j).some) i x)).2.1 i

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Belief revelation

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.6 and its discussion
(pp. 183-185), for agents with quasi-linear, possibly interdependent utilities `uᵢ(a, θ) - tᵢ`.

* `proposition_10_6`: on a finite type space in which no belief of an agent is a convex combination
  of his other beliefs, only the incentive constraints between types with *the same* belief matter:
  the payments can be changed, without changing interim expected payments, so that the mechanism
  becomes Bayesian incentive-compatible. The book only sketches the proof. `proposition_10_6_iff`
  adds that the constraints between types with the same belief are also necessary.
* `exists_scoring`: payments which reveal beliefs. The book uses Farkas's lemma; here the belief is
  separated from the convex hull of the other beliefs.
* `claim_10_7_utility_unchanged`, `claim_10_7_expected_payment`: interim utilities do not change,
  and with a common prior the expected payments do not change either (pp. 184-185).
* `claim_10_7_no_full_extraction`: types with the same belief and different values prevent full
  extraction of the surplus (p. 185).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*} {A : Type*} {𝒯 : TypeSpace Θ T}

/-! ## Payments which reveal beliefs -/

theorem expect_mix {X : Type*} (μ ν : Lottery X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : X → ℝ) :
    expect (Convexity.StdSimplex.duple μ ν ha hb hab).join f = a * expect μ f + b * expect ν f := by
  classical
  rw [expect_join]
  unfold expect
  rw [Convexity.StdSimplex.weights_duple, Finsupp.sum_add_index' (by simp) (by intros; ring)]
  simp

/-- **Revelation of beliefs** (Börgers, p. 184). If the belief `β` is not a convex combination of
the other beliefs which agent `i` may hold, there are payments, as a function of the types of the
others, with expected value zero under `β` and positive expected value under every other belief of
`i`. -/
theorem exists_scoring [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent) (i : ι)
    (x : T i) : ∃ z : Others T i → ℝ, expect (𝒯.belief i x) z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ 𝒯.belief i x → 0 < expect (𝒯.belief i y) z := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (T i)
  let vec : T i → Others T i → ℝ := fun y o => (𝒯.belief i y).weights o
  let K : Set (Others T i → ℝ) := {b | ∃ w : Lottery (T i),
    (∀ y ∈ w.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) ∧
      ∀ o, b o = expect w fun y => vec y o}
  have hconv : Convex ℝ K := by
    rintro b ⟨w, hw, hb⟩ b' ⟨w', hw', hb'⟩ s s' hs hs' hss
    refine ⟨(Convexity.StdSimplex.duple w w' hs hs' hss).join, fun y hy => ?_, fun o => ?_⟩
    · by_contra hne
      have h0 : ∀ v : Lottery (T i), (∀ y ∈ v.weights.support, 𝒯.belief i y ≠ 𝒯.belief i x) →
          expect v (fun y' => if y' = y then 1 else 0) = 0 := fun v hv => by
        rw [expect_single]
        by_contra h1
        exact hv y (Finsupp.mem_support_iff.2 h1) hne
      have h2 := expect_mix w w' hs hs' hss fun y' => if y' = y then 1 else 0
      rw [h0 w hw, h0 w' hw', expect_single] at h2
      exact Finsupp.mem_support_iff.1 hy (by simpa using h2)
    · rw [expect_mix, ← hb, ← hb']
      simp
  let G : Set (Others T i → ℝ) := vec '' {y | 𝒯.belief i y ≠ 𝒯.belief i x}
  have hGK : convexHull ℝ G ⊆ K := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨dirac y, fun y' hy' => ?_, fun o => by rw [expect_dirac]⟩
    rw [mem_support_dirac.1 hy']
    exact hy
  have hx : vec x ∉ convexHull ℝ G := by
    intro hmem
    obtain ⟨w, hw, hb⟩ := hGK hmem
    refine h i x ⟨w, hw, lottery_ext_expect fun f => ?_⟩
    rw [expect_bind, expect_eq_sum]
    have h1 : ∀ o, (𝒯.belief i x).weights o = expect w fun y => (𝒯.belief i y).weights o := hb
    simp only [h1, expect_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hclosed : IsClosed (convexHull ℝ G) :=
    ((Set.toFinite G).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, c, hfx, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ G) hclosed hx
  have hlin : ∀ y, expect (𝒯.belief i y) (fun o => f (Pi.single o 1)) = f (vec y) := by
    intro y
    rw [expect_eq_sum, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext o'
    simp [Pi.single_apply, eq_comm]
  refine ⟨fun o => f (Pi.single o 1) - f (vec x), ?_, fun y hy => ?_⟩
  · rw [expect_sub, hlin, expect_const, sub_self]
  · rw [expect_sub, hlin, expect_const]
    have := hf (vec y) (subset_convexHull ℝ G ⟨y, hy, rfl⟩)
    linarith

/-! ## Proposition 10.6 -/

variable [DecidableEq ι] {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
  {t : ι → ((i : ι) → T i) → ℝ}

/-- Condition (ii) of Proposition 10.6 (Börgers, p. 183): no type gains by pretending to be another
type with the same belief. -/
def IsPayoffTypeIC (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (q : ((i : ι) → T i) → A) (t : ι → ((i : ι) → T i) → ℝ) : Prop :=
  ∀ i x y, 𝒯.belief i x = 𝒯.belief i y →
    reportUtility u 𝒯 q t i x y ≤ reportUtility u 𝒯 q t i x x

/-- The interim expected payment after a report depends only on the belief of the reporting type. -/
theorem interimPayment_congr {i : ι} {x y : T i} (h : 𝒯.belief i x = 𝒯.belief i y) (r : T i) :
    interimPayment 𝒯 t i x r = interimPayment 𝒯 t i y r := by
  unfold interimPayment
  rw [h]

/-- **Proposition 10.6** (Börgers, p. 183). Consider a finite type space such that (i) for every
agent no element of the set of beliefs which he may hold is a convex combination of the other
elements, and a direct mechanism `(q, t)` such that (ii) no type gains by pretending to be another
type with the same belief. Then there are payments `t'` such that `(q, t')` is Bayesian
incentive-compatible, and such that the interim expected payments of all types are the same in the
two mechanisms. The alternative implemented is `q τ` in both. -/
theorem proposition_10_6 [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent)
    (hIC : IsPayoffTypeIC u 𝒯 q t) :
    ∃ t' : ι → ((i : ι) → T i) → ℝ, IsBayesianIC u 𝒯 q t' ∧
      ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x := by
  classical
  -- the payments for the revelation of beliefs depend only on the reported belief
  have hz : ∀ i, ∀ β : Set.range (𝒯.belief i), ∃ z : Others T i → ℝ, expect β.1 z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ β.1 → 0 < expect (𝒯.belief i y) z := by
    rintro i ⟨_, x, rfl⟩
    exact exists_scoring h i x
  choose Z hZ0 hZ using hz
  let z : (i : ι) → T i → Others T i → ℝ := fun i x => Z i ⟨_, x, rfl⟩
  -- a multiple which outweighs all other gains
  let gain : (Σ i, T i × T i) → ℝ := fun p =>
    (reportUtility u 𝒯 q t p.1 p.2.1 p.2.2 - reportUtility u 𝒯 q t p.1 p.2.1 p.2.1) /
      expect (𝒯.belief p.1 p.2.1) (z p.1 p.2.2)
  obtain ⟨c, hc⟩ := (Set.finite_range gain).bddAbove
  let t' : ι → ((i : ι) → T i) → ℝ := fun i τ => t i τ + c * z i (τ i) (others i τ)
  have hpay : ∀ i x y, interimPayment 𝒯 t' i x y =
      interimPayment 𝒯 t i x y + c * expect (𝒯.belief i x) (z i y) := by
    intro i x y
    simp only [interimPayment, t', combine_same, others_combine]
    rw [expect_add, expect_const_mul]
  have hself : ∀ i x y, 𝒯.belief i x = 𝒯.belief i y → expect (𝒯.belief i x) (z i y) = 0 := by
    intro i x y hxy
    rw [hxy]
    exact hZ0 i ⟨_, y, rfl⟩
  refine ⟨t', fun i x y => ?_, fun i x => by rw [hpay, hself i x x rfl, mul_zero, add_zero]⟩
  have h1 : ∀ y, reportUtility u 𝒯 q t' i x y =
      reportUtility u 𝒯 q t i x y - c * expect (𝒯.belief i x) (z i y) := fun y => by
    rw [reportUtility_eq, reportUtility_eq, hpay]; ring
  rw [h1, h1, hself i x x rfl]
  by_cases hxy : 𝒯.belief i x = 𝒯.belief i y
  · rw [hself i x y hxy]
    simpa using hIC i x y hxy
  · have hpos : 0 < expect (𝒯.belief i x) (z i y) := hZ i ⟨_, y, rfl⟩ x hxy
    have h2 : gain ⟨i, x, y⟩ ≤ c := hc ⟨_, rfl⟩
    have h3 := (div_le_iff₀ hpos).1 h2
    dsimp only at h3
    linarith

/-- Condition (ii) of Proposition 10.6 is also necessary: under condition (i) the interim expected
payments of `(q, t)` are those of some Bayesian incentive-compatible mechanism with the rule `q` if
and only if no type gains by pretending to be another type with the same belief. -/
theorem proposition_10_6_iff [Finite ι] [∀ i, Finite (T i)] (h : 𝒯.BeliefsConvexlyIndependent) :
    (∃ t' : ι → ((i : ι) → T i) → ℝ, IsBayesianIC u 𝒯 q t' ∧
      ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) ↔ IsPayoffTypeIC u 𝒯 q t := by
  refine ⟨?_, proposition_10_6 h⟩
  rintro ⟨t', hIC, hpay⟩ i x y hxy
  have h1 := hIC i x y
  rw [reportUtility_eq, reportUtility_eq, interimPayment_congr hxy, hpay, hpay] at h1
  rw [reportUtility_eq, reportUtility_eq, interimPayment_congr hxy]
  exact h1

/-- If interim expected payments do not change, interim expected utilities do not change (Börgers,
p. 184); in particular individual rationality is preserved. -/
theorem claim_10_7_utility_unchanged {t' : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) :
    (∀ i x, reportUtility u 𝒯 q t' i x x = reportUtility u 𝒯 q t i x x) ∧
      (IsInterimIR u 𝒯 q t' ↔ IsInterimIR u 𝒯 q t) := by
  have h1 : ∀ i x, reportUtility u 𝒯 q t' i x x = reportUtility u 𝒯 q t i x x := fun i x => by
    rw [reportUtility_eq, reportUtility_eq, h]
  exact ⟨h1, by simp only [IsInterimIR, h1]⟩

/-! ## The expected payments under a common prior -/

/-- Under a common prior the expected value of a function of the types can be computed in two steps:
first conditional on the type of agent `i`, then over the types of agent `i`. -/
theorem TypeSpace.IsCommonPrior.expect_eq [Finite ι] {μ : Lottery ((i : ι) → T i)}
    (h : 𝒯.IsCommonPrior μ) (i : ι) [Fintype (T i)] [∀ j, Finite (T j)]
    (f : ((i : ι) → T i) → ℝ) :
    expect μ f = ∑ x, TypeSpace.marginal μ i x *
      expect (𝒯.belief i x) fun η => f (combine i x η) := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (T j) := fun j => Fintype.ofFinite _
  rw [expect_eq_sum, ← (Equiv.piSplitAt i T).symm.sum_comp, Fintype.sum_prod_type]
  simp only [expect_eq_sum, Finset.mul_sum]
  have hfin : ‹∀ j, Fintype (T j)› i = ‹Fintype (T i)› := Subsingleton.elim _ _
  refine Finset.sum_congr (by rw [hfin]) fun x _ => Finset.sum_congr rfl fun η _ => ?_
  change μ.weights (combine i x η) * f (combine i x η) = _
  rw [h.weights_eq i (combine i x η), combine_same, others_combine]
  ring

/-- With a common prior which the designer shares, a change of the payments which keeps the interim
expected payments also keeps the expected payments (Börgers, p. 184). -/
theorem claim_10_7_expected_payment [Finite ι] [∀ i, Finite (T i)]
    {μ : Lottery ((i : ι) → T i)} (hμ : 𝒯.IsCommonPrior μ) {t' : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) (i : ι) :
    expect μ (t' i) = expect μ (t i) := by
  have := Fintype.ofFinite (T i)
  rw [hμ.expect_eq i, hμ.expect_eq i]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (h i x)

/-! ## The limits of surplus extraction -/

/-- **No full extraction** (Börgers, p. 185). Consider a single good and private values, `θᵢ` being
the value of agent `i`, where `q τ i` is the probability with which `i` gets the good. If the types
`x` and `y` of agent `i` have the same belief and `x` has the higher value, then in every Bayesian
incentive-compatible, individually rational mechanism the utility of `x` is at least the difference
of the values times the probability with which `y` expects to get the good. If this probability is
positive, the surplus of `x` is not extracted. -/
theorem claim_10_7_no_full_extraction {𝒯 : TypeSpace (fun _ : ι => ℝ) T}
    {q : ((i : ι) → T i) → ι → ℝ} {t : ι → ((i : ι) → T i) → ℝ}
    (hIC : IsBayesianIC (fun i a θ => θ i * a i) 𝒯 q t)
    (hIR : IsInterimIR (fun i a θ => θ i * a i) 𝒯 q t) {i : ι} {x y : T i}
    (hb : 𝒯.belief i x = 𝒯.belief i y) :
    (𝒯.payoffType i x - 𝒯.payoffType i y) *
        expect (𝒯.belief i y) (fun η => q (combine i y η) i) ≤
      reportUtility (fun i a θ => θ i * a i) 𝒯 q t i x x := by
  have h1 := hIC i x y
  have h2 := hIR i y
  have h3 : ∀ w, 𝒯.belief i w = 𝒯.belief i y → reportUtility (fun i a θ => θ i * a i) 𝒯 q t i w y =
      𝒯.payoffType i w * expect (𝒯.belief i y) (fun η => q (combine i y η) i) -
        interimPayment 𝒯 t i y y := by
    intro w hw
    rw [reportUtility_eq, interimPayment_congr hw, reportValue, hw, ← expect_const_mul]
    simp
  rw [h3 x hb] at h1
  rw [h3 y rfl] at h2
  linarith

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Further claims about type spaces

Börgers, *An Introduction to the Theory of Mechanism Design*, claims in the text of Sections 10.3.3
and 10.4 (pp. 175-176) and note 9 of Chapter 10 (p. 237).

* `claim_10_3_stochastic`: if an agent has two types with the same belief and different payoff
  types, his payoff type is random conditional on the belief types, also when this holds for several
  agents (p. 175).
* `claim_10_3_payoff_irrelevant`: if agents have information about payoff-irrelevant variables
  which are independent of the payoff types, there can be many belief types, but the conditional
  distribution of the payoff types is the same for all of them (p. 175);
  `claim_10_3_payoff_irrelevant_instance` is an example.
* `claim_10_3_of_prior`: every distribution with positive marginal probabilities is the common prior
  of the type space `TypeSpace.ofPrior` (p. 173).
* `claim_10_4_infinite`: the space of finite types is infinite (p. 176).
* `claim_10_12_linear_independence`, `claim_10_12_converse_false`: linearly independent beliefs
  satisfy condition (i) of Proposition 10.6, but not conversely (p. 202 and note 9).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T : ι → Type*} {𝒯 : TypeSpace Θ T}

/-! ## Random payoff types -/

/-- If the type `τ i` and another type of agent `i` have the same belief and different payoff types,
then conditional on the belief types of `τ` the payoff type of `i` is not certain (Börgers, p. 175).
By Proposition 10.1 the payoff types of several such agents are independent. -/
theorem claim_10_3_stochastic {μ : Lottery ((i : ι) → T i)} (hfull : ∀ τ, 0 < μ.weights τ)
    (τ : (i : ι) → T i) {i : ι} {x : T i} (hb : 𝒯.belief i x = 𝒯.belief i (τ i))
    (hp : 𝒯.payoffType i x ≠ 𝒯.payoffType i (τ i)) :
    0 < condProb μ (𝒯.payoffEventAt i (𝒯.payoffType i (τ i)))
        (𝒯.beliefEvent fun j => 𝒯.belief j (τ j)) ∧
      condProb μ (𝒯.payoffEventAt i (𝒯.payoffType i (τ i)))
        (𝒯.beliefEvent fun j => 𝒯.belief j (τ j)) < 1 := by
  classical
  set F := 𝒯.beliefEvent fun j => 𝒯.belief j (τ j) with hF
  set E := 𝒯.payoffEventAt i (𝒯.payoffType i (τ i)) with hE
  have hτF : τ ∈ F := fun _ => rfl
  have hτE : τ ∈ E := rfl
  have hsupp : ∀ σ, σ ∈ μ.weights.support := fun σ => weights_pos_iff.1 (hfull σ)
  have h1 : 0 < prob μ (E ∩ F) := prob_pos_iff.2 ⟨τ, hsupp τ, hτE, hτF⟩
  have h2 : 0 < prob μ F := prob_pos_iff.2 ⟨τ, hsupp τ, hτF⟩
  refine ⟨div_pos h1 h2, (div_lt_one h2).2 ?_⟩
  have hσF : Function.update τ i x ∈ F := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hb
    · rw [Function.update_of_ne hj]
  have hσE : Function.update τ i x ∉ E := fun h => hp (by
    have h' : 𝒯.payoffType i (Function.update τ i x i) = 𝒯.payoffType i (τ i) := h
    rwa [Function.update_self] at h')
  refine expect_lt (fun σ _ => ?_) (hsupp (Function.update τ i x)) ?_
  · exact Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ => zero_le_one) σ
  · rw [Set.indicator_of_notMem fun h => hσE h.1, Set.indicator_of_mem hσF]
    exact zero_lt_one

/-! ## Payoff-irrelevant information -/

theorem lottery_ext_prob {X : Type*} {μ ν : Lottery X} (h : ∀ E, prob μ E = prob ν E) : μ = ν :=
  Convexity.StdSimplex.ext (Finsupp.ext fun x => by
    rw [← prob_singleton μ, ← prob_singleton ν, h])

/-- The distribution of the types `(θᵢ, zᵢ)` if the payoff types are drawn independently from the
lotteries `p i` and the payoff-irrelevant information `z` independently of them from `ρ`. -/
noncomputable def irrelevantPrior [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    (p : (i : ι) → Lottery (Θ i)) (ρ : Lottery ((i : ι) → Z i)) :
    Lottery ((i : ι) → Θ i × Z i) :=
  bind (independent p) fun θ => ρ.map fun z i => (θ i, z i)

theorem expect_irrelevantPrior [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    (p : (i : ι) → Lottery (Θ i)) (ρ : Lottery ((i : ι) → Z i))
    (f : ((i : ι) → Θ i × Z i) → ℝ) : expect (irrelevantPrior p ρ) f =
      expect (independent p) fun θ => expect ρ fun z => f fun i => (θ i, z i) := by
  simp only [irrelevantPrior, expect_bind, expect_map]

/-- **Payoff-irrelevant information** (Börgers, p. 175). Let types be pairs of a payoff type and
some payoff-irrelevant information, with a common prior under which the payoff types are independent
of each other and of the information. Then the belief of an agent depends only on his information,
so there may be many belief types; but for every vector of belief types which occurs the
conditional distribution of the payoff types is the same, namely `∏ᵢ pᵢ(θᵢ)`. -/
theorem claim_10_3_payoff_irrelevant [Fintype ι] [DecidableEq ι] {Z : ι → Type*}
    {p : (i : ι) → Lottery (Θ i)} {ρ : Lottery ((i : ι) → Z i)}
    {𝒯 : TypeSpace Θ fun i => Θ i × Z i} (hpay : ∀ i x, 𝒯.payoffType i x = x.1)
    (h : 𝒯.IsCommonPrior (irrelevantPrior p ρ)) :
    (∀ i x x' z, 𝒯.belief i (x, z) = 𝒯.belief i (x', z)) ∧
      ∀ b, 0 < prob (irrelevantPrior p ρ) (𝒯.beliefEvent b) → ∀ θ : (i : ι) → Θ i,
        condProb (irrelevantPrior p ρ) (𝒯.payoffEvent θ) (𝒯.beliefEvent b) =
          ∏ i, (p i).weights (θ i) := by
  classical
  have hbel : ∀ i x x' z, 𝒯.belief i (x, z) = 𝒯.belief i (x', z) := by
    intro i x x' z
    refine lottery_ext_prob fun E => ?_
    -- the part of the probabilities which does not depend on the own payoff type
    let H : Set (Others (fun i => Θ i × Z i) i) → ℝ := fun E =>
      expect (independent (others i p)) fun η => expect ρ fun ζ =>
        if (fun j : {j // j ≠ i} => (η j, ζ j)) ∈ E ∧ ζ i = z then 1 else 0
    have key : ∀ (y : Θ i) (E : Set (Others (fun i => Θ i × Z i) i)),
        prob (irrelevantPrior p ρ) ({τ | others i τ ∈ E} ∩ {τ | τ i = (y, z)}) =
          (p i).weights y * H E := by
      intro y E
      rw [prob, expect_irrelevantPrior, ← combine_self i p, expect_independent_combine,
        combine_same, ← expect_single, mul_comm, ← expect_const_mul]
      refine congrArg _ (funext fun y' => ?_)
      by_cases hy : y' = y
      · subst hy
        simp only [↓reduceIte, mul_one, H]
        refine congrArg _ (funext fun η => congrArg _ (funext fun ζ => ?_))
        have h1 : others i (fun j => (combine i y' η j, ζ j)) =
            fun j : {j // j ≠ i} => ((η j, ζ j) : Θ j × Z j) :=
          funext fun j => by rw [others_apply, combine_ne _ _ _ j.2]
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, combine_same,
          Prod.mk.injEq, true_and]
      · simp only [hy, ↓reduceIte, mul_zero]
        rw [← expect_const (independent (others i p)) 0]
        refine congrArg _ (funext fun η => ?_)
        rw [← expect_const ρ 0]
        refine congrArg _ (funext fun ζ => ?_)
        simp [hy]
    have hall : ∀ y, TypeSpace.marginal (irrelevantPrior p ρ) i (y, z) =
        (p i).weights y * H Set.univ := by
      intro y
      have hset : {τ : (i : ι) → Θ i × Z i | τ i = (y, z)} =
          {τ | others i τ ∈ (Set.univ : Set (Others (fun i => Θ i × Z i) i))} ∩
            {τ | τ i = (y, z)} := by
        ext τ
        simp
      rw [← key y Set.univ, ← hset]
      rfl
    have hE : ∀ y, prob (𝒯.belief i (y, z)) E = H E / H Set.univ := by
      intro y
      rw [← h.condProb_type i (y, z) E]
      have h1 := h.1 i (y, z)
      rw [hall y] at h1
      change prob _ _ /
        TypeSpace.marginal (T := fun i => Θ i × Z i) (irrelevantPrior p ρ) i (y, z) = _
      rw [key, hall, mul_div_mul_left _ _ (left_ne_zero_of_mul h1.ne')]
    rw [hE, hE]
  refine ⟨hbel, fun b hb θ => ?_⟩
  obtain ⟨σ, -, -⟩ := prob_pos_iff.1 hb
  -- whether the belief types are `b` depends only on the information
  let φ : ((i : ι) → Z i) → ℝ := fun z =>
    if ∀ i, 𝒯.belief i ((σ i).1, z i) = b i then 1 else 0
  have hφ : ∀ (θ' : (i : ι) → Θ i) (z : (i : ι) → Z i),
      (fun i => (θ' i, z i)) ∈ 𝒯.beliefEvent b ↔ ∀ i, 𝒯.belief i ((σ i).1, z i) = b i :=
    fun θ' z => forall_congr' fun i => by rw [hbel i (θ' i) (σ i).1]
  have h1 : prob (irrelevantPrior p ρ) (𝒯.beliefEvent b) = expect ρ φ := by
    rw [prob, expect_irrelevantPrior, ← expect_const (independent p) (expect ρ φ)]
    refine congrArg _ (funext fun θ' => congrArg _ (funext fun z => ?_))
    simp only [Set.indicator_apply, hφ, φ]
  have h2 : prob (irrelevantPrior p ρ) (𝒯.payoffEvent θ ∩ 𝒯.beliefEvent b) =
      (∏ i, (p i).weights (θ i)) * expect ρ φ := by
    rw [prob, expect_irrelevantPrior, ← independent_weights, ← expect_single, mul_comm,
      ← expect_const_mul]
    refine congrArg _ (funext fun θ' => ?_)
    have h3 : ∀ z : (i : ι) → Z i, (fun i => (θ' i, z i)) ∈ 𝒯.payoffEvent θ ↔ θ' = θ := fun z => by
      simp only [TypeSpace.payoffEvent, Set.mem_ofPred_eq, funext_iff,
        TypeSpace.payoffTypes_apply, hpay]
    by_cases hθ : θ' = θ
    · subst hθ
      simp only [Set.indicator_apply, Set.mem_inter_iff, h3, hφ, true_and, ↓reduceIte,
        mul_one, φ]
    · simp only [Set.indicator_apply, Set.mem_inter_iff, h3, hθ, false_and, ↓reduceIte, mul_zero,
        expect_const]
  rw [condProb, h2, h1, mul_div_assoc, div_self (h1 ▸ hb).ne', mul_one]

/-! ## Type spaces from a prior -/

theorem marginal_eq_sum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (μ : Lottery ((i : ι) → T i)) (i : ι) (x : T i) :
    TypeSpace.marginal μ i x = ∑ η : Others T i, μ.weights (combine i x η) := by
  classical
  unfold TypeSpace.marginal prob
  rw [expect_eq_sum, ← (Equiv.piSplitAt i T).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun η _ => ?_
    change μ.weights (combine i x η) * _ = _
    rw [Set.indicator_of_mem, mul_one]
    exact combine_same i x η
  · intro y _ hy
    refine Finset.sum_eq_zero fun η _ => ?_
    rw [Set.indicator_of_notMem, mul_zero]
    exact fun h => hy ((combine_same i y η).symm.trans h)
  · exact fun h => absurd (Finset.mem_univ x) h

/-- The type space in which the beliefs are the conditional distributions of the prior `μ`, given
that every type of every agent has positive probability. -/
noncomputable def TypeSpace.ofPrior [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (hne : ∀ i, Nonempty (T i)) (pay : ∀ i, T i → Θ i) (μ : Lottery ((i : ι) → T i))
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) : TypeSpace Θ T where
  nonempty := hne
  payoffType := pay
  belief i x := lotteryOf (fun η => μ.weights (combine i x η) / TypeSpace.marginal μ i x)
    (fun _ => div_nonneg (Convexity.StdSimplex.weights_nonneg _) (hμ i x).le)
    (by rw [← Finset.sum_div, ← marginal_eq_sum, div_self (hμ i x).ne'])

/-- Every distribution of the types in which all types have positive probability is the common prior
of a type space (Börgers, p. 173). -/
theorem claim_10_3_of_prior [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)]
    (hne : ∀ i, Nonempty (T i)) (pay : ∀ i, T i → Θ i) (μ : Lottery ((i : ι) → T i))
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) :
    (TypeSpace.ofPrior hne pay μ hμ).IsCommonPrior μ := by
  refine ⟨hμ, fun i τ => ?_⟩
  change μ.weights (combine i (τ i) (others i τ)) / _ = _
  rw [combine_self]

/-- An instance of `claim_10_3_payoff_irrelevant`: two agents with two payoff types each observe the
same payoff-irrelevant signal. Each agent then has two different beliefs, and for each belief two
different payoff types. -/
theorem claim_10_3_payoff_irrelevant_instance :
    ∃ (p : Fin 2 → Lottery (Fin 2)) (ρ : Lottery (Fin 2 → Fin 2))
      (𝒯 : TypeSpace (fun _ : Fin 2 => Fin 2) fun _ => Fin 2 × Fin 2),
      (∀ i x, 𝒯.payoffType i x = x.1) ∧ 𝒯.IsCommonPrior (irrelevantPrior p ρ) ∧
        ∀ i x x', 𝒯.belief i (x, 0) ≠ 𝒯.belief i (x', 1) := by
  classical
  let p : Fin 2 → Lottery (Fin 2) := fun _ => uniform (Fin 2)
  let ρ : Lottery (Fin 2 → Fin 2) := (uniform (Fin 2)).map fun z _ => z
  have hu : ∀ x : Fin 2, x ∈ (uniform (Fin 2)).weights.support := fun x =>
    weights_pos_iff.1 (by norm_num [uniform])
  have hsupp : ∀ τ : Fin 2 → Fin 2 × Fin 2,
      τ ∈ (irrelevantPrior p ρ).weights.support ↔ (τ 0).2 = (τ 1).2 := by
    intro τ
    unfold irrelevantPrior
    simp only [mem_support_bind, mem_support_map, mem_support_independent, ρ, p]
    constructor
    · rintro ⟨θ, -, ζ, ⟨z, -, rfl⟩, rfl⟩
      rfl
    · intro h
      refine ⟨fun i => (τ i).1, fun i => hu _, fun _ => (τ 0).2, ⟨(τ 0).2, hu _, rfl⟩, ?_⟩
      funext i
      match i with
      | 0 => rfl
      | 1 => exact Prod.ext rfl h
  have hμ : ∀ (i : Fin 2) (x : Fin 2 × Fin 2),
      0 < TypeSpace.marginal (T := fun _ => Fin 2 × Fin 2) (irrelevantPrior p ρ) i x :=
    fun i x => prob_pos_iff.2 ⟨fun _ => x, (hsupp _).2 rfl, rfl⟩
  have hprior := claim_10_3_of_prior (Θ := fun _ : Fin 2 => Fin 2) (fun _ => ⟨(0, 0)⟩)
    (fun _ x => x.1) (irrelevantPrior p ρ) hμ
  refine ⟨p, ρ, _, fun _ _ => rfl, hprior, fun i x x' h => ?_⟩
  -- the signal 0 of the other agent is possible after the signal 0, but not after the signal 1
  let τ : Fin 2 → Fin 2 × Fin 2 := fun _ => (x, 0)
  have h1 := weights_pos_iff.2 ((hsupp τ).2 rfl)
  have h2 := hprior.weights_eq i τ
  have h3 := hprior.weights_eq i (Function.update τ i (x', 1))
  rw [others_update, Function.update_self, ← h] at h3
  have h4 : 0 < (irrelevantPrior p ρ).weights (Function.update τ i (x', 1)) := by
    rw [h3]
    rw [h2] at h1
    exact mul_pos (hμ i _) (pos_of_mul_pos_right h1 (hμ i _).le)
  have h5 := (hsupp _).1 (weights_pos_iff.1 h4)
  revert h5
  fin_cases i <;> simp [τ]

/-! ## The number of types -/

/-- There are infinitely many lotteries on a set with at least two elements. -/
theorem infinite_lottery {X : Type*} [Nontrivial X] : Infinite (Lottery X) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let f : ℕ → Lottery X := fun n => Convexity.StdSimplex.duple x y
    (s := 1 / ((n : ℝ) + 1)) (t := 1 - 1 / ((n : ℝ) + 1)) (by positivity)
    (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])))
    (by ring)
  refine Infinite.of_injective f fun n m h => ?_
  have h1 := congrArg (fun μ : Lottery X => μ.weights x) h
  simp only [f, Convexity.StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hxy, add_zero, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h1
  exact h1

/-- A belief-complete type space is infinite if there are two agents and some agent has two payoff
types. -/
theorem infinite_of_beliefComplete [Nontrivial ι] (h : 𝒯.IsBeliefComplete) {k : ι}
    (hk : Nontrivial (Θ k)) (i : ι) : Infinite (T i) := by
  classical
  have step : ∀ (i j : ι), j ≠ i → Nontrivial (T j) → Infinite (T i) := by
    intro i j hji hj
    obtain ⟨y, y', hy⟩ := hj
    have : Nontrivial (Others T i) := by
      let η : Others T i := fun l => (𝒯.nonempty l).some
      refine ⟨Function.update η ⟨j, hji⟩ y, Function.update η ⟨j, hji⟩ y', fun he => hy ?_⟩
      simpa using congrFun he ⟨j, hji⟩
    have := infinite_lottery (X := Others T i)
    choose g hg using fun β => h i (𝒯.payoffType i (𝒯.nonempty i).some) β
    exact Infinite.of_injective g fun β β' he => by rw [← (hg β).2, ← (hg β').2, he]
  have hTk : Nontrivial (T k) := by
    obtain ⟨x, x', hx⟩ := hk
    obtain ⟨y, hy⟩ := h.everyPayoffType k x
    obtain ⟨y', hy'⟩ := h.everyPayoffType k x'
    exact ⟨y, y', fun he => hx (by rw [← hy, ← hy', he])⟩
  by_cases hik : k = i
  · subst hik
    obtain ⟨j, hj⟩ := exists_ne k
    have := step j k hj.symm hTk
    exact step k j hj inferInstance
  · exact step i k hik hTk

/-- The space of finite types is infinite (Börgers, p. 176), if there are at least two agents and
some agent has at least two payoff types. (If every agent has only one payoff type, there is only
one hierarchy of beliefs.) -/
theorem claim_10_4_infinite [Finite ι] [Nontrivial ι] {hΘ : ∀ i, Nonempty (Θ i)} {k : ι}
    (hk : Nontrivial (Θ k)) (i : ι) : Infinite (FiniteType Θ i) :=
  infinite_of_beliefComplete (finiteTypes_isBeliefComplete (hΘ := hΘ)) hk i

/-! ## Linear independence of beliefs -/

/-- Linear independence of the set of the beliefs which each agent may hold implies condition (i) of
Proposition 10.6 (Börgers, p. 202 and note 9). -/
theorem claim_10_12_linear_independence
    (h : ∀ i, LinearIndepOn ℝ id (Set.range fun x => (𝒯.belief i x).weights)) :
    𝒯.BeliefsConvexlyIndependent := by
  classical
  rintro i x ⟨w, hw, hb⟩
  have h1 := (h i).notMem_span (i := (𝒯.belief i x).weights) ⟨x, rfl⟩
  rw [Set.image_id] at h1
  refine h1 ?_
  have h2 : (𝒯.belief i x).weights =
      ∑ y ∈ w.weights.support, w.weights y • (𝒯.belief i y).weights := by
    ext o
    rw [hb, bind_weights, expect_eq_support, Finsupp.finsetSum_apply]
    rfl
  have h3 : ∑ y ∈ w.weights.support, w.weights y • (𝒯.belief i y).weights ∈
      Submodule.span ℝ ((Set.range fun x => (𝒯.belief i x).weights) \ {(𝒯.belief i x).weights}) :=
    Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨y, rfl⟩, fun he => hw y hy (Convexity.StdSimplex.ext he)⟩)
  rwa [← h2] at h3

/-- If for every belief of every agent there are payments with expected value zero under this belief
and positive expected value under his other beliefs, condition (i) of Proposition 10.6 holds: the
converse of `exists_scoring`. -/
theorem beliefsConvexlyIndependent_of_scoring (h : ∀ i x, ∃ z : Others T i → ℝ,
    expect (𝒯.belief i x) z = 0 ∧
      ∀ y, 𝒯.belief i y ≠ 𝒯.belief i x → 0 < expect (𝒯.belief i y) z) :
    𝒯.BeliefsConvexlyIndependent := by
  rintro i x ⟨w, hw, hb⟩
  obtain ⟨z, h0, hz⟩ := h i x
  obtain ⟨y, hy⟩ := w.support_weights_nonempty
  have h1 := expect_lt (μ := w) (f := fun _ => 0) (g := fun y => expect (𝒯.belief i y) z)
    (fun y hy => (hz y (hw y hy)).le) hy (hz y (hw y hy))
  rw [expect_const, ← expect_bind, ← hb, h0] at h1
  exact lt_irrefl _ h1

/-- Four beliefs about three states, the corners of a parallelogram. (The fourth state has the
probability zero.) -/
noncomputable def cornerWeights : Fin 4 → Fin 4 → ℝ :=
  ![![3 / 5, 1 / 5, 1 / 5, 0], ![1 / 5, 3 / 5, 1 / 5, 0], ![1 / 10, 1 / 2, 2 / 5, 0],
    ![1 / 2, 1 / 10, 2 / 5, 0]]

/-- The lotteries with the weights `cornerWeights`. -/
noncomputable def cornerBelief (x : Fin 4) : Lottery (Fin 4) :=
  lotteryOf (cornerWeights x)
    (by intro y; fin_cases x <;> fin_cases y <;> norm_num [cornerWeights])
    (by fin_cases x <;> norm_num [Fin.sum_univ_succ, cornerWeights])

/-- A type space for two agents in which the first agent has the four beliefs `cornerWeights` about
the type of the second one, and the second agent has only one belief. -/
noncomputable def cornerSpace : TypeSpace (fun _ : Fin 2 => Unit) fun _ => Fin 4 where
  nonempty _ := ⟨0⟩
  payoffType _ _ := ()
  belief i x := if i = 0 then (cornerBelief x).map fun y _ => y else dirac fun _ => 0

/-- Condition (i) of Proposition 10.6 is weaker than linear independence of the beliefs (Börgers,
p. 202 and note 9): the four beliefs in `cornerSpace` satisfy the condition, but they are linearly
dependent. -/
theorem claim_10_12_converse_false : cornerSpace.BeliefsConvexlyIndependent ∧
    ¬ ∀ i, LinearIndepOn ℝ id (Set.range fun x => (cornerSpace.belief i x).weights) := by
  classical
  have hbel : ∀ x, cornerSpace.belief 0 x = (cornerBelief x).map fun y _ => y :=
    fun x => by simp [cornerSpace]
  have hw : ∀ x y : Fin 4, (cornerSpace.belief 0 x).weights (fun _ => y) = cornerWeights x y := by
    intro x y
    have hinj : Function.Injective fun (y : Fin 4) =>
        (fun _ => y : Others (fun _ : Fin 2 => Fin 4) 0) :=
      fun y y' h => congrFun h ⟨(1 : Fin 2), by decide⟩
    rw [hbel, Convexity.StdSimplex.weights_map]
    exact Finsupp.mapDomain_apply_of_injective hinj (cornerBelief x).weights y
  have he : ∀ (x : Fin 4) (z : Fin 4 → ℝ), expect (cornerSpace.belief 0 x)
      (fun η => z (η ⟨1, by decide⟩)) = ∑ y, cornerWeights x y * z y := by
    intro x z
    rw [hbel, expect_map]
    exact expect_lotteryOf _ _ _ _
  constructor
  · refine beliefsConvexlyIndependent_of_scoring fun i x => ?_
    by_cases hi : i = 0
    · subst hi
      let z : Fin 4 → Fin 4 → ℝ := ![![-2, 0, 6, 0], ![0, -2, 6, 0], ![3, 1, -2, 0], ![1, 3, -2, 0]]
      refine ⟨fun η => z x (η ⟨1, by decide⟩), ?_, fun y hy => ?_⟩
      · rw [he]
        fin_cases x <;> norm_num [Fin.sum_univ_succ, cornerWeights, z]
      · have hne : y ≠ x := fun h => hy (by rw [h])
        rw [he]
        revert hne
        clear hy
        fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ, cornerWeights, z]
    · refine ⟨fun _ => 0, expect_const _ _, fun y hy => absurd ?_ hy⟩
      simp [cornerSpace, hi]
  · intro h
    have hinj : Function.Injective fun x => (cornerSpace.belief 0 x).weights := by
      intro x y hxy
      have h0 := hw x 0
      have h1 := hw x 1
      dsimp only at hxy
      rw [hxy, hw] at h0 h1
      revert h0 h1
      fin_cases x <;> fin_cases y <;> norm_num [cornerWeights]
    have h1 := (linearIndepOn_range_iff hinj id).1 (h 0)
    rw [Fintype.linearIndependent_iff] at h1
    have h2 := h1 ![1, -1, 1, -1] (by
      ext η
      have hη : η = fun _ => η ⟨1, by decide⟩ := funext fun j => by
        have hj : j = ⟨1, by decide⟩ := Subtype.ext (Fin.eq_one_of_ne_zero _ j.2)
        rw [hj]
      rw [hη, Finsupp.finsetSum_apply]
      generalize η ⟨1, by decide⟩ = y
      simp only [Function.comp_apply, id_eq, Finsupp.smul_apply, hw]
      fin_cases y <;> norm_num [Fin.sum_univ_succ, cornerWeights]) 0
    norm_num at h2

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Side bets

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.2 (pp. 185-187).

Agents `i` and `j` bet on the types of the other agents. The bet is added to the payments of a
Bayesian incentive-compatible direct mechanism.

* `isBayesianIC_add`: with quasi-linear utility, payments which are by themselves
  incentive-compatible can be added to every incentive-compatible mechanism.
* `IsBettingEvent`: the conditions (i) and (ii) of Proposition 10.7.
* `proposition_10_7`: the bet preserves Bayesian incentive compatibility, with corrected signs in
  part (v). With the printed signs the statement is false: see the module `SideBetExamples`.
* `claim_10_7_bet_attractive`: exactly the types in `T̂ᵢ` and `T̂ⱼ` gain by the bet.
* `claim_10_7_scaled_bet`, `claim_10_7_unbounded_bet`: bets of any size.

**Departures.** The assumptions that `N ≥ 3` and that `T̂₋ᵢⱼ` is a proper subset follow from the
other assumptions and are omitted. If `p + ε = 1` the printed upper bound for `cᵢ` divides by
zero; `proposition_10_7_general` replaces the bounds by inequalities without division.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*}

/-! ## Beliefs as probabilities of events -/

/-- The types `τ₋ᵢⱼ` of the agents other than `i` and `j`. -/
abbrev OthersTwo (T : ι → Type*) (i j : ι) := (k : {k : ι // k ≠ i ∧ k ≠ j}) → T k

/-- The part `τ₋ᵢⱼ` of the type vector `τ`. -/
def othersTwo (i j : ι) (τ : (k : ι) → T k) : OthersTwo T i j := fun k => τ k

variable [DecidableEq ι]

/-- The probability which the type `x` of agent `i` attaches to a set `E` of type vectors; his own
type is `x`. -/
noncomputable def TypeSpace.beliefProb (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    (E : Set ((k : ι) → T k)) : ℝ := prob (𝒯.belief i x) {η | combine i x η ∈ E}

/-- The conditional probability of `E` given `F` in the belief of the type `x` of agent `i`. -/
noncomputable def TypeSpace.beliefCond (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    (E F : Set ((k : ι) → T k)) : ℝ :=
  condProb (𝒯.belief i x) {η | combine i x η ∈ E} {η | combine i x η ∈ F}

theorem beliefCond_eq (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (E F : Set ((k : ι) → T k)) :
    𝒯.beliefCond i x E F = 𝒯.beliefProb i x (E ∩ F) / 𝒯.beliefProb i x F := rfl

/-- The set of type vectors in which the type of agent `j` is in `C`. -/
def typeEvent (j : ι) (C : Set (T j)) : Set ((k : ι) → T k) := {τ | τ j ∈ C}

/-- The set of type vectors in which the types of the agents other than `i, j` are in `E`. -/
def othersEvent (i j : ι) (E : Set (OthersTwo T i j)) : Set ((k : ι) → T k) :=
  {τ | othersTwo i j τ ∈ E}

omit [DecidableEq ι] in
@[simp]
theorem mem_typeEvent {j : ι} {C : Set (T j)} {τ : (k : ι) → T k} :
    τ ∈ typeEvent j C ↔ τ j ∈ C := Iff.rfl

omit [DecidableEq ι] in
@[simp]
theorem mem_othersEvent {i j : ι} {E : Set (OthersTwo T i j)} {τ : (k : ι) → T k} :
    τ ∈ othersEvent i j E ↔ othersTwo i j τ ∈ E := Iff.rfl

theorem othersTwo_combine_left (i j : ι) (x y : T i) (η : Others T i) :
    othersTwo i j (combine i x η) = othersTwo i j (combine i y η) :=
  funext fun k => (combine_ne i x η k.2.1).trans (combine_ne i y η k.2.1).symm

theorem othersTwo_combine_right (i j : ι) (x y : T j) (η : Others T j) :
    othersTwo i j (combine j x η) = othersTwo i j (combine j y η) :=
  funext fun k => (combine_ne j x η k.2.2).trans (combine_ne j y η k.2.2).symm

theorem TypeSpace.beliefProb_mono (𝒯 : TypeSpace Θ T) (i : ι) (x : T i)
    {E F : Set ((k : ι) → T k)} (h : E ⊆ F) : 𝒯.beliefProb i x E ≤ 𝒯.beliefProb i x F := by
  refine expect_mono fun η _ => Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) η
  exact fun ζ (hζ : combine i x ζ ∈ E) => h hζ

/-! ## Payments that can be added to every mechanism -/

/-- With quasi-linear utility, payments which are by themselves incentive-compatible do not
interact with the incentives in the original mechanism (Börgers, p. 187). -/
theorem isBayesianIC_add {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t s : ι → ((i : ι) → T i) → ℝ} (h : IsBayesianIC u 𝒯 q t)
    (hs : ∀ i x y, interimPayment 𝒯 s i x x ≤ interimPayment 𝒯 s i x y) :
    IsBayesianIC u 𝒯 q fun i τ => t i τ + s i τ := by
  intro i x y
  have h1 := h i x y
  have h2 := hs i x y
  have h3 : ∀ y, interimPayment 𝒯 (fun i τ => t i τ + s i τ) i x y =
      interimPayment 𝒯 t i x y + interimPayment 𝒯 s i x y := fun y => expect_add _ _ _
  rw [reportUtility_eq, reportUtility_eq] at h1 ⊢
  rw [h3, h3]
  linarith

/-! ## The bet -/

open Classical in
/-- The payments of the bet of size `κ` between `i` and `j` on the event that the types of the other
agents are in `E`. It takes place if `τᵢ ∈ Cᵢ` and `τⱼ ∈ Cⱼ`. Then `i` pays `κ` to `j` if
`τ₋ᵢⱼ ∈ E`, and `j` pays `κ c` to `i` otherwise. -/
noncomputable def sideBet (i j : ι) (Ci : Set (T i)) (Cj : Set (T j)) (E : Set (OthersTwo T i j))
    (c κ : ℝ) (k : ι) (τ : (k : ι) → T k) : ℝ :=
  if τ i ∈ Ci ∧ τ j ∈ Cj then
    (if othersTwo i j τ ∈ E then κ else -(κ * c)) * (if k = i then 1 else if k = j then -1 else 0)
  else 0

/-- Whatever the types are, the payments of the bet add up to zero. -/
theorem sideBet_sum [Fintype ι] {i j : ι} (hij : i ≠ j) (Ci : Set (T i)) (Cj : Set (T j))
    (E : Set (OthersTwo T i j)) (c κ : ℝ) (τ : (k : ι) → T k) :
    ∑ k, sideBet i j Ci Cj E c κ k τ = 0 := by
  unfold sideBet
  split_ifs
  · rw [← Finset.mul_sum]
    have h : ∀ k, (if k = i then (1 : ℝ) else if k = j then -1 else 0) =
        (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
      intro k
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · simp [h1]
    simp [h, Finset.sum_add_distrib]
  · rw [← Finset.mul_sum]
    have h : ∀ k, (if k = i then (1 : ℝ) else if k = j then -1 else 0) =
        (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
      intro k
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · simp [h1]
    simp [h, Finset.sum_add_distrib]
  · simp

/-- Expected value of the bet: `m` is the probability that the other side accepts the bet. -/
theorem expect_bet {X : Type*} (μ : Lottery X) (F E : Set X) (c κ : ℝ) (b : X → ℝ)
    (h1 : ∀ x, x ∈ F → x ∈ E → b x = κ) (h2 : ∀ x, x ∈ F → x ∉ E → b x = -(κ * c))
    (h3 : ∀ x, x ∉ F → b x = 0) :
    expect μ b = κ * (prob μ (E ∩ F) - c * (prob μ F - prob μ (E ∩ F))) := by
  unfold prob
  rw [← expect_sub, ← expect_const_mul, ← expect_sub, ← expect_const_mul]
  refine expect_congr fun x _ => ?_
  by_cases hF : x ∈ F
  · by_cases hE : x ∈ E
    · simp [h1 x hF hE, hF, hE]
    · simp [h2 x hF hE, hF, hE]
  · simp [h3 x hF, hF]

/-- The expected payment of agent `i` in the bet. -/
theorem interimPayment_sideBet_left (𝒯 : TypeSpace Θ T) {i j : ι} (hij : i ≠ j) (Ci : Set (T i))
    (Cj : Set (T j)) (E : Set (OthersTwo T i j)) (c κ : ℝ) (x y : T i) (hy : y ∈ Ci) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y =
      κ * (𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j Cj) -
        c * (𝒯.beliefProb i x (typeEvent j Cj) -
          𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j Cj))) := by
  have e1 : ∀ η, combine i y η j = combine i x η j := fun η => by
    rw [combine_ne _ _ _ hij.symm, combine_ne _ _ _ hij.symm]
  have e2 := othersTwo_combine_left i j y x
  refine expect_bet _ {η | combine i x η ∈ typeEvent j Cj}
    {η | combine i x η ∈ othersEvent i j E} c κ _ (fun η h1 h2 => ?_) (fun η h1 h2 => ?_)
    fun η h1 => ?_
  · have h3 : combine i y η j ∈ Cj := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine i y η) ∈ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4]
  · have h3 : combine i y η j ∈ Cj := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine i y η) ∉ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4]
  · have h3 : combine i y η j ∉ Cj := by rw [e1]; exact h1
    simp [sideBet, h3]

/-- The expected payment of agent `j` in the bet. -/
theorem interimPayment_sideBet_right (𝒯 : TypeSpace Θ T) {i j : ι} (hij : i ≠ j) (Ci : Set (T i))
    (Cj : Set (T j)) (E : Set (OthersTwo T i j)) (c κ : ℝ) (x y : T j) (hy : y ∈ Cj) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y =
      -κ * (𝒯.beliefProb j x (othersEvent i j E ∩ typeEvent i Ci) -
        c * (𝒯.beliefProb j x (typeEvent i Ci) -
          𝒯.beliefProb j x (othersEvent i j E ∩ typeEvent i Ci))) := by
  have e1 : ∀ η, combine j y η i = combine j x η i := fun η => by
    rw [combine_ne _ _ _ hij, combine_ne _ _ _ hij]
  have e2 := othersTwo_combine_right i j y x
  refine expect_bet _ {η | combine j x η ∈ typeEvent i Ci}
    {η | combine j x η ∈ othersEvent i j E} c (-κ) _ (fun η h1 h2 => ?_) (fun η h1 h2 => ?_)
    fun η h1 => ?_
  · have h3 : combine j y η i ∈ Ci := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine j y η) ∈ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4, hij.symm]
  · have h3 : combine j y η i ∈ Ci := by rw [e1]; exact h1
    have h4 : othersTwo i j (combine j y η) ∉ E := by rw [e2]; exact h2
    simp [sideBet, hy, h3, h4, hij.symm]
  · have h3 : combine j y η i ∉ Ci := by rw [e1]; exact h1
    simp [sideBet, h3]

/-- There are no payments for a report outside of the set of types that bet. -/
theorem interimPayment_sideBet_zero (𝒯 : TypeSpace Θ T) (i j : ι) (Ci : Set (T i)) (Cj : Set (T j))
    (E : Set (OthersTwo T i j)) (c κ : ℝ) (k : ι) (x y : T k)
    (h : (∃ e : i = k, e ▸ y ∉ Ci) ∨ (∃ e : j = k, e ▸ y ∉ Cj) ∨ (k ≠ i ∧ k ≠ j)) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x y = 0 := by
  unfold interimPayment
  rw [expect_congr (g := fun _ => 0) fun η _ => ?_, expect_const]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h2⟩
  · simp only at h
    simp [sideBet, h]
  · simp only at h
    simp [sideBet, h]
  · simp [sideBet, h1, h2]

/-! ## Proposition 10.7 -/

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T) (i j : ι) (Ci : Set (T i)) (Cj : Set (T j))

/-- The conditions (i) and (ii) of **Proposition 10.7** (Börgers, p. 186). Each type of `i` thinks
it possible that `τⱼ ∈ Cⱼ`, and each type of `j` that `τᵢ ∈ Cᵢ`. Conditional on this, the types in
`Cᵢ` attach at most the probability `p - ε` to the event `E` about the types of the other agents,
and those outside of `Cᵢ` at least `p + ε`; for agent `j` it is the other way round. (The book
also asks that `p` and `ε` are in `(0, 1)`.) -/
structure IsBettingEvent (E : Set (OthersTwo T i j)) (p ε : ℝ) : Prop where
  /-- Condition (i) for agent `i`. -/
  pos_left : ∀ x, 0 < 𝒯.beliefProb i x (typeEvent j Cj)
  /-- Condition (i) for agent `j`. -/
  pos_right : ∀ y, 0 < 𝒯.beliefProb j y (typeEvent i Ci)
  /-- Condition (ii) for the types of `i` that bet. -/
  left_mem : ∀ x ∈ Ci, 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Cj) ≤ p - ε
  /-- Condition (ii) for the types of `i` that do not bet. -/
  left_notMem : ∀ x ∉ Ci, p + ε ≤ 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Cj)
  /-- Condition (ii) for the types of `j` that bet. -/
  right_mem : ∀ y ∈ Cj, p + ε ≤ 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Ci)
  /-- Condition (ii) for the types of `j` that do not bet. -/
  right_notMem : ∀ y ∉ Cj, 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Ci) ≤ p - ε

end TypeSpace

theorem beliefCond_mul {𝒯 : TypeSpace Θ T} {i : ι} {x : T i} {E F : Set ((k : ι) → T k)}
    (h : 0 < 𝒯.beliefProb i x F) :
    𝒯.beliefProb i x (E ∩ F) = 𝒯.beliefCond i x E F * 𝒯.beliefProb i x F :=
  (div_mul_cancel₀ _ h.ne').symm

theorem beliefCond_mem_Icc (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (E F : Set ((k : ι) → T k)) :
    0 ≤ 𝒯.beliefCond i x E F ∧ 𝒯.beliefCond i x E F ≤ 1 :=
  ⟨div_nonneg (prob_nonneg _ _) (prob_nonneg _ _),
    div_le_one_of_le₀ (𝒯.beliefProb_mono i x Set.inter_subset_right) (prob_nonneg _ _)⟩

/-- The conditions of Proposition 10.7 imply `0 ≤ p - ε` and `p + ε ≤ 1`. -/
theorem TypeSpace.IsBettingEvent.bounds {𝒯 : TypeSpace Θ T} {i j : ι} {Ci : Set (T i)}
    {Cj : Set (T j)}
    {E : Set (OthersTwo T i j)} {p ε : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) :
    0 ≤ p - ε ∧ p + ε ≤ 1 := by
  obtain ⟨y₀⟩ := 𝒯.nonempty j
  obtain ⟨x₀⟩ := 𝒯.nonempty i
  obtain ⟨η, _, hx⟩ := prob_pos_iff.1 (h.pos_right y₀)
  obtain ⟨ζ, _, hy⟩ := prob_pos_iff.1 (h.pos_left x₀)
  exact ⟨(beliefCond_mem_Icc 𝒯 i _ _ _).1.trans (h.left_mem _ hx),
    (h.right_mem _ hy).trans (beliefCond_mem_Icc 𝒯 j _ _ _).2⟩

/-- The gain from the bet is an increasing function of the probability of the event. -/
theorem bet_factor_pos {p ε c : ℝ} (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) : 0 < 1 + c := by
  have h : 0 < 2 * ε * (1 + c) := by linarith
  exact pos_of_mul_pos_right h (by positivity)

/-- The expected payment of a type of `i` for a report in `Cᵢ`: negative for the types in `Cᵢ`,
positive for the others. -/
theorem TypeSpace.IsBettingEvent.payment_left {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) {x y : T i} (hy : y ∈ Ci) :
    (x ∈ Ci → interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y < 0) ∧
      (x ∉ Ci → 0 < interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x y) := by
  have hc := bet_factor_pos hε hc1 hc2
  have hm := h.pos_left x
  rw [interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x y hy, beliefCond_mul hm]
  have e : ∀ r m, κ * (r * m - c * (m - r * m)) = κ * m * (r * (1 + c) - c) := fun _ _ => by ring
  rw [e]
  refine ⟨fun hx => mul_neg_of_pos_of_neg (mul_pos hκ hm) ?_, fun hx => mul_pos (mul_pos hκ hm) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (h.left_mem x hx) hc.le]
  · linarith [mul_le_mul_of_nonneg_right (h.left_notMem x hx) hc.le]

/-- The expected payment of a type of `j` for a report in `Cⱼ`: negative for the types in `Cⱼ`,
positive for the others. -/
theorem TypeSpace.IsBettingEvent.payment_right {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) {x y : T j} (hy : y ∈ Cj) :
    (x ∈ Cj → interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y < 0) ∧
      (x ∉ Cj → 0 < interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x y) := by
  have hc := bet_factor_pos hε hc1 hc2
  have hm := h.pos_right x
  rw [interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x y hy, beliefCond_mul hm]
  have e : ∀ r m, -κ * (r * m - c * (m - r * m)) = κ * m * (c - r * (1 + c)) := fun _ _ => by ring
  rw [e]
  refine ⟨fun hx => mul_neg_of_pos_of_neg (mul_pos hκ hm) ?_, fun hx => mul_pos (mul_pos hκ hm) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (h.right_mem x hx) hc.le]
  · linarith [mul_le_mul_of_nonneg_right (h.right_notMem x hx) hc.le]

/-- **Proposition 10.7** (Börgers, pp. 186-187), the bet alone: with payments of any size `κ > 0`
no type gains by a false report in the bet. -/
theorem TypeSpace.IsBettingEvent.payment_truthful {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j)
    {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c κ : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : p - ε < c * (1 - (p - ε)))
    (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) (k : ι) (x y : T k) :
    interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x x ≤
      interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x y := by
  have hz := interimPayment_sideBet_zero 𝒯 i j Ci Cj E c κ k
  by_cases h1 : k = i
  · subst h1
    have h0 : ∀ y ∉ Ci, interimPayment 𝒯 (sideBet k j Ci Cj E c κ) k x y = 0 :=
      fun y hy => hz x y (Or.inl ⟨rfl, hy⟩)
    have hl := fun y hy => h.payment_left hij hε hc1 hc2 hκ (x := x) (y := y) hy
    by_cases hx : x ∈ Ci <;> by_cases hy : y ∈ Ci
    · rw [interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x x hx,
        interimPayment_sideBet_left 𝒯 hij Ci Cj E c κ x y hy]
    · rw [h0 y hy]; exact ((hl x hx).1 hx).le
    · rw [h0 x hx]; exact ((hl y hy).2 hx).le
    · rw [h0 x hx, h0 y hy]
  by_cases h2 : k = j
  · subst h2
    have h0 : ∀ y ∉ Cj, interimPayment 𝒯 (sideBet i k Ci Cj E c κ) k x y = 0 :=
      fun y hy => hz x y (Or.inr (Or.inl ⟨rfl, hy⟩))
    have hl := fun y hy => h.payment_right hij hε hc1 hc2 hκ (x := x) (y := y) hy
    by_cases hx : x ∈ Cj <;> by_cases hy : y ∈ Cj
    · rw [interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x x hx,
        interimPayment_sideBet_right 𝒯 hij Ci Cj E c κ x y hy]
    · rw [h0 y hy]; exact ((hl x hx).1 hx).le
    · rw [h0 x hx]; exact ((hl y hy).2 hx).le
    · rw [h0 x hx, h0 y hy]
  · rw [hz x x (Or.inr (Or.inr ⟨h1, h2⟩)), hz x y (Or.inr (Or.inr ⟨h1, h2⟩))]

/-- **Proposition 10.7** (Börgers, pp. 186-187) with bounds for the odds `c` that need no division,
and with bets of any size `κ > 0` (p. 187): adding the bet to a Bayesian incentive-compatible direct
mechanism gives a Bayesian incentive-compatible direct mechanism. -/
theorem proposition_10_7_general {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c κ : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : p - ε < c * (1 - (p - ε))) (hc2 : c * (1 - (p + ε)) < p + ε) (hκ : 0 < κ) :
    IsBayesianIC u 𝒯 q fun k τ => t k τ + sideBet i j Ci Cj E c κ k τ :=
  isBayesianIC_add hBIC (h.payment_truthful hij hε hc1 hc2 hκ)

/-- The printed bounds for the odds `c` imply the bounds without division. -/
theorem TypeSpace.IsBettingEvent.odds {𝒯 : TypeSpace Θ T} {i j : ι} {Ci : Set (T i)}
    {Cj : Set (T j)}
    {E : Set (OthersTwo T i j)} {p ε c : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε))) :
    p - ε < c * (1 - (p - ε)) ∧ c * (1 - (p + ε)) < p + ε := by
  have hb := h.bounds
  refine ⟨(div_lt_iff₀ (by linarith)).1 hc1, ?_⟩
  rcases hb.2.lt_or_eq with h1 | h1
  · exact (lt_div_iff₀ (by linarith)).1 hc2
  · rw [h1]; norm_num

/-- **Proposition 10.7** (Börgers, pp. 186-187), corrected. Let `(q, t)` be Bayesian
incentive-compatible, and let the conditions (i) and (ii) hold. If `τᵢ ∈ T̂ᵢ` and `τⱼ ∈ T̂ⱼ`, let
`i` pay one more dollar and `j` one less if `τ₋ᵢⱼ ∈ T̂₋ᵢⱼ`, and let `i` pay `c` less and `j` pay
`c` more otherwise; all other payments and the alternative are unchanged. For the stated odds `c`
the new mechanism `(q', t')` is Bayesian incentive-compatible.

In the book the signs in part (v) are reversed; see `proposition_10_7_printed_false`. -/
theorem proposition_10_7 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q q' : ((i : ι) → T i) → A} {t t' : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c : ℝ} (hε : 0 < ε) (h : 𝒯.IsBettingEvent i j Ci Cj E p ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε)))
    (iii : q' = q) (iv : ∀ k, k ≠ i → k ≠ j → t' k = t k)
    (v : ∀ τ, τ i ∈ Ci → τ j ∈ Cj →
      (othersTwo i j τ ∈ E → t' i τ = t i τ + 1 ∧ t' j τ = t j τ - 1) ∧
      (othersTwo i j τ ∉ E → t' i τ = t i τ - c ∧ t' j τ = t j τ + c))
    (vi : ∀ τ, τ i ∉ Ci ∨ τ j ∉ Cj → t' i τ = t i τ ∧ t' j τ = t j τ) :
    IsBayesianIC u 𝒯 q' t' := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  have ht : t' = fun k τ => t k τ + sideBet i j Ci Cj E c 1 k τ := by
    funext k τ
    by_cases hki : k = i
    · subst hki
      by_cases hτ : τ k ∈ Ci ∧ τ j ∈ Cj
      · by_cases hE : othersTwo k j τ ∈ E
        · rw [((v τ hτ.1 hτ.2).1 hE).1]; simp [sideBet, hτ, hE]
        · rw [((v τ hτ.1 hτ.2).2 hE).1]; simp [sideBet, hτ, hE, sub_eq_add_neg]
      · rw [(vi τ (not_and_or.1 hτ)).1]; simp only [sideBet, hτ, ↓reduceIte, add_zero]
    by_cases hkj : k = j
    · subst hkj
      by_cases hτ : τ i ∈ Ci ∧ τ k ∈ Cj
      · by_cases hE : othersTwo i k τ ∈ E
        · rw [((v τ hτ.1 hτ.2).1 hE).2]; simp [sideBet, hτ, hE, hij.symm, sub_eq_add_neg]
        · rw [((v τ hτ.1 hτ.2).2 hE).2]; simp [sideBet, hτ, hE, hij.symm]
      · rw [(vi τ (not_and_or.1 hτ)).2]; simp only [sideBet, hτ, ↓reduceIte, add_zero]
    · rw [iv k hki hkj]; simp [sideBet, hki, hkj]
  rw [iii, ht]
  exact proposition_10_7_general hBIC hij h hε h1 h2 one_pos

/-- Text after Proposition 10.7 (Börgers, p. 187): the bet by itself is attractive exactly to the
types in `T̂ᵢ` and `T̂ⱼ`. They expect a negative payment if they bet, and all other types of `i` and
`j` would expect a positive payment. -/
theorem claim_10_7_bet_attractive {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j) {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : (p - ε) / (1 - (p - ε)) < c)
    (hc2 : c < (p + ε) / (1 - (p + ε))) :
    (∀ x, ∀ y ∈ Ci, interimPayment 𝒯 (sideBet i j Ci Cj E c 1) i x y < 0 ↔ x ∈ Ci) ∧
      ∀ x, ∀ y ∈ Cj, interimPayment 𝒯 (sideBet i j Ci Cj E c 1) j x y < 0 ↔ x ∈ Cj := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  constructor
  · intro x y hy
    have hl := h.payment_left hij hε h1 h2 one_pos (x := x) hy
    exact ⟨fun hn => by_contra fun hx => lt_asymm hn (hl.2 hx), hl.1⟩
  · intro x y hy
    have hl := h.payment_right hij hε h1 h2 one_pos (x := x) hy
    exact ⟨fun hn => by_contra fun hx => lt_asymm hn (hl.2 hx), hl.1⟩

/-- The size of the bet is a factor of all payments. -/
theorem sideBet_scale (i j : ι) (Ci : Set (T i)) (Cj : Set (T j)) (E : Set (OthersTwo T i j))
    (c κ : ℝ) (k : ι) (τ : (k : ι) → T k) :
    sideBet i j Ci Cj E c κ k τ = κ * sideBet i j Ci Cj E c 1 k τ := by
  unfold sideBet
  split_ifs <;> ring

/-- Text on p. 187 (Börgers): the mechanism remains incentive-compatible if the payments `1` and `c`
of the bet are replaced by `κ` and `κ c`, for every `κ > 0`. -/
theorem claim_10_7_scaled_bet {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {q : ((i : ι) → T i) → A} {t : ι → ((i : ι) → T i) → ℝ} (hBIC : IsBayesianIC u 𝒯 q t)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)}
    {p ε c κ : ℝ} (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε)
    (hc1 : (p - ε) / (1 - (p - ε)) < c) (hc2 : c < (p + ε) / (1 - (p + ε))) (hκ : 0 < κ) :
    IsBayesianIC u 𝒯 q fun k τ => t k τ + κ * sideBet i j Ci Cj E c 1 k τ := by
  obtain ⟨h1, h2⟩ := h.odds hε hc1 hc2
  have h3 := proposition_10_7_general hBIC hij h hε h1 h2 hκ
  simp only [sideBet_scale i j Ci Cj E c κ] at h3
  exact h3

/-- Text on p. 187 (Börgers): agents with inconsistent beliefs are willing to enter arbitrarily
large bets. For every type that bets, the expected gain exceeds every bound `K` if the bet is large
enough. -/
theorem claim_10_7_unbounded_bet {𝒯 : TypeSpace Θ T} {i j : ι} (hij : i ≠ j) {Ci : Set (T i)}
    {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε c : ℝ}
    (h : 𝒯.IsBettingEvent i j Ci Cj E p ε) (hε : 0 < ε) (hc1 : (p - ε) / (1 - (p - ε)) < c)
    (hc2 : c < (p + ε) / (1 - (p + ε))) (K : ℝ) :
    (∀ x ∈ Ci, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, interimPayment 𝒯 (sideBet i j Ci Cj E c κ) i x x ≤ -K) ∧
      ∀ x ∈ Cj, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, interimPayment 𝒯 (sideBet i j Ci Cj E c κ) j x x ≤ -K := by
  have hsc : ∀ κ k (x : T k), interimPayment 𝒯 (sideBet i j Ci Cj E c κ) k x x =
      κ * interimPayment 𝒯 (sideBet i j Ci Cj E c 1) k x x := by
    intro κ k x
    unfold interimPayment
    rw [← expect_const_mul]
    exact congrArg _ (funext fun η => sideBet_scale i j Ci Cj E c κ k _)
  have hk : ∀ r : ℝ, r < 0 → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, κ * r ≤ -K := by
    intro r hr
    refine ⟨-K / r, fun κ hκ => ?_⟩
    have := mul_le_mul_of_nonpos_right hκ hr.le
    rwa [div_mul_cancel₀ _ hr.ne] at this
  obtain ⟨h1, h2⟩ := claim_10_7_bet_attractive hij h hε hc1 hc2
  constructor
  · intro x hx
    obtain ⟨κ₀, hκ⟩ := hk _ ((h1 x x hx).2 hx)
    exact ⟨κ₀, fun κ hκ' => (hsc κ i x).trans_le (hκ κ hκ')⟩
  · intro x hx
    obtain ⟨κ₀, hκ⟩ := hk _ ((h2 x x hx).2 hx)
    exact ⟨κ₀, fun κ hκ' => (hsc κ j x).trans_le (hκ κ hκ')⟩

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# When agents can bet

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.2 (pp. 185-187): when do
the conditions of Proposition 10.7 hold?

* `claim_10_7_independent_beliefs`: they hold if both agents think that the types of the others are
  independent of `τᵢ` and `τⱼ`, but have different beliefs about them.
* `claim_10_7_no_bet_common_prior`: with a common prior no bet between two agents gives any type a
  positive expected gain, if all types that accept the bet expect no loss given that the other agent
  accepts too. This is the theorem of Milgrom and Stokey for two risk-neutral agents (p. 185).
  `claim_10_7_common_prior_no_event`: so the conditions of Proposition 10.7 cannot hold.
* `claim_10_7_belief_complete_no_event`: nor can they hold for all types of a type space in which
  every belief occurs, such as the space of all finite types.
* `betExample`: a type space with three agents in which they hold (`betExample_event`).
* `proposition_10_7_printed_false`: with the signs which are printed in part (v) of Proposition 10.7
  the new mechanism need not be incentive-compatible.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [DecidableEq ι] {Θ T : ι → Type*}

/-! ## Independent beliefs -/

theorem prob_compl {X : Type*} (μ : Lottery X) (E : Set X) : prob μ Eᶜ = 1 - prob μ E := by
  unfold prob
  rw [← expect_const μ 1, ← expect_sub]
  refine expect_congr fun x _ => ?_
  by_cases h : x ∈ E <;> simp [h]

theorem beliefProb_univ (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) (j : ι) :
    𝒯.beliefProb i x (typeEvent j Set.univ) = 1 :=
  prob_eq_one_iff.2 fun _ _ => trivial

/-- Different lotteries give different probabilities to some event. -/
theorem exists_prob_lt {X : Type*} {μ ν : Lottery X} (h : μ ≠ ν) : ∃ E, prob μ E < prob ν E := by
  by_contra! hc
  refine h (Convexity.StdSimplex.ext (Finsupp.ext fun x => ?_))
  have h1 := hc {x}
  have h2 := hc {x}ᶜ
  rw [prob_compl, prob_compl] at h2
  rw [← prob_singleton, ← prob_singleton]
  linarith

/-- Text on p. 187 (Börgers): the conditions of Proposition 10.7 hold if agents `i` and `j` regard
the types of the other agents as independent of the vector `(τᵢ, τⱼ)` of their own types, but hold
different beliefs `νᵢ ≠ νⱼ` about them. Then all types of `i` and `j` bet, and `p`, `ε` can be
chosen such that there are odds `c` as in the proposition. -/
theorem claim_10_7_independent_beliefs {𝒯 : TypeSpace Θ T} {i j : ι}
    {νi νj : Lottery (OthersTwo T i j)} (hν : νi ≠ νj)
    (hi : ∀ x F E, 𝒯.beliefProb i x (othersEvent i j E ∩ typeEvent j F) =
      prob νi E * 𝒯.beliefProb i x (typeEvent j F))
    (hj : ∀ y F E, 𝒯.beliefProb j y (othersEvent i j E ∩ typeEvent i F) =
      prob νj E * 𝒯.beliefProb j y (typeEvent i F)) :
    ∃ (E : Set (OthersTwo T i j)) (p ε c : ℝ), E ≠ Set.univ ∧ 0 < p ∧ p < 1 ∧ 0 < ε ∧ ε < 1 ∧
      𝒯.IsBettingEvent i j Set.univ Set.univ E p ε ∧
      (p - ε) / (1 - (p - ε)) < c ∧ c < (p + ε) / (1 - (p + ε)) := by
  obtain ⟨E, hE⟩ := exists_prob_lt hν
  have h0 := prob_nonneg νi E
  have h1 := prob_le_one νj E
  set a := prob νi E
  set b := prob νj E
  have hci : ∀ x, 𝒯.beliefCond i x (othersEvent i j E) (typeEvent j Set.univ) = a := fun x => by
    rw [beliefCond_eq, hi, beliefProb_univ, mul_one, div_one]
  have hcj : ∀ y, 𝒯.beliefCond j y (othersEvent i j E) (typeEvent i Set.univ) = b := fun y => by
    rw [beliefCond_eq, hj, beliefProb_univ, mul_one, div_one]
  have hlt : ((a + b) / 2 - (b - a) / 4) / (1 - ((a + b) / 2 - (b - a) / 4)) <
      ((a + b) / 2 + (b - a) / 4) / (1 - ((a + b) / 2 + (b - a) / 4)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  refine ⟨E, (a + b) / 2, (b - a) / 4, c, ?_, by linarith, by linarith, by linarith, by linarith,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hc1, hc2⟩
  · intro hu
    have h2 : a = 1 := prob_eq_one_iff.2 fun x _ => hu ▸ trivial
    linarith
  · intro x; rw [beliefProb_univ]; exact one_pos
  · intro x; rw [beliefProb_univ]; exact one_pos
  · intro x _; rw [hci]; linarith
  · exact fun x hx => absurd trivial hx
  · intro y _; rw [hcj]; linarith
  · exact fun x hx => absurd trivial hx

/-! ## No bets with a common prior -/

/-- Bayes' rule for a common prior: the expected value in the belief of the type `x`, multiplied by
the prior probability of `x`. -/
theorem commonPrior_expect {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}
    (hμ : 𝒯.IsCommonPrior μ) (i : ι) (x : T i) (g : ((i : ι) → T i) → ℝ) :
    TypeSpace.marginal μ i x * expect (𝒯.belief i x) (fun η => g (combine i x η)) =
      expect μ ({τ | τ i = x}.indicator g) := by
  classical
  have hw : ∀ η, TypeSpace.marginal μ i x * (𝒯.belief i x).weights η =
      μ.weights (combine i x η) := by
    intro η
    have h := hμ.2 i (combine i x η)
    rw [combine_same, others_combine] at h
    rw [h, mul_div_cancel₀ _ (hμ.1 i x).ne']
  rw [expect_eq_support, expect_eq_support, Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun η _ _ => combine i x η) ?_ ?_ ?_ ?_
  · intro η _ h
    rw [← mul_assoc, hw] at h
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h)
  · intro η _ _ ζ _ _ h
    rw [← others_combine i x η, h, others_combine]
  · intro τ hτ h
    have hx : τ i = x := by
      by_contra hx
      exact h (by simp [hx])
    subst hx
    have h1 := hw (others i τ)
    rw [combine_self] at h1
    have h2 := Finsupp.mem_support_iff.1 hτ
    refine ⟨others i τ, Finsupp.mem_support_iff.2 fun h3 => h2 ?_, ?_, combine_self i τ⟩
    · rw [← h1, h3, mul_zero]
    · rw [← mul_assoc, h1, combine_self]
      simpa using h
  · intro η _ _
    rw [← mul_assoc, hw]
    simp

/-- The expected value under a common prior on the event `τᵢ ∈ C`: the sum over the types in `C`. -/
theorem commonPrior_sum {𝒯 : TypeSpace Θ T} {μ : Lottery ((i : ι) → T i)}
    (hμ : 𝒯.IsCommonPrior μ) (i : ι) (C : Set (T i)) (g : ((i : ι) → T i) → ℝ) :
    ∃ s : Finset (T i), (∀ x, x ∈ s ↔ x ∈ C) ∧ expect μ ({τ | τ i ∈ C}.indicator g) =
      ∑ x ∈ s, TypeSpace.marginal μ i x *
        expect (𝒯.belief i x) (fun η => g (combine i x η)) := by
  classical
  have hs : ∀ x, x ∈ μ.weights.support.image (fun τ => τ i) := by
    intro x
    obtain ⟨τ, hτ, hx⟩ := prob_pos_iff.1 (hμ.1 i x)
    exact Finset.mem_image.2 ⟨τ, hτ, hx⟩
  refine ⟨(μ.weights.support.image fun τ => τ i).filter (· ∈ C), fun x => by simp [hs], ?_⟩
  simp only [commonPrior_expect hμ]
  rw [← expect_sum]
  refine expect_congr fun τ _ => ?_
  simp only [Set.indicator_apply]
  by_cases h : τ i ∈ C
  · rw [Finset.sum_eq_single (τ i)]
    · simp [h]
    · intro x _ hx
      simp [hx.symm]
    · exact fun h' => absurd (Finset.mem_filter.2 ⟨hs _, h⟩) h'
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      have : τ i ≠ x := fun e => h (e ▸ (Finset.mem_filter.1 hx).2)
      simp [this]

/-- Text on p. 185 (Börgers), the theorem of Milgrom and Stokey for two risk-neutral agents. The
beliefs come from a common prior. If the types in `Cᵢ` and `Cⱼ` accept a bet, then `j` pays `b τ` to
`i`. If no type that accepts expects a loss, given that the other agent accepts too, then no type
that accepts expects a gain. The payment `b τ` may depend on the types of all agents. -/
theorem claim_10_7_no_bet_common_prior {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.HasCommonPrior) {i j : ι}
    {Ci : Set (T i)} {Cj : Set (T j)} (b : ((k : ι) → T k) → ℝ)
    (hi : ∀ x ∈ Ci, 0 ≤ expect (𝒯.belief i x) fun η =>
      (typeEvent j Cj).indicator b (combine i x η))
    (hj : ∀ y ∈ Cj, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) ≤ 0) :
    (∀ x ∈ Ci, expect (𝒯.belief i x) (fun η =>
      (typeEvent j Cj).indicator b (combine i x η)) = 0) ∧
    ∀ y ∈ Cj, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) = 0 := by
  obtain ⟨μ, hμ⟩ := h𝒯
  obtain ⟨s, hs, h1⟩ := commonPrior_sum hμ i Ci ((typeEvent j Cj).indicator b)
  obtain ⟨r, hr, h2⟩ := commonPrior_sum hμ j Cj ((typeEvent i Ci).indicator b)
  have h3 : expect μ ({τ | τ i ∈ Ci}.indicator ((typeEvent j Cj).indicator b)) =
      expect μ ({τ | τ j ∈ Cj}.indicator ((typeEvent i Ci).indicator b)) := by
    change expect μ ((typeEvent i Ci).indicator ((typeEvent j Cj).indicator b)) =
      expect μ ((typeEvent j Cj).indicator ((typeEvent i Ci).indicator b))
    rw [Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
  have p1 : ∀ x ∈ s, 0 ≤ TypeSpace.marginal μ i x * expect (𝒯.belief i x) fun η =>
      (typeEvent j Cj).indicator b (combine i x η) :=
    fun x hx => mul_nonneg (hμ.1 i x).le (hi x ((hs x).1 hx))
  have p2 : ∀ y ∈ r, TypeSpace.marginal μ j y * expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) ≤ 0 :=
    fun y hy => mul_nonpos_of_nonneg_of_nonpos (hμ.1 j y).le (hj y ((hr y).1 hy))
  have s1 := Finset.sum_nonneg p1
  have s2 := Finset.sum_nonpos p2
  rw [← h1] at s1
  rw [← h2, ← h3] at s2
  have h0 := le_antisymm s2 s1
  constructor
  · intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg p1).1 (h1 ▸ h0) x ((hs x).2 hx)
    exact (mul_eq_zero.1 this).resolve_left (hμ.1 i x).ne'
  · intro y hy
    have := (Finset.sum_eq_zero_iff_of_nonpos p2).1 (h2 ▸ h3 ▸ h0) y ((hr y).2 hy)
    exact (mul_eq_zero.1 this).resolve_left (hμ.1 j y).ne'

/-- Text on pp. 185-187 (Börgers): with a common prior the conditions of Proposition 10.7 cannot
hold; they need inconsistent beliefs. -/
theorem claim_10_7_common_prior_no_event {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.HasCommonPrior) {i j : ι}
    (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε : ℝ}
    (hε : 0 < ε) : ¬ 𝒯.IsBettingEvent i j Ci Cj E p ε := by
  intro h
  have hb := h.bounds
  have hp : 0 < 1 - p := by linarith
  have h1 : p - ε < p / (1 - p) * (1 - (p - ε)) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; linarith
  have h2 : p / (1 - p) * (1 - (p + ε)) < p + ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith
  have hl : ∀ x ∈ Ci, _ := fun x hx => (h.payment_left hij hε h1 h2 one_pos hx).1 hx
  have hr : ∀ y ∈ Cj, _ := fun y hy => (h.payment_right hij hε h1 h2 one_pos hy).1 hy
  set b : ((k : ι) → T k) → ℝ := fun τ => -sideBet i j Ci Cj E (p / (1 - p)) 1 i τ with hbdef
  have ei : ∀ x, expect (𝒯.belief i x) (fun η =>
      (typeEvent j Cj).indicator b (combine i x η)) =
      -interimPayment 𝒯 (sideBet i j Ci Cj E (p / (1 - p)) 1) i x x := by
    intro x
    rw [interimPayment, ← expect_neg]
    refine expect_congr fun η _ => ?_
    by_cases hη : combine i x η j ∈ Cj <;> simp [hη, hbdef, sideBet]
  have ej : ∀ y, expect (𝒯.belief j y) (fun η =>
      (typeEvent i Ci).indicator b (combine j y η)) =
      interimPayment 𝒯 (sideBet i j Ci Cj E (p / (1 - p)) 1) j y y := by
    intro y
    refine expect_congr fun η _ => ?_
    by_cases hη : combine j y η i ∈ Ci <;>
      simp [hη, hbdef, sideBet, hij.symm]
    split_ifs <;> simp
  have key := (claim_10_7_no_bet_common_prior ⟨h𝒯.choose, h𝒯.choose_spec⟩ b
    (fun x hx => by rw [ei]; linarith [hl x hx]) fun y hy => by rw [ej]; exact (hr y hy).le).1
  obtain ⟨y₀⟩ := 𝒯.nonempty j
  obtain ⟨η, _, hx⟩ := prob_pos_iff.1 (h.pos_right y₀)
  have h3 := key _ hx
  rw [ei] at h3
  linarith [hl _ hx]

/-! ## Large type spaces -/

omit [DecidableEq ι] in
theorem prob_dirac {X : Type*} (x : X) (E : Set X) [Decidable (x ∈ E)] :
    prob (dirac x) E = if x ∈ E then 1 else 0 := by
  rw [prob, expect_dirac]
  by_cases h : x ∈ E <;> simp [h]

/-- On a type space in which every belief (of finite support) occurs, the conditions of Proposition
10.7 cannot hold for all types. By condition (i) no type of `i` is certain that `τⱼ` is not in `Cⱼ`,
so `Cⱼ` contains all types, and in the same way `Cᵢ`. But types of `i` and `j` which are certain of
the same types of the other agents do not disagree. So the remark on p. 194 (Börgers) that on the
space of all finite types Proposition 10.7 can be applied needs an extra step: the bet must be made
on a part of the type space, and the choices of all other types have to be found.
See the module `DominanceBets`. -/
theorem claim_10_7_belief_complete_no_event {𝒯 : TypeSpace Θ T} (hc : 𝒯.IsBeliefComplete)
    {i j : ι} (hij : i ≠ j) {Ci : Set (T i)} {Cj : Set (T j)} {E : Set (OthersTwo T i j)} {p ε : ℝ}
    (hε : 0 < ε) : ¬ 𝒯.IsBettingEvent i j Ci Cj E p ε := by
  classical
  intro h
  let τ : (k : ι) → T k := fun k => (𝒯.nonempty k).some
  have hbel : ∀ k, ∃ x : T k, 𝒯.belief k x = dirac (others k τ) := fun k =>
    (hc k (𝒯.payoffType k (τ k)) (dirac (others k τ))).imp fun _ h => h.2
  have hprob : ∀ k (x : T k), 𝒯.belief k x = dirac (others k τ) → ∀ F : Set ((k : ι) → T k),
      𝒯.beliefProb k x F = if Function.update τ k x ∈ F then 1 else 0 := by
    intro k x hx F
    rw [TypeSpace.beliefProb, hx, prob_dirac]
    simp only [Set.mem_ofPred_eq, combine_others]
  obtain ⟨x, hx⟩ := hbel i
  obtain ⟨y, hy⟩ := hbel j
  -- `x` thinks it possible that the type of `j` is in `Cj`, and `y` that the type of `i` is in `Ci`
  have hall : ∀ z, z ∈ Ci := by
    intro z
    obtain ⟨y', -, hy'⟩ := hc j (𝒯.payoffType j (τ j)) (dirac (others j (Function.update τ i z)))
    obtain ⟨η, hη, hz⟩ := prob_pos_iff.1 (h.pos_right y')
    rw [hy', mem_support_dirac] at hη
    rw [hη] at hz
    have hz' : combine j y' (others j (Function.update τ i z)) i ∈ Ci := hz
    rwa [combine_ne _ _ _ hij, others_apply, Function.update_self] at hz'
  have hall' : ∀ z, z ∈ Cj := by
    intro z
    obtain ⟨x', -, hx'⟩ := hc i (𝒯.payoffType i (τ i)) (dirac (others i (Function.update τ j z)))
    obtain ⟨η, hη, hz⟩ := prob_pos_iff.1 (h.pos_left x')
    rw [hx', mem_support_dirac] at hη
    rw [hη] at hz
    have hz' : combine i x' (others i (Function.update τ j z)) j ∈ Cj := hz
    rwa [combine_ne _ _ _ hij.symm, others_apply, Function.update_self] at hz'
  have e1 : othersTwo i j (Function.update τ i x) = othersTwo i j τ :=
    funext fun k => Function.update_of_ne k.2.1 _ _
  have e2 : othersTwo i j (Function.update τ j y) = othersTwo i j τ :=
    funext fun k => Function.update_of_ne k.2.2 _ _
  have h1 := h.left_mem x (hall x)
  have h2 := h.right_mem y (hall' y)
  rw [beliefCond_eq, hprob i x hx, hprob i x hx] at h1
  rw [beliefCond_eq, hprob j y hy, hprob j y hy] at h2
  simp only [Set.mem_inter_iff, mem_othersEvent, mem_typeEvent, e1, e2, hall, hall', and_true,
    ↓reduceIte, div_one] at h1 h2
  linarith

/-! ## An example with three agents -/

/-- The lottery on `Bool` which gives `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Lottery Bool :=
  lotteryOf (fun b => if b then p else 1 - p) (fun b => by cases b <;> simp [h0, h1]) (by simp)

theorem expect_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    expect (coin p h0 h1) f = p * f true + (1 - p) * f false := by
  simp [coin, expect_lotteryOf]

/-- The probability with which the type `x` of agent `i` expects the type `true` of agent 3 (index
`2`): `1/4` for the type `true` of agent 1 and the type `false` of agent 2, `3/4` for the others. -/
noncomputable def betExampleProb (i : Fin 3) (x : Bool) : ℝ :=
  if (i = 0 ↔ x = true) then 1 / 4 else 3 / 4

theorem betExampleProb_mem (i : Fin 3) (x : Bool) :
    0 ≤ betExampleProb i x ∧ betExampleProb i x ≤ 1 := by
  unfold betExampleProb; split_ifs <;> norm_num

/-- A type space with three agents and two types of each agent. All agents are sure that agents 1
and 2 have the type `true`; they have different beliefs about the type of agent 3. -/
noncomputable def betExample : TypeSpace (fun _ : Fin 3 => Bool) (fun _ => Bool) where
  nonempty _ := ⟨true⟩
  payoffType _ := id
  belief i x := (coin (betExampleProb i x) (betExampleProb_mem i x).1
    (betExampleProb_mem i x).2).map fun b => others i fun k => if k = 2 then b else true

theorem expect_betExample (i : Fin 3) (x : Bool) (f : Others (fun _ : Fin 3 => Bool) i → ℝ) :
    expect (betExample.belief i x) f =
      betExampleProb i x * f (others i fun _ => true) +
        (1 - betExampleProb i x) * f (others i fun k => if k = 2 then false else true) := by
  simp only [betExample, expect_map, expect_coin]
  simp

/-- The conditions of Proposition 10.7 hold in the example, with `p = 1/2` and `ε = 1/4`. The types
`true` of agents 1 and 2 bet on the event that agent 3 has the type `true`. -/
theorem betExample_event : betExample.IsBettingEvent 0 1 {true} {true}
    {ρ | ρ ⟨2, by decide⟩ = true} (1 / 2) (1 / 4) := by
  have hb : ∀ i x E, betExample.beliefProb i x E =
      betExampleProb i x * E.indicator (fun _ => 1) (Function.update (fun _ => true) i x) +
      (1 - betExampleProb i x) * E.indicator (fun _ => 1)
        (Function.update (fun k => if k = 2 then false else true) i x) := by
    intro i x E
    rw [TypeSpace.beliefProb, prob, expect_betExample, ← combine_others, ← combine_others]
    rfl
  have h1 : ∀ x, betExample.beliefProb 0 x (typeEvent 1 {true}) = 1 := fun x => by
    rw [hb]; simp
  have h2 : ∀ x, betExample.beliefProb 1 x (typeEvent 0 {true}) = 1 := fun x => by
    rw [hb]; simp
  have h3 : ∀ x, betExample.beliefCond 0 x (othersEvent 0 1 {ρ | ρ ⟨2, by decide⟩ = true})
      (typeEvent 1 {true}) = betExampleProb 0 x := fun x => by
    rw [beliefCond_eq, h1, hb]; simp [othersTwo]
  have h4 : ∀ x, betExample.beliefCond 1 x (othersEvent 0 1 {ρ | ρ ⟨2, by decide⟩ = true})
      (typeEvent 0 {true}) = betExampleProb 1 x := fun x => by
    rw [beliefCond_eq, h2, hb]; simp [othersTwo]
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h1]; exact one_pos
  · rw [h2]; exact one_pos
  · obtain rfl : x = true := hx
    rw [h3]; norm_num [betExampleProb]
  · obtain rfl : x = false := by simpa using hx
    rw [h3]; norm_num [betExampleProb]
  · obtain rfl : x = true := hx
    rw [h4]; norm_num [betExampleProb]
  · obtain rfl : x = false := by simpa using hx
    rw [h4]; norm_num [betExampleProb]

/-- With the signs of part (v) of **Proposition 10.7** as printed (Börgers, p. 187) the statement is
false: agent `i` receives a dollar if the types of the others are in `T̂₋ᵢⱼ`, which the types in
`T̂ᵢ` think unlikely. In the example all assumptions hold, with `p = 1/2`, `ε = 1/4`, `cᵢ = 1`, a
constant alternative and no transfers in the given mechanism, but the new mechanism is not Bayesian
incentive-compatible. -/
theorem proposition_10_7_printed_false : ¬ ∀ (u : Fin 3 → Unit → (Fin 3 → Bool) → ℝ)
    (𝒯 : TypeSpace (fun _ : Fin 3 => Bool) (fun _ => Bool)) (q : (Fin 3 → Bool) → Unit)
    (t t' : Fin 3 → (Fin 3 → Bool) → ℝ), IsBayesianIC u 𝒯 q t →
    ∀ (i j : Fin 3), i ≠ j → ∀ (Ci Cj : Set Bool) (E : Set (OthersTwo (fun _ => Bool) i j))
    (p ε c : ℝ), 0 < p → p < 1 → 0 < ε → ε < 1 → E ≠ Set.univ → 𝒯.IsBettingEvent i j Ci Cj E p ε →
    (p - ε) / (1 - (p - ε)) < c → c < (p + ε) / (1 - (p + ε)) →
    (∀ k, k ≠ i → k ≠ j → t' k = t k) →
    (∀ τ, τ i ∈ Ci → τ j ∈ Cj →
      (othersTwo i j τ ∈ E → t' i τ = t i τ - 1 ∧ t' j τ = t j τ + 1) ∧
      (othersTwo i j τ ∉ E → t' i τ = t i τ + c ∧ t' j τ = t j τ - c)) →
    (∀ τ, τ i ∉ Ci ∨ τ j ∉ Cj → t' i τ = t i τ ∧ t' j τ = t j τ) →
    IsBayesianIC u 𝒯 q t' := by
  intro h
  have h1 := h (fun _ _ _ => 0) betExample (fun _ => ()) (fun _ _ => 0)
    (fun k τ => -sideBet (T := fun _ => Bool) 0 1 {true} {true}
      {ρ | ρ ⟨2, by decide⟩ = true} 1 1 k τ)
    (fun i x y => by simp [reportUtility]) 0 1 (by decide) {true} {true} _ (1 / 2) (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ betExample_event (by norm_num)
    (by norm_num) (fun k h0 h1 => by funext τ; simp [sideBet, h0, h1])
    (fun τ h0 h1 => ?_) (fun τ h0 => ?_)
  · have h2 := h1 0 true false
    clear h h1
    simp only [reportUtility, expect_betExample, combine_others] at h2
    simp [sideBet, betExampleProb, othersTwo] at h2
    norm_num at h2
  · intro hu
    have : (fun _ => false) ∈ {ρ : OthersTwo (fun _ : Fin 3 => Bool) 0 1 |
      ρ ⟨2, by decide⟩ = true} := hu ▸ trivial
    simp at this
  · clear h
    simp only [Set.mem_singleton_iff] at h0 h1
    constructor <;> intro hE <;> simp_all [sideBet]
  · simp only [sideBet, not_and_or.2 h0, ↓reduceIte, neg_zero, and_self]

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Outcomes that depend only on payoff types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.7.3 (pp. 188-189).

* `outcomeSet`, `allocationSet`: the correspondences `F(θ)` and `F̂(θ)`.
* `proposition_10_8`: if the type space has a large variety of certainties and `F(θ)` is a singleton
  for every `θ`, then truth-telling is an ex post Bayesian equilibrium of the reduced direct
  mechanism `F`. `claim_10_7_expost_iff`: so exactly the ex post implementable rules can be
  implemented in this sense.
* `proposition_10_9`: the quasi-linear case, in which only `F̂(θ)` must be a singleton. The proof
  needs that agents with the same beliefs can have every payoff type
  (`TypeSpace.HasSharedCertainties`). `claim_10_7_expost_iff_transfers`: the equivalence.
* `proposition_10_9_printed_false`: a large variety of certainties is not enough. If payoff types
  are common knowledge, a mechanism can punish inconsistent reports, and also rules can be
  implemented which are not ex post implementable.
* `finiteTypes_sharedCertainties`: the space of finite types has the stronger property. So has the
  universal type space, in which every belief is held with every payoff type.
* `claim_10_7_projection`, `claim_10_7_projection_strict`: it is weaker to require that `F̂(θ)` is a
  singleton than that `F(θ)` is (p. 189).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Θ : ι → Type u} {T S : ι → Type*} {A : Type*}

/-! ## The correspondences -/

/-- The set `F(θ)` of the outcomes which the mechanism `M` with the strategies `σ` implements for
the payoff types `θ` (Börgers, p. 188). Outcomes are lotteries over alternatives. -/
def outcomeSet (𝒯 : TypeSpace Θ T) (M : Mechanism S A) (σ : StrategyProfile T S)
    (θ : (i : ι) → Θ i) : Set (Lottery A) := {ℓ | ∃ τ, 𝒯.payoffTypes τ = θ ∧ M.outcomeAt σ τ = ℓ}

/-- The set `F̂(θ)`: the outcomes without the transfers (Börgers, p. 188). -/
def allocationSet (𝒯 : TypeSpace Θ T) (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile T S)
    (θ : (i : ι) → Θ i) : Set (Lottery A) := (fun ℓ => ℓ.map Prod.fst) '' outcomeSet 𝒯 M σ θ

/-- If `F(θ)` is a singleton, so is `F̂(θ)` (Börgers, p. 189). -/
theorem claim_10_7_projection {𝒯 : TypeSpace Θ T} {M : Mechanism S (A × (ι → ℝ))}
    {σ : StrategyProfile T S} {θ : (i : ι) → Θ i} {ℓ : Lottery (A × (ι → ℝ))}
    (h : outcomeSet 𝒯 M σ θ = {ℓ}) : allocationSet 𝒯 M σ θ = {ℓ.map Prod.fst} := by
  rw [allocationSet, h, Set.image_singleton]

/-! ## Ex post equilibria of reduced direct mechanisms -/

/-- Truth-telling is an ex post Bayesian equilibrium of the reduced direct mechanism `G` if no agent
gains by a false report of his payoff type when the others report theirs truthfully. If every
payoff type occurs, this is also necessary. -/
theorem truthfulReduced_expost {u : ι → A → ((i : ι) → Θ i) → ℝ} (𝒯 : TypeSpace Θ T)
    {G : ReducedMechanism Θ A}
    (h : ∀ i θ y, expect (G.outcome (Function.update θ i y)) (fun a => u i a θ) ≤
      expect (G.outcome θ) fun a => u i a θ) : IsExPostEquilibrium u 𝒯 G (truthfulReduced 𝒯) := by
  rw [isExPostEquilibrium_iff]
  intro i τ ν
  rw [exPostUtility_eq_pure]
  have h1 : ∀ y, exPostUtility u 𝒯 G (truthfulReduced 𝒯) i τ (dirac y) =
      expect (G.outcome (Function.update (𝒯.payoffTypes τ) i y))
        fun a => u i a (𝒯.payoffTypes τ) := by
    intro y
    rw [exPostUtility, StrategyProfile.update_at, ← combine_others, ← mixedOutcome_combine_dirac]
    rfl
  refine (expect_mono fun y _ => ?_).trans_eq (expect_const ν _)
  rw [show truthfulReduced 𝒯 i (τ i) = dirac (𝒯.payoffTypes τ i) from rfl, h1, h1,
    Function.update_eq_self]
  exact h i _ y

/-- The outcome if the types `τ` report their payoff types truthfully. -/
theorem outcomeAt_truthfulReduced (𝒯 : TypeSpace Θ T) (G : ReducedMechanism Θ A)
    (τ : (i : ι) → T i) : G.outcomeAt (truthfulReduced 𝒯) τ = G.outcome (𝒯.payoffTypes τ) :=
  mixedOutcome_dirac G (𝒯.payoffTypes τ)

/-! ## Proposition 10.8 -/

/-- The argument in the proof of Proposition 10.8 (Börgers, p. 188). The type `x` with payoff type
`θᵢ` is certain that the payoff types of the others are `θ₋ᵢ`. If it plays the strategy of the type
`z`, the outcome is the one for the payoff type of `z`. -/
theorem interimUtility_certain_payoffTypes {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S A} {σ : StrategyProfile T S} {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ)) {i : ι} {θ : (i : ι) → Θ i} {x : T i}
    (hx : 𝒯.payoffType i x = θ i)
    (hb : prob (𝒯.belief i x) {ζ | 𝒯.payoffTypesOthers i ζ = others i θ} = 1) (z : T i) :
    interimUtility u 𝒯 M σ i x (σ i z) =
      expect (f (Function.update θ i (𝒯.payoffType i z))) fun a => u i a θ := by
  rw [interimUtility, ← expect_const (𝒯.belief i x)
    (expect (f (Function.update θ i (𝒯.payoffType i z))) fun a => u i a θ)]
  refine expect_congr fun η hη => ?_
  have h1 : 𝒯.payoffTypesOthers i η = others i θ := prob_eq_one_iff.1 hb η hη
  rw [← StrategyProfile.at_combine]
  change expect (M.outcomeAt σ (combine i z η)) _ = _
  rw [hF, TypeSpace.payoffTypes_combine, TypeSpace.payoffTypes_combine, h1, hx, combine_others,
    combine_others, Function.update_eq_self]

/-- **Proposition 10.8** (Börgers, p. 188). Let the type space have a large variety of certainties,
and let `σ` be a Bayesian equilibrium of the mechanism `M` such that for every `θ` the set `F(θ)`
contains exactly one element `f θ`. Then truth-telling is an ex post Bayesian equilibrium of the
reduced direct mechanism `f`, and the outcomes are the same.

The book compares the type `τᵢ` with a type with the same belief and another payoff type. Such a
type need not exist, but the proof does not need it: every type with the other payoff type will
do. -/
theorem proposition_10_8 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) {M : Mechanism S A} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium u 𝒯 M σ) {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ θ, outcomeSet 𝒯 M σ θ = {f θ}) (hΘ : ∀ i, Nonempty (Θ i)) :
    IsExPostEquilibrium u 𝒯 (⟨hΘ, f⟩ : ReducedMechanism Θ A) (truthfulReduced 𝒯) ∧
      ∀ τ, (⟨hΘ, f⟩ : ReducedMechanism Θ A).outcomeAt (truthfulReduced 𝒯) τ = M.outcomeAt σ τ := by
  have hF' : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ) := fun τ => by
    have h : M.outcomeAt σ τ ∈ outcomeSet 𝒯 M σ (𝒯.payoffTypes τ) := ⟨τ, rfl, rfl⟩
    rwa [hF] at h
  refine ⟨truthfulReduced_expost 𝒯 fun i θ y => ?_, fun τ => by
    rw [outcomeAt_truthfulReduced, hF']⟩
  obtain ⟨x, hx, hb⟩ := hv i (θ i) (others i θ)
  obtain ⟨z, hz, -⟩ := hv i y (others i θ)
  have h := hσ i x (σ i z)
  rwa [interimUtility_certain_payoffTypes hF' hx hb,
    interimUtility_certain_payoffTypes hF' hx hb, hz, hx,
    Function.update_eq_self] at h

/-- Text after Proposition 10.8 (Börgers, p. 188): to implement a unique outcome for every vector of
payoff types, one can restrict attention to reduced direct mechanisms and ex post Bayesian
equilibria. On a type space with a large variety of certainties the rule `f` can be implemented in
this sense if and only if truth-telling is ex post optimal for the payoff types. -/
theorem claim_10_7_expost_iff {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) (f : ((i : ι) → Θ i) → Lottery A) :
    (∃ (S : ι → Type u) (M : Mechanism S A) (σ : StrategyProfile T S),
      IsBayesianEquilibrium u 𝒯 M σ ∧ ∀ θ, outcomeSet 𝒯 M σ θ = {f θ}) ↔
      ∀ i θ y, expect (f (Function.update θ i y)) (fun a => u i a θ) ≤
        expect (f θ) fun a => u i a θ := by
  constructor
  · rintro ⟨S, M, σ, hσ, hF⟩ i θ y
    have hF' : ∀ τ, M.outcomeAt σ τ = f (𝒯.payoffTypes τ) := fun τ => by
      have h : M.outcomeAt σ τ ∈ outcomeSet 𝒯 M σ (𝒯.payoffTypes τ) := ⟨τ, rfl, rfl⟩
      rwa [hF] at h
    obtain ⟨x, hx, hb⟩ := hv i (θ i) (others i θ)
    obtain ⟨z, hz, -⟩ := hv i y (others i θ)
    have h := hσ i x (σ i z)
    rwa [interimUtility_certain_payoffTypes hF' hx hb,
      interimUtility_certain_payoffTypes hF' hx hb, hz, hx,
      Function.update_eq_self] at h
  · intro h
    have hΘ : ∀ i, Nonempty (Θ i) := fun i => (𝒯.nonempty i).map (𝒯.payoffType i)
    refine ⟨Θ, ⟨hΘ, f⟩, truthfulReduced 𝒯, (truthfulReduced_expost 𝒯 h).1, fun θ => ?_⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · choose τ hτ using fun i => hv i (θ i) (others i θ)
      have h1 : 𝒯.payoffTypes τ = θ := funext fun i => (hτ i).1
      exact ⟨τ, h1, by rw [outcomeAt_truthfulReduced, h1]⟩
    · rintro ℓ ⟨τ, rfl, rfl⟩
      rw [outcomeAt_truthfulReduced]

/-! ## Proposition 10.9 -/

/-- The property of the type space which the proof of Proposition 10.9 uses (Börgers, p. 189): for
every agent `i` and all payoff types `θ₋ᵢ` of the others there is *one* belief which is certain of
`θ₋ᵢ` and which is held together with every payoff type of `i`. -/
def TypeSpace.HasSharedCertainties (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i (η : Others Θ i), ∃ β, prob β {ζ | 𝒯.payoffTypesOthers i ζ = η} = 1 ∧
    ∀ x, ∃ y, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = β

omit [Fintype ι] [DecidableEq ι] in
/-- A large variety of certainties is enough if every belief that occurs is held together with every
payoff type. -/
theorem TypeSpace.LargeVarietyOfCertainties.shared {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.LargeVarietyOfCertainties) (hf : 𝒯.PayoffTypesFree) : 𝒯.HasSharedCertainties := by
  intro i η
  obtain ⟨z, -, hz⟩ := hv i (𝒯.payoffType i (𝒯.nonempty i).some) η
  exact ⟨𝒯.belief i z, hz, hf i z⟩

omit [Fintype ι] [DecidableEq ι] in
theorem TypeSpace.HasSharedCertainties.largeVariety {𝒯 : TypeSpace Θ T}
    (h : 𝒯.HasSharedCertainties) : 𝒯.LargeVarietyOfCertainties := by
  intro i x η
  obtain ⟨β, hβ, hy⟩ := h i η
  obtain ⟨y, hx, hb⟩ := hy x
  exact ⟨y, hx, by rw [hb]; exact hβ⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The space of finite types has the property. -/
theorem finiteTypes_sharedCertainties [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} :
    (finiteTypes hΘ).HasSharedCertainties :=
  finiteTypes_largeVariety.shared finiteTypes_isBeliefComplete.payoffTypesFree

/-- The reduced direct mechanism which implements the lottery `f θ` over alternatives and in which
agent `i` pays `t i θ`. -/
noncomputable def reducedWithTransfers (hΘ : ∀ i, Nonempty (Θ i)) (f : ((i : ι) → Θ i) → Lottery A)
    (t : ι → ((i : ι) → Θ i) → ℝ) : ReducedMechanism Θ (A × (ι → ℝ)) where
  nonempty := hΘ
  outcome θ := (f θ).map fun a => (a, fun i => t i θ)

/-- The payment which the type `y` of agent `i` expects in the equilibrium `σ`. -/
noncomputable def equilibriumPayment (𝒯 : TypeSpace Θ T) (M : Mechanism S (A × (ι → ℝ)))
    (σ : StrategyProfile T S) (i : ι) (y : T i) : ℝ :=
  expect (𝒯.belief i y) fun η => expect (M.outcomeAt σ (combine i y η)) fun o => o.2 i

/-- **Proposition 10.9** (Börgers, p. 189), corrected. Utility is quasi-linear, and for all payoff
types `θ₋ᵢ` there is a belief certain of `θ₋ᵢ` which is held with every payoff type of `i`. Let `σ`
be a Bayesian equilibrium of `M` such that for every `θ` the set `F̂(θ)` contains exactly one
element `f θ`. Then there are transfers `t` such that truth-telling is an ex post Bayesian
equilibrium of the reduced direct mechanism `(f, t)`.

As the text after the proposition says, `t i θ` is the expected payment in the given mechanism of a
type of `i` with the payoff type `θᵢ` who is certain that the others have the payoff types `θ₋ᵢ`. -/
theorem proposition_10_9 {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.HasSharedCertainties) {M : Mechanism S (A × (ι → ℝ))} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ) {f : ((i : ι) → Θ i) → Lottery A}
    (hF : ∀ θ, allocationSet 𝒯 M σ θ = {f θ}) (hΘ : ∀ i, Nonempty (Θ i)) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ,
      IsExPostEquilibrium (quasiLinear u) 𝒯 (reducedWithTransfers hΘ f t) (truthfulReduced 𝒯) ∧
      ∀ i θ, ∃ y : T i, 𝒯.payoffType i y = θ i ∧
        prob (𝒯.belief i y) {ζ | 𝒯.payoffTypesOthers i ζ = others i θ} = 1 ∧
        t i θ = equilibriumPayment 𝒯 M σ i y := by
  have hF' : ∀ τ, (M.outcomeAt σ τ).map Prod.fst = f (𝒯.payoffTypes τ) := fun τ => by
    have h : (M.outcomeAt σ τ).map Prod.fst ∈ allocationSet 𝒯 M σ (𝒯.payoffTypes τ) :=
      ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
    rwa [hF] at h
  choose β hβ y hy hb using hv
  refine ⟨fun i θ => equilibriumPayment 𝒯 M σ i (y i (others i θ) (θ i)), ?_, fun i θ =>
    ⟨y i (others i θ) (θ i), hy _ _ _, by rw [hb]; exact hβ _ _, rfl⟩⟩
  -- the utility of the type `x` who plays the strategy of the type `z` with the same belief
  have key : ∀ i θ x', interimUtility (quasiLinear u) 𝒯 M σ i (y i (others i θ) (θ i))
      (σ i (y i (others i θ) x')) =
        expect (f (Function.update θ i x')) (fun a => u i a θ) -
          equilibriumPayment 𝒯 M σ i (y i (others i θ) x') := by
    intro i θ x'
    rw [interimUtility, equilibriumPayment, hb, hb,
      ← expect_const (β i (others i θ)) (expect (f (Function.update θ i x')) fun a => u i a θ),
      ← expect_sub]
    refine expect_congr fun η hη => ?_
    have h1 : 𝒯.payoffTypesOthers i η = others i θ := prob_eq_one_iff.1 (hβ _ _) η hη
    rw [← StrategyProfile.at_combine]
    change expect (M.outcomeAt σ (combine i (y i (others i θ) x') η)) _ = _
    have h2 := hF' (combine i (y i (others i θ) x') η)
    rw [TypeSpace.payoffTypes_combine, h1, hy, combine_others] at h2
    rw [TypeSpace.payoffTypes_combine, h1, hy, combine_others, Function.update_eq_self, ← h2,
      expect_map, ← expect_sub]
    rfl
  refine truthfulReduced_expost 𝒯 fun i θ x' => ?_
  have h := hσ i (y i (others i θ) (θ i)) (σ i (y i (others i θ) x'))
  rw [key, key, Function.update_eq_self] at h
  simp only [reducedWithTransfers, expect_map, quasiLinear, expect_sub, expect_const, others_update,
    Function.update_self]
  exact h

/-- **Proposition 10.9** (Börgers, p. 189) on the space of all finite types, where no further
assumption is needed. -/
theorem proposition_10_9_finite_types {hΘ : ∀ i, Nonempty (Θ i)}
    {u : ι → A → ((i : ι) → Θ i) → ℝ} {M : Mechanism S (A × (ι → ℝ))}
    {σ : StrategyProfile (FiniteType Θ) S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ)
    {f : ((i : ι) → Θ i) → Lottery A} (hF : ∀ θ, allocationSet (finiteTypes hΘ) M σ θ = {f θ}) :
    ∃ t : ι → ((i : ι) → Θ i) → ℝ, IsExPostEquilibrium (quasiLinear u) (finiteTypes hΘ)
      (reducedWithTransfers hΘ f t) (truthfulReduced (finiteTypes hΘ)) :=
  (proposition_10_9 finiteTypes_sharedCertainties hσ hF hΘ).imp fun _ h => h.1

omit [Fintype ι] [DecidableEq ι] in
/-- The reduced direct mechanism for a rule `q` without lotteries. -/
theorem reducedWithTransfers_dirac (hΘ : ∀ i, Nonempty (Θ i)) (q : ((i : ι) → Θ i) → A)
    (t : ι → ((i : ι) → Θ i) → ℝ) :
    reducedWithTransfers hΘ (fun θ => dirac (q θ)) t = transferMechanism hΘ q t :=
  congrArg (Mechanism.mk hΘ) (funext fun θ => lottery_ext_expect fun g => by
    rw [expect_map, expect_dirac, expect_dirac])

/-- On a type space as in `proposition_10_9` a decision rule `q` without lotteries is the unique
element of `F̂` for some mechanism with transfers and some Bayesian equilibrium of it if and only if
it is part of an ex post incentive-compatible mechanism `(q, t)` in the sense of Chapter 9 (p. 162).
So robust implementability is ex post implementability (Börgers, p. 189). -/
theorem claim_10_7_expost_iff_transfers {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (hv : 𝒯.HasSharedCertainties) (q : ((i : ι) → Θ i) → A) :
    (∃ (S : ι → Type u) (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile T S),
      IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ ∧
        ∀ θ, allocationSet 𝒯 M σ θ = {dirac (q θ)}) ↔
      ∃ t : ι → ((i : ι) → Θ i) → ℝ, VotingInterdependence.IsExPostIC u q t := by
  have hΘ : ∀ i, Nonempty (Θ i) := fun i => (𝒯.nonempty i).map (𝒯.payoffType i)
  have he := hv.largeVariety.everyPayoffType
  constructor
  · rintro ⟨S, M, σ, hσ, hF⟩
    obtain ⟨t, ht, -⟩ := proposition_10_9 hv hσ hF hΘ
    rw [reducedWithTransfers_dirac] at ht
    exact ⟨t, (isExPostEquilibrium_reduced_iff he hΘ).1 ht⟩
  · rintro ⟨t, ht⟩
    have h1 := (isExPostEquilibrium_reduced_iff he hΘ).2 ht
    have h2 : ∀ τ, ((transferMechanism hΘ q t).outcomeAt (truthfulReduced 𝒯) τ).map Prod.fst =
        dirac (q (𝒯.payoffTypes τ)) := fun τ => by
      rw [outcomeAt_truthfulReduced]
      exact lottery_ext_expect fun g => by simp [transferMechanism]
    refine ⟨Θ, transferMechanism hΘ q t, truthfulReduced 𝒯, h1.1, fun θ => ?_⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · choose τ hτ using fun i => he i (θ i)
      have h3 : 𝒯.payoffTypes τ = θ := funext hτ
      exact ⟨_, ⟨τ, h3, rfl⟩, by rw [← h3]; exact h2 τ⟩
    · rintro _ ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
      exact h2 τ

/-! ## The counterexample -/

/-- The utilities of the counterexample: the value of the alternative `true` for agent 1 (index `0`)
is `1` or `2`; the alternative `false` and agent 2 have the value zero. -/
noncomputable def certaintyExampleUtility (i : Fin 2) (a : Bool) (θ : Fin 2 → Bool) : ℝ :=
  if i = 0 ∧ a = true then (if θ 0 = true then 2 else 1) else 0

/-- The mechanism of the counterexample, on the type space in which payoff types are common
knowledge: agents report the vector of all payoff types. The alternative `true` is chosen if agent 1
reports for himself the *low* value, and he pays `100` if the two reports are different. -/
theorem certaintyExample_equilibrium :
    IsBayesianIC certaintyExampleUtility (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩)
      (fun τ => !(τ 0 0)) (fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then 100 else 0) := by
  intro i x y
  have h : ∀ z : Fin 2 → Bool, reportUtility certaintyExampleUtility
      (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩) (fun τ => !(τ 0 0))
      (fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then 100 else 0) 0 x z =
        (if z 0 = true then 0 else if x 0 = true then 2 else 1) - if z = x then 0 else 100 := by
    intro z
    have h1 : combine (T := fun _ : Fin 2 => Fin 2 → Bool) 0 z (fun _ => x) 1 = x :=
      combine_ne _ _ _ (by decide)
    simp only [reportUtility, commonKnowledgeSpace, expect_dirac, certaintyExampleUtility,
      combine_same, h1, TypeSpace.payoffTypes]
    by_cases hz : z = x <;> cases h2 : z 0 <;> simp [hz]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [h, h]
    by_cases hy : y = x
    · rw [hy]
    · simp only [hy, ↓reduceIte]
      split_ifs <;> norm_num
  · simp [reportUtility, certaintyExampleUtility]

/-- In the counterexample the alternative depends only on the payoff types. -/
theorem certaintyExample_allocation (θ : Fin 2 → Bool) :
    allocationSet (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩)
      (transferMechanism (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty
        (fun τ => !(τ 0 0)) fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0)
      (truthful _) θ = {dirac (!(θ 0))} := by
  have h : ∀ τ : Fin 2 → Fin 2 → Bool, ((transferMechanism
      (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty (fun τ => !(τ 0 0))
        fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0).outcomeAt (truthful _) τ).map
          Prod.fst = dirac (!(τ 0 0)) := fun τ =>
    lottery_ext_expect fun g => by
      rw [expect_map, Mechanism.outcomeAt]
      change expect (Mechanism.mixedOutcome _ fun i => dirac (τ i)) _ = _
      rw [mixedOutcome_dirac]
      simp [transferMechanism]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, ⟨fun _ => θ, rfl, rfl⟩, h _⟩, ?_⟩
  rintro _ ⟨_, ⟨τ, rfl, rfl⟩, rfl⟩
  exact h τ

/-- **Proposition 10.9** (Börgers, p. 189) is false as printed: a large variety of certainties is
not enough. In the example payoff types are common knowledge, `F̂(θ)` is a singleton for every `θ`,
but no transfers make truth-telling an ex post equilibrium of the reduced direct mechanism, since
agent 1 receives the object if his value is low and not if it is high. -/
theorem proposition_10_9_printed_false : ¬ ∀ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool)
      (fun _ => Fin 2 → Bool)) (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ)
    (M : DirectMechanism (fun _ : Fin 2 => Fin 2 → Bool) (Bool × (Fin 2 → ℝ)))
    (q : (Fin 2 → Bool) → Bool), 𝒯.LargeVarietyOfCertainties →
    IsBayesianEquilibrium (quasiLinear u) 𝒯 M (truthful _) →
    (∀ θ, allocationSet 𝒯 M (truthful _) θ = {dirac (q θ)}) →
    ∃ t : Fin 2 → (Fin 2 → Bool) → ℝ, IsExPostEquilibrium (quasiLinear u) 𝒯
      (transferMechanism (fun _ => ⟨true⟩) q t) (truthfulReduced 𝒯) := by
  intro h
  obtain ⟨t, ht⟩ := h (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩) certaintyExampleUtility _
    (fun θ => !(θ 0)) commonKnowledgeSpace_largeVariety
    (isBayesianIC_iff.1 certaintyExample_equilibrium) certaintyExample_allocation
  rw [isExPostEquilibrium_reduced_iff commonKnowledgeSpace_largeVariety.everyPayoffType] at ht
  have h1 := ht 0 (fun _ => false) true
  have h2 := ht 0 (Function.update (fun _ => false) 0 true) false
  have h3 : Function.update (fun _ : Fin 2 => false) 0 false = fun _ => false :=
    Function.update_eq_self 0 _
  rw [Function.update_idem, h3] at h2
  simp [VotingInterdependence.expostPayoff, certaintyExampleUtility] at h1 h2
  linarith

/-- The set `F̂(θ)` may be a singleton for every `θ` although `F(θ)` is not (Börgers, p. 189): in
the counterexample the transfers depend on the beliefs. -/
theorem claim_10_7_projection_strict : ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool)
      (fun _ => Fin 2 → Bool)) (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ)
    (M : DirectMechanism (fun _ : Fin 2 => Fin 2 → Bool) (Bool × (Fin 2 → ℝ)))
    (q : (Fin 2 → Bool) → Bool), IsBayesianEquilibrium (quasiLinear u) 𝒯 M (truthful _) ∧
    (∀ θ, allocationSet 𝒯 M (truthful _) θ = {dirac (q θ)}) ∧
    ∀ θ, ¬ ∃ ℓ, outcomeSet 𝒯 M (truthful _) θ = {ℓ} := by
  refine ⟨_, _, _, _, isBayesianIC_iff.1 certaintyExample_equilibrium,
    certaintyExample_allocation, fun θ ⟨ℓ, hℓ⟩ => ?_⟩
  -- the type vector `(θ, θ)`, and one with the same payoff types and other beliefs of agent 1
  set M := transferMechanism (commonKnowledgeSpace fun _ : Fin 2 => ⟨true⟩).nonempty
    (fun τ => !(τ 0 0)) fun i τ => if i = 0 ∧ τ 0 ≠ τ 1 then (100 : ℝ) else 0 with hM
  let τ : Fin 2 → Fin 2 → Bool := ![Function.update θ 1 (!(θ 1)), θ]
  have e : ∀ ρ : Fin 2 → Fin 2 → Bool, expect (M.outcomeAt (truthful _) ρ) (fun o => o.2 0) =
      if ρ 0 ≠ ρ 1 then 100 else 0 := by
    intro ρ
    rw [Mechanism.outcomeAt]
    change expect (Mechanism.mixedOutcome _ fun i => dirac (ρ i)) _ = _
    rw [mixedOutcome_dirac]
    simp [hM, transferMechanism]
  have h1 : M.outcomeAt (truthful _) (fun _ => θ) = ℓ := by
    have : M.outcomeAt (truthful _) (fun _ => θ) ∈ outcomeSet (commonKnowledgeSpace
      fun _ : Fin 2 => ⟨true⟩) M (truthful _) θ := ⟨_, rfl, rfl⟩
    rwa [hℓ] at this
  have h2 : M.outcomeAt (truthful _) τ = ℓ := by
    have : M.outcomeAt (truthful _) τ ∈ outcomeSet (commonKnowledgeSpace
      fun _ : Fin 2 => ⟨true⟩) M (truthful _) θ := by
      refine ⟨τ, funext fun i => ?_, rfl⟩
      fin_cases i <;> simp [commonKnowledgeSpace, τ]
    rwa [hℓ] at this
  have h3 : τ 0 ≠ τ 1 := fun h => by
    have := congrFun h 1
    simp [τ] at this
  have h4 := e τ
  rw [h2, ← h1, e] at h4
  simp [h3] at h4

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Optimal mechanisms with a common prior

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.8 (pp. 189-190).

With quasi-linear utility and a finite type space with a common prior, which is also the belief of
the designer, an optimal mechanism is found in two steps: first solve the problem in which only the
incentive constraints between types with the same belief are imposed, then change the payments with
Proposition 10.6.

* `claim_10_8_two_steps`: the mechanism found in this way is optimal among all Bayesian
  incentive-compatible and individually rational mechanisms.
* `claim_10_8_belief_vectors`: in the first step it suffices that the constraints hold for every
  vector of belief types of the other agents separately.
* `claim_10_8_shared_beliefs`: the step from one mechanism to another with the same interim expected
  payments never changes the designer's expected revenue if and only if she shares the beliefs of
  the agents.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [DecidableEq ι] {Θ T : ι → Type*} {A : Type*} {𝒯 : TypeSpace Θ T}

/-! ## The two steps -/

/-- The objective of a Bayesian designer with the belief `μ`: the expected value of a function `w`
of the alternative and the types, plus the expected transfers with the weights `c i`. Expected
revenue is the case `w = 0`, `c = 1`; for expected welfare `w` is the sum of the utilities. -/
noncomputable def designerObjective [Fintype ι] (μ : Lottery ((i : ι) → T i))
    (w : A → ((i : ι) → T i) → ℝ) (c : ι → ℝ) (q : ((i : ι) → T i) → A)
    (t : ι → ((i : ι) → T i) → ℝ) : ℝ :=
  expect μ (fun τ => w (q τ) τ) + ∑ i, c i * expect μ (t i)

/-- Bayesian incentive compatibility implies the constraints between types with the same belief. -/
theorem IsBayesianIC.payoffTypeIC {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ} (h : IsBayesianIC u 𝒯 q t) : IsPayoffTypeIC u 𝒯 q t :=
  fun i x y _ => h i x y

/-- Section 10.8 (Börgers, p. 190): the construction of an optimal mechanism on a finite type space
with a common prior `μ`, under condition (i) of Proposition 10.6. Let `(q, t)` be optimal among the
individually rational mechanisms which satisfy the incentive constraints between types with the
same belief. Then for suitable transfers `t'` with the same interim expected payments the mechanism
`(q, t')` is Bayesian incentive-compatible and individually rational, gives the designer the same
expected value, and is optimal among all Bayesian incentive-compatible and individually rational
mechanisms. -/
theorem claim_10_8_two_steps [Fintype ι] [∀ i, Finite (T i)] (h𝒯 : 𝒯.BeliefsConvexlyIndependent)
    {μ : Lottery ((i : ι) → T i)} (hμ : 𝒯.IsCommonPrior μ) {u : ι → A → ((i : ι) → Θ i) → ℝ}
    (w : A → ((i : ι) → T i) → ℝ) (c : ι → ℝ) {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ} (hIC : IsPayoffTypeIC u 𝒯 q t) (hIR : IsInterimIR u 𝒯 q t)
    (hopt : ∀ q₁ t₁, IsPayoffTypeIC u 𝒯 q₁ t₁ → IsInterimIR u 𝒯 q₁ t₁ →
      designerObjective μ w c q₁ t₁ ≤ designerObjective μ w c q t) :
    ∃ t', IsBayesianIC u 𝒯 q t' ∧ IsInterimIR u 𝒯 q t' ∧
      (∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) ∧
      designerObjective μ w c q t' = designerObjective μ w c q t ∧
      ∀ q₁ t₁, IsBayesianIC u 𝒯 q₁ t₁ → IsInterimIR u 𝒯 q₁ t₁ →
        designerObjective μ w c q₁ t₁ ≤ designerObjective μ w c q t' := by
  obtain ⟨t', h1, h2⟩ := proposition_10_6 h𝒯 hIC
  have h3 : designerObjective μ w c q t' = designerObjective μ w c q t := by
    unfold designerObjective
    simp only [claim_10_7_expected_payment hμ h2]
  exact ⟨t', h1, (claim_10_7_utility_unchanged h2).2.2 hIR, h2, h3, fun q₁ t₁ h4 h5 =>
    (hopt q₁ t₁ h4.payoffTypeIC h5).trans_eq h3.symm⟩

/-- Section 10.8 (Börgers, p. 190): in the first step the mechanism can be constructed for each
vector of belief types separately. If for every vector `b` of belief types of the other agents no
type gains, on the event that the others have the belief types `b`, by the report of a type with the
same belief, then all constraints between types with the same belief hold. -/
theorem claim_10_8_belief_vectors {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x y, 𝒯.belief i y = 𝒯.belief i x →
      ∀ b : (j : {j // j ≠ i}) → Lottery (Others T j.1),
      expect (𝒯.belief i x) ({η | ∀ j : {j // j ≠ i}, 𝒯.belief j (η j) = b j}.indicator fun η =>
        (u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)) -
        (u i (q (combine i x η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i x η))) ≤ 0) :
    IsPayoffTypeIC u 𝒯 q t := by
  classical
  intro i x y hxy
  rw [← sub_nonpos, reportUtility, reportUtility, ← expect_sub]
  set g : Others T i → ℝ := fun η =>
    (u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)) -
    (u i (q (combine i x η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i x η)) with hg
  let B : Others T i → (j : {j // j ≠ i}) → Lottery (Others T j.1) := fun η j => 𝒯.belief j (η j)
  have h1 : expect (𝒯.belief i x) g = ∑ b ∈ (𝒯.belief i x).weights.support.image B,
      expect (𝒯.belief i x)
        ({η | ∀ j : {j // j ≠ i}, 𝒯.belief j (η j) = b j}.indicator g) := by
    rw [← expect_sum]
    refine expect_congr fun η hη => ?_
    rw [Finset.sum_eq_single (B η)]
    · simp [B]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun hη' => hb (funext fun j => (hη' j).symm)) _
    · exact fun hb => absurd (Finset.mem_image_of_mem B hη) hb
  rw [h1]
  exact Finset.sum_nonpos fun b _ => h i x y hxy.symm b

/-- Section 10.8 (Börgers, p. 190): "why it is important that there is a common prior". Let `μ` be
the belief of the designer, with positive probability for every type of every agent. Expected
revenue is the same for all pairs of transfer rules with the same interim expected payments if and
only if `μ` is a common prior, that is, if the designer shares the beliefs of the agents. -/
theorem claim_10_8_shared_beliefs [Fintype ι] [∀ i, Finite (T i)] {μ : Lottery ((i : ι) → T i)}
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) :
    (∀ t t' : ι → ((i : ι) → T i) → ℝ,
      (∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) →
        ∑ i, expect μ (t' i) = ∑ i, expect μ (t i)) ↔ 𝒯.IsCommonPrior μ := by
  classical
  constructor
  · intro h
    refine ⟨hμ, fun i τ => ?_⟩
    set x := τ i with hx
    set p := (𝒯.belief i x).weights (others i τ) with hp
    -- agent `i` bets with the designer on `others i τ`, at odds which are fair for the type `x`
    let s : ι → ((i : ι) → T i) → ℝ := fun k ρ =>
      if k = i ∧ ρ i = x then (if others i ρ = others i τ then 1 else 0) - p else 0
    have h1 : ∀ k y, interimPayment 𝒯 s k y y = interimPayment 𝒯 (fun _ _ => 0) k y y := by
      intro k y
      simp only [interimPayment, expect_const]
      by_cases hk : k = i
      · subst hk
        by_cases hy : y = x
        · subst hy
          simp only [s, combine_same, and_self, ↓reduceIte, others_combine, expect_sub,
            expect_const, expect_single, sub_self, hp]
        · simp only [s, combine_same, hy, and_false, ↓reduceIte, expect_const]
      · simp only [s, hk, false_and, ↓reduceIte, expect_const]
    have h2 := h (fun _ _ => 0) s h1
    simp only [expect_const, Finset.sum_const_zero] at h2
    rw [Finset.sum_eq_single i
      (fun k _ hk => by simp only [s, hk, false_and, ↓reduceIte, expect_const])
      (fun hi => absurd (Finset.mem_univ i) hi)] at h2
    have h3 : expect μ (s i) = μ.weights τ - TypeSpace.marginal μ i x * p := by
      rw [← expect_single μ τ, TypeSpace.marginal, prob, mul_comm, ← expect_const_mul, ← expect_sub]
      refine expect_congr fun ρ _ => ?_
      by_cases hρ : ρ i = x
      · have h4 : others i ρ = others i τ ↔ ρ = τ := by
          refine ⟨fun e => ?_, fun e => by rw [e]⟩
          rw [← combine_self i ρ, e, hρ, hx, combine_self]
        simp [s, hρ, h4]
      · have h4 : ρ ≠ τ := fun e => hρ (by rw [e])
        simp [s, hρ, h4]
    rw [h3] at h2
    rw [eq_div_iff (hμ i x).ne']
    linarith
  · intro h t t' ht
    exact Finset.sum_congr rfl fun i _ => claim_10_7_expected_payment h ht i

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The mechanism designer's ranking of mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.9 (pp. 191-193): robust
mechanism design without a common prior.

* `WelfareFunction` (Definition 10.14); `exPostParetoWelfare`, `interimParetoWelfare`,
  `revenueWelfare` (Definition 10.15).
* `RanksAbove` (Definition 10.16): the partial order of mechanisms and their equilibria;
  `Dominates` is the case of direct mechanisms with truth-telling.
* `undominatedMechanisms`: the set which the designer looks for (p. 193).
* `claim_10_9_any_belief`: whoever ranks one mechanism above another prefers it for every belief
  about the type vectors that does not exclude all type vectors with a strict difference (p. 193).
* `claim_10_9_incomplete_pareto`, `claim_10_9_incomplete_types`: the two sources of incompleteness
  of the ranking (p. 193).
* `claim_10_9_expost_interim`: if ex post Pareto welfare is at least as large for all type vectors,
  so is interim Pareto welfare.

The outcomes of a mechanism are lotteries, so the utilities and transfers in Definition 10.15 are
expected values under the lottery `g(τ)`. The book writes `uᵢ(g(τ))`; since utility may depend on
payoff types we use `uᵢ(g(τ), θ̂(τ))`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe w

variable {ι : Type*} {Θ : ι → Type*} {A κ : Type*}

/-! ## Welfare functions -/

/-- **Definition 10.14** (Börgers, p. 191). A welfare function assigns to every type space, direct
mechanism and type vector a vector in `κ → ℝ`; the book takes `κ = {1, …, m}`. The value is welfare
if all agents report truthfully. Vectors are ordered by components (`claim_10_9_vector_order`). -/
abbrev WelfareFunction (Θ : ι → Type*) (A κ : Type*) :=
  ∀ T : ι → Type w, TypeSpace Θ T → DirectMechanism T A → ((i : ι) → T i) → κ → ℝ

/-- The order on `ℝ^m` (Börgers, p. 191): a vector is larger than another one if it is at least as
large in every component and larger in some component. -/
theorem claim_10_9_vector_order (v v' : κ → ℝ) :
    v < v' ↔ (∀ k, v k ≤ v' k) ∧ ∃ k, v k < v' k := Pi.lt_def

/-- **Definition 10.15**, part 1 (Börgers, p. 192): ex post Pareto welfare, the vector of the
utilities of the agents at the type vector `τ`. -/
noncomputable def exPostParetoWelfare (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ A ι :=
  fun _ 𝒯 G τ i => expect (G.outcome τ) fun a => u i a (𝒯.payoffTypes τ)

/-- **Definition 10.15**, part 2 (Börgers, p. 192): interim Pareto welfare, the vector of the
expected utilities of the types `τᵢ`, each computed with the belief of `τᵢ`. -/
noncomputable def interimParetoWelfare [DecidableEq ι] (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ A ι :=
  fun _ 𝒯 G τ i => expect (𝒯.belief i (τ i)) fun η =>
    expect (G.outcome (combine i (τ i) η)) fun a => u i a (𝒯.payoffTypes (combine i (τ i) η))

/-- **Definition 10.15**, part 3 (Börgers, p. 192): with quasi-linear utility, revenue is the sum of
the transfers of the agents. -/
noncomputable def revenueWelfare [Fintype ι] : WelfareFunction.{w} Θ (A × (ι → ℝ)) Unit :=
  fun _ _ G τ _ => expect (G.outcome τ) fun o => ∑ i, o.2 i

variable {T : ι → Type w}

/-! ## The ranking -/

/-- **Definition 10.16** (Börgers, p. 192) for direct mechanisms with truth-telling: welfare from
`G'` is at least as large as welfare from `G` for every type vector, and larger for some type
vector. -/
def Dominates (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T) (G' G : DirectMechanism T A) :
    Prop :=
  (∀ τ, W _ 𝒯 G τ ≤ W _ 𝒯 G' τ) ∧ ∃ τ, W _ 𝒯 G τ < W _ 𝒯 G' τ

/-- **Definition 10.16** (Börgers, p. 192). The designer ranks the mechanism `M'` with the
strategies `σ'` above the mechanism `M` with the strategies `σ`. The welfare of a mechanism with its
equilibrium is that of the direct mechanism with the same outcomes (Proposition 10.2). -/
def RanksAbove [Fintype ι] [DecidableEq ι] {S S' : ι → Type*} (W : WelfareFunction.{w} Θ A κ)
    (𝒯 : TypeSpace Θ T) (M' : Mechanism S' A) (σ' : StrategyProfile T S') (M : Mechanism S A)
    (σ : StrategyProfile T S) : Prop := Dominates W 𝒯 (directOf 𝒯 M' σ') (directOf 𝒯 M σ)

/-- The undominated mechanisms in the set `𝓕` of feasible mechanisms (Börgers, p. 193): the designer
ranks no feasible mechanism above them. -/
def undominatedMechanisms (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T)
    (𝓕 : Set (DirectMechanism T A)) : Set (DirectMechanism T A) :=
  {G | G ∈ 𝓕 ∧ ∀ G' ∈ 𝓕, ¬ Dominates W 𝒯 G' G}

/-- The ranking is a strict partial order (Börgers, pp. 192-193). -/
theorem claim_10_9_partial_order (W : WelfareFunction.{w} Θ A κ) (𝒯 : TypeSpace Θ T) :
    (∀ G, ¬ Dominates W 𝒯 G G) ∧
      ∀ G₁ G₂ G₃, Dominates W 𝒯 G₁ G₂ → Dominates W 𝒯 G₂ G₃ → Dominates W 𝒯 G₁ G₃ :=
  ⟨fun _ h => h.2.elim fun _ hτ => lt_irrefl _ hτ, fun _ _ _ h1 h2 =>
    ⟨fun τ => (h2.1 τ).trans (h1.1 τ), h1.2.imp fun τ hτ => (h2.1 τ).trans_lt hτ⟩⟩

/-- Text after Definition 10.16 (Börgers, p. 193): if the designer ranks `G'` above `G`, then she
prefers `G'` whatever her belief `μ` about the type vectors is. Expected welfare from `G'` is at
least as large in every component, and it is larger if `μ` does not ignore a type vector at which
`G'` is better. -/
theorem claim_10_9_any_belief {W : WelfareFunction.{w} Θ A κ} {𝒯 : TypeSpace Θ T}
    {G' G : DirectMechanism T A} (h : Dominates W 𝒯 G' G) (μ : Lottery ((i : ι) → T i)) :
    ((fun k => expect μ fun τ => W _ 𝒯 G τ k) ≤ fun k => expect μ fun τ => W _ 𝒯 G' τ k) ∧
      ((∃ τ ∈ μ.weights.support, W _ 𝒯 G τ < W _ 𝒯 G' τ) →
        (fun k => expect μ fun τ => W _ 𝒯 G τ k) < fun k => expect μ fun τ => W _ 𝒯 G' τ k) := by
  have h1 : (fun k => expect μ fun τ => W _ 𝒯 G τ k) ≤ fun k => expect μ fun τ => W _ 𝒯 G' τ k :=
    fun k => expect_mono fun τ _ => h.1 τ k
  refine ⟨h1, fun ⟨τ, hτ, hlt⟩ => Pi.lt_def.2 ⟨h1, ?_⟩⟩
  obtain ⟨k, hk⟩ := (Pi.lt_def.1 hlt).2
  exact ⟨k, expect_lt (fun τ _ => h.1 τ k) hτ hk⟩

/-- Interim Pareto welfare is the expected utility of truth-telling in the direct mechanism. -/
theorem interimParetoWelfare_eq [Fintype ι] [DecidableEq ι] (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) (G : DirectMechanism T A) (τ : (i : ι) → T i) (i : ι) :
    interimParetoWelfare u _ 𝒯 G τ i = interimUtility u 𝒯 G (truthful T) i (τ i) (dirac (τ i)) :=
  (interimUtility_truthful u 𝒯 G i (τ i) (τ i)).symm

/-- Interim Pareto welfare of a mechanism with its equilibrium: the vector of the equilibrium
utilities of the types. -/
theorem interimParetoWelfare_directOf [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T) (M : Mechanism S A)
    (σ : StrategyProfile T S) (τ : (i : ι) → T i) (i : ι) :
    interimParetoWelfare u _ 𝒯 (directOf 𝒯 M σ) τ i =
      interimUtility u 𝒯 M σ i (τ i) (σ i (τ i)) := by
  rw [interimParetoWelfare_eq, interimUtility_directOf]

/-- Interim Pareto welfare is the conditional expectation of ex post Pareto welfare. So interim
welfare from `G'` is at least as large for all types if ex post welfare is for all type vectors. -/
theorem claim_10_9_expost_interim [DecidableEq ι] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G' G : DirectMechanism T A}
    (h : ∀ τ, exPostParetoWelfare u _ 𝒯 G τ ≤ exPostParetoWelfare u _ 𝒯 G' τ) (τ : (i : ι) → T i) :
    interimParetoWelfare u _ 𝒯 G τ ≤ interimParetoWelfare u _ 𝒯 G' τ :=
  fun i => expect_mono fun η _ => h (combine i (τ i) η) i

/-! ## The ranking is incomplete -/

/-- The first source of incompleteness (Börgers, p. 193): the welfare objective may itself be an
incomplete order. With one type of each of two agents and two alternatives, on which the agents
disagree, no constant mechanism is ranked above the other by ex post or interim Pareto welfare. -/
theorem claim_10_9_incomplete_pareto :
    ∃ (u : Fin 2 → Bool → (Fin 2 → Unit) → ℝ) (𝒯 : TypeSpace (fun _ : Fin 2 => Unit) fun _ => Unit)
      (G G' : DirectMechanism (fun _ : Fin 2 => Unit) Bool),
      (¬ Dominates (exPostParetoWelfare u) 𝒯 G G' ∧ ¬ Dominates (exPostParetoWelfare u) 𝒯 G' G) ∧
      ¬ Dominates (interimParetoWelfare u) 𝒯 G G' ∧
        ¬ Dominates (interimParetoWelfare u) 𝒯 G' G := by
  refine ⟨fun i a _ => if (i = 0 ↔ a = true) then 1 else 0,
    ⟨fun _ => ⟨()⟩, fun _ => id, fun _ _ => dirac fun _ => ()⟩,
    ⟨fun _ => ⟨()⟩, fun _ => dirac true⟩, ⟨fun _ => ⟨()⟩, fun _ => dirac false⟩,
    ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have h1 := h.1 (fun _ => ()) 1
    norm_num [exPostParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 0
    norm_num [exPostParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 1
    norm_num [interimParetoWelfare] at h1
  · have h1 := h.1 (fun _ => ()) 0
    norm_num [interimParetoWelfare] at h1

/-- The second source of incompleteness (Börgers, p. 193): the comparison need not be uniform over
the type space, also with a real-valued objective. Agent 1 pays one dollar if he has the type `true`
in one mechanism, and if he has the type `false` in the other one; each has a higher revenue than
the other one for some type vectors. -/
theorem claim_10_9_incomplete_types :
    ∃ (𝒯 : TypeSpace (fun _ : Fin 2 => Bool) fun _ => Bool)
      (G G' : DirectMechanism (fun _ : Fin 2 => Bool) (Unit × (Fin 2 → ℝ))),
      ¬ Dominates revenueWelfare 𝒯 G G' ∧ ¬ Dominates revenueWelfare 𝒯 G' G := by
  refine ⟨⟨fun _ => ⟨true⟩, fun _ => id, fun _ _ => dirac fun _ => true⟩,
    ⟨fun _ => ⟨true⟩, fun τ => dirac ((), fun i => if i = 0 ∧ τ 0 = true then 1 else 0)⟩,
    ⟨fun _ => ⟨true⟩, fun τ => dirac ((), fun i => if i = 0 ∧ τ 0 = false then 1 else 0)⟩,
    fun h => ?_, fun h => ?_⟩
  · have h1 := h.1 (fun _ => false) ()
    norm_num [revenueWelfare] at h1
  · have h1 := h.1 (fun _ => true) ()
    norm_num [revenueWelfare] at h1

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bets which improve every mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.10 (pp. 193-194): tools for
Propositions 10.10 and 10.11, for which the book gives only the intuition.

* `IsBettingCycle`: types `x true, x false` of agent `i` and `y true, y false` of agent `j`, such
  that `x b` is certain of `y b`, and `y b` is certain of `x (!b)`. Such types have inconsistent
  beliefs. `finiteTypes_bettingCycle`: they are finite types if some agent has two payoff types.
* `matchBet`: agents `i` and `j` choose `true`, `false` or `none`. If neither chooses `none`, then
  `i` wins the amount `K` from `j` if they choose the same, and otherwise `j` wins it from `i`; each
  of them pays the fee `K δ` to the designer. If one of them chooses `none`, nobody pays anything.
* `exists_equilibrium_prescribed`: on a type space in which every type vector lies in a finite
  belief-closed subset, a finite mechanism has strategies which are optimal for all types outside of
  a given set, whatever is prescribed for the types in the set. This is Proposition 10.5 for a
  changed game.
* `matchBet_equilibrium`: the bet has an equilibrium in which the types of the cycle win for sure in
  their own opinion. No other type loses, because every agent can choose `none`.
* `withPayments`: adds the outcome of the bet to any direct mechanism with transfers.
* `exists_improvement`: the result on which the propositions rest. It holds for every mechanism with
  quasi-linear utilities and every Bayesian equilibrium of it.

**Difference from the book.** The bets of Proposition 10.7 concern the types of third agents, and
the types that bet have to be known in advance, which is a fixed-point problem on a large type
space. The bet used here is between two agents about their own types; it works for `N ≥ 2`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ T S : ι → Type*} {A : Type*}

/-! ## Equilibria in which some choices are prescribed -/

/-- Let a finite mechanism be given on a type space in which every type vector lies in a finite
belief-closed subset. Prescribe the pure strategies `s₀` for the types in `D`. Then there are
strategies of the other types which are optimal, given the strategies of all types. -/
theorem exists_equilibrium_prescribed [∀ i, Finite (S i)] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A)
    (D : (i : ι) → Set (T i)) (s₀ : (i : ι) → T i → S i) :
    ∃ σ : StrategyProfile T S, (∀ i, ∀ x ∈ D i, σ i x = dirac (s₀ i x)) ∧
      ∀ i, ∀ x ∉ D i, ∀ ν, interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x) := by
  classical
  -- the same beliefs, but now the payoff type is the type, and the outcome is the strategy vector
  let 𝒯' : TypeSpace T T := ⟨𝒯.nonempty, fun _ => id, 𝒯.belief⟩
  let M' : Mechanism S ((i : ι) → S i) := ⟨M.nonempty, dirac⟩
  let v : ι → ((i : ι) → S i) → ((i : ι) → T i) → ℝ := fun i s τ =>
    if τ i ∈ D i then (if s i = s₀ i (τ i) then 1 else 0)
    else expect (M.outcome s) fun a => u i a (𝒯.payoffTypes τ)
  have h' : 𝒯'.IsLocallyFinite := h𝒯
  obtain ⟨σ, hσ⟩ := proposition_10_5_general h' v M'
  have hin : ∀ i, ∀ x ∈ D i, ∀ ν, interimUtility v 𝒯' M' σ i x ν = prob ν {s₀ i x} := by
    intro i x hx ν
    unfold interimUtility
    rw [← expect_const (𝒯'.belief i x) (prob ν {s₀ i x})]
    refine congrArg _ (funext fun η => ?_)
    simp only [Mechanism.mixedOutcome, expect_bind, M', expect_dirac, v,
      TypeSpace.payoffTypes, 𝒯', id, combine_same, hx, ↓reduceIte, expect_independent_combine,
      expect_const]
    exact expect_congr fun s _ => by simp [Set.indicator_apply]
  have hout : ∀ i, ∀ x ∉ D i, ∀ ν,
      interimUtility v 𝒯' M' σ i x ν = interimUtility u 𝒯 M σ i x ν := by
    intro i x hx ν
    unfold interimUtility
    refine congrArg _ (funext fun η => ?_)
    simp only [Mechanism.mixedOutcome, expect_bind, M', expect_dirac]
    refine congrArg _ (funext fun s => ?_)
    simp only [v, TypeSpace.payoffTypes_apply, 𝒯', id, combine_same, hx, ↓reduceIte]
    rfl
  refine ⟨σ, fun i x hx => ?_, fun i x hx ν => ?_⟩
  · have h1 := hσ i x (dirac (s₀ i x))
    rw [hin i x hx, hin i x hx] at h1
    have h2 : prob (dirac (s₀ i x)) {s₀ i x} = 1 := by simp [prob]
    rw [h2] at h1
    exact eq_dirac_of_support (prob_eq_one_iff.1 (le_antisymm (prob_le_one _ _) h1))
  · rw [← hout i x hx, ← hout i x hx]
    exact hσ i x ν

/-! ## Types with inconsistent beliefs -/

namespace TypeSpace

variable (𝒯 : TypeSpace Θ T) (i j : ι)

omit [Fintype ι] in
/-- Types of the agents `i` and `j` with inconsistent beliefs: the type `x b` of `i` is certain that
`j` has the type `y b`, and the type `y b` of `j` is certain that `i` has the type `x (!b)`. -/
structure IsBettingCycle (x : Bool → T i) (y : Bool → T j) : Prop where
  /-- The two agents are different. -/
  ne : i ≠ j
  /-- The two types of `i` are different. -/
  left_injective : Function.Injective x
  /-- The two types of `j` are different. -/
  right_injective : Function.Injective y
  /-- The beliefs of the types of `i`. -/
  left_certain : ∀ b, ∀ η ∈ (𝒯.belief i (x b)).weights.support, combine i (x b) η j = y b
  /-- The beliefs of the types of `j`. -/
  right_certain : ∀ b, ∀ η ∈ (𝒯.belief j (y b)).weights.support, combine j (y b) η i = x (!b)

end TypeSpace

omit [Fintype ι] in
/-- If agent `j` has two different payoff types and there is another agent `i`, then there are
betting cycles in the space of finite types. -/
theorem finiteTypes_bettingCycle [Finite ι] {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') : ∃ x y, (finiteTypes hΘ).IsBettingCycle i j x y := by
  classical
  -- a finite type space in which every agent has the types `true` and `false`
  let 𝒯₀ : TypeSpace Θ fun _ => Bool :=
    { nonempty := fun _ => ⟨true⟩
      payoffType := fun k b => Function.update (fun k => (hΘ k).some) j (if b then a else a') k
      belief := fun k b => dirac fun _ => if k = j then !b else b }
  have hy : Function.Injective (toFiniteType 𝒯₀ j) := by
    intro b b' h
    have h1 : 𝒯₀.payoffType j b = 𝒯₀.payoffType j b' := congrArg (fun p => p.1.1) h
    simp only [𝒯₀, Function.update_self] at h1
    cases b <;> cases b' <;> simp_all
  have hcert : ∀ k b, ∀ η ∈ ((finiteTypes hΘ).belief k (toFiniteType 𝒯₀ k b)).weights.support,
      η = fun l : {l // l ≠ k} => toFiniteType 𝒯₀ l (if k = j then !b else b) := by
    intro k b η hη
    rw [finiteTypes_belief, mem_support_map] at hη
    obtain ⟨ζ, hζ, rfl⟩ := hη
    rw [mem_support_dirac.1 hζ]
    rfl
  have hx : ∀ b, ∀ η ∈ ((finiteTypes hΘ).belief i (toFiniteType 𝒯₀ i b)).weights.support,
      combine i (toFiniteType 𝒯₀ i b) η j = toFiniteType 𝒯₀ j b := by
    intro b η hη
    rw [combine_ne _ _ _ hij.symm, hcert i b η hη]
    simp [hij]
  refine ⟨toFiniteType 𝒯₀ i, toFiniteType 𝒯₀ j, hij, fun b b' h => ?_, hy, hx, fun b η hη => ?_⟩
  · -- the types of `i` have different beliefs about the payoff type of `j`
    obtain ⟨η, hη⟩ := ((finiteTypes hΘ).belief i (toFiniteType 𝒯₀ i b)).support_weights_nonempty
    have h1 := hx b η hη
    rw [h] at hη h1
    exact hy (h1.symm.trans (hx b' η hη))
  · rw [combine_ne _ _ _ hij, hcert j b η hη]
    simp

/-! ## The bet -/

/-- The payments in the bet between `i` and `j`; see the description of the module. -/
noncomputable def matchBet (i j : ι) (K δ : ℝ) (s : ι → Option Bool) (k : ι) : ℝ :=
  if s i = none ∨ s j = none then 0
  else if k = i then K * ((if s i = s j then -1 else 1) + δ)
  else if k = j then K * ((if s i = s j then 1 else -1) + δ) else 0

/-- The bet as a mechanism whose outcomes are vectors of payments. -/
noncomputable def matchBetMechanism (i j : ι) (K δ : ℝ) :
    Mechanism (fun _ : ι => Option Bool) (ι → ℝ) :=
  ⟨fun _ => ⟨none⟩, fun s => dirac (matchBet i j K δ s)⟩

/-- Utility from payments. -/
def paymentUtility (Θ : ι → Type*) (k : ι) (r : ι → ℝ) (_ : (i : ι) → Θ i) : ℝ := -r k

omit [Fintype ι] in
theorem matchBet_ge {i j : ι} {K δ : ℝ} (hK : 0 ≤ K) (h1 : δ ≤ 1) (s : ι → Option Bool) (k : ι) :
    -(K * (1 - δ)) ≤ matchBet i j K δ s k := by
  have h2 : 0 ≤ K * (1 - δ) := mul_nonneg hK (by linarith)
  unfold matchBet
  split_ifs <;> linarith

theorem matchBet_sum {i j : ι} (hij : i ≠ j) (K δ : ℝ) (s : ι → Option Bool) :
    ∑ k, matchBet i j K δ s k = if s i = none ∨ s j = none then 0 else 2 * (K * δ) := by
  by_cases h : s i = none ∨ s j = none
  · simp [matchBet, h]
  · have h1 : ∀ k, matchBet i j K δ s k =
        (if k = i then K * ((if s i = s j then -1 else 1) + δ) else 0) +
          (if k = j then K * ((if s i = s j then 1 else -1) + δ) else 0) := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [matchBet, h, hij]
      · simp [matchBet, h, hk]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h]
    split_ifs <;> ring

/-- The expected utility from the bet is the expected value of a payment. -/
theorem expect_matchBet (i j : ι) (K δ : ℝ) (m : (k : ι) → Lottery (Option Bool))
    (f : (ι → ℝ) → ℝ) :
    expect ((matchBetMechanism i j K δ).mixedOutcome m) f =
      expect (independent m) fun s => f (matchBet i j K δ s) := by
  simp only [Mechanism.mixedOutcome, expect_bind, matchBetMechanism, expect_dirac]

/-- **The equilibrium of the bet.** Let every type vector lie in a finite belief-closed subset, and
let there be a betting cycle. Then the bet has a Bayesian equilibrium in which

* no type of any agent expects a loss;
* the types of the cycle expect the gain `K (1 - δ)`, the prize without the fee;
* the types `x b` and `y b'` choose `b` and `b'`. -/
theorem matchBet_equilibrium {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.IsLocallyFinite) {i j : ι}
    {x : Bool → T i} {y : Bool → T j} (h : 𝒯.IsBettingCycle i j x y) {K δ : ℝ} (hK : 0 ≤ K)
    (h1 : δ ≤ 1) : ∃ σ : StrategyProfile T fun _ => Option Bool,
      IsBayesianEquilibrium (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ ∧
      (∀ k z, 0 ≤ interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ k z (σ k z)) ∧
      (∀ b, interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ i (x b)
        (σ i (x b)) = K * (1 - δ)) ∧
      (∀ b, interimUtility (paymentUtility Θ) 𝒯 (matchBetMechanism i j K δ) σ j (y b)
        (σ j (y b)) = K * (1 - δ)) ∧
      (∀ b, σ i (x b) = dirac (some b)) ∧ ∀ b, σ j (y b) = dirac (some b) := by
  classical
  set u := paymentUtility (ι := ι) Θ with hu
  set B := matchBetMechanism i j K δ with hB
  have hij := h.ne
  let D : (k : ι) → Set (T k) := fun k =>
    {z | (∃ (e : i = k) (b : Bool), z = e ▸ x b) ∨ ∃ (e : j = k) (b : Bool), z = e ▸ y b}
  let s₀ : (k : ι) → T k → Option Bool := fun k z =>
    if (∃ e : i = k, z = e ▸ x true) ∨ ∃ e : j = k, z = e ▸ y true then some true else some false
  obtain ⟨σ, hD, hopt⟩ := exists_equilibrium_prescribed h𝒯 u B D s₀
  have hx : ∀ b, σ i (x b) = dirac (some b) := by
    intro b
    rw [hD i (x b) (Or.inl ⟨rfl, b, rfl⟩)]
    congr 1
    have h2 : (∃ e : j = i, x b = e ▸ y true) ↔ False := ⟨fun ⟨e, _⟩ => hij e.symm, False.elim⟩
    simp only [s₀, h2, or_false, exists_const, h.left_injective.eq_iff]
    cases b <;> simp
  have hy : ∀ b, σ j (y b) = dirac (some b) := by
    intro b
    rw [hD j (y b) (Or.inr ⟨rfl, b, rfl⟩)]
    congr 1
    have h2 : (∃ e : i = j, y b = e ▸ x true) ↔ False := ⟨fun ⟨e, _⟩ => hij e, False.elim⟩
    simp only [s₀, h2, false_or, exists_const, h.right_injective.eq_iff]
    cases b <;> simp
  -- no strategy gives more than the prize without the fee
  have hle : ∀ k z ν, interimUtility u 𝒯 B σ k z ν ≤ K * (1 - δ) := by
    intro k z ν
    unfold interimUtility
    refine (expect_mono fun η _ => ?_).trans_eq (expect_const _ (K * (1 - δ)))
    rw [hB, expect_matchBet]
    refine (expect_mono fun s _ => ?_).trans_eq (expect_const _ (K * (1 - δ)))
    have := matchBet_ge (i := i) (j := j) hK h1 s k
    simp only [hu, paymentUtility]
    linarith
  -- the strategy `none` gives zero
  have hnone : ∀ k z, interimUtility u 𝒯 B σ k z (dirac none) = 0 := by
    intro k z
    unfold interimUtility
    rw [← expect_const (𝒯.belief k z) 0]
    refine congrArg _ (funext fun η => ?_)
    rw [hB, expect_matchBet, expect_independent_combine, expect_dirac,
      ← expect_const (independent (σ.atOthers k η)) 0]
    refine congrArg _ (funext fun s => ?_)
    simp only [hu, paymentUtility, matchBet, neg_eq_zero]
    by_cases hki : i = k
    · subst hki; simp
    by_cases hkj : j = k
    · subst hkj; simp
    · simp [Ne.symm hki, Ne.symm hkj]
  -- the types of the cycle win for sure in their own opinion
  have hwx : ∀ b, interimUtility u 𝒯 B σ i (x b) (σ i (x b)) = K * (1 - δ) := by
    intro b
    unfold interimUtility
    rw [← expect_const (𝒯.belief i (x b)) (K * (1 - δ))]
    refine expect_congr fun η hη => ?_
    rw [hB, expect_matchBet, ← expect_const (independent (combine i (σ i (x b)) (σ.atOthers i η)))
      (K * (1 - δ))]
    refine expect_congr fun s hs => ?_
    rw [← StrategyProfile.at_combine, mem_support_independent] at hs
    have h2 := hs i
    have h3 := hs j
    rw [StrategyProfile.at, combine_same, hx, mem_support_dirac] at h2
    rw [StrategyProfile.at, h.left_certain b η hη, hy, mem_support_dirac] at h3
    simp only [hu, paymentUtility, matchBet, h2, h3, reduceCtorEq, or_self, ↓reduceIte]
    ring
  have hwy : ∀ b, interimUtility u 𝒯 B σ j (y b) (σ j (y b)) = K * (1 - δ) := by
    intro b
    unfold interimUtility
    rw [← expect_const (𝒯.belief j (y b)) (K * (1 - δ))]
    refine expect_congr fun η hη => ?_
    rw [hB, expect_matchBet, ← expect_const (independent (combine j (σ j (y b)) (σ.atOthers j η)))
      (K * (1 - δ))]
    refine expect_congr fun s hs => ?_
    rw [← StrategyProfile.at_combine, mem_support_independent] at hs
    have h2 := hs j
    have h3 := hs i
    rw [StrategyProfile.at, combine_same, hy, mem_support_dirac] at h2
    rw [StrategyProfile.at, h.right_certain b η hη, hx, mem_support_dirac] at h3
    have h4 : (some (!b) = some b) ↔ False := by cases b <;> simp
    simp only [hu, paymentUtility, matchBet, h2, h3, reduceCtorEq, or_self, ↓reduceIte, hij.symm,
      h4]
    ring
  have hall : ∀ k z ν, interimUtility u 𝒯 B σ k z ν ≤ interimUtility u 𝒯 B σ k z (σ k z) := by
    intro k z ν
    by_cases hz : z ∈ D k
    · rcases hz with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩
      · exact (hle _ _ ν).trans_eq (hwx b).symm
      · exact (hle _ _ ν).trans_eq (hwy b).symm
    · exact hopt k z hz ν
  exact ⟨σ, hall, fun k z => (hnone k z).symm.trans_le (hall k z _), hwx, hwy, hx, hy⟩

/-! ## Adding the bet to a mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- The direct mechanism `G` with the additional payments of `H`. -/
noncomputable def withPayments (G : DirectMechanism T (A × (ι → ℝ)))
    (H : DirectMechanism T (ι → ℝ)) : DirectMechanism T (A × (ι → ℝ)) where
  nonempty := G.nonempty
  outcome τ := bind (G.outcome τ) fun o => (H.outcome τ).map fun r => (o.1, o.2 + r)

omit [Fintype ι] [DecidableEq ι] in
theorem expect_withPayments (G : DirectMechanism T (A × (ι → ℝ))) (H : DirectMechanism T (ι → ℝ))
    (τ : (i : ι) → T i) (f : A → ℝ) (g : (ι → ℝ) → ℝ) (hg : ∀ r s, g (r + s) = g r + g s) :
    expect ((withPayments G H).outcome τ) (fun o => f o.1 + g o.2) =
      expect (G.outcome τ) (fun o => f o.1 + g o.2) + expect (H.outcome τ) g := by
  simp only [withPayments, expect_bind, expect_map, hg, ← add_assoc, expect_add, expect_const]

/-- With quasi-linear utility the expected utilities from the mechanism and from the additional
payments add up. -/
theorem interimUtility_withPayments (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (G : DirectMechanism T (A × (ι → ℝ))) (H : DirectMechanism T (ι → ℝ)) (i : ι) (x y : T i) :
    interimUtility (quasiLinear u) 𝒯 (withPayments G H) (truthful T) i x (dirac y) =
      interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac y) +
        interimUtility (paymentUtility Θ) 𝒯 H (truthful T) i x (dirac y) := by
  simp only [interimUtility_truthful]
  rw [← expect_add]
  refine congrArg _ (funext fun η => ?_)
  exact expect_withPayments G H _ (fun a => u i a (𝒯.payoffTypes (combine i x η)))
    (fun r => -r i) fun r s => by simp; ring

/-- Truth-telling is an equilibrium of the combined mechanism if it is one of both parts. -/
theorem withPayments_equilibrium {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    {G : DirectMechanism T (A × (ι → ℝ))} {H : DirectMechanism T (ι → ℝ)}
    (hG : IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T))
    (hH : IsBayesianEquilibrium (paymentUtility Θ) 𝒯 H (truthful T)) :
    IsBayesianEquilibrium (quasiLinear u) 𝒯 (withPayments G H) (truthful T) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i x y
  rw [show truthful T i x = dirac x from rfl, interimUtility_withPayments,
    interimUtility_withPayments]
  exact add_le_add (hG i x _) (hH i x _)

omit [Fintype ι] [DecidableEq ι] in
/-- The additional payments do not change the lottery over alternatives. -/
theorem withPayments_allocation (G : DirectMechanism T (A × (ι → ℝ)))
    (H : DirectMechanism T (ι → ℝ)) (τ : (i : ι) → T i) :
    ((withPayments G H).outcome τ).map Prod.fst = (G.outcome τ).map Prod.fst :=
  lottery_ext_expect fun f => by
    simp only [withPayments, expect_map, expect_bind, expect_const]

/-- **The improvement on which Propositions 10.10 and 10.11 rest** (Börgers, pp. 193-194). Let
utility be quasi-linear, let every type vector lie in a finite belief-closed subset, and let there
be a betting cycle `x, y`. For every mechanism with a Bayesian equilibrium `σ`, every prize `K ≥ 0`
and every fee `0 ≤ δ ≤ 1` there is a direct mechanism `G` in which truth-telling is a Bayesian
equilibrium, such that

* no type has a lower expected utility than in the equilibrium `σ`, and the expected utility of the
  types in the cycle is higher by `K (1 - δ)`;
* for every type vector the lottery over alternatives is unchanged;
* revenue is at least as large for every type vector, it is unchanged if `δ = 0`, and it is higher
  by `2 K δ` if the types of `i` and `j` are in the cycle. -/
theorem exists_improvement {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) {i j : ι} {x : Bool → T i} {y : Bool → T j}
    (h : 𝒯.IsBettingCycle i j x y) {M : Mechanism S (A × (ι → ℝ))} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (quasiLinear u) 𝒯 M σ) {K δ : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : ∃ G : DirectMechanism T (A × (ι → ℝ)),
      IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T) ∧
      (∀ k z, interimUtility (quasiLinear u) 𝒯 M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) 𝒯 G (truthful T) k z (dirac z)) ∧
      (∀ b, interimUtility (quasiLinear u) 𝒯 G (truthful T) i (x b) (dirac (x b)) =
        interimUtility (quasiLinear u) 𝒯 M σ i (x b) (σ i (x b)) + K * (1 - δ)) ∧
      (∀ b, interimUtility (quasiLinear u) 𝒯 G (truthful T) j (y b) (dirac (y b)) =
        interimUtility (quasiLinear u) 𝒯 M σ j (y b) (σ j (y b)) + K * (1 - δ)) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      (∀ τ, expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) ≤
        expect (G.outcome τ) fun o => ∑ k, o.2 k) ∧
      (δ = 0 → ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k) ∧
      ∀ τ b b', τ i = x b → τ j = y b' → expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) + 2 * (K * δ) := by
  obtain ⟨ρ, hρ, hpos, hwx, hwy, hx, hy⟩ := matchBet_equilibrium h𝒯 h hK h1
  set B := matchBetMechanism i j K δ with hB
  have hrev : ∀ τ, expect ((withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ)).outcome τ)
      (fun o => ∑ k, o.2 k) = expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) +
        expect (independent (ρ.at τ)) fun s =>
          if s i = none ∨ s j = none then 0 else 2 * (K * δ) := by
    intro τ
    have h2 := expect_withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ) τ (fun _ => 0)
      (fun r => ∑ k, r k) fun r s => by simp [Finset.sum_add_distrib]
    simp only [zero_add] at h2
    rw [h2]
    congr 1
    change expect (B.mixedOutcome (ρ.at τ)) _ = _
    rw [hB, expect_matchBet]
    exact congrArg _ (funext fun s => matchBet_sum h.ne K δ s)
  have hint : ∀ k z, interimUtility (quasiLinear u) 𝒯
      (withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ)) (truthful T) k z (dirac z) =
        interimUtility (quasiLinear u) 𝒯 M σ k z (σ k z) +
          interimUtility (paymentUtility Θ) 𝒯 B ρ k z (ρ k z) := by
    intro k z
    rw [interimUtility_withPayments, interimUtility_directOf, interimUtility_directOf]
  refine ⟨withPayments (directOf 𝒯 M σ) (directOf 𝒯 B ρ),
    withPayments_equilibrium (proposition_10_2 hσ).1 (proposition_10_2 hρ).1, fun k z => ?_,
    fun b => ?_, fun b => ?_, fun τ => withPayments_allocation _ _ τ, fun τ => ?_, fun hδ τ => ?_,
    fun τ b b' hb hb' => ?_⟩
  · rw [hint]; linarith [hpos k z]
  · rw [hint, hwx]
  · rw [hint, hwy]
  · rw [hrev]
    refine le_add_of_nonneg_right ((expect_const (independent (ρ.at τ)) 0).symm.trans_le ?_)
    refine expect_mono fun s _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  · rw [hrev, hδ]; simp
  · rw [hrev]
    congr 1
    rw [← expect_const (independent (ρ.at τ)) (2 * (K * δ))]
    refine expect_congr fun s hs => ?_
    rw [mem_support_independent] at hs
    have h2 := hs i
    have h3 := hs j
    rw [StrategyProfile.at, hb, hx, mem_support_dirac] at h2
    rw [StrategyProfile.at, hb', hy, mem_support_dirac] at h3
    simp [h2, h3]

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# No undominated mechanisms in the quasi-linear case

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.10 (pp. 193-194).

* `proposition_10_10`, `proposition_10_10_empty`: in the single unit auction problem on the space of
  all finite types every mechanism with a Bayesian equilibrium is dominated for the objective
  interim Pareto welfare. The dominating mechanism has the same allocation and the same revenue for
  every type vector. So the set of undominated mechanisms is empty, with and without the
  requirement that participation is voluntary.
* `proposition_10_11`, `proposition_10_11_empty`: the same for the objective revenue. The dominating
  mechanism keeps the allocation, and no type has a lower interim utility.
* `claim_10_10_other_problems`: the results hold for all quasi-linear problems, among them the
  public goods and the bilateral trade problem (p. 194).
* `claim_10_10_utility_unbounded`, `claim_10_10_fees_unbounded`: the interim utility of some types
  and the revenue at some type vectors can be raised by any amount (pp. 193-194).
* `claim_10_10_lump_sum`: without a restriction on the payments Proposition 10.10 is trivial.

**Departures.** The book assumes `N ≥ 3`; two agents suffice. It does not say that some agent
must have at least two payoff types; this is needed, since otherwise there is only one finite type
of each agent. In the auction problem we assume `lo < hi`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Θ : ι → Type u} {A : Type*}

/-! ## Feasible mechanisms -/

/-- The direct mechanisms with transfers in which truth-telling is a Bayesian equilibrium. -/
def incentiveCompatibleMechanisms {T : ι → Type*} (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) : Set (DirectMechanism T (A × (ι → ℝ))) :=
  {G | IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T)}

/-- The direct mechanisms with transfers in which truth-telling is a Bayesian equilibrium and no
type expects a utility below zero. -/
def feasibleMechanisms {T : ι → Type*} (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) : Set (DirectMechanism T (A × (ι → ℝ))) :=
  {G | IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T) ∧
    ∀ i x, 0 ≤ interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac x)}

/-! ## All problems with quasi-linear utility -/

/-- Text on p. 194 (Börgers): interim Pareto welfare in any problem with quasi-linear utility, such
as the public goods or the bilateral trade problem. On the space of finite types let there be two
agents, one of them (`j`) with two payoff types. Then every mechanism with a Bayesian equilibrium
is dominated by a direct mechanism with the same lottery over alternatives and the same revenue
for every type vector. -/
theorem claim_10_10_other_problems {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j) {a a' : Θ j}
    (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      RanksAbove (interimParetoWelfare (quasiLinear u)) (finiteTypes hΘ) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, hx, -, hA, -, hrev, -⟩ :=
    exists_improvement finiteTypes_isLocallyFinite h hσ zero_le_one le_rfl zero_le_one
  have h1 : ∀ τ, interimParetoWelfare (quasiLinear u) _ (finiteTypes hΘ)
      (directOf (finiteTypes hΘ) M σ) τ ≤ interimParetoWelfare (quasiLinear u) _ (finiteTypes hΘ)
        (directOf (finiteTypes hΘ) G (truthful _)) τ := by
    intro τ k
    rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf]
    exact hle k (τ k)
  refine ⟨G, hG, ⟨h1, Function.update (fun k => ((finiteTypes hΘ).nonempty k).some) i (x true),
    Pi.lt_def.2 ⟨h1 _, i, ?_⟩⟩, hA, hrev rfl⟩
  rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf, Function.update_self]
  refine lt_of_lt_of_eq ?_ (hx true).symm
  linarith

/-- Text on pp. 193-194 (Börgers): a designer who evaluates mechanisms by the expectations of the
agents can raise interim expected utility without limit. For every `K` there is a mechanism with the
same allocation and the same revenue in which no type is worse off and some type gains `K`. -/
theorem claim_10_10_utility_unbounded {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      (∀ k z, interimUtility (quasiLinear u) (finiteTypes hΘ) M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) k z (dirac z)) ∧
      (∃ z, interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) i z (dirac z) =
        interimUtility (quasiLinear u) (finiteTypes hΘ) M σ i z (σ i z) + K) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, hx, -, hA, -, hrev, -⟩ :=
    exists_improvement finiteTypes_isLocallyFinite h hσ hK le_rfl zero_le_one
  exact ⟨G, hG, hle, ⟨x true, by rw [hx]; ring⟩, hA, hrev rfl⟩

/-- Text on p. 194 (Börgers): the fees for arranging bets can be arbitrarily large. For every `K`
there is a mechanism with the same allocation in which no type has a lower interim utility, revenue
is not lower for any type vector, and revenue is higher by `K` for some type vector. -/
theorem claim_10_10_fees_unbounded {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      (∀ k z, interimUtility (quasiLinear u) (finiteTypes hΘ) M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) k z (dirac z)) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      (∀ τ, expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) ≤
        expect (G.outcome τ) fun o => ∑ k, o.2 k) ∧
      ∃ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) + K := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, -, -, hA, hrev, -, hτ⟩ := exists_improvement finiteTypes_isLocallyFinite h hσ
    hK (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨G, hG, hle, hA, hrev, Function.update (Function.update
    (fun k => ((finiteTypes hΘ).nonempty k).some) i (x true)) j (y true), ?_⟩
  rw [hτ _ true true (by rw [Function.update_of_ne hij, Function.update_self])
    (Function.update_self ..)]
  ring

/-- Without a restriction on the payments Proposition 10.10 holds for a simple reason, on every type
space and without bets: the designer pays one dollar more to every agent. Therefore the results
above say more: the dominating mechanism has the same revenue for every type vector. -/
theorem claim_10_10_lump_sum [Nonempty ι] {T : ι → Type*} {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G : DirectMechanism T (A × (ι → ℝ))}
    (hG : G ∈ incentiveCompatibleMechanisms u 𝒯) :
    ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates (interimParetoWelfare (quasiLinear u)) 𝒯 G' G := by
  let H : DirectMechanism T (ι → ℝ) := ⟨𝒯.nonempty, fun _ => dirac fun _ => -1⟩
  have hH : ∀ i x y, interimUtility (paymentUtility Θ) 𝒯 H (truthful T) i x (dirac y) = 1 := by
    intro i x y
    simp [interimUtility_truthful, H, paymentUtility]
  have h1 : ∀ τ i, interimParetoWelfare (quasiLinear u) _ 𝒯 G τ i <
      interimParetoWelfare (quasiLinear u) _ 𝒯 (withPayments G H) τ i := by
    intro τ i
    rw [interimParetoWelfare_eq, interimParetoWelfare_eq, interimUtility_withPayments, hH]
    linarith
  refine ⟨withPayments G H, withPayments_equilibrium hG ?_, fun τ i => (h1 τ i).le,
    fun i => (𝒯.nonempty i).some, Pi.lt_def.2 ⟨fun i => (h1 _ i).le, Classical.arbitrary ι, h1 _ _⟩⟩
  rw [isBayesianEquilibrium_iff_pure]
  intro i x y
  rw [show truthful T i x = dirac x from rfl, hH, hH]

/-! ## The single unit auction -/

/-- Utility in the single unit auction problem with private values: the alternative `some i` gives
the object to agent `i`, and `none` leaves it with the seller. The payoff type is the value. -/
noncomputable def unitAuctionUtility (V : ι → Set ℝ) (i : ι) (a : Option ι)
    (θ : (i : ι) → V i) : ℝ :=
  if a = some i then (θ i : ℝ) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem unitAuction_nonempty {lo hi : ℝ} (h : lo < hi) :
    ∀ i, Nonempty ((fun _ : ι => Set.Icc lo hi) i) := fun _ => ⟨⟨lo, le_rfl, h.le⟩⟩

/-- **Proposition 10.10** (Börgers, pp. 193-194). In the single unit auction problem with values in
`[lo, hi]` let the type space be the set of all finite types, and let there be at least two agents.
Every mechanism with a Bayesian equilibrium is dominated, for the objective interim Pareto welfare,
by a direct mechanism in which truth-telling is a Bayesian equilibrium, with the same allocation and
the same revenue for every type vector. -/
theorem proposition_10_10 [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) {S : ι → Type*}
    (M : Mechanism S (Option ι × (ι → ℝ)))
    (σ : StrategyProfile (FiniteType fun _ : ι => Set.Icc lo hi) S)
    (hσ : IsBayesianEquilibrium (quasiLinear (unitAuctionUtility _))
      (finiteTypes (unitAuction_nonempty h)) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h)),
      RanksAbove (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
        (finiteTypes (unitAuction_nonempty h)) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact claim_10_10_other_problems hij (a := ⟨lo, le_rfl, h.le⟩) (a' := ⟨hi, h.le, le_rfl⟩)
    (fun e => h.ne (congrArg Subtype.val e)) _ M σ hσ

/-- **Proposition 10.11** (Börgers, p. 194). In the single unit auction problem with values in
`[lo, hi]` let the type space be the set of all finite types, and let there be at least two agents.
Every mechanism with a Bayesian equilibrium is dominated, for the objective ex post revenue, by a
direct mechanism in which truth-telling is a Bayesian equilibrium, with the same allocation, and
in which no type has a lower interim utility. -/
theorem proposition_10_11 [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) {S : ι → Type*}
    (M : Mechanism S (Option ι × (ι → ℝ)))
    (σ : StrategyProfile (FiniteType fun _ : ι => Set.Icc lo hi) S)
    (hσ : IsBayesianEquilibrium (quasiLinear (unitAuctionUtility _))
      (finiteTypes (unitAuction_nonempty h)) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h)),
      RanksAbove revenueWelfare (finiteTypes (unitAuction_nonempty h)) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ k z, interimUtility (quasiLinear (unitAuctionUtility _))
          (finiteTypes (unitAuction_nonempty h)) M σ k z (σ k z) ≤
        interimUtility (quasiLinear (unitAuctionUtility _))
          (finiteTypes (unitAuction_nonempty h)) G (truthful _) k z (dirac z) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨G, hG, hle, hA, hrev, τ, hτ⟩ := claim_10_10_fees_unbounded
    (hΘ := unitAuction_nonempty h) hij (a := ⟨lo, le_rfl, h.le⟩) (a' := ⟨hi, h.le, le_rfl⟩)
    (fun e => h.ne (congrArg Subtype.val e)) (unitAuctionUtility _) M σ hσ zero_le_one
  have h1 : ∀ τ, (directOf (finiteTypes (unitAuction_nonempty h)) G (truthful _)).outcome τ =
      G.outcome τ := fun τ => mixedOutcome_dirac G τ
  have h2 : ∀ τ, revenueWelfare _ (finiteTypes (unitAuction_nonempty h))
      (directOf (finiteTypes (unitAuction_nonempty h)) M σ) τ ≤
        revenueWelfare _ (finiteTypes (unitAuction_nonempty h))
          (directOf (finiteTypes (unitAuction_nonempty h)) G (truthful _)) τ := by
    intro τ _
    unfold revenueWelfare
    rw [h1]
    exact hrev τ
  refine ⟨G, hG, ⟨h2, τ, Pi.lt_def.2 ⟨h2 τ, (), ?_⟩⟩, hA, hle⟩
  unfold revenueWelfare
  rw [h1, hτ]
  exact lt_add_one _

/-- The mechanism which never sells the object is feasible, so the two sets of mechanisms in
`proposition_10_10_empty` and `proposition_10_11_empty` are not empty. -/
theorem unitAuction_feasible_nonempty {T : ι → Type*} {V : ι → Set ℝ}
    (𝒯 : TypeSpace (fun i => V i) T) : (feasibleMechanisms (unitAuctionUtility V) 𝒯).Nonempty := by
  refine ⟨⟨𝒯.nonempty, fun _ => dirac (none, 0)⟩, isBayesianEquilibrium_iff_pure.2 fun i x y => ?_,
    fun i x => ?_⟩
  · rw [show truthful T i x = dirac x from rfl, interimUtility_truthful, interimUtility_truthful]
  · rw [interimUtility_truthful]
    simp [quasiLinear, unitAuctionUtility]

/-- If every incentive-compatible mechanism is dominated by an incentive-compatible mechanism in
which no type is worse off, then there are no undominated mechanisms, whether participation is
voluntary or not. -/
theorem undominated_empty {T : ι → Type*} {κ : Type*}
    {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (W : WelfareFunction Θ (A × (ι → ℝ)) κ)
    (h : ∀ G ∈ incentiveCompatibleMechanisms u 𝒯, ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates W 𝒯 G' G ∧ ∀ k z, interimUtility (quasiLinear u) 𝒯 G (truthful T) k z (dirac z) ≤
        interimUtility (quasiLinear u) 𝒯 G' (truthful T) k z (dirac z)) :
    undominatedMechanisms W 𝒯 (incentiveCompatibleMechanisms u 𝒯) = ∅ ∧
      undominatedMechanisms W 𝒯 (feasibleMechanisms u 𝒯) = ∅ := by
  constructor
  · refine Set.eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨G', hG', hd, -⟩ := h G hG.1
    exact hG.2 G' hG' hd
  · refine Set.eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨G', hG', hd, hle⟩ := h G hG.1.1
    exact hG.2 G' ⟨hG', fun k z => (hG.1.2 k z).trans (hle k z)⟩ hd

theorem directOf_truthful {T : ι → Type*} (𝒯 : TypeSpace Θ T) (G : DirectMechanism T A) :
    directOf 𝒯 G (truthful T) = G := by
  cases G
  exact congrArg (Mechanism.mk _) (funext fun τ => mixedOutcome_dirac _ τ)

/-- **Proposition 10.10** (Börgers, pp. 193-194) as printed: in the single unit auction problem on
the space of all finite types the set of undominated mechanisms is empty if the objective is interim
Pareto welfare. The first part is about all incentive-compatible direct mechanisms, the second one
about those in which participation is voluntary. By the revelation principle direct mechanisms
suffice; `proposition_10_10` is about all mechanisms. -/
theorem proposition_10_10_empty [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) :
    undominatedMechanisms (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
      (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h))) = ∅ ∧
    undominatedMechanisms (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
      (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (feasibleMechanisms (unitAuctionUtility _) (finiteTypes (unitAuction_nonempty h))) = ∅ := by
  refine undominated_empty _ fun G hG => ?_
  obtain ⟨G', hG', hd, -⟩ := proposition_10_10 h G _ hG
  unfold RanksAbove at hd
  rw [directOf_truthful, directOf_truthful] at hd
  refine ⟨G', hG', hd, fun k z => ?_⟩
  have h1 := hd.1 (Function.update (fun k =>
    ((finiteTypes (unitAuction_nonempty h)).nonempty k).some) k z) k
  rwa [interimParetoWelfare_eq, interimParetoWelfare_eq, Function.update_self] at h1

/-- **Proposition 10.11** (Börgers, p. 194) as printed: in the single unit auction problem on the
space of all finite types the set of undominated mechanisms is empty if the objective is ex post
revenue, whether participation has to be voluntary or not. -/
theorem proposition_10_11_empty [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) :
    undominatedMechanisms revenueWelfare (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h))) = ∅ ∧
    undominatedMechanisms revenueWelfare (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (feasibleMechanisms (unitAuctionUtility _) (finiteTypes (unitAuction_nonempty h))) = ∅ := by
  refine undominated_empty _ fun G hG => ?_
  obtain ⟨G', hG', hd, -, hle⟩ := proposition_10_11 h G _ hG
  unfold RanksAbove at hd
  rw [directOf_truthful, directOf_truthful] at hd
  exact ⟨G', hG', hd, hle⟩

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Undominated mechanisms for the ex post sum of utilities

Börgers, *An Introduction to the Theory of Mechanism Design*, end of Section 10.10 (p. 195): the
betting arguments do not affect a designer whose objective is the ex post sum of utilities.

* `surplusWelfare`: the sum of the utilities of the agents and of the transfers which the designer
  receives. `claim_10_10_surplus_transfers`: it does not depend on the transfers.
* `claim_10_10_surplus`: with private values and finitely many alternatives there is, on every type
  space, an incentive-compatible mechanism which is undominated for this objective. It is the
  mechanism of Groves in which each agent receives the sum of the utilities of the others.
* `claim_10_10_surplus_auction`: so there is no analogue of Propositions 10.10 and 10.11 in the
  single unit auction problem, whether participation has to be voluntary or not.
* `claim_10_10_agents_sum`: the transfers to the designer have to be counted. If welfare is the sum
  of the utilities of the agents alone, every mechanism is dominated, by a lump-sum payment.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v w

variable {ι : Type v} [Fintype ι] {Θ : ι → Type u} {A : Type w}

/-- The ex post sum of utilities (Börgers, p. 195): the sum of the utilities of the agents and of
the transfers which the designer receives. The transfers cancel, so only the alternative counts. -/
noncomputable def surplusWelfare (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ (A × (ι → ℝ)) Unit :=
  fun _ 𝒯 G τ _ => expect (G.outcome τ) fun o => ∑ i, u i o.1 (𝒯.payoffTypes τ)

variable {T : ι → Type w}

/-- Text on p. 195 (Börgers): the sum of the utilities is not affected by monetary transfers. The
sum of the utilities of the agents, with their payments, and of the revenue is the sum of the
utilities from the alternative. -/
theorem claim_10_10_surplus_transfers (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (G : DirectMechanism T (A × (ι → ℝ))) (τ : (i : ι) → T i) :
    ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i + revenueWelfare _ 𝒯 G τ () =
      surplusWelfare u _ 𝒯 G τ () := by
  simp only [exPostParetoWelfare, revenueWelfare, surplusWelfare]
  rw [← expect_sum, ← expect_add]
  refine congrArg _ (funext fun o => ?_)
  simp only [quasiLinear, Finset.sum_sub_distrib, sub_add_cancel]

variable [DecidableEq ι]

/-- Text on p. 195 (Börgers): the bets do not matter if the objective is the ex post sum of
utilities. With private values and finitely many alternatives there is on every type space an
incentive-compatible direct mechanism `G` which no other direct mechanism dominates. If some
alternative `a₀` gives utility zero to all agents, `G` satisfies the participation constraints. -/
theorem claim_10_10_surplus [Finite A] [Nonempty A] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    (hu : ∀ i a θ θ', θ i = θ' i → u i a θ = u i a θ') (𝒯 : TypeSpace Θ T) :
    ∃ G ∈ incentiveCompatibleMechanisms u 𝒯,
      (∀ G' : DirectMechanism T (A × (ι → ℝ)), ¬ Dominates (surplusWelfare u) 𝒯 G' G) ∧
      ((∃ a₀, ∀ i θ, u i a₀ θ = 0) → G ∈ feasibleMechanisms u 𝒯) := by
  classical
  choose q hq using fun θ : (i : ι) → Θ i => Finite.exists_max fun a => ∑ i, u i a θ
  let G : DirectMechanism T (A × (ι → ℝ)) := ⟨𝒯.nonempty, fun τ => dirac (q (𝒯.payoffTypes τ),
    fun i => -∑ j ∈ Finset.univ.erase i, u j (q (𝒯.payoffTypes τ)) (𝒯.payoffTypes τ))⟩
  -- the utility of an agent who reports `y` is the surplus at the alternative which is chosen
  have hU : ∀ i x y, interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac y) =
      expect (𝒯.belief i x) fun η => ∑ j, u j (q (𝒯.payoffTypes (combine i y η)))
        (𝒯.payoffTypes (combine i x η)) := by
    intro i x y
    rw [interimUtility_truthful]
    refine congrArg _ (funext fun η => ?_)
    simp only [G, expect_dirac, quasiLinear, sub_neg_eq_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => hu j _ _ _ ?_)
    have hji := Finset.ne_of_mem_erase hj
    rw [TypeSpace.payoffTypes_apply, TypeSpace.payoffTypes_apply, combine_ne _ _ _ hji,
      combine_ne _ _ _ hji]
  have hG : G ∈ incentiveCompatibleMechanisms u 𝒯 := by
    refine isBayesianEquilibrium_iff_pure.2 fun i x y => ?_
    rw [show truthful T i x = dirac x from rfl, hU, hU]
    exact expect_mono fun η _ => hq _ _
  refine ⟨G, hG, ?_, fun ⟨a₀, h0⟩ => ⟨hG, fun i x => ?_⟩⟩
  · rintro G' ⟨-, τ, hτ⟩
    obtain ⟨-, ⟨⟩, h⟩ := Pi.lt_def.1 hτ
    refine absurd h (not_lt.2 ?_)
    simp only [surplusWelfare, G, expect_dirac]
    exact (expect_mono fun o _ => hq (𝒯.payoffTypes τ) o.1).trans_eq (expect_const _ _)
  · rw [hU, ← expect_const (𝒯.belief i x) 0]
    refine expect_mono fun η _ => ?_
    refine le_of_eq_of_le ?_ (hq _ a₀)
    simp only [h0, Finset.sum_const_zero]

/-- Text on p. 195 (Börgers): in the single unit auction problem there is no analogue of
Propositions 10.10 and 10.11 for the ex post sum of utilities. On every type space the set of
undominated mechanisms is not empty, whether participation has to be voluntary or not. -/
theorem claim_10_10_surplus_auction {V : ι → Set ℝ} {T : ι → Type v}
    (𝒯 : TypeSpace (fun i => V i) T) :
    (undominatedMechanisms (surplusWelfare (unitAuctionUtility V)) 𝒯
      (incentiveCompatibleMechanisms (unitAuctionUtility V) 𝒯)).Nonempty ∧
    (undominatedMechanisms (surplusWelfare (unitAuctionUtility V)) 𝒯
      (feasibleMechanisms (unitAuctionUtility V) 𝒯)).Nonempty := by
  obtain ⟨G, hG, hd, hf⟩ := claim_10_10_surplus (u := unitAuctionUtility V)
    (fun i a θ θ' h => by simp only [unitAuctionUtility, h]) 𝒯
  exact ⟨⟨G, hG, fun G' _ => hd G'⟩, ⟨G, hf ⟨none, fun i θ => by simp [unitAuctionUtility]⟩,
    fun G' _ => hd G'⟩⟩

/-- The claim on p. 195 (Börgers) that the sum of the utilities is not affected by transfers needs
that the transfers to the designer are counted. If welfare is the sum of the utilities of the agents
alone, then on every type space every incentive-compatible mechanism is dominated by one in which
the designer pays one dollar more to every agent. -/
theorem claim_10_10_agents_sum [Nonempty ι] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G : DirectMechanism T (A × (ι → ℝ))}
    (hG : G ∈ incentiveCompatibleMechanisms u 𝒯) :
    ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates (fun _ 𝒯 G τ (_ : Unit) => ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i)
        𝒯 G' G := by
  let G' : DirectMechanism T (A × (ι → ℝ)) :=
    ⟨𝒯.nonempty, fun τ => (G.outcome τ).map fun o => (o.1, fun i => o.2 i - 1)⟩
  have h1 : ∀ i (θ : (i : ι) → Θ i) τ, expect (G'.outcome τ) (fun o => quasiLinear u i o θ) =
      expect (G.outcome τ) (fun o => quasiLinear u i o θ) + 1 := by
    intro i θ τ
    simp only [G', expect_map]
    rw [← expect_const (G.outcome τ) 1, ← expect_add]
    refine congrArg _ (funext fun o => ?_)
    simp only [quasiLinear, expect_const]
    ring
  have h2 : ∀ τ, ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i <
      ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G' τ i := fun τ =>
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
      simp only [exPostParetoWelfare, h1]
      linarith
  refine ⟨G', isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, fun τ _ => (h2 τ).le,
    fun i => (𝒯.nonempty i).some, Pi.lt_def.2 ⟨fun _ => (h2 _).le, (), h2 _⟩⟩
  have h3 := isBayesianEquilibrium_iff_pure.1 hG i x y
  rw [show truthful T i x = dirac x from rfl, interimUtility_truthful,
    interimUtility_truthful] at h3 ⊢
  simp only [h1, expect_add, expect_const]
  linarith

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A mechanism that dominates a fixed price

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem 10.13 (b) (p. 203): bilateral
trade between a seller whose value is known to be zero and a buyer with a value in `[0, 1]`.

* `fixedPriceMechanism`: the object is sold at the price `1/2` if the buyer reports more than `1/2`.
* `priceChoiceMechanism`: the seller chooses the price `2/5` or `1/2`, the buyer reports a value.
* `problem_10_b_interim`: the equilibrium which the problem has in mind. The buyer is truthful, and
  the seller asks for `2/5` if he expects more from this price. It dominates the fixed price for
  *interim* Pareto welfare.
* `problem_10_b_never_expost`: this equilibrium does not dominate the fixed price *ex post*, as the
  problem says. No strategies do in which some type of the seller chooses the price `2/5` with
  positive probability: he loses if the value of the buyer is above `1/2`.
* `problem_10_b`: the statement of the problem is nevertheless true as printed, for an equilibrium
  in which the lower price is never chosen. The buyer buys also if her value is exactly `1/2`, when
  the fixed price mechanism does not sell the object; this is a gain for the seller.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-! ## The model -/

/-- The payoff types: the value of the seller (index `0`) is zero, the value of the buyer (index
`1`) is in `[0, 1]`. -/
def tradeTypes : Fin 2 → Set ℝ := ![{0}, Set.Icc 0 1]

/-- The strategies in the second mechanism: a price for the seller, a report for the buyer. -/
def tradeStrategies : Fin 2 → Set ℝ := ![{2 / 5, 1 / 2}, Set.Icc 0 1]

/-- The outcome if the price is `p` and the buyer reports `r`: trade at the price `p` if `r > p`. -/
noncomputable def tradeOutcome (p r : ℝ) : Bool × (Fin 2 → ℝ) :=
  if p < r then (true, ![-p, p]) else (false, 0)

/-- The utilities without the payments: the value of the object for its owner. -/
noncomputable def tradeUtility (i : Fin 2) (a : Bool) (θ : (i : Fin 2) → tradeTypes i) : ℝ :=
  if i = 0 then (if a = true then 0 else (θ 0 : ℝ)) else if a = true then (θ 1 : ℝ) else 0

theorem tradeTypes_nonempty : ∀ i, Nonempty (tradeTypes i) := by
  intro i
  fin_cases i
  · exact ⟨⟨0, by simp [tradeTypes]⟩⟩
  · exact ⟨⟨0, by simp [tradeTypes]⟩⟩

theorem tradeTypes_seller (θ : (i : Fin 2) → tradeTypes i) : (θ 0 : ℝ) = 0 := by
  have h := (θ 0).2
  simpa [tradeTypes] using h

/-- The value of the buyer as an element of the set of payoff types. -/
def buyerValue (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : tradeTypes 1 :=
  ⟨v, by simp [tradeTypes, h0, h1]⟩

theorem seller_utility (p r : ℝ) (θ : (i : Fin 2) → tradeTypes i) :
    quasiLinear tradeUtility 0 (tradeOutcome p r) θ = if p < r then p else 0 := by
  unfold tradeOutcome
  split_ifs <;> simp [quasiLinear, tradeUtility, tradeTypes_seller]

theorem buyer_utility (p r : ℝ) (θ : (i : Fin 2) → tradeTypes i) :
    quasiLinear tradeUtility 1 (tradeOutcome p r) θ = if p < r then (θ 1 : ℝ) - p else 0 := by
  unfold tradeOutcome
  split_ifs <;> simp [quasiLinear, tradeUtility]

/-- The fixed price mechanism: the buyer reports her type, and buys at the price `1/2` if the report
is above `1/2`. -/
noncomputable def fixedPriceMechanism :
    ReducedMechanism (fun i => tradeTypes i) (Bool × (Fin 2 → ℝ)) :=
  ⟨tradeTypes_nonempty, fun θ => dirac (tradeOutcome (1 / 2) (θ 1))⟩

/-- The mechanism in which the seller chooses the price `2/5` or `1/2`. -/
noncomputable def priceChoiceMechanism :
    Mechanism (fun i => tradeStrategies i) (Bool × (Fin 2 → ℝ)) where
  nonempty i := by
    fin_cases i
    · exact ⟨⟨1 / 2, by simp [tradeStrategies]⟩⟩
    · exact ⟨⟨0, by simp [tradeStrategies]⟩⟩
  outcome s := dirac (tradeOutcome (s 0) (s 1))

/-- The low price `2/5`. -/
noncomputable def lowPrice : tradeStrategies 0 := ⟨2 / 5, by simp [tradeStrategies]⟩

/-- The high price `1/2`. -/
noncomputable def highPrice : tradeStrategies 0 := ⟨1 / 2, by simp [tradeStrategies]⟩

theorem price_cases (p : tradeStrategies 0) : p = lowPrice ∨ p = highPrice := by
  have h := p.2
  simp only [tradeStrategies, Matrix.cons_val_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  exact h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h

variable {T : Fin 2 → Type*} {𝒯 : TypeSpace (fun i => tradeTypes i) T}

/-- Pure strategies in the second mechanism: `f` for the seller and `g` for the buyer. -/
noncomputable def pricePure (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) :
    StrategyProfile T fun i => tradeStrategies i
  | 0 => fun x => dirac (f x)
  | 1 => fun y => dirac (g y)

/-- The value of the buyer at a type vector. -/
def valueAt (𝒯 : TypeSpace (fun i => tradeTypes i) T) (y : T 1) : ℝ := (𝒯.payoffType 1 y : ℝ)

theorem valueAt_mem (y : T 1) : 0 ≤ valueAt 𝒯 y ∧ valueAt 𝒯 y ≤ 1 := by
  have h := (𝒯.payoffType 1 y).2
  simpa [tradeTypes, valueAt] using h

/-- The outcome in the fixed price mechanism if the buyer is truthful. -/
theorem fixedPrice_outcomeAt (τ : (i : Fin 2) → T i) :
    fixedPriceMechanism.outcomeAt (truthfulReduced 𝒯) τ =
      dirac (tradeOutcome (1 / 2) (valueAt 𝒯 (τ 1))) :=
  mixedOutcome_dirac fixedPriceMechanism (𝒯.payoffTypes τ)

/-- The outcome in the second mechanism for pure strategies. -/
theorem priceChoice_outcomeAt (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1)
    (τ : (i : Fin 2) → T i) : priceChoiceMechanism.outcomeAt (pricePure f g) τ =
      dirac (tradeOutcome (f (τ 0)) (g (τ 1))) := by
  let s : (i : Fin 2) → tradeStrategies i := fun i => match i with
    | 0 => f (τ 0)
    | 1 => g (τ 1)
  have h : (pricePure f g).at τ = fun i => dirac (s i) := by
    funext i
    fin_cases i <;> rfl
  rw [Mechanism.outcomeAt, h, mixedOutcome_dirac]
  rfl

theorem combine_seller (x : T 0) (η : Others T 0) :
    combine 0 x η 1 = η ⟨1, by decide⟩ := combine_ne _ _ _ _

theorem combine_buyer (y : T 1) (η : Others T 1) :
    combine 1 y η 0 = η ⟨0, by decide⟩ := combine_ne _ _ _ _

/-- The expected utility of a seller who asks for the price `p`. -/
theorem seller_interim (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) (x : T 0)
    (p : tradeStrategies 0) :
    interimUtility (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) 0 x (dirac p) =
      expect (𝒯.belief 0 x) fun η =>
        if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0 := by
  refine congrArg _ (funext fun η => ?_)
  have h : combine (T := fun i => Lottery (tradeStrategies i)) 0 (dirac p)
      ((pricePure f g).atOthers 0 η) =
      (pricePure (fun _ => p) g).at (combine 0 x η) := by
    funext i
    fin_cases i
    · simp [StrategyProfile.at, pricePure]
    · change combine (T := fun i => Lottery (tradeStrategies i)) 0 (dirac p)
        ((pricePure f g).atOthers 0 η) 1 = dirac (g (combine 0 x η 1))
      rw [combine_ne _ _ _ (by decide), combine_seller]
      rfl
  rw [h]
  change expect (priceChoiceMechanism.outcomeAt (pricePure (fun _ => p) g) (combine 0 x η)) _ = _
  rw [priceChoice_outcomeAt, expect_dirac, seller_utility, combine_seller]

/-- The expected utility of a buyer who reports `r`. -/
theorem buyer_interim (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) (y : T 1)
    (r : tradeStrategies 1) :
    interimUtility (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) 1 y (dirac r) =
      expect (𝒯.belief 1 y) fun η => if (f (η ⟨0, by decide⟩) : ℝ) < r
        then valueAt 𝒯 y - f (η ⟨0, by decide⟩) else 0 := by
  refine congrArg _ (funext fun η => ?_)
  have h : combine (T := fun i => Lottery (tradeStrategies i)) 1 (dirac r)
      ((pricePure f g).atOthers 1 η) =
      (pricePure f fun _ => r).at (combine 1 y η) := by
    funext i
    fin_cases i
    · change combine (T := fun i => Lottery (tradeStrategies i)) 1 (dirac r)
        ((pricePure f g).atOthers 1 η) 0 = dirac (f (combine 1 y η 0))
      rw [combine_ne _ _ _ (by decide), combine_buyer]
      rfl
    · simp [StrategyProfile.at, pricePure]
  rw [h]
  change expect (priceChoiceMechanism.outcomeAt (pricePure f fun _ => r) (combine 1 y η)) _ = _
  rw [priceChoice_outcomeAt, expect_dirac, buyer_utility, combine_buyer,
    TypeSpace.payoffTypes_apply, combine_same]
  rfl

/-- When pure strategies of the seller and the buyer are an equilibrium. -/
theorem pricePure_equilibrium {f : T 0 → tradeStrategies 0} {g : T 1 → tradeStrategies 1}
    (h0 : ∀ x (p : tradeStrategies 0), expect (𝒯.belief 0 x) (fun η =>
        if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0) ≤
      expect (𝒯.belief 0 x) fun η => if (f x : ℝ) < g (η ⟨1, by decide⟩) then (f x : ℝ) else 0)
    (h1 : ∀ y x (r : tradeStrategies 1), (if (f x : ℝ) < r then valueAt 𝒯 y - f x else 0) ≤
      if (f x : ℝ) < g y then valueAt 𝒯 y - f x else 0) :
    IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i
  fin_cases i
  · intro x p
    refine (seller_interim f g x p).trans_le ((h0 x p).trans_eq (seller_interim f g x _).symm)
  · intro y r
    refine (buyer_interim f g y r).trans_le (le_of_le_of_eq ?_ (buyer_interim f g y _).symm)
    exact expect_mono fun η _ => h1 y _ r

/-! ## The problem as printed -/

/-- **Problem 10.13 (b)** (Börgers, p. 203) as printed, on every type space in which the value
`1/2` of the buyer occurs, in particular on the space of all finite types
(`problem_10_b_finite_types`). The mechanism in which the seller chooses the price has a Bayesian
equilibrium which ex post Pareto dominates the truthful equilibrium of the fixed price mechanism.

In this equilibrium the seller always chooses `1/2`, and the buyer reports `1` if her value is at
least `1/2` and `0` otherwise. For all other values the outcomes are those of the fixed price
mechanism. This is not the equilibrium which the problem has in mind; see
`problem_10_b_interim`. -/
theorem problem_10_b (h : ∃ y, valueAt 𝒯 y = 1 / 2) :
    ∃ σ, IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism σ ∧
      RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism σ
        fixedPriceMechanism (truthfulReduced 𝒯) := by
  classical
  let g : T 1 → tradeStrategies 1 := fun y =>
    if 1 / 2 ≤ valueAt 𝒯 y then ⟨1, by simp [tradeStrategies]⟩ else ⟨0, by simp [tradeStrategies]⟩
  have hg : ∀ y, (g y : ℝ) = if 1 / 2 ≤ valueAt 𝒯 y then 1 else 0 := fun y => by
    simp only [g]; split_ifs <;> rfl
  have hp : (highPrice : ℝ) = 1 / 2 := rfl
  have hw : ∀ τ i, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure (fun _ => highPrice) g)) τ i =
        quasiLinear tradeUtility i (tradeOutcome (1 / 2) (g (τ 1))) (𝒯.payoffTypes τ) := by
    intro τ i
    change expect (priceChoiceMechanism.outcomeAt _ τ) _ = _
    rw [priceChoice_outcomeAt, expect_dirac, hp]
  have hw' : ∀ τ i, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ i =
        quasiLinear tradeUtility i (tradeOutcome (1 / 2) (valueAt 𝒯 (τ 1))) (𝒯.payoffTypes τ) := by
    intro τ i
    change expect (fixedPriceMechanism.outcomeAt _ τ) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac]
  have hle : ∀ τ, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ ≤
        exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
          (directOf 𝒯 priceChoiceMechanism (pricePure (fun _ => highPrice) g)) τ := by
    intro τ i
    rw [hw, hw', hg]
    fin_cases i
    · simp only [Fin.zero_eta, seller_utility]
      split_ifs <;> linarith
    · have hv : (𝒯.payoffTypes τ 1 : ℝ) = valueAt 𝒯 (τ 1) := rfl
      simp only [Fin.mk_one, buyer_utility, hv]
      split_ifs <;> linarith
  refine ⟨pricePure (fun _ => highPrice) g, pricePure_equilibrium (fun x p => ?_)
    (fun y x r => ?_), hle, ?_⟩
  · refine expect_mono fun η _ => ?_
    rcases price_cases p with rfl | rfl
    · rw [hg, hp, show (lowPrice : ℝ) = 2 / 5 from rfl]
      split_ifs <;> norm_num at *
    · exact le_rfl
  · rw [hg, hp]
    split_ifs <;> linarith
  · obtain ⟨y, hy⟩ := h
    let τ : (i : Fin 2) → T i := combine 1 y fun j => (𝒯.nonempty j).some
    have hτ : τ 1 = y := combine_same _ _ _
    refine ⟨τ, Pi.lt_def.2 ⟨hle τ, 0, ?_⟩⟩
    rw [hw, hw', hg, seller_utility, seller_utility, hτ, hy]
    norm_num

/-- **Problem 10.13 (b)** (Börgers, p. 203) on the space of all finite types. -/
theorem problem_10_b_finite_types :
    ∃ σ, IsBayesianEquilibrium (quasiLinear tradeUtility) (finiteTypes tradeTypes_nonempty)
        priceChoiceMechanism σ ∧
      RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) (finiteTypes tradeTypes_nonempty)
        priceChoiceMechanism σ fixedPriceMechanism
          (truthfulReduced (finiteTypes tradeTypes_nonempty)) := by
  obtain ⟨y, hy⟩ := (finiteTypes_isBeliefComplete (hΘ := tradeTypes_nonempty)).everyPayoffType 1
    (buyerValue (1 / 2) (by norm_num) (by norm_num))
  exact problem_10_b ⟨y, congrArg Subtype.val hy⟩

/-! ## The equilibrium with a truthful buyer -/

/-- **Problem 10.13 (b)** (Börgers, p. 203), corrected: *interim* Pareto dominance. On every type
space with a large variety of certainties, such as the space of all finite types, the second
mechanism has a Bayesian equilibrium in which the buyer reports her value truthfully and the seller
chooses the price from which he expects more. It interim Pareto dominates the truthful equilibrium
of the fixed price mechanism, and some type of the seller chooses the price `2/5`. -/
theorem problem_10_b_interim (hv : 𝒯.LargeVarietyOfCertainties) :
    ∃ (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1),
      (∀ y, (g y : ℝ) = valueAt 𝒯 y) ∧ (∃ x, f x = lowPrice) ∧
      IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) ∧
      RanksAbove (interimParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism
        (pricePure f g) fixedPriceMechanism (truthfulReduced 𝒯) := by
  classical
  let g : T 1 → tradeStrategies 1 := fun y => ⟨valueAt 𝒯 y, by
    simpa [tradeStrategies] using valueAt_mem (𝒯 := 𝒯) y⟩
  have hg : ∀ y, (g y : ℝ) = valueAt 𝒯 y := fun y => rfl
  -- the expected revenue of the seller from the price `p`
  let V : T 0 → tradeStrategies 0 → ℝ := fun x p => expect (𝒯.belief 0 x) fun η =>
    if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0
  let f : T 0 → tradeStrategies 0 := fun x =>
    if V x highPrice < V x lowPrice then lowPrice else highPrice
  have hf : ∀ x p, V x p ≤ V x (f x) := by
    intro x p
    simp only [f]
    split_ifs with h
    · rcases price_cases p with rfl | rfl
      exacts [le_rfl, h.le]
    · rcases price_cases p with rfl | rfl
      exacts [not_lt.1 h, le_rfl]
  have heq : IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism
      (pricePure f g) := by
    refine pricePure_equilibrium hf fun y x r => ?_
    rw [hg]
    split_ifs <;> linarith
  -- a type of the seller who is certain of the value `9/20`
  obtain ⟨x, -, hx⟩ := hv 0 (𝒯.payoffType 0 (𝒯.nonempty 0).some) fun j =>
    if h : j.1 = 1 then h ▸ buyerValue (9 / 20) (by norm_num) (by norm_num)
      else (tradeTypes_nonempty j).some
  have hx' : ∀ η ∈ (𝒯.belief 0 x).weights.support, valueAt 𝒯 (η ⟨1, by decide⟩) = 9 / 20 := by
    intro η hη
    have h1 := congrFun (prob_eq_one_iff.1 hx η hη) ⟨1, by decide⟩
    exact congrArg Subtype.val h1
  have hVx : ∀ p, V x p = if (p : ℝ) < 9 / 20 then (p : ℝ) else 0 := by
    intro p
    rw [← expect_const (𝒯.belief 0 x) (if (p : ℝ) < 9 / 20 then (p : ℝ) else 0)]
    exact expect_congr fun η hη => by rw [hg, hx' η hη]
  have hlow : V x lowPrice = 2 / 5 := by
    rw [hVx, show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
  have hhigh : V x highPrice = 0 := by
    rw [hVx, show (highPrice : ℝ) = 1 / 2 from rfl]; norm_num
  have hfx : f x = lowPrice := by
    simp only [f, hlow, hhigh]; norm_num
  -- interim welfare in the two mechanisms
  have w0 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 0 = V (τ 0) highPrice := by
    intro τ
    refine congrArg _ (funext fun η => ?_)
    change expect (fixedPriceMechanism.outcomeAt _ _) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, seller_utility, combine_seller]
    rfl
  have w1 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 1 = expect (𝒯.belief 1 (τ 1))
        fun _ => if 1 / 2 < valueAt 𝒯 (τ 1) then valueAt 𝒯 (τ 1) - 1 / 2 else 0 := by
    intro τ
    refine congrArg _ (funext fun η => ?_)
    change expect (fixedPriceMechanism.outcomeAt _ _) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, buyer_utility, TypeSpace.payoffTypes_apply,
      combine_same]
    rfl
  have v0 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ 0 = V (τ 0) (f (τ 0)) := by
    intro τ
    rw [interimParetoWelfare_directOf]
    exact seller_interim f g (τ 0) (f (τ 0))
  have v1 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ 1 = expect (𝒯.belief 1 (τ 1)) fun η =>
        if (f (η ⟨0, by decide⟩) : ℝ) < valueAt 𝒯 (τ 1)
          then valueAt 𝒯 (τ 1) - f (η ⟨0, by decide⟩) else 0 := by
    intro τ
    rw [interimParetoWelfare_directOf]
    exact buyer_interim f g (τ 1) (g (τ 1))
  have hle : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ ≤
        interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
          (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ := by
    intro τ i
    fin_cases i
    · exact (w0 τ).trans_le ((hf _ _).trans_eq (v0 τ).symm)
    · refine (w1 τ).trans_le (le_of_le_of_eq (expect_mono fun η _ => ?_) (v1 τ).symm)
      have h1 : (f (η ⟨0, by decide⟩) : ℝ) ≤ 1 / 2 := by
        rcases price_cases (f (η ⟨0, by decide⟩)) with h | h <;> rw [h]
        · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
        · exact le_rfl
      split_ifs <;> linarith
  refine ⟨f, g, hg, ⟨x, hfx⟩, heq, hle, ?_⟩
  let τ : (i : Fin 2) → T i := combine 0 x fun j => (𝒯.nonempty j).some
  have hτ : τ 0 = x := combine_same _ _ _
  refine ⟨τ, Pi.lt_def.2 ⟨hle τ, 0, ?_⟩⟩
  rw [w0, v0, hτ, hfx, hlow, hhigh]
  norm_num

/-- **Problem 10.13 (b)** (Börgers, p. 203): why "ex post" must be "interim" for the equilibrium
which the problem has in mind. Let the value `1` of the buyer occur. If some type `x` of the seller
chooses the price `2/5` with positive probability, then the strategies `σ` do not ex post Pareto
dominate the truthful equilibrium of the fixed price mechanism: if the buyer has the value `1`, the
seller gets less than `1/2`. This holds for all strategies `σ`, equilibrium or not. -/
theorem problem_10_b_never_expost (h1 : ∃ y, valueAt 𝒯 y = 1)
    (σ : StrategyProfile T fun i => tradeStrategies i) {x : T 0}
    (hx : lowPrice ∈ (σ 0 x).weights.support) :
    ¬ RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism σ
      fixedPriceMechanism (truthfulReduced 𝒯) := by
  intro h
  obtain ⟨y, hy⟩ := h1
  let τ : (i : Fin 2) → T i := fun i => match i with
    | 0 => x
    | 1 => y
  have h2 := h.1 τ 0
  have h3 : exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 0 = 1 / 2 := by
    change expect (fixedPriceMechanism.outcomeAt _ τ) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, seller_utility]
    change (if (1 / 2 : ℝ) < valueAt 𝒯 y then (1 / 2 : ℝ) else 0) = _
    rw [hy]; norm_num
  have h4 : exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism σ) τ 0 ≤ expect (σ 0 x) fun p => (p : ℝ) := by
    change expect (priceChoiceMechanism.mixedOutcome (σ.at τ)) _ ≤ _
    rw [← combine_self 0 (σ.at τ), Mechanism.mixedOutcome, expect_bind,
      expect_independent_combine]
    refine expect_mono fun p _ => ?_
    refine (expect_mono (g := fun _ => (p : ℝ)) fun η _ => ?_).trans_eq (expect_const _ _)
    simp only [priceChoiceMechanism, expect_dirac, seller_utility, combine_same]
    have : (0 : ℝ) ≤ p := by
      rcases price_cases p with rfl | rfl
      · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
      · rw [show (highPrice : ℝ) = 1 / 2 from rfl]; norm_num
    split_ifs
    exacts [le_rfl, this]
  have h5 : expect (σ 0 x) (fun p => (p : ℝ)) < 1 / 2 := by
    rw [← expect_const (σ 0 x) (1 / 2)]
    refine expect_lt (fun p _ => ?_) hx ?_
    · rcases price_cases p with rfl | rfl
      · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
      · exact le_rfl
    · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
  rw [h3] at h2
  linarith

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A vote that dominates a constant mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem 10.13 (c) (p. 203), in the
setting of Problem 9.6 (c) (p. 163): two alternatives `a` and `b`, two agents with types
`(θₐ, θ_b) ∈ [0, 1]²`. The utility from `a` is the sum of the types `θₐ` of both agents, and the
utility of agent `i` from `b` is his own type `θ_b`. There is no money.

* `unanimityVote`: both agents vote; `b` is chosen if both vote for `b`, and `a` otherwise.
* `problem_10_c_weak`: on every type space every type has in every Bayesian equilibrium of the vote
  at least the interim utility from the constant mechanism which chooses `a`, since each agent can
  enforce `a`.
* `problem_10_c`: on the space of all finite types the vote has a Bayesian equilibrium which interim
  Pareto dominates the constant mechanism, and does not ex post Pareto dominate it: the answer to
  the question of the problem is no. An agent who votes for `b` because he believes that the other
  agent's `θₐ` is zero may be wrong.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-- The payoff types in Problem 9.6 (c). -/
abbrev SquareTypes : Fin 2 → Type := fun _ => VotingInterdependence.ExPostSquare

/-- The utilities in Problem 9.6 (c); `true` is the alternative `a` and `false` is `b`. The other
agent is `i + 1`. -/
def squareUtility (i : Fin 2) (o : Bool) (θ : (i : Fin 2) → SquareTypes i) : ℝ :=
  VotingInterdependence.expostSquareUtility o (θ i) (θ (i + 1))

theorem squareTypes_nonempty : ∀ i, Nonempty (SquareTypes i) :=
  fun _ => ⟨⟨(0, 0), by norm_num, by norm_num⟩⟩

/-- The mechanism which chooses `a` regardless of the types. -/
noncomputable def constantMechanism : ReducedMechanism SquareTypes Bool :=
  ⟨squareTypes_nonempty, fun _ => dirac true⟩

/-- The vote: the strategy `true` is a vote for `b`. The alternative `b` is chosen if nobody votes
for `a`. -/
noncomputable def unanimityVote : Mechanism (fun _ : Fin 2 => Bool) Bool :=
  ⟨fun _ => ⟨true⟩, fun s => dirac (decide (∃ j, s j = false))⟩

variable {T : Fin 2 → Type*} {𝒯 : TypeSpace SquareTypes T}

/-- An agent who votes for `a` enforces `a`. -/
theorem unanimityVote_veto (i : Fin 2) (m : Others (fun _ : Fin 2 => Lottery Bool) i)
    (f : Bool → ℝ) :
    expect (unanimityVote.mixedOutcome (combine i (dirac false) m)) f = f true := by
  rw [Mechanism.mixedOutcome, expect_bind, expect_independent_combine, expect_dirac,
    ← expect_const (independent m) (f true)]
  refine congrArg _ (funext fun η => ?_)
  have h : ∃ j, combine (T := fun _ : Fin 2 => Bool) i false η j = false :=
    ⟨i, combine_same _ _ _⟩
  simp only [unanimityVote, expect_dirac, h, decide_true]

/-- If the other agent votes for `b`, an agent decides alone. -/
theorem unanimityVote_pivotal (i : Fin 2) (ν : Lottery Bool) (f : Bool → ℝ) :
    expect (unanimityVote.mixedOutcome (combine i ν fun _ => dirac true)) f =
      expect ν fun s => f (!s) := by
  rw [expect_mixedOutcome_combine]
  refine congrArg _ (funext fun s => ?_)
  rw [mixedOutcome_combine_dirac unanimityVote i s fun _ => true]
  have h : (∃ j, combine (T := fun _ : Fin 2 => Bool) i s (fun _ => true) j = false) ↔
      s = false := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; rwa [combine_same] at hj
      · rw [combine_ne _ _ _ hji] at hj; exact absurd hj (by decide)
    · exact fun hs => ⟨i, by rw [combine_same, hs]⟩
  simp only [unanimityVote, expect_dirac, h]
  cases s <;> rfl

theorem fin_two_succ_ne (i : Fin 2) : i + 1 ≠ i := by revert i; decide

/-- Interim utility in the constant mechanism. -/
theorem constant_interim (τ : (i : Fin 2) → T i) (i : Fin 2) :
    interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ i =
      expect (𝒯.belief i (τ i)) fun η =>
        squareUtility i true (𝒯.payoffTypes (combine i (τ i) η)) := by
  refine congrArg _ (funext fun η => ?_)
  change expect (constantMechanism.outcomeAt _ _) _ = _
  rw [show constantMechanism.outcomeAt (truthfulReduced 𝒯) (combine i (τ i) η) = dirac true from
    mixedOutcome_dirac constantMechanism (𝒯.payoffTypes (combine i (τ i) η)), expect_dirac]

/-- **Problem 10.13 (c)** (Börgers, p. 203), first part: on every type space, also on every finite
one, every Bayesian equilibrium of the vote gives every type of every agent at least the expected
utility from the constant mechanism. -/
theorem problem_10_c_weak {σ : StrategyProfile T fun _ => Bool}
    (hσ : IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ) (τ : (i : Fin 2) → T i) :
    interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ ≤
      interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 unanimityVote σ) τ := by
  intro i
  rw [constant_interim, interimParetoWelfare_directOf]
  refine le_of_eq_of_le ?_ (hσ i (τ i) (dirac false))
  refine congrArg _ (funext fun η => ?_)
  rw [unanimityVote_veto]

/-- The type `(0, 1)`: `b` is as good as possible, and there is nothing in favour of `a`. -/
def squareExtreme : VotingInterdependence.ExPostSquare := ⟨(0, 1), by norm_num, by norm_num⟩

/-- The utility of a type who is certain that the other agent has the type `z` and votes for `b`. -/
theorem vote_interim {σ : StrategyProfile T fun _ => Bool} {i : Fin 2} {x : T i}
    {z : (i : Fin 2) → T i} (hz : ∀ i, 𝒯.payoffType i (z i) = squareExtreme)
    (hσ : ∀ i, σ i (z i) = dirac true)
    (hx : ∀ η ∈ (𝒯.belief i x).weights.support, η = others i z) (ν : Lottery Bool) :
    interimUtility squareUtility 𝒯 unanimityVote σ i x ν =
      expect ν fun s => if s = true then (𝒯.payoffType i x).1.2 else (𝒯.payoffType i x).1.1 := by
  rw [interimUtility, ← expect_const (𝒯.belief i x) (expect ν fun s =>
    if s = true then (𝒯.payoffType i x).1.2 else (𝒯.payoffType i x).1.1)]
  refine expect_congr fun η hη => ?_
  have h1 : σ.atOthers i η = fun _ => dirac true := by
    rw [hx η hη]
    exact funext fun j => hσ j
  rw [h1, unanimityVote_pivotal]
  refine congrArg _ (funext fun s => ?_)
  have h2 : 𝒯.payoffTypes (combine i x η) i = 𝒯.payoffType i x := by
    rw [TypeSpace.payoffTypes_apply, combine_same]
  have h3 : 𝒯.payoffTypes (combine i x η) (i + 1) = squareExtreme := by
    rw [TypeSpace.payoffTypes_apply, combine_ne _ _ _ (fin_two_succ_ne i), hx η hη]
    exact hz (i + 1)
  rw [squareUtility, h2, h3]
  cases s <;> simp [VotingInterdependence.expostSquareUtility, squareExtreme]

/-- **Problem 10.13 (c)** (Börgers, p. 203) for every type space in which each type vector lies in a
finite belief-closed subset, every belief of finite support is held with every payoff type, and two
types with the payoff type `(0, 1)` are certain of each other. -/
theorem problem_10_c_general (h𝒯 : 𝒯.IsLocallyFinite) (hc : 𝒯.IsBeliefComplete)
    {z : (i : Fin 2) → T i} (hz : ∀ i, 𝒯.payoffType i (z i) = squareExtreme)
    (hb : ∀ i, ∀ η ∈ (𝒯.belief i (z i)).weights.support, η = others i z) :
    ∃ σ : StrategyProfile T fun _ => Bool, IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ ∧
      RanksAbove (interimParetoWelfare squareUtility) 𝒯 unanimityVote σ constantMechanism
        (truthfulReduced 𝒯) ∧
      ¬ RanksAbove (exPostParetoWelfare squareUtility) 𝒯 unanimityVote σ constantMechanism
        (truthfulReduced 𝒯) := by
  obtain ⟨σ, hD, hopt⟩ := exists_equilibrium_prescribed h𝒯 squareUtility unanimityVote
    (fun i => {z i}) fun _ _ => true
  have hvote : ∀ i, σ i (z i) = dirac true := fun i => hD i (z i) rfl
  have hσ : IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ := by
    intro i x ν
    by_cases hx : x = z i
    · subst hx
      rw [vote_interim hz hvote (hb i), vote_interim hz hvote (hb i), hvote, expect_dirac, hz]
      refine (expect_mono (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans_eq ?_
      · cases s <;> simp [squareExtreme]
      · rw [expect_const]; simp [squareExtreme]
    · exact hopt i x hx ν
  refine ⟨σ, hσ, ⟨problem_10_c_weak hσ, z, Pi.lt_def.2 ⟨problem_10_c_weak hσ z, 0, ?_⟩⟩, ?_⟩
  · rw [constant_interim, interimParetoWelfare_directOf, vote_interim hz hvote (hb 0), hvote,
      expect_dirac, expect_congr (g := fun _ => 0) fun η hη => ?_, expect_const, hz]
    · simp [squareExtreme]
    · rw [hb 0 η hη, combine_self]
      simp [squareUtility, TypeSpace.payoffTypes_apply, hz, squareExtreme,
        VotingInterdependence.expostSquareUtility]
  · -- types who vote for `b` because they are certain that the other agent has the type `z`
    intro h
    have key : ∀ (i : Fin 2) (y : VotingInterdependence.ExPostSquare), y.1.1 < y.1.2 →
        ∃ x : T i, 𝒯.payoffType i x = y ∧ σ i x = dirac true := by
      intro i y hy
      obtain ⟨x, hx, hbx⟩ := hc i y (dirac (others i z))
      refine ⟨x, hx, ?_⟩
      have hb' : ∀ η ∈ (𝒯.belief i x).weights.support, η = others i z := by
        rw [hbx]; exact fun η hη => mem_support_dirac.1 hη
      have h1 := hσ i x (dirac true)
      rw [vote_interim hz hvote hb', vote_interim hz hvote hb', expect_dirac, hx] at h1
      refine eq_dirac_of_support fun s hs => ?_
      by_contra hne
      have h2 := expect_lt (μ := σ i x) (f := fun s => if s = true then y.1.2 else y.1.1)
        (g := fun _ => y.1.2) (fun s _ => by cases s <;> simp [hy.le]) hs (by simp [hne, hy])
      rw [expect_const] at h2
      simp only [↓reduceIte] at h1
      exact absurd h1 (not_le.2 h2)
    obtain ⟨x, hx, hσx⟩ := key 0 ⟨(1 / 2, 9 / 10), by norm_num, by norm_num⟩ (by norm_num)
    obtain ⟨y, hy, hσy⟩ := key 1 ⟨(1 / 2, 1), by norm_num, by norm_num⟩ (by norm_num)
    let τ : (i : Fin 2) → T i := fun i => match i with
      | 0 => x
      | 1 => y
    have hτ : σ.at τ = fun _ => dirac true := by
      funext i
      fin_cases i
      exacts [hσx, hσy]
    have h1 := h.1 τ 0
    have h2 : exPostParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 unanimityVote σ) τ 0 = 9 / 10 := by
      change expect (unanimityVote.mixedOutcome (σ.at τ)) _ = _
      rw [hτ, mixedOutcome_dirac unanimityVote fun _ => true]
      simp only [unanimityVote, expect_dirac]
      change ((𝒯.payoffType 0 x).1.2 : ℝ) = _
      rw [hx]
    have h3 : exPostParetoWelfare squareUtility _ 𝒯
        (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ 0 = 1 := by
      change expect (constantMechanism.outcomeAt _ τ) _ = _
      rw [show constantMechanism.outcomeAt (truthfulReduced 𝒯) τ = dirac true from
        mixedOutcome_dirac constantMechanism (𝒯.payoffTypes τ), expect_dirac]
      change (𝒯.payoffType 0 x).1.1 + (𝒯.payoffType 1 y).1.1 = (1 : ℝ)
      rw [hx, hy]
      norm_num
    rw [h2, h3] at h1
    norm_num at h1

/-- **Problem 10.13 (c)** (Börgers, p. 203). In the setting of Problem 9.6 (c), on the space of all
finite types, the vote in which `b` needs unanimity has a Bayesian equilibrium which interim Pareto
dominates the mechanism that chooses `a` regardless of the types. The answer to the second question
is no: the vote with this equilibrium does not ex post Pareto dominate the constant mechanism. -/
theorem problem_10_c :
    ∃ σ : StrategyProfile (FiniteType SquareTypes) fun _ => Bool,
      IsBayesianEquilibrium squareUtility (finiteTypes squareTypes_nonempty) unanimityVote σ ∧
      RanksAbove (interimParetoWelfare squareUtility) (finiteTypes squareTypes_nonempty)
        unanimityVote σ constantMechanism (truthfulReduced (finiteTypes squareTypes_nonempty)) ∧
      ¬ RanksAbove (exPostParetoWelfare squareUtility) (finiteTypes squareTypes_nonempty)
        unanimityVote σ constantMechanism (truthfulReduced (finiteTypes squareTypes_nonempty)) := by
  refine problem_10_c_general finiteTypes_isLocallyFinite finiteTypes_isBeliefComplete
    (z := fun i => toFiniteType (singletonSpace fun _ => squareExtreme) i 0) (fun i => rfl) ?_
  intro i η hη
  rw [finiteTypes_belief, mem_support_map] at hη
  obtain ⟨ζ, -, rfl⟩ := hη
  exact funext fun j => congrArg _ (Subsingleton.elim _ _)

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Voting revisited: the model, unanimity and random dictatorship

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 195-197, 200).

Alternatives are candidates `C`; utility is not transferable. Values are private and no agent is
indifferent between two candidates: `U i : Θ i → StrictUtility C` is the von Neumann-Morgenstern
utility function of a payoff type. The book has two agents and three candidates. Here the agents
`ι` are any finite set and `C` is any finite set, as the book says is possible (p. 195). The weight
`p` of the random dictatorship becomes a distribution `P` on the agents, for two agents
`bookWeights p`.

* `PositiveUnanimity`, `NegativeUnanimity`: Definition 10.17, with (10.9), (10.10) in
  `equation_10_9`.
* `IsDictatorial`: Definition 10.18.
* `dictatorship`, `dictatorStrategy`: Definition 10.19; `randomDictatorship_equilibrium`.
* `equityOf`: the welfare of a candidate in Definition 10.21.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb
  bestCandidate_unique exists_bestCandidate)

variable {ι : Type*} {Θ T S : ι → Type*} {C : Type*}

/-! ## Preferences -/

/-- The utility functions of the voting model (Börgers, p. 195): agent `i` cares only about the
candidate and his own payoff type. -/
def votingUtility (U : (i : ι) → Θ i → StrictUtility C) : ι → C → ((i : ι) → Θ i) → ℝ :=
  fun i a θ => (U i (θ i)).1 a

/-- The utility function of type `x` of agent `i`. -/
def typeUtility (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    C → ℝ := (U i (𝒯.payoffType i x)).1

theorem typeUtility_injective (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : Function.Injective (typeUtility U 𝒯 i x) := (U i (𝒯.payoffType i x)).2

/-- The most preferred candidate. -/
noncomputable def bestOf [Finite C] [Nonempty C] (u : C → ℝ) : C :=
  (exists_bestCandidate u).choose

theorem bestOf_spec [Finite C] [Nonempty C] (u : C → ℝ) (x : C) : u x ≤ u (bestOf u) :=
  (exists_bestCandidate u).choose_spec x

theorem eq_bestOf [Finite C] [Nonempty C] {u : C → ℝ} (hu : Function.Injective u) {x : C}
    (hx : IsBestCandidate u x) : x = bestOf u := bestCandidate_unique hu hx (bestOf_spec u)

/-- The least preferred candidate. -/
noncomputable def worstOf [Finite C] [Nonempty C] (u : C → ℝ) : C := bestOf fun x => -u x

theorem worstOf_spec [Finite C] [Nonempty C] (u : C → ℝ) (x : C) : u (worstOf u) ≤ u x :=
  neg_le_neg_iff.1 (bestOf_spec (fun x => -u x) x)

theorem eq_worstOf [Finite C] [Nonempty C] {u : C → ℝ} (hu : Function.Injective u) {x : C}
    (hx : IsWorstCandidate u x) : x = worstOf u :=
  hu (le_antisymm (hx _) (worstOf_spec u x))

/-- With two candidates the best one is not the worst one. -/
theorem worst_ne_best [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) {x y : C}
    (hx : IsWorstCandidate u x) (hy : IsBestCandidate u y) : x ≠ y := by
  rintro rfl
  obtain ⟨z, hz⟩ := exists_ne x
  exact hz (hu (le_antisymm (hy z) (hx z)))

theorem worstOf_ne_bestOf [Finite C] [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) :
    worstOf u ≠ bestOf u := worst_ne_best hu (worstOf_spec u) (bestOf_spec u)

/-! ## Ex post equity of a candidate -/

open Classical in
/-- The welfare of a candidate in **Definition 10.21** (Börgers, p. 200), if the utility functions
are `v i`: one if all agents like him best, zero if some agent likes him least, else one half. -/
noncomputable def equityOf (v : ι → C → ℝ) (x : C) : ℝ :=
  if ∀ i, IsBestCandidate (v i) x then 1
  else if ∃ i, IsWorstCandidate (v i) x then 0 else 1 / 2

theorem equityOf_eq_one {v : ι → C → ℝ} {x : C} (h : ∀ i, IsBestCandidate (v i) x) :
    equityOf v x = 1 := by
  simp only [equityOf, h, implies_true, ↓reduceIte]

theorem equityOf_eq_zero [Nontrivial C] {v : ι → C → ℝ} (hv : ∀ i, Function.Injective (v i))
    {x : C} {i : ι} (h : IsWorstCandidate (v i) x) : equityOf v x = 0 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => worst_ne_best (hv i) h (h' i) rfl
  have h2 : ∃ i, IsWorstCandidate (v i) x := ⟨i, h⟩
  simp only [equityOf, h1, h2, ↓reduceIte]

theorem equityOf_eq_half {v : ι → C → ℝ} {x : C} {i : ι} (h : ¬ IsBestCandidate (v i) x)
    (h' : ∀ i, ¬ IsWorstCandidate (v i) x) : equityOf v x = 1 / 2 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => h (h' i)
  have h2 : ¬ ∃ i, IsWorstCandidate (v i) x := fun ⟨i, hi⟩ => h' i hi
  simp only [equityOf, h1, h2, ↓reduceIte]

/-- A candidate who is not liked best by all has at most the welfare one half. -/
theorem equityOf_le_half {v : ι → C → ℝ} {x : C} {i : ι} (h : ¬ IsBestCandidate (v i) x) :
    equityOf v x ≤ 1 / 2 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => h (h' i)
  simp only [equityOf, h1, ↓reduceIte]
  split_ifs <;> norm_num

/-- A candidate whom nobody likes least has at least the welfare one half. -/
theorem half_le_equityOf {v : ι → C → ℝ} {x : C} (h : ∀ i, ¬ IsWorstCandidate (v i) x) :
    1 / 2 ≤ equityOf v x := by
  have h2 : ¬ ∃ i, IsWorstCandidate (v i) x := fun ⟨i, hi⟩ => h i hi
  simp only [equityOf, h2, ↓reduceIte]
  split_ifs <;> norm_num

/-! ## Expected utility in the voting model -/

variable [Fintype ι] [DecidableEq ι] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S}

omit [Fintype ι] in
theorem votingUtility_combine (i : ι) (x : T i) (η : Others T i) (a : C) :
    votingUtility U i a (𝒯.payoffTypes (combine i x η)) = typeUtility U 𝒯 i x a := by
  simp [votingUtility, typeUtility]

/-- Expected utility from a pure strategy: the expected value over the types of the others and
over their mixed strategies. -/
theorem interimUtility_voting (i : ι) (x : T i) (s : S i) :
    interimUtility (votingUtility U) 𝒯 M σ i x (dirac s) = expect (𝒯.belief i x) fun η =>
      expect (independent (σ.atOthers i η)) fun t =>
        expect (M.outcome (combine i s t)) (typeUtility U 𝒯 i x) := by
  unfold interimUtility
  refine congrArg _ (funext fun η => ?_)
  rw [funext (votingUtility_combine (U := U) (𝒯 := 𝒯) i x η), Mechanism.mixedOutcome, expect_bind,
    expect_independent_combine, expect_dirac]

/-- Expected utility of a type which follows the strategy `σ`. -/
theorem interimUtility_voting_self (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) = expect (𝒯.belief i x) fun η =>
      expect (M.outcomeAt σ (combine i x η)) (typeUtility U 𝒯 i x) := by
  simp only [interimUtility, votingUtility_combine, Mechanism.outcomeAt,
    StrategyProfile.at_combine]

/-- The outcome if all agents play pure strategies. -/
theorem outcomeAt_of_dirac {τ : (i : ι) → T i} {s : (i : ι) → S i}
    (h : ∀ i, σ i (τ i) = dirac (s i)) : M.outcomeAt σ τ = M.outcome s := by
  have h1 : σ.at τ = fun i => dirac (s i) := funext h
  unfold Mechanism.outcomeAt
  rw [h1]
  exact mixedOutcome_dirac M s

/-- The expected value of a function of the outcome is the expected value over the strategies. -/
theorem expect_outcomeAt (τ : (i : ι) → T i) (f : C → ℝ) :
    expect (M.outcomeAt σ τ) f = expect (independent (σ.at τ)) fun s => expect (M.outcome s) f :=
  expect_bind _ _ _

/-! ## Unanimity and random dictatorship -/

/-- **Definition 10.17 (i)** (Börgers, p. 196). Positive unanimity: a candidate whom all agents
prefer most is chosen with probability one. -/
def PositiveUnanimity (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∀ (τ : (i : ι) → T i) (x : C), (∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) →
    (M.outcomeAt σ τ).weights x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196). Negative unanimity: a candidate whom all agents
prefer least is chosen with probability zero. -/
def NegativeUnanimity (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∀ (τ : (i : ι) → T i) (x : C), (∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) x) →
    (M.outcomeAt σ τ).weights x = 0

/-- The left side of **(10.9)**, **(10.10)** and **(10.11)** (Börgers, p. 196): in
a finite mechanism the probability of candidate `x` is the sum over the strategy vectors `s` of the
probability of `s` times the probability `g(s)[x]`. -/
theorem equation_10_9 [∀ i, Fintype (S i)] (τ : (i : ι) → T i) (x : C) :
    (M.outcomeAt σ τ).weights x =
      ∑ s : (i : ι) → S i, (∏ i, (σ i (τ i)).weights (s i)) * (M.outcome s).weights x := by
  classical
  rw [← expect_single, expect_outcomeAt, expect_eq_sum]
  simp only [expect_single, independent_weights]
  rfl

/-- **Definition 10.18** (Börgers, p. 196), for any number of agents. A mechanism and a strategy
vector are a random dictatorship if there are fixed weights `P` such that at all type vectors each
candidate has the total weight of the agents who like him best. -/
def IsDictatorial (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∃ P : Lottery ι, ∀ (τ : (i : ι) → T i) (x : C),
    (M.outcomeAt σ τ).weights x = dictatorshipProb P.weights (fun i => typeUtility U 𝒯 i (τ i)) x

/-- The weights `p` and `1 - p` of the two agents in the book. -/
noncomputable def bookWeights (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Lottery (Fin 2) :=
  lotteryOf ![p, 1 - p] (fun i => by fin_cases i <;> simp [h0, h1]) (by simp)

theorem expect_bookWeights {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Fin 2 → ℝ) :
    expect (bookWeights p h0 h1) f = p * f 0 + (1 - p) * f 1 := by
  simp [bookWeights, expect_lotteryOf]

/-- Two agents: **(10.11)** with one number `p` (Börgers, p. 196). -/
theorem isDictatorial_two_iff {Θ T S : Fin 2 → Type*} {U : (i : Fin 2) → Θ i → StrictUtility C}
    {𝒯 : TypeSpace Θ T} {M : Mechanism S C} {σ : StrategyProfile T S} :
    IsDictatorial U 𝒯 M σ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : (i : Fin 2) → T i) (x : C),
      (M.outcomeAt σ τ).weights x =
        dictatorshipProb ![p, 1 - p] (fun i => typeUtility U 𝒯 i (τ i)) x := by
  constructor
  · rintro ⟨P, hP⟩
    have h1 : P.weights 0 + P.weights 1 = 1 := by
      have := expect_eq_sum P fun _ => 1
      rw [expect_const, Fin.sum_univ_two] at this
      linarith
    have h0 : ⇑P.weights = ![P.weights 0, 1 - P.weights 0] := by
      funext i
      fin_cases i
      · rfl
      · exact eq_sub_of_add_eq' h1
    have h2 := Convexity.StdSimplex.weights_nonneg (w := P) 1
    exact ⟨P.weights 0, Convexity.StdSimplex.weights_nonneg _, by linarith,
      fun τ x => by rw [hP τ x, ← h0]⟩
  · rintro ⟨p, h0, h1, h⟩
    exact ⟨bookWeights p h0 h1, h⟩

/-! ## The random dictatorship mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.19 (i), (ii)** (Börgers, p. 197). Strategies are candidates, and the candidate
named by agent `i` is chosen with probability `P i`. -/
noncomputable def dictatorship [Nonempty C] (P : Lottery ι) : Mechanism (fun _ : ι => C) C where
  nonempty _ := inferInstance
  outcome s := P.map s

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.19 (iii)** (Börgers, p. 197): every type names the candidate whom he likes
best. -/
noncomputable def dictatorStrategy [Finite C] [Nonempty C] (U : (i : ι) → Θ i → StrictUtility C)
    (𝒯 : TypeSpace Θ T) : StrategyProfile T fun _ => C :=
  fun i x => dirac (bestOf (typeUtility U 𝒯 i x))

omit [DecidableEq ι] in
/-- The formula in **Definition 10.19 (ii)**: candidate `x` has the total weight of the agents who
name `x`. -/
theorem definition_10_19_weights [DecidableEq C] [Nonempty C] (P : Lottery ι) (s : ι → C) (x : C) :
    ((dictatorship P).outcome s).weights x = ∑ i, if s i = x then P.weights i else 0 := by
  rw [← expect_single]
  change expect (P.map s) _ = _
  rw [expect_map, expect_eq_sum]
  simp

variable [Finite C] [Nonempty C] {P : Lottery ι}

/-- The outcome of random dictatorship: the best candidate of agent `i` with probability `P i`. -/
theorem dictatorship_outcomeAt (P : Lottery ι) (τ : (i : ι) → T i) :
    (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ =
      P.map fun i => bestOf (typeUtility U 𝒯 i (τ i)) :=
  outcomeAt_of_dirac fun _ => rfl

/-- The expected value of a function of the outcome of random dictatorship. -/
theorem expect_dictatorship (P : Lottery ι) (τ : (i : ι) → T i) (f : C → ℝ) :
    expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ) f =
      expect P fun i => f (bestOf (typeUtility U 𝒯 i (τ i))) := by
  rw [dictatorship_outcomeAt, expect_map]

theorem dictatorship_weights (P : Lottery ι) (τ : (i : ι) → T i) (x : C) :
    ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights x =
      dictatorshipProb P.weights (fun i => typeUtility U 𝒯 i (τ i)) x := by
  classical
  rw [← expect_single, expect_dictatorship, expect_eq_sum, dictatorshipProb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : bestOf (typeUtility U 𝒯 i (τ i)) = x ↔
      IsBestCandidate (typeUtility U 𝒯 i (τ i)) x :=
    ⟨fun h => h ▸ bestOf_spec _, fun h => (eq_bestOf (typeUtility_injective U 𝒯 i (τ i)) h).symm⟩
  simp only [h, mul_ite, mul_one, mul_zero]

/-- **Definition 10.19** (Börgers, p. 197): mechanism and strategies are a random dictatorship in
the sense of Definition 10.18. -/
theorem randomDictatorship_isDictatorial (P : Lottery ι) :
    IsDictatorial U 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) :=
  ⟨P, dictatorship_weights P⟩

/-- **Definition 10.19** (Börgers, p. 197): to name the best candidate is a Bayesian equilibrium, on
every type space; it is optimal also ex post. -/
theorem randomDictatorship_equilibrium (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (P : Lottery ι) : IsBayesianEquilibrium (votingUtility U) 𝒯 (dictatorship P)
      (dictatorStrategy U 𝒯) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i x s
  rw [dictatorStrategy, interimUtility_voting, interimUtility_voting]
  refine expect_mono fun η _ => expect_mono fun t _ => ?_
  change expect (P.map _) _ ≤ expect (P.map _) _
  rw [expect_map, expect_map]
  refine expect_mono fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [combine_same, combine_same]
    exact bestOf_spec _ s
  · rw [combine_ne _ _ _ hj, combine_ne _ _ _ hj]

omit [Fintype ι] [DecidableEq ι] in
/-- The equilibrium of random dictatorship is belief-independent (Definition 10.12). -/
theorem randomDictatorship_beliefIndependent :
    IsBeliefIndependent 𝒯 (dictatorStrategy U 𝒯) := by
  intro i x y h
  simp only [dictatorStrategy, typeUtility, h]

omit [Fintype ι] [DecidableEq ι] in
/-- In every equilibrium of the form of Definition 10.19 (iii) the strategies are
`dictatorStrategy`: a strategy which puts probability one on the best candidates is unique. -/
theorem dictatorStrategy_unique {σ : StrategyProfile T fun _ => C}
    (h : ∀ i x, prob (σ i x) {c | IsBestCandidate (typeUtility U 𝒯 i x) c} = 1) :
    σ = dictatorStrategy U 𝒯 := by
  funext i x
  exact eq_dirac_of_support fun c hc =>
    eq_bestOf (typeUtility_injective U 𝒯 i x) (prob_eq_one_iff.1 (h i x) c hc)

omit [Nonempty C] [Finite C] in
/-- Any two mechanisms with strategies which are random dictatorships with the same weights lead to
the same lotteries over candidates (Börgers, p. 197: it is enough to consider Definition 10.19). -/
theorem outcomeAt_eq_of_dictatorial {S' : ι → Type*} {M' : Mechanism S' C}
    {σ' : StrategyProfile T S'} {w : ι → ℝ}
    (h : ∀ τ x, (M.outcomeAt σ τ).weights x =
      dictatorshipProb w (fun i => typeUtility U 𝒯 i (τ i)) x)
    (h' : ∀ τ x, (M'.outcomeAt σ' τ).weights x =
      dictatorshipProb w (fun i => typeUtility U 𝒯 i (τ i)) x) (τ : (i : ι) → T i) :
    M.outcomeAt σ τ = M'.outcomeAt σ' τ :=
  Convexity.StdSimplex.ext (Finsupp.ext fun x => (h τ x).trans (h' τ x).symm)

/-- Every random dictatorship in the sense of Definition 10.18 has the outcomes of the mechanism of
Definition 10.19 with some weights `P` (Börgers, p. 197). -/
theorem claim_10_11_without_loss (h : IsDictatorial U 𝒯 M σ) :
    ∃ P : Lottery ι, ∀ τ, M.outcomeAt σ τ =
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, outcomeAt_eq_of_dictatorial hP (dictatorship_weights P)⟩

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Voting revisited: welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 197, 200): the
three welfare functions of the section, in the ranking `RanksAbove` of Definition 10.16.

* Interim and ex post Pareto welfare (Definition 10.15) in the voting model:
  `ranksAbove_interim_iff`, `ranksAbove_expost_iff`.
* `equityWelfare`: ex post equity (Definition 10.21); `ranksAbove_equity_iff`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {S S' : ι → Type*} {C : Type*}

/-- **Definition 10.21** (Börgers, p. 200): ex post equity. The welfare of a candidate is
`equityOf`, the welfare of a lottery over candidates is the expected value. -/
noncomputable def equityWelfare (U : (i : ι) → Θ i → StrictUtility C) :
    WelfareFunction.{w} Θ C Unit :=
  fun _ 𝒯 G τ _ => expect (G.outcome τ) (equityOf fun i => typeUtility U 𝒯 i (τ i))

variable [Fintype ι] [DecidableEq ι] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S} {M' : Mechanism S' C} {σ' : StrategyProfile T S'}

/-- Ex post Pareto welfare in the voting model. -/
theorem exPostParetoWelfare_voting (τ : (i : ι) → T i) (i : ι) :
    exPostParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M σ) τ i =
      expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) := rfl

/-- The ranking by ex post Pareto welfare in the voting model. -/
theorem ranksAbove_expost_iff :
    RanksAbove (exPostParetoWelfare (votingUtility U)) 𝒯 M' σ' M σ ↔
      (∀ τ i, expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) ≤
        expect (M'.outcomeAt σ' τ) (typeUtility U 𝒯 i (τ i))) ∧
      ∃ τ i, expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) <
        expect (M'.outcomeAt σ' τ) (typeUtility U 𝒯 i (τ i)) := by
  unfold RanksAbove Dominates
  refine and_congr_right fun h => exists_congr fun τ => ?_
  rw [Pi.lt_def]
  exact and_iff_right (h τ)

/-- The ranking by interim Pareto welfare in the voting model: no type of any agent loses, and some
type gains. -/
theorem ranksAbove_interim_iff :
    RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M' σ' M σ ↔
      (∀ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) ≤
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x)) ∧
      ∃ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) <
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x) := by
  have key : ∀ i x, ∃ τ : (i : ι) → T i, τ i = x := fun i x =>
    ⟨Function.update (fun j => (𝒯.nonempty j).some) i x, Function.update_self _ _ _⟩
  have h1 : (∀ τ, interimParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M σ) τ ≤
      interimParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M' σ') τ) ↔
      ∀ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) ≤
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x) := by
    constructor
    · intro h i x
      obtain ⟨τ, rfl⟩ := key i x
      have := h τ i
      rwa [interimParetoWelfare_directOf, interimParetoWelfare_directOf] at this
    · intro h τ i
      rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf]
      exact h i (τ i)
  unfold RanksAbove Dominates
  rw [h1]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨i, hi⟩ := (Pi.lt_def.1 hτ).2
    rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf] at hi
    exact ⟨i, τ i, hi⟩
  · rintro ⟨i, x, hx⟩
    obtain ⟨τ, rfl⟩ := key i x
    refine ⟨τ, Pi.lt_def.2 ⟨h1.2 h τ, i, ?_⟩⟩
    rwa [interimParetoWelfare_directOf, interimParetoWelfare_directOf]

/-- The ranking by ex post equity. -/
theorem ranksAbove_equity_iff :
    RanksAbove (equityWelfare U) 𝒯 M' σ' M σ ↔
      (∀ τ, expect (M.outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) ≤
        expect (M'.outcomeAt σ' τ) (equityOf fun i => typeUtility U 𝒯 i (τ i))) ∧
      ∃ τ, expect (M.outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) <
        expect (M'.outcomeAt σ' τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) := by
  unfold RanksAbove Dominates
  refine and_congr (forall_congr' fun τ => ⟨fun h => h (), fun h _ => h⟩)
    (exists_congr fun τ => ?_)
  rw [Pi.lt_def]
  exact ⟨fun h => h.2.elim fun _ h => h, fun h => ⟨fun _ => h.le, (), h⟩⟩

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random dictatorship with compromise: the mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 197-198), for any
finite sets of agents and candidates.

* `compromise P`: the mechanism of Definition 10.20. Every agent `i` names a nonempty set `Cᵢ` of
  acceptable candidates and a complete strict ranking `Rᵢ`. A dictator, drawn with the
  probabilities `P`, chooses the highest candidate of his ranking among the unanimously acceptable
  ones, or among all candidates if there is none.
* `IsTruthful`: the truthful strategies of p. 198.
* `claim_10_11_add_best`, `claim_10_11_true_ranking`: the two facts on weakly dominated strategies
  (p. 198). `claim_10_11_drop_worst`: also to list the worst candidate is weakly dominated, so some
  truthful strategies are weakly dominated, as the book remarks.
* `improve_le`: every strategy is weakly dominated by a truthful one which does not list the worst
  candidate.
-/

namespace Borgers.RobustDesign

open RobertsHylland (IsBestCandidate IsWorstCandidate)

/-! ## Rankings -/

/-- The set `ℛ` of the complete strict rankings of `C` (Börgers, p. 197). `R.1 x y` means that `x`
is ranked at least as high as `y`. -/
abbrev StrictRanking (C : Type*) := {R : C → C → Prop // (∀ x y, R x y ∨ R y x) ∧
  (∀ x y, R x y → R y x → x = y) ∧ ∀ x y z, R x y → R y z → R x z}

variable {ι C : Type*}

/-- The ranking of an agent with the utility function `u`. -/
def rankingOf (u : C → ℝ) (hu : Function.Injective u) : StrictRanking C :=
  ⟨fun x y => u y ≤ u x, fun x y => le_total (u y) (u x), fun _ _ h h' => hu (le_antisymm h' h),
    fun _ _ _ h h' => h'.trans h⟩

theorem StrictRanking.exists_top (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, R.1 x y := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun y hy => by
      rw [Finset.mem_singleton.1 hy]; exact (R.2.1 a a).elim id id⟩
  | cons a F ha hF ih =>
    obtain ⟨x, hx, h⟩ := ih
    rcases R.2.1 a x with h1 | h1
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact (R.2.1 y y).elim id id
      · exact R.2.2.2 _ _ _ h1 (h y hy)
    · refine ⟨x, by simp [hx], fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h y hy

/-- The highest candidate of the ranking `R` in the set `F`. -/
noncomputable def rankTop (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) : C :=
  (R.exists_top hF).choose

theorem rankTop_mem (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) : rankTop R hF ∈ F :=
  (R.exists_top hF).choose_spec.1

theorem rankTop_spec (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) {y : C}
    (hy : y ∈ F) : R.1 (rankTop R hF) y := (R.exists_top hF).choose_spec.2 y hy

theorem rankTop_eq {R : StrictRanking C} {F : Finset C} (hF : F.Nonempty) {x : C} (hx : x ∈ F)
    (h : ∀ y ∈ F, R.1 x y) : rankTop R hF = x :=
  R.2.2.1 _ _ (rankTop_spec R hF hx) (h _ (rankTop_mem R hF))

/-! ## The mechanism -/

/-- The strategy set `𝒞 × ℛ` of **Definition 10.20 (i)** (Börgers, p. 197): a nonempty set of
candidates and a ranking. -/
abbrev CompromiseStrategy (C : Type*) := {D : Finset C // D.Nonempty} × StrictRanking C

/-- The strategy sets are finite. -/
theorem compromiseStrategy_finite [Finite C] : Finite (CompromiseStrategy C) := by
  have h1 : Finite (Finset C) := Finite.of_injective (fun D : Finset C => (D : Set C))
    Finset.coe_injective
  have h2 : Finite (StrictRanking C) := Subtype.finite
  have h3 : Finite {D : Finset C // D.Nonempty} := Subtype.finite
  exact Finite.instProd

variable [Fintype C]

open Classical in
/-- The set `⋂ᵢ Cᵢ` of the candidates who are acceptable to all agents. -/
noncomputable def agreed (s : ι → CompromiseStrategy C) : Finset C :=
  Finset.univ.filter fun x => ∀ i, x ∈ (s i).1.1

theorem mem_agreed {s : ι → CompromiseStrategy C} {x : C} :
    x ∈ agreed s ↔ ∀ i, x ∈ (s i).1.1 := by
  simp [agreed]

open Classical in
/-- The set from which the dictator chooses. -/
noncomputable def choiceSet (s : ι → CompromiseStrategy C) : Finset C :=
  if (agreed s).Nonempty then agreed s else Finset.univ

theorem choiceSet_of_nonempty {s : ι → CompromiseStrategy C} (h : (agreed s).Nonempty) :
    choiceSet s = agreed s := by
  simp only [choiceSet, h, ↓reduceIte]

theorem choiceSet_of_empty {s : ι → CompromiseStrategy C} (h : ¬ (agreed s).Nonempty) :
    choiceSet s = Finset.univ := by
  simp only [choiceSet, h, ↓reduceIte]

theorem choiceSet_congr {s s' : ι → CompromiseStrategy C} (h : agreed s = agreed s') :
    choiceSet s = choiceSet s' := by
  simp only [choiceSet, h]

variable [Nonempty C]

theorem choiceSet_nonempty (s : ι → CompromiseStrategy C) : (choiceSet s).Nonempty := by
  by_cases h : (agreed s).Nonempty
  · rwa [choiceSet_of_nonempty h]
  · rw [choiceSet_of_empty h]
    exact Finset.univ_nonempty

/-- The candidate whom agent `i` chooses if he is the dictator. -/
noncomputable def pick (s : ι → CompromiseStrategy C) (i : ι) : C :=
  rankTop (s i).2 (choiceSet_nonempty s)

/-- **Definition 10.20** (Börgers, p. 197): random dictatorship with compromise, with the weights
`P`. -/
noncomputable def compromise (P : Lottery ι) : Mechanism (fun _ : ι => CompromiseStrategy C) C where
  nonempty _ := ⟨⟨Finset.univ, Finset.univ_nonempty⟩,
    ⟨fun x y => (Fintype.equivFin C) x ≤ (Fintype.equivFin C) y, fun _ _ => le_total _ _,
      fun _ _ h h' => (Fintype.equivFin C).injective (le_antisymm h h'), fun _ _ _ => le_trans⟩⟩
  outcome s := P.map (pick s)

theorem pick_eq {s : ι → CompromiseStrategy C} {i : ι} {x : C} (hx : x ∈ choiceSet s)
    (h : ∀ y ∈ choiceSet s, (s i).2.1 x y) : pick s i = x := rankTop_eq _ hx h

theorem pick_eq_iff {s : ι → CompromiseStrategy C} {i : ι} {x : C} :
    pick s i = x ↔ x ∈ choiceSet s ∧ ∀ y ∈ choiceSet s, (s i).2.1 x y :=
  ⟨fun h => h ▸ ⟨rankTop_mem _ _, fun _ hy => rankTop_spec _ _ hy⟩, fun h => pick_eq h.1 h.2⟩

theorem pick_mem (s : ι → CompromiseStrategy C) (i : ι) : pick s i ∈ choiceSet s :=
  rankTop_mem _ _

theorem pick_mem_agreed {s : ι → CompromiseStrategy C} (h : (agreed s).Nonempty) (i : ι) :
    pick s i ∈ agreed s := by
  have := pick_mem s i
  rwa [choiceSet_of_nonempty h] at this

theorem pick_spec (s : ι → CompromiseStrategy C) (i : ι) {y : C} (hy : y ∈ choiceSet s) :
    (s i).2.1 (pick s i) y := rankTop_spec _ _ hy

theorem pick_congr {s s' : ι → CompromiseStrategy C} {i : ι} (h : agreed s = agreed s')
    (hi : (s i).2 = (s' i).2) : pick s i = pick s' i := by
  rw [pick_eq_iff, choiceSet_congr h, hi]
  exact ⟨pick_mem _ _, fun _ => pick_spec _ _⟩

/-- **Definition 10.20 (ii)** (Börgers, p. 197): without an acceptable candidate, `x` has the total
weight of the agents who rank `x` highest among all candidates. -/
theorem definition_10_20_fallback [Fintype ι] (P : Lottery ι) {s : ι → CompromiseStrategy C}
    (h : agreed s = ∅) (x : C) [DecidablePred fun i => ∀ y, (s i).2.1 x y] :
    ((compromise P).outcome s).weights x =
      ∑ i, if ∀ y, (s i).2.1 x y then P.weights i else 0 := by
  classical
  have h1 : choiceSet s = Finset.univ := choiceSet_of_empty (by simp [h])
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map, expect_eq_sum]
  simp only [pick_eq_iff, h1, Finset.mem_univ, true_and, forall_const, mul_ite, mul_one, mul_zero]

/-- **Definition 10.20 (iii)** (Börgers, p. 197): if there are acceptable candidates, one of them,
`x`, has the total weight of the agents who rank him highest among the acceptable candidates. -/
theorem definition_10_20_compromise [Fintype ι] (P : Lottery ι) {s : ι → CompromiseStrategy C}
    {x : C} (hx : x ∈ agreed s) [DecidablePred fun i => ∀ y ∈ agreed s, (s i).2.1 x y] :
    ((compromise P).outcome s).weights x =
      ∑ i, if ∀ y ∈ agreed s, (s i).2.1 x y then P.weights i else 0 := by
  classical
  have h1 : choiceSet s = agreed s := choiceSet_of_nonempty ⟨x, hx⟩
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map, expect_eq_sum]
  simp only [pick_eq_iff, h1, hx, true_and, mul_ite, mul_one, mul_zero]

/-- **Definition 10.20 (iii)** (Börgers, p. 197): if there are acceptable candidates, all others
have the probability zero. -/
theorem definition_10_20_outside (P : Lottery ι) {s : ι → CompromiseStrategy C}
    (h : (agreed s).Nonempty) {x : C} (hx : x ∉ agreed s) :
    ((compromise P).outcome s).weights x = 0 := by
  classical
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map]
  refine (expect_congr fun i _ => ?_).trans (expect_const P 0)
  have h1 : pick s i ≠ x := fun h' => hx (h' ▸ pick_mem_agreed h i)
  simp only [h1, ↓reduceIte]

theorem expect_compromise (P : Lottery ι) (s : ι → CompromiseStrategy C) (f : C → ℝ) :
    expect ((compromise P).outcome s) f = expect P fun i => f (pick s i) := expect_map _ _ _

/-! ## Comparison of strategies -/

variable {u : C → ℝ} (hu : Function.Injective u)

/-- To add the best candidate to the own acceptable candidates improves the choice of every possible
dictator. -/
theorem pick_add_best [DecidableEq C] {s s' : ι → CompromiseStrategy C} {i : ι} {a : C}
    (ha : IsBestCandidate u a) (hi : (s' i).1.1 = insert a (s i).1.1) (hR : (s' i).2 = (s i).2)
    (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) : u (pick s j) ≤ u (pick s' j) := by
  have hR' : ∀ j, (s' j).2 = (s j).2 := fun j => by
    by_cases h : j = i
    · rw [h, hR]
    · rw [hj j h]
  by_cases hall : ∀ j, j ≠ i → a ∈ (s j).1.1
  · have h1 : agreed s' = insert a (agreed s) := by
      ext x
      rw [Finset.mem_insert, mem_agreed, mem_agreed]
      constructor
      · intro h
        by_cases hx : x = a
        · exact Or.inl hx
        · refine Or.inr fun j => ?_
          by_cases h' : j = i
          · subst h'
            have := h j
            rw [hi, Finset.mem_insert] at this
            exact this.resolve_left hx
          · rw [← hj j h']; exact h j
      · intro h j
        by_cases h' : j = i
        · subst h'
          rw [hi, Finset.mem_insert]
          exact h.imp_right fun h => h j
        · rw [hj j h']
          rcases h with rfl | h
          · exact hall j h'
          · exact h j
    by_cases hz : pick s' j = a
    · rw [hz]; exact ha _
    · have h2 : choiceSet s' = insert a (agreed s) := by
        rw [choiceSet_of_nonempty (by rw [h1]; exact Finset.insert_nonempty _ _), h1]
      have h3 := pick_mem s' j
      rw [h2, Finset.mem_insert] at h3
      have h4 := h3.resolve_left hz
      have h5 := choiceSet_of_nonempty ⟨_, h4⟩
      refine (congrArg u (pick_eq (by rwa [h5]) fun y hy => ?_)).le
      rw [← hR' j]
      refine pick_spec s' j ?_
      rw [h2]
      exact Finset.mem_insert_of_mem (h5 ▸ hy)
  · refine (congrArg u (pick_congr ?_ (hR' j).symm)).le
    push Not at hall
    obtain ⟨k, hk, hka⟩ := hall
    ext x
    rw [mem_agreed, mem_agreed]
    have hxa : (∀ l, x ∈ (s l).1.1) ∨ (∀ l, x ∈ (s' l).1.1) → x ≠ a := by
      rintro (h | h) rfl
      · exact hka (h k)
      · exact hka (hj k hk ▸ h k)
    have key : x ≠ a → ∀ l, x ∈ (s l).1.1 ↔ x ∈ (s' l).1.1 := by
      intro hx l
      by_cases h' : l = i
      · subst h'
        rw [hi, Finset.mem_insert]
        exact ⟨Or.inr, fun h => h.resolve_left hx⟩
      · rw [hj l h']
    exact ⟨fun h l => (key (hxa (Or.inl h)) l).1 (h l),
      fun h l => (key (hxa (Or.inr h)) l).2 (h l)⟩

/-- To drop the worst candidate from the own acceptable candidates improves the choice of every
possible dictator. -/
theorem pick_drop_worst [DecidableEq C] {s s' : ι → CompromiseStrategy C} {i : ι} {w : C}
    (hw : IsWorstCandidate u w) (hi : (s' i).1.1 = (s i).1.1.erase w) (hR : (s' i).2 = (s i).2)
    (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) : u (pick s j) ≤ u (pick s' j) := by
  have hR' : (s' j).2 = (s j).2 := by
    by_cases h : j = i
    · rw [h, hR]
    · rw [hj j h]
  have h1 : agreed s' = (agreed s).erase w := by
    ext x
    rw [Finset.mem_erase, mem_agreed, mem_agreed]
    constructor
    · intro h
      have h2 := h i
      rw [hi, Finset.mem_erase] at h2
      refine ⟨h2.1, fun l => ?_⟩
      by_cases h' : l = i
      · rw [h']; exact h2.2
      · rw [← hj l h']; exact h l
    · rintro ⟨hx, h⟩ l
      by_cases h' : l = i
      · rw [h', hi, Finset.mem_erase]; exact ⟨hx, h i⟩
      · rw [hj l h']; exact h l
  by_cases hz : pick s j = w
  · rw [hz]; exact hw _
  by_cases hne : (agreed s).Nonempty
  · have h2 : pick s j ∈ agreed s' := by
      rw [h1, Finset.mem_erase]; exact ⟨hz, pick_mem_agreed hne j⟩
    have h3 := choiceSet_of_nonempty ⟨_, h2⟩
    refine (congrArg u (pick_eq (by rwa [h3]) fun y hy => ?_)).ge
    rw [hR']
    refine pick_spec s j ?_
    rw [choiceSet_of_nonempty hne]
    rw [h3, h1] at hy
    exact Finset.mem_of_mem_erase hy
  · refine (congrArg u (pick_congr ?_ hR'.symm)).le
    rw [h1, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.erase_empty]

include hu in
/-- To report the true ranking improves the choice of every possible dictator. -/
theorem pick_true_ranking {s s' : ι → CompromiseStrategy C} {i : ι} (hi : (s' i).1 = (s i).1)
    (hR : (s' i).2 = rankingOf u hu) (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) :
    u (pick s j) ≤ u (pick s' j) := by
  have h1 : agreed s = agreed s' := by
    ext x
    rw [mem_agreed, mem_agreed]
    refine forall_congr' fun l => ?_
    by_cases h' : l = i
    · rw [h', hi]
    · rw [hj l h']
  by_cases h' : j = i
  · subst h'
    have h2 := pick_spec s' j (y := pick s j) (choiceSet_congr h1 ▸ pick_mem s j)
    rw [hR] at h2
    exact h2
  · rw [pick_congr h1 (by rw [hj j h'])]

/-- **Truthful strategies** (Börgers, p. 198) for the utility function `u`: the best candidate is
acceptable, and the ranking is the true one. -/
def IsTruthful (hu : Function.Injective u) (t : CompromiseStrategy C) : Prop :=
  bestOf u ∈ t.1.1 ∧ t.2 = rankingOf u hu

/-- The strategy does not list the worst candidate as acceptable. -/
def AvoidsWorst (u : C → ℝ) (t : CompromiseStrategy C) : Prop := worstOf u ∉ t.1.1

open Classical in
/-- Adds the best candidate to the acceptable ones. -/
noncomputable def addBest (u : C → ℝ) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  (⟨insert (bestOf u) t.1.1, Finset.insert_nonempty _ _⟩, t.2)

/-- Replaces the ranking by the true one. -/
def reportTruth (hu : Function.Injective u) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  (t.1, rankingOf u hu)

open Classical in
/-- Removes the worst candidate from the acceptable ones, if there are others. -/
noncomputable def dropWorst (u : C → ℝ) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  if h : (t.1.1.erase (worstOf u)).Nonempty then (⟨_, h⟩, t.2) else t

/-- The truthful strategy without the worst candidate which corresponds to `t`. -/
noncomputable def improve (hu : Function.Injective u) (t : CompromiseStrategy C) :
    CompromiseStrategy C := reportTruth hu (dropWorst u (addBest u t))

theorem dropWorst_of_best [Nontrivial C] (hu : Function.Injective u) {t : CompromiseStrategy C}
    (h : bestOf u ∈ t.1.1) : bestOf u ∈ (dropWorst u t).1.1 ∧ worstOf u ∉ (dropWorst u t).1.1 := by
  classical
  have h1 : bestOf u ∈ t.1.1.erase (worstOf u) :=
    Finset.mem_erase.2 ⟨(worstOf_ne_bestOf hu).symm, h⟩
  have h2 : (t.1.1.erase (worstOf u)).Nonempty := ⟨_, h1⟩
  simp only [dropWorst, h2, ↓reduceDIte]
  exact ⟨h1, Finset.notMem_erase _ _⟩

theorem improve_truthful [Nontrivial C] (hu : Function.Injective u) (t : CompromiseStrategy C) :
    IsTruthful hu (improve hu t) ∧ AvoidsWorst u (improve hu t) := by
  classical
  have h := dropWorst_of_best hu (t := addBest u t) (Finset.mem_insert_self _ _)
  exact ⟨⟨h.1, rfl⟩, h.2⟩

variable [DecidableEq ι]

theorem pick_addBest_le (u : C → ℝ) (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (addBest u t)) j) := by
  classical
  refine pick_add_best (i := i) (bestOf_spec u) ?_ ?_ (fun k hk => ?_) j
  · simp only [Function.update_self, addBest]
  · simp only [Function.update_self, addBest]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]

theorem pick_dropWorst_le (u : C → ℝ) (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (dropWorst u t)) j) := by
  classical
  by_cases h : (t.1.1.erase (worstOf u)).Nonempty
  · refine pick_drop_worst (i := i) (worstOf_spec u) ?_ ?_ (fun k hk => ?_) j
    · simp only [Function.update_self, dropWorst, h, ↓reduceDIte]
    · simp only [Function.update_self, dropWorst, h, ↓reduceDIte]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  · simp only [dropWorst, h, ↓reduceDIte, le_refl]

theorem pick_reportTruth_le (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (reportTruth hu t)) j) := by
  refine pick_true_ranking hu (i := i) ?_ ?_ (fun k hk => ?_) j
  · simp only [Function.update_self, reportTruth]
  · simp only [Function.update_self, reportTruth]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]

/-- Whatever the others do, every strategy can be replaced by a truthful one which does not list the
worst candidate, without a loss for any possible dictator. -/
theorem improve_le (s : ι → CompromiseStrategy C) (i : ι) (t : CompromiseStrategy C) (j : ι) :
    u (pick (Function.update s i t) j) ≤ u (pick (Function.update s i (improve hu t)) j) :=
  (pick_addBest_le u s i t j).trans <| (pick_dropWorst_le u s i _ j).trans <|
    pick_reportTruth_le hu s i _ j

/-! ## Weakly dominated strategies -/

/-- The strategy `t` of agent `i` with the utility function `u` is weakly dominated by `t'`: it is
never better, and it is worse for some strategies of the others. -/
def IsWeaklyDominatedBy (P : Lottery ι) (i : ι) (u : C → ℝ) (t t' : CompromiseStrategy C) : Prop :=
  (∀ s : ι → CompromiseStrategy C, expect ((compromise P).outcome (Function.update s i t)) u ≤
      expect ((compromise P).outcome (Function.update s i t')) u) ∧
    ∃ s : ι → CompromiseStrategy C, expect ((compromise P).outcome (Function.update s i t)) u <
      expect ((compromise P).outcome (Function.update s i t')) u

/-- Weak dominance from the choices of the dictators. -/
theorem isWeaklyDominatedBy_of_pick {P : Lottery ι} {i : ι} {t t' : CompromiseStrategy C}
    (h : ∀ s j, u (pick (Function.update s i t) j) ≤ u (pick (Function.update s i t') j))
    {s : ι → CompromiseStrategy C} {j : ι} (hj : j ∈ P.weights.support)
    (hlt : u (pick (Function.update s i t) j) < u (pick (Function.update s i t') j)) :
    IsWeaklyDominatedBy P i u t t' := by
  refine ⟨fun s => ?_, s, ?_⟩
  · rw [expect_compromise, expect_compromise]
    exact expect_mono fun j _ => h s j
  · rw [expect_compromise, expect_compromise]
    exact expect_lt (fun j _ => h s j) hj hlt

variable [Nontrivial ι]

omit [Nonempty C] in
theorem agreed_update_of_forall (i : ι) (t t₀ : CompromiseStrategy C)
    (x : C) : x ∈ agreed (Function.update (fun _ => t₀) i t) ↔ x ∈ t.1.1 ∧ x ∈ t₀.1.1 := by
  obtain ⟨k, hk⟩ := exists_ne i
  rw [mem_agreed]
  constructor
  · intro h
    have h1 := h i
    have h2 := h k
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hk] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ l
    by_cases hl : l = i
    · rw [hl, Function.update_self]; exact h1
    · rw [Function.update_of_ne hl]; exact h2

include hu in
/-- **Weakly dominated strategies, first claim** (Börgers, p. 198). A strategy in which the most
preferred candidate is not acceptable is weakly dominated by the same strategy with this candidate
added. For all weights `P`, all numbers of agents (at least two) and of candidates. -/
theorem claim_10_11_add_best (P : Lottery ι) (i : ι) {t : CompromiseStrategy C}
    (ht : bestOf u ∉ t.1.1) : IsWeaklyDominatedBy P i u t (addBest u t) := by
  classical
  obtain ⟨x, hx⟩ := t.1.2
  have hxa : x ≠ bestOf u := fun h => ht (h ▸ hx)
  have : Nontrivial C := ⟨x, _, hxa⟩
  have hlt : ∀ y, y ≠ bestOf u → u y < u (bestOf u) := fun y hy =>
    lt_of_le_of_ne (bestOf_spec u y) fun h => hy (hu h)
  have hbest : ∀ y, y ∈ (addBest u t).1.1 ↔ y = bestOf u ∨ y ∈ t.1.1 := fun y =>
    Finset.mem_insert
  -- the others accept only the best candidate of `i`, and rank him last
  let t₀ : CompromiseStrategy C := (⟨{bestOf u}, Finset.singleton_nonempty _⟩,
    rankingOf (fun y => -u y) fun _ _ h => hu (neg_injective h))
  have h1 : ¬ (agreed (Function.update (fun _ => t₀) i t)).Nonempty := by
    rintro ⟨y, hy⟩
    rw [agreed_update_of_forall] at hy
    exact ht (Finset.mem_singleton.1 hy.2 ▸ hy.1)
  have h2 : ∀ j, pick (Function.update (fun _ => t₀) i (addBest u t)) j = bestOf u := by
    intro j
    have h3 : (agreed (Function.update (fun _ => t₀) i (addBest u t))).Nonempty :=
      ⟨bestOf u, (agreed_update_of_forall _ _ _ _).2 ⟨(hbest _).2 (Or.inl rfl),
        Finset.mem_singleton_self _⟩⟩
    exact Finset.mem_singleton.1 ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h3 j)).2
  by_cases hP : ∃ j ∈ P.weights.support, j ≠ i
  · obtain ⟨j, hj, hji⟩ := hP
    refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hj
      (s := fun _ => t₀) ?_
    rw [h2]
    refine hlt _ fun h => ?_
    have h3 := pick_spec (Function.update (fun _ => t₀) i t) j (y := x)
      (by rw [choiceSet_of_empty h1]; exact Finset.mem_univ _)
    rw [Function.update_of_ne hji, h] at h3
    have h4 : -u x ≤ -u (bestOf u) := h3
    linarith [hlt x hxa]
  · push Not at hP
    obtain ⟨j, hj⟩ := P.support_weights_nonempty
    have hi : i ∈ P.weights.support := hP j hj ▸ hj
    by_cases htop : pick (Function.update (fun _ => t₀) i t) i = bestOf u
    · -- `i` ranks the best candidate first: the others accept all candidates
      let t₁ : CompromiseStrategy C := (⟨Finset.univ, Finset.univ_nonempty⟩, t.2)
      refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hi
        (s := fun _ => t₁) ?_
      have h3 : pick (Function.update (fun _ => t₁) i (addBest u t)) i = bestOf u := by
        have h4 : bestOf u ∈ agreed (Function.update (fun _ => t₁) i (addBest u t)) :=
          (agreed_update_of_forall _ _ _ _).2 ⟨(hbest _).2 (Or.inl rfl), Finset.mem_univ _⟩
        refine pick_eq (by rwa [choiceSet_of_nonempty ⟨_, h4⟩]) fun y _ => ?_
        have h5 := pick_spec (Function.update (fun _ => t₀) i t) i (y := y)
          (by rw [choiceSet_of_empty h1]; exact Finset.mem_univ _)
        rw [htop, Function.update_self] at h5
        rw [Function.update_self]
        exact h5
      rw [h3]
      refine hlt _ fun h => ht ?_
      have h4 : (agreed (Function.update (fun _ => t₁) i t)).Nonempty :=
        ⟨x, (agreed_update_of_forall _ _ _ _).2 ⟨hx, Finset.mem_univ _⟩⟩
      exact h ▸ ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h4 i)).1
    · refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hi
        (s := fun _ => t₀) ?_
      rw [h2]
      exact hlt _ htop

/-- **Weakly dominated strategies, second claim** (Börgers, p. 198). A strategy whose ranking is not
the true preference over the acceptable candidates `Cᵢ` is weakly dominated by the strategy with the
same `Cᵢ` and the true ranking. The weight of agent `i` has to be positive; otherwise see
`claim_10_11_true_ranking_zero_weight`. -/
theorem claim_10_11_true_ranking (P : Lottery ι) {i : ι} (hi : 0 < P.weights i)
    {t : CompromiseStrategy C} {x y : C} (hx : x ∈ t.1.1) (hy : y ∈ t.1.1) (hxy : u y < u x)
    (hR : t.2.1 y x) : IsWeaklyDominatedBy P i u t (reportTruth hu t) := by
  classical
  -- the others accept `x` and `y`
  let t₀ : CompromiseStrategy C := (⟨{x, y}, Finset.insert_nonempty _ _⟩, t.2)
  have hmem : ∀ t' : CompromiseStrategy C, t'.1 = t.1 → ∀ z,
      z ∈ choiceSet (Function.update (fun _ => t₀) i t') ↔ z = x ∨ z = y := by
    intro t' ht' z
    have h1 : ∀ z, z ∈ agreed (Function.update (fun _ => t₀) i t') ↔ z = x ∨ z = y := by
      intro z
      rw [agreed_update_of_forall, ht']
      change _ ∧ z ∈ ({x, y} : Finset C) ↔ _
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine and_iff_right_of_imp ?_
      rintro (rfl | rfl) <;> assumption
    rw [choiceSet_of_nonempty ⟨x, (h1 x).2 (Or.inl rfl)⟩, h1]
  refine isWeaklyDominatedBy_of_pick (fun s j => pick_reportTruth_le hu s i t j)
    (weights_pos_iff.1 hi) (s := fun _ => t₀) ?_
  have h1 : pick (Function.update (fun _ => t₀) i t) i = y := by
    refine pick_eq ((hmem t rfl y).2 (Or.inr rfl)) fun z hz => ?_
    rw [Function.update_self]
    rcases (hmem t rfl z).1 hz with rfl | rfl
    · exact hR
    · exact (t.2.2.1 z z).elim id id
  have h2 : pick (Function.update (fun _ => t₀) i (reportTruth hu t)) i = x := by
    refine pick_eq ((hmem (reportTruth hu t) rfl x).2 (Or.inl rfl)) fun z hz => ?_
    rw [Function.update_self]
    rcases (hmem (reportTruth hu t) rfl z).1 hz with rfl | rfl
    · exact le_refl (u z)
    · exact hxy.le
  rw [h1, h2]
  exact hxy

omit [Nontrivial ι] in
/-- An agent whose weight is zero never is the dictator, so his ranking has no influence: for him
the second claim of p. 198 is false. -/
theorem claim_10_11_true_ranking_zero_weight (P : Lottery ι) {i : ι} (hi : P.weights i = 0)
    (t : CompromiseStrategy C) : ¬ IsWeaklyDominatedBy P i u t (reportTruth hu t) := by
  rintro ⟨-, s, hs⟩
  refine hs.ne ?_
  rw [expect_compromise, expect_compromise]
  refine expect_congr fun j hj => congrArg u (pick_congr ?_ ?_)
  · ext x
    rw [mem_agreed, mem_agreed]
    refine forall_congr' fun l => ?_
    by_cases hl : l = i
    · rw [hl, Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  · have hji : j ≠ i := fun h => (weights_pos_iff.2 hj).ne' (h ▸ hi)
    rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- Some truthful strategies are weakly dominated (Börgers, p. 198: not all weakly dominated
strategies are ruled out): a truthful strategy which lists the worst candidate is weakly dominated
by the strategy without him. -/
theorem claim_10_11_drop_worst [Nontrivial C] (P : Lottery ι) (i : ι) {t : CompromiseStrategy C}
    (ht : IsTruthful hu t) (hw : worstOf u ∈ t.1.1) :
    IsWeaklyDominatedBy P i u t (dropWorst u t) := by
  classical
  -- the others accept only the worst candidate, and rank him last
  let t₀ : CompromiseStrategy C := (⟨{worstOf u}, Finset.singleton_nonempty _⟩, rankingOf u hu)
  obtain ⟨j, hj⟩ := P.support_weights_nonempty
  have hdrop := dropWorst_of_best hu ht.1
  have hR : (dropWorst u t).2 = rankingOf u hu := by
    unfold dropWorst
    split_ifs <;> exact ht.2
  refine isWeaklyDominatedBy_of_pick (fun s j => pick_dropWorst_le u s i t j) hj
    (s := fun _ => t₀) ?_
  have h1 : pick (Function.update (fun _ => t₀) i t) j = worstOf u := by
    have h : (agreed (Function.update (fun _ => t₀) i t)).Nonempty :=
      ⟨_, (agreed_update_of_forall _ _ _ _).2 ⟨hw, Finset.mem_singleton_self _⟩⟩
    exact Finset.mem_singleton.1 ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h j)).2
  have h2 : pick (Function.update (fun _ => t₀) i (dropWorst u t)) j = bestOf u := by
    have h : ¬ (agreed (Function.update (fun _ => t₀) i (dropWorst u t))).Nonempty := by
      rintro ⟨y, hy⟩
      rw [agreed_update_of_forall] at hy
      exact hdrop.2 (Finset.mem_singleton.1 hy.2 ▸ hy.1)
    refine pick_eq (by rw [choiceSet_of_empty h]; exact Finset.mem_univ _) fun y _ => ?_
    have h3 : (Function.update (fun _ => t₀) i (dropWorst u t) j).2 = rankingOf u hu := by
      by_cases hji : j = i
      · rw [hji, Function.update_self, hR]
      · rw [Function.update_of_ne hji]
    rw [h3]
    exact bestOf_spec u y
  rw [h1, h2]
  exact lt_of_le_of_ne (bestOf_spec u _) fun h => worstOf_ne_bestOf hu (hu h)

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibria of random dictatorship with compromise

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 198-201).

* `exists_equilibrium_restricted`: on a type space in which every type vector lies in a finite
  belief-closed subset, a finite mechanism has an equilibrium of the game in which type `x` may use
  only strategies of the form `r i x s`.
* `exists_truthful_equilibrium`: random dictatorship with compromise has a Bayesian equilibrium in
  truthful strategies in which nobody lists his worst candidate as acceptable. The strategies of
  some types can be prescribed if they are optimal. The proofs of Propositions 10.13 and 10.15 need
  these equilibria; an arbitrary equilibrium in truthful strategies is not enough, see
  `proposition_10_13_proof_printed_false`.
* `claim_10_11_truthful_interim`, `claim_10_11_singleton_equilibrium`: the two claims of p. 198.
* `truthful_positiveUnanimity`, `truthful_negativeUnanimity`, `truthful_equity`: properties of the
  outcomes.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

variable {ι : Type*} {Θ T S : ι → Type*} {A C : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Equilibria with type-dependent restrictions of the strategies -/

/-- Independent draws which are transformed coordinate by coordinate. -/
theorem independent_map {S' : ι → Type*} (r : (i : ι) → S' i → S i) (m : (i : ι) → Lottery (S' i)) :
    independent (fun i => (m i).map (r i)) = (independent m).map fun s i => r i (s i) := by
  classical
  refine Convexity.StdSimplex.ext (Finsupp.ext fun t => ?_)
  rw [← expect_single ((independent m).map _), expect_map, expect_independent, independent_weights]
  have h1 : ∀ i, ((m i).map (r i)).weights (t i) =
      ∑ x ∈ (m i).weights.support, (m i).weights x * if r i x = t i then 1 else 0 := by
    intro i
    rw [← expect_single, expect_map, expect_eq_support]
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : (fun i => r i (s i)) = t
  · simp [← h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

theorem map_dirac {X Y : Type*} (g : X → Y) (x : X) : (dirac x).map g = dirac (g x) :=
  lottery_ext_expect fun f => by rw [expect_map, expect_dirac, expect_dirac]

/-- Let `r i x` be a map of the strategies of agent `i` into themselves, which may depend on the
type `x`. If every type vector lies in a finite belief-closed subset, there are strategies `σ`
such that type `x` uses only strategies of the form `r i x t`, and `σ i x` is optimal among those.
This is Proposition 10.5 for the mechanism whose outcome is the vector of strategies. -/
theorem exists_equilibrium_restricted [∀ i, Finite (S i)] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A)
    (r : (i : ι) → T i → S i → S i) :
    ∃ σ : StrategyProfile T S,
      (∀ i x, ∀ s ∈ (σ i x).weights.support, ∃ t, r i x t = s) ∧
      ∀ i x t, interimUtility u 𝒯 M σ i x (dirac (r i x t)) ≤
        interimUtility u 𝒯 M σ i x (σ i x) := by
  let 𝒯' : TypeSpace T T := ⟨𝒯.nonempty, fun _ x => x, 𝒯.belief⟩
  let M' : Mechanism S ((i : ι) → S i) := ⟨M.nonempty, dirac⟩
  let u' : ι → ((i : ι) → S i) → ((i : ι) → T i) → ℝ := fun i s τ =>
    expect (M.outcome fun j => r j (τ j) (s j)) fun a => u i a (𝒯.payoffTypes τ)
  obtain ⟨σ', hσ'⟩ := proposition_10_5_general (𝒯 := 𝒯') (fun τ => h𝒯 τ) u' M'
  let σ : StrategyProfile T S := fun i x => (σ' i x).map (r i x)
  have key : ∀ i x ν, interimUtility u' 𝒯' M' σ' i x ν =
      interimUtility u 𝒯 M σ i x (ν.map (r i x)) := by
    intro i x ν
    unfold interimUtility
    refine congrArg (expect (𝒯.belief i x)) (funext fun η => ?_)
    have h1 : combine i (ν.map (r i x)) (σ.atOthers i η) =
        fun j => (combine i ν (σ'.atOthers i η) j).map (r j (combine i x η j)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [combine_same]
      · rw [combine_ne _ _ _ hj, combine_ne _ _ _ hj, combine_ne _ _ _ hj]
        rfl
    rw [h1, Mechanism.mixedOutcome, Mechanism.mixedOutcome, expect_bind, expect_bind,
      independent_map, expect_map]
    refine congrArg _ (funext fun s => ?_)
    rw [expect_dirac]
    rfl
  refine ⟨σ, fun i x s hs => ?_, fun i x t => ?_⟩
  · obtain ⟨t, -, ht⟩ := mem_support_map.1 hs
    exact ⟨t, ht⟩
  · have h1 := hσ' i x (dirac t)
    rwa [key, key, map_dirac] at h1

/-! ## Truthful equilibria -/

variable [Fintype C] [Nonempty C] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {P : Lottery ι} {σ : StrategyProfile T fun _ => CompromiseStrategy C}

omit [Fintype ι] [DecidableEq ι] in
/-- All types use truthful strategies (Börgers, p. 198). -/
def IsTruthfulProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (σ : StrategyProfile T fun _ => CompromiseStrategy C) : Prop :=
  ∀ i x, ∀ s ∈ (σ i x).weights.support, IsTruthful (typeUtility_injective U 𝒯 i x) s

omit [Fintype ι] [DecidableEq ι] in
/-- No type lists the own worst candidate as acceptable. -/
def AvoidsWorstProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (σ : StrategyProfile T fun _ => CompromiseStrategy C) : Prop :=
  ∀ i x, ∀ s ∈ (σ i x).weights.support, AvoidsWorst (typeUtility U 𝒯 i x) s

/-- Expected utility from a pure strategy in random dictatorship with compromise. -/
theorem interimUtility_compromise (i : ι) (x : T i) (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) =
      expect (𝒯.belief i x) fun η => expect (independent (σ.atOthers i η)) fun t =>
        expect P fun j => typeUtility U 𝒯 i x
          (pick (combine (T := fun _ => CompromiseStrategy C) i s t) j) := by
  rw [interimUtility_voting]
  simp only [expect_compromise]

omit [Fintype C] in
/-- Expected utility from random dictatorship. -/
theorem interimUtility_dictatorship [Finite C] (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
        (dictatorStrategy U 𝒯 i x) = expect (𝒯.belief i x) fun η => expect P fun j =>
          typeUtility U 𝒯 i x (bestOf (typeUtility U 𝒯 j (combine i x η j))) := by
  rw [interimUtility_voting_self]
  simp only [expect_dictatorship]

/-- Every strategy can be replaced by the corresponding truthful strategy without the worst
candidate, whatever the others do. -/
theorem interimUtility_improve_le (i : ι) (x : T i) (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) ≤
      interimUtility (votingUtility U) 𝒯 (compromise P) σ i x
        (dirac (improve (typeUtility_injective U 𝒯 i x) s)) := by
  rw [interimUtility_compromise, interimUtility_compromise]
  refine expect_mono fun η _ => expect_mono fun t _ => expect_mono fun j _ => ?_
  have h := improve_le (typeUtility_injective U 𝒯 i x)
    (combine (T := fun _ => CompromiseStrategy C) i s t) i s j
  rwa [update_combine, update_combine] at h

/-- **Existence of the equilibria** which Propositions 10.13 and 10.15 need. The type space has the
property of the space of finite types that every type vector lies in a finite belief-closed subset.
The strategies `pre` of some types are prescribed; they have to be optimal whenever all prescribed
strategies are played. Then there is a Bayesian equilibrium in which the other types use truthful
strategies and do not list their worst candidate. -/
theorem exists_truthful_equilibrium [Nontrivial C] (h𝒯 : 𝒯.IsLocallyFinite)
    (U : (i : ι) → Θ i → StrictUtility C) (P : Lottery ι)
    (pre : (i : ι) → T i → Option (CompromiseStrategy C))
    (hpre : ∀ i x s, pre i x = some s → ∀ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      (∀ j y t, pre j y = some t → σ j y = dirac t) → ∀ s',
        interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s') ≤
          interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s)) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      (∀ i x s, pre i x = some s → σ i x = dirac s) ∧
      ∀ i x, pre i x = none → ∀ s ∈ (σ i x).weights.support,
        IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
  have := fun _ : ι => compromiseStrategy_finite (C := C)
  obtain ⟨σ, h1, h2⟩ := exists_equilibrium_restricted h𝒯 (votingUtility U) (compromise P)
    fun i x s => (pre i x).elim (improve (typeUtility_injective U 𝒯 i x) s) id
  have h3 : ∀ i x s, pre i x = some s → σ i x = dirac s := by
    intro i x s hs
    refine eq_dirac_of_support fun s' hs' => ?_
    obtain ⟨t, ht⟩ := h1 i x s' hs'
    rw [hs] at ht
    exact ht.symm
  refine ⟨σ, isBayesianEquilibrium_iff_pure.2 fun i x s => ?_, h3, fun i x hx s hs => ?_⟩
  · cases hx : pre i x with
    | none =>
      have h4 := h2 i x s
      rw [hx] at h4
      exact (interimUtility_improve_le i x s).trans h4
    | some s₀ =>
      rw [h3 i x s₀ hx]
      exact hpre i x s₀ hx σ h3 s
  · obtain ⟨t, ht⟩ := h1 i x s hs
    rw [hx] at ht
    rw [← ht]
    exact improve_truthful _ _

/-! ## The claims of p. 198 -/

/-- The truthful strategy with the most preferred candidate as the only acceptable one. -/
noncomputable def singletonStrategy {u : C → ℝ} (hu : Function.Injective u) :
    CompromiseStrategy C := (⟨{bestOf u}, Finset.singleton_nonempty _⟩, rankingOf u hu)

theorem singletonStrategy_truthful {u : C → ℝ} (hu : Function.Injective u) :
    IsTruthful hu (singletonStrategy hu) := ⟨Finset.mem_singleton_self _, rfl⟩

theorem singletonStrategy_avoids [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) :
    AvoidsWorst u (singletonStrategy hu) :=
  fun h => worstOf_ne_bestOf hu (Finset.mem_singleton.1 h)

omit [Fintype ι] [DecidableEq ι] in
/-- Without an agreement the dictator gets his best candidate, if he reports his true ranking. -/
theorem pick_of_empty {s : ι → CompromiseStrategy C} {j : ι} {v : C → ℝ}
    (hv : Function.Injective v) (hR : (s j).2 = rankingOf v hv) (h : ¬ (agreed s).Nonempty) :
    pick s j = bestOf v := by
  refine pick_eq (by rw [choiceSet_of_empty h]; exact Finset.mem_univ _) fun y _ => ?_
  rw [hR]
  exact bestOf_spec v y

omit [Fintype ι] [DecidableEq ι] in
/-- Agent `i` accepts only the own best candidate, and all rankings are true: for `i` no possible
dictator chooses a worse candidate than in random dictatorship. -/
theorem pick_singleton_ge {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hR : ∀ j, (s j).2 = rankingOf (v j) (hv j)) {i : ι}
    (hi : (s i).1.1 = {bestOf (v i)}) (j : ι) : v i (bestOf (v j)) ≤ v i (pick s j) := by
  by_cases h : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed h j) i
    rw [hi, Finset.mem_singleton] at h1
    rw [h1]
    exact bestOf_spec _ _
  · rw [pick_of_empty (hv j) (hR j) h]

omit [Fintype ι] [DecidableEq ι] in
/-- The others accept only their own best candidates and report true rankings: whatever `i` does,
for him no possible dictator chooses a better candidate than in random dictatorship. -/
theorem pick_le_of_singletons {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) {i : ι}
    (h : ∀ j, j ≠ i → s j = singletonStrategy (hv j)) (j : ι) :
    v i (pick s j) ≤ v i (bestOf (v j)) := by
  by_cases hj : j = i
  · subst hj; exact bestOf_spec _ _
  by_cases hne : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed hne j) j
    rw [h j hj] at h1
    rw [Finset.mem_singleton.1 h1]
  · rw [pick_of_empty (hv j) (by rw [h j hj]; rfl) hne]

/-- In a truthful equilibrium every type expects at least the utility of random dictatorship, on
every type space (Börgers, p. 198): he can accept only his best candidate. -/
theorem claim_10_11_truthful_interim
    (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ)
    (ht : IsTruthfulProfile U 𝒯 σ) (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
        (dictatorStrategy U 𝒯 i x) ≤
      interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (σ i x) := by
  refine le_trans ?_ (hσ i x (dirac (singletonStrategy (typeUtility_injective U 𝒯 i x))))
  rw [interimUtility_dictatorship, interimUtility_compromise]
  refine expect_mono fun η _ => ?_
  refine (expect_const (independent (σ.atOthers i η)) _).symm.trans_le (expect_mono fun t hts => ?_)
  refine expect_mono fun j _ => ?_
  have h := pick_singleton_ge
    (s := combine (T := fun _ => CompromiseStrategy C) i
      (singletonStrategy (typeUtility_injective U 𝒯 i x)) t)
    (v := fun j => typeUtility U 𝒯 j (combine i x η j)) (fun j => typeUtility_injective U 𝒯 j _)
    (fun j => ?_) (i := i) ?_ j
  · simpa only [combine_same] using h
  · by_cases hj : j = i
    · subst hj; simp only [combine_same]; rfl
    · rw [combine_ne _ _ _ hj]
      have h1 := (ht j _ _ (mem_support_independent.1 hts ⟨j, hj⟩)).2
      rw [h1]
      simp only [combine_ne i x η hj]
  · simp only [combine_same]; rfl

/-- The strategies in which every type accepts only the own best candidate. -/
noncomputable def singletonProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) :
    StrategyProfile T fun _ => CompromiseStrategy C :=
  fun i x => dirac (singletonStrategy (typeUtility_injective U 𝒯 i x))

/-- On every type space it is a Bayesian equilibrium in truthful strategies that all types accept
only their best candidates (Börgers, p. 198). Its outcomes are those of random dictatorship. -/
theorem claim_10_11_singleton_equilibrium (U : (i : ι) → Θ i → StrictUtility C)
    (𝒯 : TypeSpace Θ T) (P : Lottery ι) :
    IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) (singletonProfile U 𝒯) ∧
      IsTruthfulProfile U 𝒯 (singletonProfile U 𝒯) ∧
      ∀ τ, (compromise P).outcomeAt (singletonProfile U 𝒯) τ =
        (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
  have h1 : ∀ (τ : (i : ι) → T i) j,
      pick (fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))) j =
        bestOf (typeUtility U 𝒯 j (τ j)) := by
    intro τ j
    by_cases h : (agreed fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))).Nonempty
    · exact Finset.mem_singleton.1 (mem_agreed.1 (pick_mem_agreed h j) j)
    · exact pick_of_empty (typeUtility_injective U 𝒯 j (τ j)) rfl h
  have h2 : ∀ τ, (compromise P).outcomeAt (singletonProfile U 𝒯) τ =
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
    intro τ
    rw [dictatorship_outcomeAt, outcomeAt_of_dirac (σ := singletonProfile U 𝒯)
      (s := fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))) fun _ => rfl]
    exact congrArg P.map (funext (h1 τ))
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x s => ?_, fun i x s hs => ?_, h2⟩
  · rw [interimUtility_voting_self, interimUtility_compromise]
    simp only [h2, expect_dictatorship]
    refine expect_mono fun η _ => ?_
    have h3 : independent ((singletonProfile U 𝒯).atOthers i η) =
        dirac fun j : {j // j ≠ i} => singletonStrategy (typeUtility_injective U 𝒯 j (η j)) :=
      independent_dirac (S := fun _ : {j // j ≠ i} => CompromiseStrategy C)
        fun j => singletonStrategy (typeUtility_injective U 𝒯 j (η j))
    rw [h3, expect_dirac]
    refine expect_mono fun j _ => ?_
    have h := pick_le_of_singletons (i := i)
      (s := combine (T := fun _ => CompromiseStrategy C) i s
        fun j : {j // j ≠ i} => singletonStrategy (typeUtility_injective U 𝒯 j (η j)))
      (v := fun j => typeUtility U 𝒯 j (combine i x η j)) (fun j => typeUtility_injective U 𝒯 j _)
      (fun j hj => ?_) j
    · simpa only [combine_same] using h
    · rw [combine_ne _ _ _ hj]
      simp only [combine_ne i x η hj]
  · rw [mem_support_dirac.1 hs]
    exact singletonStrategy_truthful _

/-! ## Outcomes of truthful strategies -/

theorem expect_outcomeAt_compromise (τ : (i : ι) → T i) (f : C → ℝ) :
    expect ((compromise P).outcomeAt σ τ) f =
      expect (independent (σ.at τ)) fun s => expect P fun j => f (pick s j) := by
  rw [expect_outcomeAt]
  simp only [expect_compromise]

theorem weights_outcomeAt_compromise (τ : (i : ι) → T i) (x : C) [DecidableEq C] :
    ((compromise P).outcomeAt σ τ).weights x =
      expect (independent (σ.at τ)) fun s => expect P fun j => if pick s j = x then 1 else 0 := by
  rw [← expect_single, expect_outcomeAt_compromise]

/-- Truthful strategies in random dictatorship with compromise satisfy positive unanimity. -/
theorem truthful_positiveUnanimity (ht : IsTruthfulProfile U 𝒯 σ) :
    PositiveUnanimity U 𝒯 (compromise P) σ := by
  classical
  intro τ x hx
  rw [weights_outcomeAt_compromise, expect_congr (g := fun _ => 1) fun s hs => ?_, expect_const]
  rw [expect_congr (g := fun _ => 1) fun j _ => ?_, expect_const]
  have hs' : ∀ i, IsTruthful (typeUtility_injective U 𝒯 i (τ i)) (s i) := fun i =>
    ht i _ _ (mem_support_independent.1 hs i)
  have h1 : x ∈ agreed s := mem_agreed.2 fun i => by
    rw [eq_bestOf (typeUtility_injective U 𝒯 i (τ i)) (hx i)]
    exact (hs' i).1
  have h2 : pick s j = x := by
    refine pick_eq (by rwa [choiceSet_of_nonempty ⟨x, h1⟩]) fun y _ => ?_
    rw [(hs' j).2]
    exact hx j y
  simp only [h2, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
/-- If nobody accepts his worst candidate, a common worst candidate is not chosen. -/
theorem pick_ne_worst [Nontrivial C] {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hs : ∀ j, IsTruthful (hv j) (s j))
    (hw : ∀ j, AvoidsWorst (v j) (s j)) {x : C} (hx : ∀ j, IsWorstCandidate (v j) x) (j : ι) :
    pick s j ≠ x := by
  intro h
  by_cases hne : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed hne j) j
    rw [h, eq_worstOf (hv j) (hx j)] at h1
    exact hw j h1
  · rw [pick_of_empty (hv j) (hs j).2 hne] at h
    exact worst_ne_best (hv j) (hx j) (bestOf_spec _) h.symm

/-- Truthful strategies in random dictatorship with compromise satisfy negative unanimity if nobody
lists his worst candidate as acceptable. -/
theorem truthful_negativeUnanimity [Nontrivial C] (ht : IsTruthfulProfile U 𝒯 σ)
    (hw : AvoidsWorstProfile U 𝒯 σ) : NegativeUnanimity U 𝒯 (compromise P) σ := by
  classical
  intro τ x hx
  rw [weights_outcomeAt_compromise, expect_congr (g := fun _ => 0) fun s hs => ?_, expect_const]
  rw [expect_congr (g := fun _ => 0) fun j _ => ?_, expect_const]
  have h1 := pick_ne_worst (fun i => typeUtility_injective U 𝒯 i (τ i))
    (fun i => ht i _ _ (mem_support_independent.1 hs i))
    (fun i => hw i _ _ (mem_support_independent.1 hs i)) hx j
  simp only [h1, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
/-- Ex post equity of the choice of every possible dictator is at least as large as in random
dictatorship if the strategies are truthful and nobody lists his worst candidate. For any numbers of
agents and candidates. -/
theorem equityOf_pick_ge [Nontrivial C] {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hs : ∀ j, IsTruthful (hv j) (s j))
    (hw : ∀ j, AvoidsWorst (v j) (s j)) (j : ι) :
    equityOf v (bestOf (v j)) ≤ equityOf v (pick s j) := by
  by_cases hne : (agreed s).Nonempty
  · by_cases hall : ∀ k, IsBestCandidate (v k) (bestOf (v j))
    · have h1 : bestOf (v j) ∈ agreed s := mem_agreed.2 fun k => by
        rw [eq_bestOf (hv k) (hall k)]; exact (hs k).1
      have h2 : pick s j = bestOf (v j) := by
        refine pick_eq (by rwa [choiceSet_of_nonempty hne]) fun y _ => ?_
        rw [(hs j).2]
        exact bestOf_spec _ y
      rw [h2]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      refine (equityOf_le_half hk).trans (half_le_equityOf fun l hl => hw l ?_)
      rw [← eq_worstOf (hv l) hl]
      exact mem_agreed.1 (pick_mem_agreed hne j) l
  · rw [pick_of_empty (hv j) (hs j).2 hne]

/-- **The comparison in the proof of Proposition 10.15** (Börgers, pp. 200-201): at every type
vector truthful strategies in which nobody lists his worst candidate give at least the ex post
equity of random dictatorship. For any numbers of agents and candidates; the book has three
candidates. -/
theorem truthful_equity [Nontrivial C] (ht : IsTruthfulProfile U 𝒯 σ)
    (hw : AvoidsWorstProfile U 𝒯 σ) (τ : (i : ι) → T i) :
    expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ)
        (equityOf fun i => typeUtility U 𝒯 i (τ i)) ≤
      expect ((compromise P).outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) := by
  rw [expect_dictatorship, expect_outcomeAt_compromise]
  refine (expect_const (independent (σ.at τ)) _).symm.trans_le (expect_mono fun s hs => ?_)
  exact expect_mono fun j _ => equityOf_pick_ge (fun i => typeUtility_injective U 𝒯 i (τ i))
    (fun i => ht i _ _ (mem_support_independent.1 hs i))
    (fun i => hw i _ _ (mem_support_independent.1 hs i)) j

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Compromise at special types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11: the types used in the
proofs of Propositions 10.13 and 10.15.

* `TypeSpace.ContainsFiniteSpaces`: the type space contains an image of every finite type space with
  the same payoff types and beliefs. The space of finite types has this property
  (`finiteTypes_containsFiniteSpaces`), and so has the universal type space, by definition of the
  hierarchies of beliefs.
* `exists_two_types`: two types `X i`, `Y i` of every agent, with given payoff types. The types `Y`
  are common certainty among themselves. `X i` is certain either of the types `Y` or of the
  types `X` of the others.
* `exists_two_type_equilibrium`: an equilibrium of random dictatorship with compromise in which the
  sets of acceptable candidates of the types `X i` are prescribed.
* `exists_medal_utility`: utility functions with a given best, second best and worst candidate.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

/-! ## Utility functions -/

/-- Different numbers between zero and one for the elements of a finite set. -/
theorem exists_unit_numbering (C : Type*) [Finite C] :
    ∃ e : C → ℝ, Function.Injective e ∧ ∀ x, 0 < e x ∧ e x < 1 := by
  have := Fintype.ofFinite C
  let k := Fintype.equivFin C
  have hn : (0 : ℝ) < Fintype.card C + 1 := by positivity
  refine ⟨fun x => ((k x : ℕ) + 1) / (Fintype.card C + 1), fun x y h => ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 : ((k x : ℕ) : ℝ) + 1 = (k y : ℕ) + 1 := (div_left_inj' hn.ne').1 h
    have h2 : (k x : ℕ) = k y := by exact_mod_cast add_right_cancel h1
    exact k.injective (Fin.ext h2)
  · positivity
  · rw [div_lt_one hn]
    have : ((k x : ℕ) : ℝ) < Fintype.card C := by exact_mod_cast (k x).2
    linarith

/-- A utility function with the value 1 for the best candidate `a`, the value `η` for the second
best candidate `b`, and the value 0 for the worst candidate `c`. With three candidates it is
the only one, and it is used in the proof of Proposition 10.13 (Börgers, p. 199). -/
theorem exists_medal_utility {C : Type*} [Finite C] {a b c : C} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ v : StrictUtility C, v.1 a = 1 ∧ v.1 b = η ∧ v.1 c = 0 ∧
      ∀ x, x ≠ a → 0 ≤ v.1 x ∧ v.1 x ≤ η := by
  classical
  obtain ⟨e, he, he1⟩ := exists_unit_numbering C
  let f : C → ℝ := fun x => if x = a then 1 else if x = b then η else if x = c then 0 else η * e x
  have hfa : f a = 1 := by simp [f]
  have hfb : f b = η := by simp [f, hab.symm]
  have hfc : f c = 0 := by simp [f, hac.symm, hbc.symm]
  have hfx : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = η * e x := by
    intro x h1 h2 h3
    simp [f, h1, h2, h3]
  have hpos : ∀ x, 0 < η * e x := fun x => mul_pos h0 (he1 x).1
  have hlt : ∀ x, η * e x < η := fun x => mul_lt_of_lt_one_right h0 (he1 x).2
  have hcl : ∀ x, (x = a ∧ f x = 1) ∨ (x = b ∧ f x = η) ∨ (x = c ∧ f x = 0) ∨
      (f x = η * e x ∧ 0 < f x ∧ f x < η) := by
    intro x
    by_cases h1 : x = a
    · exact Or.inl ⟨h1, h1 ▸ hfa⟩
    by_cases h2 : x = b
    · exact Or.inr (Or.inl ⟨h2, h2 ▸ hfb⟩)
    by_cases h3 : x = c
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h3 ▸ hfc⟩))
    · rw [hfx x h1 h2 h3]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hpos x, hlt x⟩))
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ <;>
      rcases hcl y with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k', k''⟩ <;>
      first
      | exact h.trans k.symm
      | (exfalso; linarith)
      | exact he (mul_left_cancel₀ h0.ne' (h.symm.trans (hxy.trans k)))
  refine ⟨⟨f, hinj⟩, hfa, hfb, hfc, fun x hx => ?_⟩
  change 0 ≤ f x ∧ f x ≤ η
  by_cases hb : x = b
  · rw [hb, hfb]; exact ⟨h0.le, le_rfl⟩
  by_cases hc : x = c
  · rw [hc, hfc]; exact ⟨le_rfl, h0.le⟩
  · rw [hfx x hx hb hc]; exact ⟨(hpos x).le, (hlt x).le⟩

/-! ## Finite type spaces in a large type space -/

variable {ι : Type*} {Θ T : ι → Type*} {C : Type*}

/-- The type space contains an image of every finite type space: types with the same payoff types
and the image of the beliefs. -/
def TypeSpace.ContainsFiniteSpaces (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ (n : ι → ℕ) (𝒮 : TypeSpace Θ fun j => Fin (n j)), ∃ f : (j : ι) → Fin (n j) → T j,
    (∀ j x, 𝒯.payoffType j (f j x) = 𝒮.payoffType j x) ∧
      ∀ j x, 𝒯.belief j (f j x) = (𝒮.belief j x).map (mapOthers f j)

/-- The space of finite types contains every finite type space (Börgers, p. 177). -/
theorem finiteTypes_containsFiniteSpaces {ι : Type*} {Θ : ι → Type*}
    {hΘ : ∀ i, Nonempty (Θ i)} : (finiteTypes hΘ).ContainsFiniteSpaces :=
  fun _ 𝒮 => ⟨toFiniteType 𝒮, fun _ _ => rfl, finiteTypes_belief 𝒮⟩

/-- Two types of every agent with the payoff types `θ i` and `θ' i`. The second types `Y` are
certain of each other. `X i` is certain of the types `Y` of the others if `r i`, otherwise of the
types `X` of the others. -/
theorem exists_two_types {𝒯 : TypeSpace Θ T} (h : 𝒯.ContainsFiniteSpaces)
    (θ θ' : (i : ι) → Θ i) (r : ι → Prop) :
    ∃ X Y : (i : ι) → T i, (∀ i, 𝒯.payoffType i (X i) = θ i) ∧ (∀ i, 𝒯.payoffType i (Y i) = θ' i) ∧
      (∀ i, 𝒯.belief i (Y i) = dirac (others i Y)) ∧
      (∀ i, r i → 𝒯.belief i (X i) = dirac (others i Y)) ∧
      ∀ i, ¬ r i → 𝒯.belief i (X i) = dirac (others i X) := by
  classical
  let 𝒮 : TypeSpace Θ fun _ => Fin 2 :=
    { nonempty := fun _ => ⟨0⟩
      payoffType := fun i k => if k = 0 then θ i else θ' i
      belief := fun i k => dirac fun _ => if k = 0 ∧ ¬ r i then 0 else 1 }
  obtain ⟨f, h1, h2⟩ := h (fun _ => 2) 𝒮
  have h3 : ∀ i (k l : Fin 2), 𝒮.belief i k = dirac (fun _ => l) →
      𝒯.belief i (f i k) = dirac (others i fun j => f j l) := by
    intro i k l hk
    rw [h2, hk, map_dirac]
    rfl
  refine ⟨fun i => f i 0, fun i => f i 1, fun i => ?_, fun i => ?_, fun i => h3 i 1 1 ?_,
    fun i hi => h3 i 0 1 ?_, fun i hi => h3 i 0 0 ?_⟩
  · rw [h1]; simp [𝒮]
  · rw [h1]; simp [𝒮]
  · simp [𝒮]
  · simp [𝒮, hi]
  · simp [𝒮, hi]

/-! ## Equilibria with prescribed strategies at the special types -/

variable [Fintype ι] [DecidableEq ι] [Fintype C] [Nonempty C]
  {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T} {P : Lottery ι}

/-- Expected utility in random dictatorship with compromise of a type who is certain of the types
`Z` of the others, if these play the pure strategies `t`. -/
theorem interimUtility_certain {σ : StrategyProfile T fun _ => CompromiseStrategy C} {i : ι}
    {x : T i} {Z : (j : ι) → T j} (hx : 𝒯.belief i x = dirac (others i Z))
    {t : ι → CompromiseStrategy C} (ht : ∀ j, j ≠ i → σ j (Z j) = dirac (t j))
    (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) =
      expect P fun j => typeUtility U 𝒯 i x (pick (Function.update t i s) j) := by
  rw [interimUtility_compromise, hx, expect_dirac]
  have h1 : independent (σ.atOthers i (others i Z)) =
      dirac (others (Θ := fun _ => CompromiseStrategy C) i t) := by
    have h2 : σ.atOthers i (others i Z) = fun j : {j // j ≠ i} => dirac (t j) :=
      funext fun j => ht j j.2
    rw [h2]
    exact independent_dirac (S := fun _ : {j // j ≠ i} => CompromiseStrategy C) fun j => t j
  rw [h1, expect_dirac, combine_others]

/-- **Equilibria with prescribed strategies.** `X` and `Y` are types as in `exists_two_types`. The
type `X i` lists the set `E i` of acceptable candidates and his true ranking.
* If `r i`, the type `X i` believes that the others are the types `Y`, who accept only their best
  candidates, and the best candidate of one of them is not in `E i`. So he does not expect an
  agreement.
* Otherwise the prescribed strategy has to be a best reply to the prescribed strategies (`hopt`).
Then there is an equilibrium in which the types `X i` play in this way, and all other types use
truthful strategies which do not list the worst candidate. -/
theorem exists_two_type_equilibrium [Nontrivial C] (h𝒯 : 𝒯.IsLocallyFinite)
    (U : (i : ι) → Θ i → StrictUtility C) (P : Lottery ι) {X Y : (i : ι) → T i} {r : ι → Prop}
    (hXY : ∀ i, X i ≠ Y i) (hY : ∀ i, 𝒯.belief i (Y i) = dirac (others i Y))
    (hr : ∀ i, r i → 𝒯.belief i (X i) = dirac (others i Y))
    (hnr : ∀ i, ¬ r i → 𝒯.belief i (X i) = dirac (others i X))
    (E : ι → {D : Finset C // D.Nonempty})
    (hE : ∀ i, r i → ∃ j, j ≠ i ∧ bestOf (typeUtility U 𝒯 j (Y j)) ∉ (E i).1)
    (hopt : ∀ i, ¬ r i → ∀ s,
      expect P (fun j => typeUtility U 𝒯 i (X i) (pick (Function.update
        (fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))) i s) j)) ≤
      expect P fun j => typeUtility U 𝒯 i (X i) (pick
        (fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))) j)) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      (∀ i, σ i (X i) = dirac (E i, rankingOf _ (typeUtility_injective U 𝒯 i (X i)))) ∧
      ∀ i x, x ≠ X i → ∀ s ∈ (σ i x).weights.support,
        IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
  classical
  let D : ι → CompromiseStrategy C :=
    fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))
  let t : ι → CompromiseStrategy C :=
    fun k => singletonStrategy (typeUtility_injective U 𝒯 k (Y k))
  let pre : (i : ι) → T i → Option (CompromiseStrategy C) := fun i x =>
    if x = Y i then some (t i) else if x = X i then some (D i) else none
  have hpreY : ∀ i, pre i (Y i) = some (t i) := fun i => by simp only [pre, ↓reduceIte]
  have hpreX : ∀ i, pre i (X i) = some (D i) := fun i => by simp only [pre, hXY i, ↓reduceIte]
  -- against the types `Y` nobody expects more than random dictatorship
  have hdev : ∀ i (u : C → ℝ), Function.Injective u → ∀ s j,
      u (pick (Function.update t i s) j) ≤ u (bestOf (if j = i then u else
        typeUtility U 𝒯 j (Y j))) := by
    intro i u hu s j
    have h := pick_le_of_singletons (i := i) (s := Function.update t i s)
      (v := fun j => if j = i then u else typeUtility U 𝒯 j (Y j)) (fun j => by
        by_cases hj : j = i
        · simpa only [hj, ↓reduceIte] using hu
        · simpa only [hj, ↓reduceIte] using typeUtility_injective U 𝒯 j (Y j)) (fun j hj => by
        rw [Function.update_of_ne hj]
        simp only [hj, ↓reduceIte, t]) j
    simpa only [↓reduceIte] using h
  obtain ⟨σ, h1, h2, h3⟩ := exists_truthful_equilibrium h𝒯 U P pre (by
    intro i x s hs σ hσ s'
    have hσY : ∀ j, σ j (Y j) = dirac (t j) := fun j => hσ j _ _ (hpreY j)
    have hσX : ∀ j, σ j (X j) = dirac (D j) := fun j => hσ j _ _ (hpreX j)
    by_cases hxY : x = Y i
    · subst hxY
      rw [hpreY, Option.some.injEq] at hs
      subst hs
      rw [interimUtility_certain (hY i) fun j _ => hσY j,
        interimUtility_certain (hY i) fun j _ => hσY j]
      refine expect_mono fun j _ => (hdev i _ (typeUtility_injective U 𝒯 i (Y i)) s' j).trans ?_
      have h4 := pick_singleton_ge (i := i) (s := t) (v := fun j => typeUtility U 𝒯 j (Y j))
        (fun j => typeUtility_injective U 𝒯 j (Y j)) (fun j => rfl) rfl j
      rw [Function.update_eq_self]
      by_cases hj : j = i
      · subst hj; simpa only [↓reduceIte] using h4
      · simpa only [hj, ↓reduceIte] using h4
    · by_cases hxX : x = X i
      · subst hxX
        rw [hpreX, Option.some.injEq] at hs
        subst hs
        by_cases hri : r i
        · rw [interimUtility_certain (hr i hri) fun j _ => hσY j,
            interimUtility_certain (hr i hri) fun j _ => hσY j]
          refine expect_mono fun j _ =>
            (hdev i _ (typeUtility_injective U 𝒯 i (X i)) s' j).trans (le_of_eq ?_)
          -- there is no agreement
          have hempty : ¬ (agreed (Function.update t i (D i))).Nonempty := by
            rintro ⟨z, hz⟩
            rw [mem_agreed] at hz
            obtain ⟨k, hk, hkE⟩ := hE i hri
            have hz1 := hz k
            have hz2 := hz i
            rw [Function.update_of_ne hk] at hz1
            rw [Function.update_self] at hz2
            exact hkE (Finset.mem_singleton.1 hz1 ▸ hz2)
          refine congrArg _ ?_
          by_cases hj : j = i
          · subst hj
            simp only [↓reduceIte]
            refine (pick_of_empty (typeUtility_injective U 𝒯 j (X j)) ?_ hempty).symm
            rw [Function.update_self]
          · simp only [hj, ↓reduceIte]
            refine (pick_of_empty (typeUtility_injective U 𝒯 j (Y j)) ?_ hempty).symm
            rw [Function.update_of_ne hj]; rfl
        · rw [interimUtility_certain (hnr i hri) fun j _ => hσX j,
            interimUtility_certain (hnr i hri) fun j _ => hσX j, Function.update_eq_self]
          exact hopt i hri s'
      · simp only [pre, hxY, hxX, ↓reduceIte, reduceCtorEq] at hs)
  refine ⟨σ, h1, fun i => h2 i _ _ (hpreX i), fun i x hx s hs => ?_⟩
  by_cases hxY : x = Y i
  · subst hxY
    rw [h2 i _ _ (hpreY i), mem_support_dirac] at hs
    subst hs
    exact ⟨singletonStrategy_truthful _, singletonStrategy_avoids _⟩
  · exact h3 i x (by simp only [pre, hxY, hx, ↓reduceIte]) s hs

omit [Fintype ι] [DecidableEq ι] in
/-- A bound for deviations from an agreement. Agent `k` reports his true ranking, and accepts only
candidates with a utility of at most `η` for the agent with the utility function `u`, whose worst
candidate is the best candidate of `k`. Then this agent expects at most the larger of `η` and the
total weight of the agents other than `k`. -/
theorem expect_pick_le {s : ι → CompromiseStrategy C} {u v : C → ℝ}
    (hv : Function.Injective v) {k : ι} (hk : (s k).2 = rankingOf v hv) {η : ℝ}
    (h1 : ∀ x ∈ (s k).1.1, u x ≤ η) (h2 : u (bestOf v) = 0) (h3 : ∀ x, u x ≤ 1)
    (h4 : 1 - P.weights k ≤ η) : expect P (fun j => u (pick s j)) ≤ η := by
  classical
  by_cases hne : (agreed s).Nonempty
  · exact (expect_mono fun j _ => h1 _ (mem_agreed.1 (pick_mem_agreed hne j) k)).trans_eq
      (expect_const _ _)
  · calc expect P (fun j => u (pick s j)) ≤ expect P fun j => 1 - if j = k then 1 else 0 := by
          refine expect_mono fun j _ => ?_
          by_cases hj : j = k
          · rw [hj, pick_of_empty hv hk hne, h2]; simp
          · simpa only [hj, ↓reduceIte, sub_zero] using h3 _
      _ = 1 - P.weights k := by rw [expect_sub, expect_const, expect_single]
      _ ≤ η := h4

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random dictatorship with compromise dominates random dictatorship

Börgers, *An Introduction to the Theory of Mechanism Design*, Propositions 10.13 and 10.15
(pp. 199-201).

* `proposition_10_13_general`, `proposition_10_15_general`: any number of agents (at least two), any
  finite number of candidates (at least three), any weights `P`, and any type space which contains
  the finite type spaces and in which every type vector lies in a finite belief-closed subset. One
  equilibrium has all the properties (`exists_compromise_equilibrium`).
* `proposition_10_13`, `proposition_10_15`: the book's case, two agents and three candidates on the
  space of finite types.
* `proposition_10_13_all_weights`: Proposition 10.13 holds also for `p = 0` and `p = 1`. So the
  claim of endnote 8 is false, see the module `RandomCompromiseLimits`.

The proofs in the book allow arbitrary equilibria in truthful strategies. Such an equilibrium can
elect the candidate whom all agents like least (`proposition_10_13_proof_printed_false` in the
module `RandomCompromiseLimits`). Therefore an equilibrium is chosen in which nobody lists his worst
candidate.

**The construction.** Agent `i₀` with a positive weight has the best candidate `a` and the worst
candidate `c`, for the others it is the other way round; all like `b` second best. The type `X i₀`
wrongly expects types `Y` of the others who accept only `c`; so he can accept `a` and `b` without a
loss. The types `X j` of the others are certain of each other and of `X i₀`; they accept `c` and
`b`. The outcome is `b`. The book uses types for which the payoff types are common certainty; this
construction fails if a weight is zero or one, see the module `RandomCompromiseNumbers`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {C : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype C]

omit [Fintype ι] [DecidableEq ι] [Fintype C] in
theorem typeUtility_eq {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T} {i : ι} {x : T i}
    {θ : Θ i} {v : StrictUtility C} (hx : 𝒯.payoffType i x = θ) (hθ : U i θ = v) :
    typeUtility U 𝒯 i x = v.1 := by
  rw [typeUtility, hx, hθ]

/-- **The equilibrium for Propositions 10.13 and 10.15.** A Bayesian equilibrium of random
dictatorship with compromise in truthful strategies in which nobody lists his worst candidate.
At some type vector `τ` the candidate `b` is chosen for sure. Nobody likes `b` best or least, but
every best candidate of an agent is the worst one of another agent. Some type gains strictly
compared with random dictatorship. -/
theorem exists_compromise_equilibrium [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      IsTruthfulProfile U 𝒯 σ ∧ AvoidsWorstProfile U 𝒯 σ ∧
      (∃ (τ : (i : ι) → T i) (b : C), (compromise P).outcomeAt σ τ = dirac b ∧
        (∀ i, ¬ IsBestCandidate (typeUtility U 𝒯 i (τ i)) b) ∧
        (∀ i, ¬ IsWorstCandidate (typeUtility U 𝒯 i (τ i)) b) ∧
        ∀ i, ∃ j, IsWorstCandidate (typeUtility U 𝒯 j (τ j))
          (bestOf (typeUtility U 𝒯 i (τ i)))) ∧
      ∃ i x, interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
          (dictatorStrategy U 𝒯 i x) <
        interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (σ i x) := by
  classical
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
  obtain ⟨i₀, hi₀⟩ := P.support_weights_nonempty
  have hp : 0 < P.weights i₀ := weights_pos_iff.2 hi₀
  have hp1 : P.weights i₀ ≤ 1 := by
    rw [← expect_single]
    exact (expect_mono fun j _ => by split_ifs <;> norm_num).trans_eq (expect_const P 1)
  set η : ℝ := 1 - P.weights i₀ / 2 with hη
  set η' : ℝ := 1 - P.weights i₀ / 3 with hη'
  obtain ⟨v, hva, hvb, hvc, hv⟩ := exists_medal_utility hab hac hbc (η := η)
    (by linarith) (by linarith)
  obtain ⟨v', hva', hvb', hvc', hv'⟩ := exists_medal_utility hab hac hbc (η := η')
    (by linarith) (by linarith)
  obtain ⟨w, hwc, hwb, hwa, hw⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := η)
    (by linarith) (by linarith)
  obtain ⟨w', hwc', hwb', hwa', hw'⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := η')
    (by linarith) (by linarith)
  choose θ hθ using fun i => hU i (if i = i₀ then v else w)
  choose θ' hθ' using fun i => hU i (if i = i₀ then v' else w')
  obtain ⟨X, Y, hXθ, hYθ, hY, hr, hnr⟩ := exists_two_types hfin θ θ' (· = i₀)
  have hX0 : typeUtility U 𝒯 i₀ (X i₀) = v.1 :=
    typeUtility_eq (hXθ i₀) (by rw [hθ]; simp only [↓reduceIte])
  have hX : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (X i) = w.1 := fun i hi =>
    typeUtility_eq (hXθ i) (by rw [hθ]; simp only [hi, ↓reduceIte])
  have hY1 : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (Y i) = w'.1 := fun i hi =>
    typeUtility_eq (hYθ i) (by rw [hθ']; simp only [hi, ↓reduceIte])
  have hbestv : IsBestCandidate v.1 a := fun x => by
    by_cases hx : x = a
    · rw [hx]
    · rw [hva]; linarith [(hv x hx).2]
  have hbestw : ∀ x, w.1 x ≤ 1 := fun x => by
    by_cases hx : x = c
    · rw [hx, hwc]
    · linarith [(hw x hx).2]
  have hbestw' : IsBestCandidate w'.1 c := fun x => by
    by_cases hx : x = c
    · rw [hx]
    · rw [hwc']; linarith [(hw' x hx).2]
  have hav : bestOf v.1 = a := (eq_bestOf v.2 hbestv).symm
  have hcw : bestOf w.1 = c := (eq_bestOf w.2 fun x => by rw [hwc]; exact hbestw x).symm
  have hcw' : bestOf w'.1 = c := (eq_bestOf w'.2 hbestw').symm
  have hworstv : IsWorstCandidate v.1 c := fun x => by
    by_cases hx : x = a
    · rw [hx, hva, hvc]; exact zero_le_one
    · rw [hvc]; exact (hv x hx).1
  have hworstw : IsWorstCandidate w.1 a := fun x => by
    by_cases hx : x = c
    · rw [hx, hwc, hwa]; exact zero_le_one
    · rw [hwa]; exact (hw x hx).1
  have hXY : ∀ i, X i ≠ Y i := by
    intro i h
    have h1 : θ i = θ' i := by rw [← hXθ, ← hYθ, h]
    have h2 : (if i = i₀ then v else w) = if i = i₀ then v' else w' := by rw [← hθ, ← hθ', h1]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hvb'] at hvb; linarith
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hwb'] at hwb; linarith
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  -- the sets of acceptable candidates
  let E : ι → {D : Finset C // D.Nonempty} := fun i =>
    if i = i₀ then ⟨{a, b}, Finset.insert_nonempty _ _⟩ else ⟨{c, b}, Finset.insert_nonempty _ _⟩
  have hE0 : ∀ x, x ∈ (E i₀).1 ↔ x = a ∨ x = b := fun x => by simp [E]
  have hE1 : ∀ i, i ≠ i₀ → ∀ x, x ∈ (E i).1 ↔ x = c ∨ x = b := fun i hi x => by simp [E, hi]
  let D : ι → CompromiseStrategy C :=
    fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))
  have hbD : ∀ j, pick D j = b := by
    have hag : ∀ x, x ∈ agreed D ↔ x = b := by
      intro x
      rw [mem_agreed]
      constructor
      · intro h
        rcases (hE0 x).1 (h i₀) with hx | hx
        · rcases (hE1 j₀ hj₀ x).1 (h j₀) with hx' | hx'
          · exact absurd (hx.symm.trans hx') hac
          · exact hx'
        · exact hx
      · rintro rfl i
        by_cases hi : i = i₀
        · rw [hi]; exact (hE0 x).2 (Or.inr rfl)
        · exact (hE1 i hi x).2 (Or.inr rfl)
    intro j
    exact (hag _).1 (pick_mem_agreed ⟨b, (hag b).2 rfl⟩ j)
  obtain ⟨σ, hσ, hσX, hσo⟩ := exists_two_type_equilibrium (P := P) (r := (· = i₀)) h𝒯 U hXY hY hr
    hnr E (by
      rintro i rfl
      refine ⟨j₀, hj₀, ?_⟩
      rw [hY1 j₀ hj₀, hcw', hE0]
      rintro (h | h)
      · exact hac h.symm
      · exact hbc h.symm) (by
      intro i hi s
      have h1 : expect P (fun j => typeUtility U 𝒯 i (X i) (pick D j)) = η := by
        rw [hX i hi]
        simp only [hbD, hwb, expect_const]
      refine le_trans ?_ h1.ge
      rw [hX i hi]
      refine expect_pick_le (typeUtility_injective U 𝒯 i₀ (X i₀)) (k := i₀) ?_ ?_ ?_ hbestw ?_
      · rw [Function.update_of_ne (Ne.symm hi)]
      · intro x hx
        rw [Function.update_of_ne (Ne.symm hi)] at hx
        rcases (hE0 x).1 hx with rfl | rfl
        · rw [hwa]; linarith
        · rw [hwb]
      · rw [hX0, hav, hwa]
      · linarith)
  have htr : ∀ i x, ∀ s ∈ (σ i x).weights.support,
      IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
    intro i x s hs
    by_cases hx : x = X i
    · subst hx
      rw [hσX, mem_support_dirac] at hs
      subst hs
      by_cases hi : i = i₀
      · subst hi
        refine ⟨⟨?_, rfl⟩, ?_⟩
        · change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
          rw [hX0, hav]; exact (hE0 a).2 (Or.inl rfl)
        · change worstOf (typeUtility U 𝒯 i (X i)) ∉ (E i).1
          rw [hX0, ← eq_worstOf v.2 hworstv]
          exact fun h => ((hE0 c).1 h).elim (fun h => hac h.symm) fun h => hbc h.symm
      · refine ⟨⟨?_, rfl⟩, ?_⟩
        · change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
          rw [hX i hi, hcw]; exact (hE1 i hi c).2 (Or.inl rfl)
        · change worstOf (typeUtility U 𝒯 i (X i)) ∉ (E i).1
          rw [hX i hi, ← eq_worstOf w.2 hworstw]
          exact fun h => ((hE1 i hi a).1 h).elim (fun h => hac h) fun h => hab h
    · exact hσo i x hx s hs
  have hout : (compromise P).outcomeAt σ X = dirac b := by
    rw [outcomeAt_of_dirac hσX]
    refine lottery_ext_expect fun f => ?_
    rw [expect_compromise, expect_dirac]
    exact (expect_congr fun j _ => by rw [hbD]).trans (expect_const _ _)
  refine ⟨σ, hσ, fun i x s hs => (htr i x s hs).1, fun i x s hs => (htr i x s hs).2,
    ⟨X, b, hout, fun i h => ?_, fun i h => ?_, fun i => ?_⟩, j₀, X j₀, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      have := h a
      rw [hX0, hva, hvb] at this; linarith
    · have := h c
      rw [hX i hi, hwc, hwb] at this; linarith
  · by_cases hi : i = i₀
    · subst hi
      have := h c
      rw [hX0, hvc, hvb] at this; linarith
    · have := h a
      rw [hX i hi, hwa, hwb] at this; linarith
  · by_cases hi : i = i₀
    · subst hi
      exact ⟨j₀, by rw [hX0, hav, hX j₀ hj₀]; exact hworstw⟩
    · exact ⟨i₀, by rw [hX i hi, hcw, hX0]; exact hworstv⟩
  · have h1 : interimUtility (votingUtility U) 𝒯 (compromise P) σ j₀ (X j₀) (σ j₀ (X j₀)) = η := by
      rw [interimUtility_voting_self, hnr j₀ hj₀, expect_dirac, combine_self, hout, expect_dirac,
        hX j₀ hj₀, hwb]
    have h2 : interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) j₀ (X j₀)
        (dictatorStrategy U 𝒯 j₀ (X j₀)) = 1 - P.weights i₀ := by
      rw [interimUtility_dictatorship, hnr j₀ hj₀, expect_dirac, combine_self, hX j₀ hj₀,
        ← expect_single P i₀, ← expect_const P 1, ← expect_sub]
      refine expect_congr fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj
        rw [hX0, hav, hwa]; simp
      · rw [hX j hj, hcw, hwc]; simp [hj]
    rw [h1, h2]
    linarith

/-! ## Propositions 10.13 and 10.15 -/

/-- **Propositions 10.13 and 10.15** (Börgers, pp. 199-201) for any number of agents (at least two),
any finite number of candidates (at least three) and any weights `P`: one Bayesian equilibrium of
random dictatorship with compromise is in truthful strategies, is ranked above random dictatorship
by interim Pareto welfare and by ex post equity, and satisfies positive and negative unanimity. -/
theorem proposition_10_13_15_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 (compromise P) σ
        (dictatorship P) (dictatorStrategy U 𝒯) ∧
      RanksAbove (equityWelfare U) 𝒯 (compromise P) σ (dictatorship P) (dictatorStrategy U 𝒯) ∧
      PositiveUnanimity U 𝒯 (compromise P) σ ∧ NegativeUnanimity U 𝒯 (compromise P) σ := by
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨σ, h1, h2, h3, ⟨τ, b, h4, h5, h6, h7⟩, h8⟩ :=
    exists_compromise_equilibrium h𝒯 hfin hC hU P
  refine ⟨σ, h1, h2, ranksAbove_interim_iff.2
    ⟨fun i x => claim_10_11_truthful_interim h1 h2 i x, h8⟩,
    ranksAbove_equity_iff.2 ⟨truthful_equity h2 h3, τ, ?_⟩, truthful_positiveUnanimity h2,
    truthful_negativeUnanimity h2 h3⟩
  obtain ⟨i, -⟩ := P.support_weights_nonempty
  rw [h4, expect_dirac, equityOf_eq_half (v := fun i => typeUtility U 𝒯 i (τ i)) (h5 i) h6,
    expect_dictatorship, expect_congr (g := fun _ => 0) fun j _ => ?_, expect_const]
  · norm_num
  · obtain ⟨k, hk⟩ := h7 j
    exact equityOf_eq_zero (fun i => typeUtility_injective U 𝒯 i (τ i)) hk

/-- **Proposition 10.13** (Börgers, p. 199) for any number of agents and candidates and any weights:
see `proposition_10_13_15_general`. -/
theorem proposition_10_13_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 (compromise P) σ
        (dictatorship P) (dictatorStrategy U 𝒯) ∧
      PositiveUnanimity U 𝒯 (compromise P) σ ∧ NegativeUnanimity U 𝒯 (compromise P) σ :=
  (proposition_10_13_15_general h𝒯 hfin hC hU P).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **Proposition 10.15** (Börgers, p. 200) for any number of agents and candidates and any weights.
The book does not know whether the result holds for more than three candidates (p. 195). It does. -/
theorem proposition_10_15_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (equityWelfare U) 𝒯 (compromise P) σ (dictatorship P) (dictatorStrategy U 𝒯) :=
  (proposition_10_13_15_general h𝒯 hfin hC hU P).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- **Proposition 10.13 for all weights** `p ∈ [0, 1]`, also for the deterministic dictatorships
`p = 0` and `p = 1`. Two agents, three candidates, the space of finite types. -/
theorem proposition_10_13_all_weights {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ ∧
      NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ :=
  proposition_10_13_general finiteTypes_isLocallyFinite finiteTypes_containsFiniteSpaces (by simp)
    hU _

/-- **Proposition 10.13** (Börgers, p. 199). Two agents, three candidates, and the space of finite
types. For every `p ∈ (0, 1)`, `p`-random dictatorship with compromise has a Bayesian equilibrium
which interim Pareto dominates `p`-random dictatorship and satisfies positive and negative
unanimity. The equilibrium is in truthful strategies. -/
theorem proposition_10_13 {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0.le h1.le)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ)
        (compromise (bookWeights p h0.le h1.le)) σ
        (dictatorship (bookWeights p h0.le h1.le)) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0.le h1.le)) σ ∧
      NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0.le h1.le)) σ :=
  proposition_10_13_all_weights hΘ hU h0.le h1.le

/-- **Proposition 10.15** (Börgers, p. 200). Two agents, three candidates, and the space of finite
types. For every `p ∈ [0, 1]`, `p`-random dictatorship with compromise has a Bayesian equilibrium in
truthful strategies which dominates `p`-random dictatorship in terms of ex post equity. -/
theorem proposition_10_15 {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (equityWelfare U) (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) :=
  proposition_10_15_general finiteTypes_isLocallyFinite finiteTypes_containsFiniteSpaces (by simp)
    hU _

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two steps of the book which need a correction

Börgers, *An Introduction to the Theory of Mechanism Design*, the proofs of Propositions 10.13 and
10.15 (pp. 199-201) and endnote 8 (p. 197).

* `exists_truthful_equilibrium_worst`: random dictatorship with compromise has a Bayesian
  equilibrium in truthful strategies in which, for some types, the candidate whom all agents like
  least is chosen for sure. Such an equilibrium violates negative unanimity and does not dominate
  random dictatorship in terms of ex post equity (`proposition_10_13_proof_printed_false`,
  `proposition_10_15_proof_printed_false`). So the equilibrium outside the special types must not be
  arbitrary, as the proofs in the book say.
* `endnote_8_printed_false`: also a deterministic dictatorship is dominated in terms of interim
  Pareto welfare, on the space of finite types. `endnote_8_common_prior`: it is not dominated on
  type spaces with a common prior.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {C : Type*} [Fintype ι] [DecidableEq ι]

/-! ## An equilibrium which elects the worst candidate -/

/-- A Bayesian equilibrium in truthful strategies which elects, for some types, the candidate whom
all agents like least. Agent `i₀` likes `a` best and accepts `a` and `c`; the others like `b` best
and accept `b` and `c`; all like `c` least. Everybody wrongly believes that the others accept only
their best candidates, so nobody expects an agreement on `c`. -/
theorem exists_truthful_equilibrium_worst [Fintype C] [Nontrivial ι] [Nonempty C]
    {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces)
    (hC : 3 ≤ Fintype.card C) {U : (i : ι) → Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      ∃ (τ : (i : ι) → T i) (c : C), (∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) c) ∧
        (∃ i j, bestOf (typeUtility U 𝒯 i (τ i)) ≠ bestOf (typeUtility U 𝒯 j (τ j))) ∧
        (compromise P).outcomeAt σ τ = dirac c := by
  classical
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
  obtain ⟨i₀, -⟩ := P.support_weights_nonempty
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  -- a utility function with the best candidate `x`, the worst candidate `c` and the parameter `η`
  have hmed : ∀ x y, x ≠ y → x ≠ c → y ≠ c → ∀ η : ℝ, 0 < η → η < 1 → ∃ v : StrictUtility C,
      v.1 y = η ∧ bestOf v.1 = x ∧ IsWorstCandidate v.1 c := by
    intro x y hxy hxc hyc η h0 h1
    obtain ⟨v, hvx, hvy, hvc, hv⟩ := exists_medal_utility hxy hxc hyc h0 h1
    refine ⟨v, hvy, (eq_bestOf v.2 fun z => ?_).symm, fun z => ?_⟩
    · by_cases hz : z = x
      · rw [hz]
      · rw [hvx]; linarith [(hv z hz).2]
    · rw [hvc]
      by_cases hz : z = x
      · rw [hz, hvx]; exact zero_le_one
      · exact (hv z hz).1
  obtain ⟨v, hv1, hv2, hv3⟩ := hmed a b hab hac hbc (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨v', hv1', hv2', hv3'⟩ := hmed a b hab hac hbc (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨w, hw1, hw2, hw3⟩ := hmed b a hab.symm hbc hac (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨w', hw1', hw2', hw3'⟩ := hmed b a hab.symm hbc hac (1 / 3) (by norm_num) (by norm_num)
  choose θ hθ using fun i => hU i (if i = i₀ then v else w)
  choose θ' hθ' using fun i => hU i (if i = i₀ then v' else w')
  obtain ⟨X, Y, hXθ, hYθ, hY, hr, hnr⟩ := exists_two_types hfin θ θ' fun _ => True
  have hX0 : typeUtility U 𝒯 i₀ (X i₀) = v.1 :=
    typeUtility_eq (hXθ i₀) (by rw [hθ]; simp only [↓reduceIte])
  have hX : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (X i) = w.1 := fun i hi =>
    typeUtility_eq (hXθ i) (by rw [hθ]; simp only [hi, ↓reduceIte])
  have hY0 : typeUtility U 𝒯 i₀ (Y i₀) = v'.1 :=
    typeUtility_eq (hYθ i₀) (by rw [hθ']; simp only [↓reduceIte])
  have hY1 : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (Y i) = w'.1 := fun i hi =>
    typeUtility_eq (hYθ i) (by rw [hθ']; simp only [hi, ↓reduceIte])
  have hXY : ∀ i, X i ≠ Y i := by
    intro i h
    have h1 : θ i = θ' i := by rw [← hXθ, ← hYθ, h]
    have h2 : (if i = i₀ then v else w) = if i = i₀ then v' else w' := by rw [← hθ, ← hθ', h1]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hv1'] at hv1; norm_num at hv1
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hw1'] at hw1; norm_num at hw1
  let E : ι → {D : Finset C // D.Nonempty} := fun i =>
    if i = i₀ then ⟨{a, c}, Finset.insert_nonempty _ _⟩ else ⟨{b, c}, Finset.insert_nonempty _ _⟩
  have hE0 : ∀ x, x ∈ (E i₀).1 ↔ x = a ∨ x = c := fun x => by simp [E]
  have hE1 : ∀ i, i ≠ i₀ → ∀ x, x ∈ (E i).1 ↔ x = b ∨ x = c := fun i hi x => by simp [E, hi]
  obtain ⟨σ, hσ, hσX, hσo⟩ := exists_two_type_equilibrium (P := P) (r := fun _ => True) h𝒯 U hXY hY
    hr hnr E (by
      intro i _
      by_cases hi : i = i₀
      · subst hi
        refine ⟨j₀, hj₀, ?_⟩
        rw [hY1 j₀ hj₀, hw2', hE0]
        rintro (h | h)
        · exact hab h.symm
        · exact hbc h
      · refine ⟨i₀, Ne.symm hi, ?_⟩
        rw [hY0, hv2', hE1 i hi]
        rintro (h | h)
        · exact hab h
        · exact hac h) (fun i hi => absurd trivial hi)
  refine ⟨σ, hσ, fun i x s hs => ?_, X, c, fun i => ?_, ⟨i₀, j₀, ?_⟩, ?_⟩
  · by_cases hx : x = X i
    · subst hx
      rw [hσX, mem_support_dirac] at hs
      subst hs
      refine ⟨?_, rfl⟩
      change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
      by_cases hi : i = i₀
      · subst hi
        rw [hX0, hv2]; exact (hE0 a).2 (Or.inl rfl)
      · rw [hX i hi, hw2]; exact (hE1 i hi b).2 (Or.inl rfl)
    · exact (hσo i x hx s hs).1
  · by_cases hi : i = i₀
    · subst hi
      rw [hX0]; exact hv3
    · rw [hX i hi]; exact hw3
  · rw [hX0, hv2, hX j₀ hj₀, hw2]
    exact hab
  · rw [outcomeAt_of_dirac hσX]
    refine lottery_ext_expect fun f => ?_
    rw [expect_compromise, expect_dirac]
    refine (expect_congr fun j _ => ?_).trans (expect_const _ _)
    set D : ι → CompromiseStrategy C :=
      fun i => (E i, rankingOf _ (typeUtility_injective U 𝒯 i (X i)))
    have hag : ∀ x, x ∈ agreed D ↔ x = c := by
      intro x
      rw [mem_agreed]
      constructor
      · intro h
        rcases (hE0 x).1 (h i₀) with hx | hx
        · rcases (hE1 j₀ hj₀ x).1 (h j₀) with hx' | hx'
          · exact absurd (hx.symm.trans hx') hab
          · exact hx'
        · exact hx
      · rintro rfl i
        by_cases hi : i = i₀
        · rw [hi]; exact (hE0 x).2 (Or.inr rfl)
        · exact (hE1 i hi x).2 (Or.inr rfl)
    rw [(hag _).1 (pick_mem_agreed ⟨c, (hag c).2 rfl⟩ j)]

/-- **A step of the proof of Proposition 10.13 is false** (Börgers, p. 199): the proof lets the
players play any Bayesian equilibrium in truthful strategies outside the special types. On the
space of finite types there is an equilibrium in truthful strategies which violates negative
unanimity. -/
theorem proposition_10_13_proof_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      ¬ NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ := by
  classical
  obtain ⟨σ, h2, h3, τ, c, h4, -, h5⟩ := exists_truthful_equilibrium_worst
    (finiteTypes_isLocallyFinite (hΘ := hΘ)) finiteTypes_containsFiniteSpaces (by simp) hU
    (bookWeights p h0 h1)
  refine ⟨σ, h2, h3, fun h => ?_⟩
  have h6 := h τ c h4
  rw [h5, ← expect_single, expect_dirac] at h6
  simp at h6

/-- **A step of the proof of Proposition 10.15 is false** (Börgers, p. 200): the proof claims that
all truthful strategies give at least the ex post equity of random dictatorship at every type
vector. On the space of finite types there is an equilibrium in truthful strategies which gives
strictly less at some type vector, so it does not dominate random dictatorship. -/
theorem proposition_10_15_proof_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      (∃ τ, expect ((compromise (bookWeights p h0 h1)).outcomeAt σ τ)
          (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 0 ∧
        expect ((dictatorship (bookWeights p h0 h1)).outcomeAt
          (dictatorStrategy U (finiteTypes hΘ)) τ)
          (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 1 / 2) ∧
      ¬ RanksAbove (equityWelfare U) (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) := by
  obtain ⟨σ, h2, h3, τ, c, h4, ⟨i, j, hij⟩, h5⟩ := exists_truthful_equilibrium_worst
    (finiteTypes_isLocallyFinite (hΘ := hΘ)) finiteTypes_containsFiniteSpaces (by simp) hU
    (bookWeights p h0 h1)
  have hinj := fun i => typeUtility_injective U (finiteTypes hΘ) i (τ i)
  have h6 : expect ((compromise (bookWeights p h0 h1)).outcomeAt σ τ)
      (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 0 := by
    rw [h5, expect_dirac]
    exact equityOf_eq_zero hinj (h4 0)
  have h7 : expect ((dictatorship (bookWeights p h0 h1)).outcomeAt
      (dictatorStrategy U (finiteTypes hΘ)) τ)
      (equityOf fun i => typeUtility U (finiteTypes hΘ) i (τ i)) = 1 / 2 := by
    rw [expect_dictatorship]
    refine (expect_congr fun k _ => ?_).trans (expect_const _ _)
    have h8 : ∃ l, ¬ IsBestCandidate (typeUtility U (finiteTypes hΘ) l (τ l))
        (bestOf (typeUtility U (finiteTypes hΘ) k (τ k))) := by
      by_contra! h
      exact hij ((eq_bestOf (hinj i) (h i)).symm.trans (eq_bestOf (hinj j) (h j)))
    obtain ⟨l, hl⟩ := h8
    refine equityOf_eq_half hl fun m hm => ?_
    refine worst_ne_best (hinj k) (h4 k) (bestOf_spec _) ?_
    rw [eq_worstOf (hinj m) (h4 m), ← eq_worstOf (hinj m) hm]
  refine ⟨σ, h2, h3, ⟨τ, h6, h7⟩, fun h => ?_⟩
  have h8 := (ranksAbove_equity_iff.1 h).1 τ
  rw [h6, h7] at h8
  norm_num at h8

/-! ## Endnote 8: deterministic dictatorship -/

/-- **Endnote 8 is false** (Börgers, p. 197). The note says that no mechanism is ranked above a
deterministic dictatorship (`p = 1`) by a designer with interim Pareto welfare. On the space of
finite types the mechanism of Definition 10.20 with `p = 1` has a Bayesian equilibrium which is
ranked above it: agent 1 may accept a compromise because he wrongly believes that agent 2 will
refuse it. -/
theorem endnote_8_printed_false {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i)) :
    ∃ (M : Mechanism (fun _ : Fin 2 => CompromiseStrategy (Fin 3)) (Fin 3))
      (σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3)),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) M σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ) M σ
        (dictatorship (bookWeights 1 zero_le_one le_rfl)) (dictatorStrategy U (finiteTypes hΘ)) :=
  let ⟨σ, h⟩ := proposition_10_13_all_weights hΘ hU zero_le_one le_rfl
  ⟨_, σ, h.1, h.2.2.1⟩

theorem expect_eq_of_ge {X : Type*} {μ : Lottery X} {f : X → ℝ} {m : ℝ} (h : ∀ x, f x ≤ m)
    (hm : m ≤ expect μ f) : ∀ x ∈ μ.weights.support, f x = m := by
  intro x hx
  by_contra hne
  have := expect_lt (g := fun _ => m) (fun y _ => h y) hx (lt_of_le_of_ne (h x) hne)
  rw [expect_const] at this
  exact absurd hm (not_le.2 this)

/-- **Endnote 8, corrected** (Börgers, p. 197). On a type space with a common prior no mechanism
with any strategies interim Pareto dominates the dictatorship of an agent `i₀`: types who consider
each other possible agree about this, so whenever another agent expects to gain, the dictator
loses. -/
theorem endnote_8_common_prior [Finite C] [Nonempty C] {S : ι → Type*} {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.HasCommonPrior) (U : (i : ι) → Θ i → StrictUtility C) (i₀ : ι) (M : Mechanism S C)
    (σ : StrategyProfile T S) :
    ¬ RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship (dirac i₀)) (dictatorStrategy U 𝒯) := by
  rw [ranksAbove_interim_iff]
  rintro ⟨hall, j, x, hlt⟩
  obtain ⟨μ, hμ, hμb⟩ := h𝒯
  refine hlt.ne ?_
  have hRD : ∀ τ, (dictatorship (dirac i₀)).outcomeAt (dictatorStrategy U 𝒯) τ =
      dirac (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := by
    intro τ
    refine lottery_ext_expect fun f => ?_
    rw [expect_dictatorship, expect_dirac, expect_dirac]
  -- the outcomes which type `y` of the dictator considers possible
  have h1 : ∀ τ : (i : ι) → T i, μ.weights τ ≠ 0 →
      M.outcomeAt σ τ = dirac (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := by
    intro τ hτ
    have h2 := hall i₀ (τ i₀)
    rw [interimUtility_voting_self, interimUtility_voting_self] at h2
    simp only [hRD, combine_same, expect_dirac, expect_const] at h2
    have hle : ∀ η, expect (M.outcomeAt σ (combine i₀ (τ i₀) η)) (typeUtility U 𝒯 i₀ (τ i₀)) ≤
        typeUtility U 𝒯 i₀ (τ i₀) (bestOf (typeUtility U 𝒯 i₀ (τ i₀))) := fun η =>
      (expect_mono fun y _ => bestOf_spec _ y).trans_eq (expect_const _ _)
    have hs : others i₀ τ ∈ (𝒯.belief i₀ (τ i₀)).weights.support := by
      rw [Finsupp.mem_support_iff, hμb]
      exact div_ne_zero hτ (hμ _ _).ne'
    have h3 := expect_eq_of_ge hle h2 _ hs
    rw [combine_self] at h3
    refine eq_dirac_of_support fun y hy => typeUtility_injective U 𝒯 i₀ (τ i₀) ?_
    exact expect_eq_of_ge (fun z => bestOf_spec _ z) h3.ge y hy
  rw [interimUtility_voting_self, interimUtility_voting_self]
  refine expect_congr fun η hη => ?_
  rw [hRD, h1]
  have h2 := hμb j (combine j x η)
  rw [combine_same, others_combine] at h2
  intro h
  rw [h, zero_div] at h2
  exact Finsupp.mem_support_iff.1 hη h2

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The example in the proofs of Propositions 10.13 and 10.15

Börgers, *An Introduction to the Theory of Mechanism Design*, pp. 199-201. Candidates `a = 0`,
`b = 1`, `c = 2`. Player 1 has the utilities `1, η, 0` and player 2 the utilities `0, η, 1`; the
payoff types are common certainty. Player 1 accepts `{a, b}` and player 2 accepts `{c, b}`.

* `claim_10_11_agreement_outcome`: the outcome is `b` for sure.
* `claim_10_11_agreement_preferred_iff`, `claim_10_11_agreement_equilibrium_iff`: both players
  prefer `b` to random dictatorship exactly if `η > max p (1 - p)`, and the strategies are an
  equilibrium exactly if `η ≥ max p (1 - p)`. The book asks only for `η > 1 / 2`; this is not enough
  (`claim_10_11_agreement_printed_false`), and for `p = 0` and `p = 1` no `η` is large enough
  (`claim_10_11_agreement_degenerate`).
* `claim_10_11_agreement_equity`: ex post equity is one half for `b`, and zero for random
  dictatorship.
* The cases in the proof of Proposition 10.15: `claim_10_11_common_best`,
  `claim_10_11_common_worst`, `claim_10_11_top_is_bottom`; two printed statements which are false:
  `claim_10_11_half_printed_false`, `claim_10_11_zero_welfare_printed_false`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

/-! ## The payoff types -/

/-- The utility function with the values `x, y, z` for the candidates `a, b, c`. -/
def threeUtility (x y z : ℝ) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) : StrictUtility (Fin 3) :=
  ⟨![x, y, z], by
    intro i j hij
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- The payoff types `θ₁*(η)` and `θ₂*(η)` (Börgers, p. 199). -/
def agreementPayoffs (η : ℝ) (h0 : 0 < η) (h1 : η < 1) : (_ : Fin 2) → StrictUtility (Fin 3) :=
  ![threeUtility 1 η 0 ⟨h1.ne', one_ne_zero, h0.ne'⟩,
    threeUtility 0 η 1 ⟨h0.ne, zero_ne_one, h1.ne⟩]

/-- A type space in which the payoff types `v` are common certainty. -/
noncomputable abbrev certaintySpace (v : (_ : Fin 2) → StrictUtility (Fin 3)) :
    TypeSpace (fun _ : Fin 2 => StrictUtility (Fin 3)) fun _ => Fin 1 := singletonSpace v

/-- Payoff types are utility functions. -/
def ownUtility : (i : Fin 2) → StrictUtility (Fin 3) → StrictUtility (Fin 3) := fun _ v => v

/-- The strategies with the sets `E i` of acceptable candidates and true rankings. -/
noncomputable def listProfile (v : (_ : Fin 2) → StrictUtility (Fin 3))
    (E : Fin 2 → {D : Finset (Fin 3) // D.Nonempty}) :
    StrategyProfile (fun _ : Fin 2 => Fin 1) fun _ => CompromiseStrategy (Fin 3) :=
  fun i _ => dirac (E i, rankingOf (v i).1 (v i).2)

/-- The sets `{a, b}` and `{c, b}` (Börgers, p. 199). -/
def agreementSets : Fin 2 → {D : Finset (Fin 3) // D.Nonempty} :=
  ![⟨{0, 1}, Finset.insert_nonempty _ _⟩, ⟨{2, 1}, Finset.insert_nonempty _ _⟩]

variable {η p : ℝ}

/-- The best candidate of a utility function on three candidates. -/
theorem bestOf_eq {v : StrictUtility (Fin 3)} {x : Fin 3} (h : ∀ y, v.1 y ≤ v.1 x) :
    bestOf v.1 = x := (eq_bestOf v.2 h).symm

theorem best_first (h0 : 0 < η) (h1 : η < 1) : bestOf (agreementPayoffs η h0 h1 0).1 = 0 := by
  refine bestOf_eq fun y => ?_
  fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]

theorem best_second (h0 : 0 < η) (h1 : η < 1) : bestOf (agreementPayoffs η h0 h1 1).1 = 2 := by
  refine bestOf_eq fun y => ?_
  fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]

/-- In the example every dictator chooses `b`. -/
theorem pick_agreement (v : (_ : Fin 2) → StrictUtility (Fin 3)) (j : Fin 2) :
    pick (fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) j = 1 := by
  have hag : ∀ x, x ∈ agreed (fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) ↔ x = 1 := by
    intro x
    rw [mem_agreed, Fin.forall_fin_two]
    change x ∈ ({0, 1} : Finset (Fin 3)) ∧ x ∈ ({2, 1} : Finset (Fin 3)) ↔ _
    fin_cases x <;> decide
  exact (hag _).1 (pick_mem_agreed ⟨1, (hag 1).2 rfl⟩ j)

/-- **The outcome of the example** (Börgers, p. 199): `b` is chosen for sure. -/
theorem claim_10_11_agreement_outcome (v : (_ : Fin 2) → StrictUtility (Fin 3))
    (P : Lottery (Fin 2)) (τ : Fin 2 → Fin 1) :
    (compromise P).outcomeAt (listProfile v agreementSets) τ = dirac 1 := by
  rw [outcomeAt_of_dirac (σ := listProfile v agreementSets)
    (s := fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) fun _ => rfl]
  refine lottery_ext_expect fun f => ?_
  rw [expect_compromise, expect_dirac]
  exact (expect_congr fun j _ => by rw [pick_agreement]).trans (expect_const _ _)

/-- Expected utility in the example. -/
theorem agreement_utility (h0 : 0 < η) (h1 : η < 1) (P : Lottery (Fin 2)) (i : Fin 2) :
    interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise P) (listProfile (agreementPayoffs η h0 h1) agreementSets) i 0
      (listProfile (agreementPayoffs η h0 h1) agreementSets i 0) = η := by
  rw [interimUtility_voting_self]
  simp only [claim_10_11_agreement_outcome, expect_dirac, expect_const]
  change (agreementPayoffs η h0 h1 i).1 1 = η
  fin_cases i <;> rfl

/-- Expected utility from random dictatorship in the example: `p` for player 1 and `1 - p` for
player 2. -/
theorem agreement_dictatorship (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 2) :
    interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (dictatorship (bookWeights p hp0 hp1))
      (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) i 0
      (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) i 0) =
        ![p, 1 - p] i := by
  rw [interimUtility_dictatorship]
  simp only [expect_bookWeights]
  change expect _ (fun _ => p * (agreementPayoffs η h0 h1 i).1 (bestOf
    (agreementPayoffs η h0 h1 0).1) + (1 - p) * (agreementPayoffs η h0 h1 i).1 (bestOf
    (agreementPayoffs η h0 h1 1).1)) = _
  rw [expect_const, best_first, best_second]
  fin_cases i <;> simp [agreementPayoffs, threeUtility]

/-- **A claim in the proof of Proposition 10.13, corrected** (Börgers, p. 199). Both players
strictly prefer the outcome `b` to `p`-random dictatorship exactly if `η > max p (1 - p)`. -/
theorem claim_10_11_agreement_preferred_iff (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ i, interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
        (dictatorship (bookWeights p hp0 hp1))
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) i 0
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) i 0) <
      interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
        (compromise (bookWeights p hp0 hp1))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) i 0
        (listProfile (agreementPayoffs η h0 h1) agreementSets i 0)) ↔ max p (1 - p) < η := by
  simp only [agreement_utility, agreement_dictatorship, Fin.forall_fin_two, max_lt_iff]
  rfl

/-- **A claim in the proof of Proposition 10.13, corrected** (Börgers, p. 199). The strategies
`{a, b}` and `{c, b}` with true rankings are a Bayesian equilibrium exactly if
`η ≥ max p (1 - p)`. -/
theorem claim_10_11_agreement_equilibrium_iff (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    IsBayesianEquilibrium (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise (bookWeights p hp0 hp1))
      (listProfile (agreementPayoffs η h0 h1) agreementSets) ↔ max p (1 - p) ≤ η := by
  constructor
  · intro h
    have ht : IsTruthfulProfile ownUtility (certaintySpace (agreementPayoffs η h0 h1))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) := by
      intro i x s hs
      rw [listProfile, mem_support_dirac] at hs
      subst hs
      refine ⟨?_, rfl⟩
      change bestOf (agreementPayoffs η h0 h1 i).1 ∈ (agreementSets i).1
      fin_cases i
      · change bestOf (agreementPayoffs η h0 h1 0).1 ∈ ({0, 1} : Finset (Fin 3))
        rw [best_first]; decide
      · change bestOf (agreementPayoffs η h0 h1 1).1 ∈ ({2, 1} : Finset (Fin 3))
        rw [best_second]; decide
    have h2 := fun i => claim_10_11_truthful_interim h ht i 0
    simp only [agreement_utility, agreement_dictatorship] at h2
    exact max_le (h2 0) (h2 1)
  · intro h
    obtain ⟨h2, h3⟩ := max_le_iff.1 h
    rw [isBayesianEquilibrium_iff_pure]
    intro i x s
    obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [agreement_utility, interimUtility_certain (Z := fun _ => 0)
      (t := fun i => (agreementSets i, rankingOf (agreementPayoffs η h0 h1 i).1
        (agreementPayoffs η h0 h1 i).2)) rfl fun _ _ => rfl]
    fin_cases i
    · refine expect_pick_le (agreementPayoffs η h0 h1 1).2 (k := 1) rfl ?_ ?_ ?_ ?_
      · intro x hx
        change x ∈ ({2, 1} : Finset (Fin 3)) at hx
        change (agreementPayoffs η h0 h1 0).1 x ≤ η
        fin_cases x
        · exact absurd hx (by decide)
        · exact le_rfl
        · exact h0.le
      · rw [best_second]; rfl
      · intro x
        change (agreementPayoffs η h0 h1 0).1 x ≤ 1
        fin_cases x <;> simp [agreementPayoffs, threeUtility, h1.le]
      · change 1 - (1 - p) ≤ η
        linarith
    · refine expect_pick_le (agreementPayoffs η h0 h1 0).2 (k := 0) rfl ?_ ?_ ?_ ?_
      · intro x hx
        change x ∈ ({0, 1} : Finset (Fin 3)) at hx
        change (agreementPayoffs η h0 h1 1).1 x ≤ η
        fin_cases x
        · exact h0.le
        · exact le_rfl
        · exact absurd hx (by decide)
      · rw [best_first]; rfl
      · intro x
        change (agreementPayoffs η h0 h1 1).1 x ≤ 1
        fin_cases x <;> simp [agreementPayoffs, threeUtility, h1.le]
      · exact h3

/-- **The printed condition `1/2 < η < 1` is not enough** (Börgers, p. 199). For `p = 9/10` and
`η = 3/5` the strategies of the proof are not an equilibrium, and player 1 prefers random
dictatorship to `b`. -/
theorem claim_10_11_agreement_printed_false :
    ∃ (p η : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 < η) (h1 : η < 1), 1 / 2 < η ∧
      ¬ IsBayesianEquilibrium (votingUtility ownUtility)
        (certaintySpace (agreementPayoffs η h0 h1)) (compromise (bookWeights p hp0.le hp1.le))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) ∧
      interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
          (compromise (bookWeights p hp0.le hp1.le))
          (listProfile (agreementPayoffs η h0 h1) agreementSets) 0 0
          (listProfile (agreementPayoffs η h0 h1) agreementSets 0 0) <
        interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
          (dictatorship (bookWeights p hp0.le hp1.le))
          (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) 0 0
          (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) 0 0) := by
  refine ⟨9 / 10, 3 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [claim_10_11_agreement_equilibrium_iff]
    norm_num
  · rw [agreement_utility, agreement_dictatorship]
    norm_num

/-- For `p = 0` and `p = 1`, which Proposition 10.15 includes, the strategies of the proof are not
an equilibrium for any `η < 1` (Börgers, p. 200). -/
theorem claim_10_11_agreement_degenerate (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p = 0 ∨ p = 1) :
    ¬ IsBayesianEquilibrium (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise (bookWeights p hp0 hp1))
      (listProfile (agreementPayoffs η h0 h1) agreementSets) := by
  rw [claim_10_11_agreement_equilibrium_iff, max_le_iff]
  rintro ⟨h2, h3⟩
  rcases hp with rfl | rfl <;> linarith

/-- **The types of the example in the space of finite types** (Börgers, p. 199): the finite types
with common certainty of the payoff types `v` form a belief-closed subset with one type of each
player. It is minimal: no other belief-closed subset with at least one type is contained in it. -/
theorem claim_10_11_minimal_closed {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    (v : (i : Fin 2) → Θ i) :
    (finiteTypes hΘ).IsBeliefClosed (fun i => {toFiniteType (singletonSpace v) i 0}) ∧
      ∀ D : (i : Fin 2) → Set (FiniteType Θ i), (finiteTypes hΘ).IsBeliefClosed D →
        (∀ i, D i ⊆ {toFiniteType (singletonSpace v) i 0}) → (∃ i, (D i).Nonempty) →
          D = fun i => {toFiniteType (singletonSpace v) i 0} := by
  have h1 : (fun i => Set.range (toFiniteType (singletonSpace v) i)) =
      fun i => {toFiniteType (singletonSpace v) i 0} := by
    funext i
    ext y
    rw [Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_one]
    exact eq_comm
  refine ⟨h1 ▸ isBeliefClosed_range (singletonSpace v), fun D hD hsub ⟨i, y, hy⟩ => ?_⟩
  have h2 : ∀ j, toFiniteType (singletonSpace v) j 0 ∈ D j := by
    intro j
    obtain rfl := hsub i hy
    by_cases hj : j = i
    · subst hj; exact hy
    · have h3 := (TypeSpace.isBeliefClosed_iff _).1 hD i _ hy
        (fun k => toFiniteType (singletonSpace v) k 0) (by
          rw [finiteTypes_belief]
          exact mem_support_map.2 ⟨fun _ => 0, mem_support_dirac.2 rfl, rfl⟩) ⟨j, hj⟩
      exact h3
  funext j
  exact Set.Subset.antisymm (hsub j) (Set.singleton_subset_iff.2 (h2 j))

/-- The assumptions of the voting model (Börgers, p. 195) can be satisfied: if the payoff types are
the utility functions without ties, every such utility function belongs to a payoff type. So the
Propositions 10.12-10.15 apply to this model. -/
theorem voting_model_instance :
    (∀ _ : Fin 2, Nonempty (StrictUtility (Fin 3))) ∧
      ∀ i, Function.Surjective (ownUtility i) :=
  ⟨fun _ => ⟨threeUtility 2 1 0 (by norm_num)⟩, fun _ v => ⟨v, rfl⟩⟩

/-! ## Ex post equity in the example -/

/-- **Ex post equity in the example** (Börgers, p. 200): the welfare of the outcome `b` is one half,
and the welfare of random dictatorship is zero. The book prints the value 1 for random
dictatorship. -/
theorem claim_10_11_agreement_equity (h0 : 0 < η) (h1 : η < 1) (P : Lottery (Fin 2))
    (τ : Fin 2 → Fin 1) :
    expect ((compromise P).outcomeAt (listProfile (agreementPayoffs η h0 h1) agreementSets) τ)
        (equityOf fun i => (agreementPayoffs η h0 h1 i).1) = 1 / 2 ∧
      expect ((dictatorship P).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) τ)
        (equityOf fun i => (agreementPayoffs η h0 h1 i).1) = 0 := by
  constructor
  · rw [claim_10_11_agreement_outcome, expect_dirac]
    refine equityOf_eq_half (i := 0) (fun h => ?_) fun i h => ?_
    · have h2 : (1 : ℝ) ≤ η := h 0
      linarith
    · fin_cases i
      · have h2 : η ≤ 0 := h 2
        linarith
      · have h2 : η ≤ 0 := h 0
        linarith
  · rw [expect_dictatorship]
    refine (expect_congr fun j _ => ?_).trans (expect_const _ 0)
    change equityOf _ (bestOf (agreementPayoffs η h0 h1 j).1) = 0
    fin_cases j
    · refine equityOf_eq_zero (fun i => (agreementPayoffs η h0 h1 i).2) (i := 1) ?_
      change IsWorstCandidate _ (bestOf (agreementPayoffs η h0 h1 0).1)
      rw [best_first]
      intro y
      fin_cases y <;> simp [agreementPayoffs, threeUtility, h0.le]
    · refine equityOf_eq_zero (fun i => (agreementPayoffs η h0 h1 i).2) (i := 0) ?_
      change IsWorstCandidate _ (bestOf (agreementPayoffs η h0 h1 1).1)
      rw [best_second]
      intro y
      fin_cases y <;> simp [agreementPayoffs, threeUtility, h0.le]

/-- The set `{a, b}` which is printed for player 2 (Börgers, p. 200) is a misprint for `{c, b}`: if
both players accept `{a, b}` and report their true rankings, player 1 as the dictator chooses
`a`. -/
theorem claim_10_11_printed_sets_false (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (τ : Fin 2 → Fin 1) :
    (compromise (bookWeights p hp0.le hp1)).outcomeAt (listProfile (agreementPayoffs η h0 h1)
      fun _ => ⟨{0, 1}, Finset.insert_nonempty _ _⟩) τ ≠ dirac 1 := by
  intro h
  have h2 := congrArg (fun μ => expect μ (fun x => if x = (0 : Fin 3) then (1 : ℝ) else 0)) h
  rw [outcomeAt_of_dirac (σ := listProfile (agreementPayoffs η h0 h1)
    fun _ => ⟨{0, 1}, Finset.insert_nonempty _ _⟩) (s := fun i =>
      ((⟨{0, 1}, Finset.insert_nonempty _ _⟩ : {D : Finset (Fin 3) // D.Nonempty}),
        rankingOf (agreementPayoffs η h0 h1 i).1 (agreementPayoffs η h0 h1 i).2))
    fun _ => rfl] at h2
  simp only [expect_compromise, expect_bookWeights, expect_dirac] at h2
  set s : Fin 2 → CompromiseStrategy (Fin 3) := fun i => (⟨{0, 1}, Finset.insert_nonempty _ _⟩,
    rankingOf (agreementPayoffs η h0 h1 i).1 (agreementPayoffs η h0 h1 i).2)
  have h3 : pick s 0 = 0 := by
    have h4 : (0 : Fin 3) ∈ agreed s := mem_agreed.2 fun i => by
      change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide
    refine pick_eq (by rwa [choiceSet_of_nonempty ⟨_, h4⟩]) fun y _ => ?_
    change (agreementPayoffs η h0 h1 0).1 y ≤ (agreementPayoffs η h0 h1 0).1 0
    fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]
  rw [h3] at h2
  simp only [↓reduceIte, mul_one, one_ne_zero] at h2
  have h5 : 0 ≤ (1 - p) * if pick s 1 = 0 then (1 : ℝ) else 0 :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  linarith

/-! ## The cases of the proof of Proposition 10.15 -/

variable {ι : Type*} {Θ T : ι → Type*} {C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
  [Nontrivial C] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {σ : StrategyProfile T fun _ => CompromiseStrategy C}

omit [Fintype C] [Nontrivial C] in
/-- A mechanism which satisfies positive unanimity elects a common best candidate for sure. -/
theorem outcomeAt_of_common_best {S : ι → Type*} {M : Mechanism S C} {σ : StrategyProfile T S}
    (h : PositiveUnanimity U 𝒯 M σ) {τ : (i : ι) → T i} {x : C}
    (hx : ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) : M.outcomeAt σ τ = dirac x := by
  classical
  have h1 := h τ x hx
  rw [← expect_single] at h1
  refine eq_dirac_of_support fun y hy => ?_
  by_contra hne
  have h2 := expect_lt (f := fun y => if y = x then (1 : ℝ) else 0) (g := fun _ => 1)
    (fun z _ => by split_ifs <;> norm_num) hy (by simp [hne])
  rw [h1, expect_const] at h2
  exact lt_irrefl _ h2

/-- **First case** (Börgers, p. 201): if all agents like the same candidate best, both mechanisms
choose him with probability one, and ex post equity is one. -/
theorem claim_10_11_common_best (ht : IsTruthfulProfile U 𝒯 σ) (P : Lottery ι)
    {τ : (i : ι) → T i} {x : C} (hx : ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) :
    (compromise P).outcomeAt σ τ = dirac x ∧
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ = dirac x ∧
      equityOf (fun i => typeUtility U 𝒯 i (τ i)) x = 1 := by
  refine ⟨outcomeAt_of_common_best (truthful_positiveUnanimity ht) hx, ?_, equityOf_eq_one hx⟩
  refine lottery_ext_expect fun f => ?_
  rw [expect_dictatorship, expect_dirac]
  refine (expect_congr fun j _ => ?_).trans (expect_const _ _)
  rw [← eq_bestOf (typeUtility_injective U 𝒯 j (τ j)) (hx j)]

/-- **Second case** (Börgers, p. 201): all agents like the same candidate `w` least, but not the
same candidate best. If the strategies are truthful and nobody lists `w`, both mechanisms choose `w`
with probability zero, and ex post equity is one half for both. -/
theorem claim_10_11_common_worst (ht : IsTruthfulProfile U 𝒯 σ) (ha : AvoidsWorstProfile U 𝒯 σ)
    (P : Lottery ι) {τ : (i : ι) → T i} {w : C}
    (hw : ∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) w)
    (hne : ¬ ∃ x, ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) :
    expect ((compromise P).outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) = 1 / 2 ∧
      expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ)
        (equityOf fun i => typeUtility U 𝒯 i (τ i)) = 1 / 2 := by
  have hinj := fun i => typeUtility_injective U 𝒯 i (τ i)
  have h1 : ∀ x, x ≠ w → equityOf (fun i => typeUtility U 𝒯 i (τ i)) x = 1 / 2 := by
    intro x hx
    have h2 : ∃ i, ¬ IsBestCandidate (typeUtility U 𝒯 i (τ i)) x := by
      by_contra! h
      exact hne ⟨x, h⟩
    obtain ⟨i, hi⟩ := h2
    exact equityOf_eq_half hi fun j hj =>
      hx ((eq_worstOf (hinj j) hj).trans (eq_worstOf (hinj j) (hw j)).symm)
  constructor
  · rw [expect_outcomeAt_compromise]
    refine (expect_congr fun s hs => ?_).trans (expect_const _ _)
    refine (expect_congr fun j _ => h1 _ ?_).trans (expect_const _ _)
    exact pick_ne_worst hinj (fun i => ht i _ _ (mem_support_independent.1 hs i))
      (fun i => ha i _ _ (mem_support_independent.1 hs i)) hw j
  · rw [expect_dictatorship]
    refine (expect_congr fun j _ => h1 _ ?_).trans (expect_const _ _)
    exact (worst_ne_best (hinj j) (hw j) (bestOf_spec _)).symm

/-- **Third case** (Börgers, p. 201): with three candidates, if two agents differ in the best and in
the worst candidate, then the best candidate of one of them is the worst one of the other. -/
theorem claim_10_11_top_is_bottom {v v' : Fin 3 → ℝ} (hv : Function.Injective v)
    (hv' : Function.Injective v') (h : bestOf v ≠ bestOf v') (h' : worstOf v ≠ worstOf v') :
    bestOf v = worstOf v' ∨ bestOf v' = worstOf v := by
  have h1 := worstOf_ne_bestOf hv
  have h2 := worstOf_ne_bestOf hv'
  generalize bestOf v = x at *
  generalize bestOf v' = y at *
  generalize worstOf v = z at *
  generalize worstOf v' = t at *
  revert x y z t
  decide

/-- **The welfare of random dictatorship need not be zero in the third case** (Börgers, p. 201).
Player 1 ranks `a, c, b` and player 2 ranks `b, a, c`: they differ in the best and in the worst
candidate, and random dictatorship has the ex post equity `p / 2`. -/
theorem claim_10_11_zero_welfare_printed_false (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ v : (_ : Fin 2) → StrictUtility (Fin 3), bestOf (v 0).1 ≠ bestOf (v 1).1 ∧
      worstOf (v 0).1 ≠ worstOf (v 1).1 ∧ ∀ τ,
      expect ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ) (equityOf fun i => (v i).1) =
          p / 2 := by
  let v₁ := threeUtility 2 0 1 (by norm_num)
  let v₂ := threeUtility 1 2 0 (by norm_num)
  have hb1 : bestOf v₁.1 = 0 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hb2 : bestOf v₂.1 = 1 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  have hw1 : IsWorstCandidate v₁.1 1 := fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hw2 : IsWorstCandidate v₂.1 2 := fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  refine ⟨![v₁, v₂], ?_, ?_, fun τ => ?_⟩
  · change bestOf v₁.1 ≠ bestOf v₂.1
    rw [hb1, hb2]; decide
  · change worstOf v₁.1 ≠ worstOf v₂.1
    rw [← eq_worstOf v₁.2 hw1, ← eq_worstOf v₂.2 hw2]; decide
  · rw [expect_dictatorship, expect_bookWeights]
    change p * equityOf _ (bestOf v₁.1) + (1 - p) * equityOf _ (bestOf v₂.1) = p / 2
    rw [hb1, hb2, equityOf_eq_zero (fun i => (![v₁, v₂] i).2) (i := 0) hw1,
      equityOf_eq_half (i := 1) (fun h => ?_) fun i h => ?_]
    · ring
    · have h2 : (2 : ℝ) ≤ 1 := h 1
      norm_num at h2
    · fin_cases i
      · have h2 : (2 : ℝ) ≤ 0 := h 1
        norm_num at h2
      · have h2 : (1 : ℝ) ≤ 0 := h 2
        norm_num at h2

/-- **The probabilities in the second case** (Börgers, p. 201). Player 1 ranks `a, b, c` and player
2 ranks `b, a, c`: both like `c` least. Random dictatorship chooses `a` with probability `p` and `b`
with probability `1 - p`; the book prints `0.5` for both. -/
theorem claim_10_11_half_printed_false (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ v : (_ : Fin 2) → StrictUtility (Fin 3), (∀ i, IsWorstCandidate (v i).1 2) ∧ ∀ τ,
      ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ).weights 0 = p ∧
      ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ).weights 1 = 1 - p := by
  let v₁ := threeUtility 2 1 0 (by norm_num)
  let v₂ := threeUtility 1 2 0 (by norm_num)
  have hb1 : bestOf v₁.1 = 0 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hb2 : bestOf v₂.1 = 1 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  have key : ∀ (f : Fin 3 → ℝ) τ, expect ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
      (dictatorStrategy ownUtility (certaintySpace ![v₁, v₂])) τ) f = p * f 0 + (1 - p) * f 1 := by
    intro f τ
    rw [expect_dictatorship, expect_bookWeights]
    change p * f (bestOf v₁.1) + (1 - p) * f (bestOf v₂.1) = _
    rw [hb1, hb2]
  refine ⟨![v₁, v₂], fun i y => ?_, fun τ => ⟨?_, ?_⟩⟩
  · fin_cases i <;> fin_cases y <;> simp [v₁, v₂, threeUtility]
  · rw [← expect_single, key]; simp
  · rw [← expect_single, key]; simp

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random dictatorship is not dominated ex post

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.14 (pp. 199-200).

* `proposition_10_14_general`: no mechanism with a Bayesian equilibrium ex post Pareto dominates
  random dictatorship. Any number of agents, any finite number of candidates (at least two), any
  weights, any mechanism (also with infinitely many strategies). The type space has to contain, for
  every payoff type of an agent and all types `η` of the others, a type with this payoff type who
  is certain of `η` (`TypeSpace.CertainOfTypes`). The space of finite types and the universal type
  space have this property.
* `proposition_10_14`: the book's case.

The proof is the one of the book. With more than two agents, the agents who do not like the
candidate `a` best are replaced one after the other by types who are certain of the types which the
others have at this step.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

universe w

/-- Every payoff type of agent `i` is held together with certainty about every vector of types of
the other agents. -/
def TypeSpace.CertainOfTypes {ι : Type*} {Θ T : ι → Type*} (𝒯 : TypeSpace Θ T) : Prop :=
  ∀ i (x : Θ i) (η : Others T i), ∃ y : T i, 𝒯.payoffType i y = x ∧ 𝒯.belief i y = dirac η

theorem TypeSpace.IsBeliefComplete.certainOfTypes {ι : Type*} {Θ T : ι → Type*}
    {𝒯 : TypeSpace Θ T} (h : 𝒯.IsBeliefComplete) : 𝒯.CertainOfTypes :=
  fun i x η => h i x (dirac η)

/-- The utility function of the types which the proof of Proposition 10.14 uses (Börgers, p. 199):
the value 1 for `b`, 0 for `a`, and more than `1 - ε` for all other candidates. -/
theorem exists_blocking_utility {C : Type*} [Finite C] {a b : C} (hab : a ≠ b) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ v : StrictUtility C, v.1 a = 0 ∧ v.1 b = 1 ∧ ∀ x, x ≠ a → 1 - ε ≤ v.1 x ∧ v.1 x ≤ 1 := by
  classical
  have := Fintype.ofFinite C
  let k := Fintype.equivFin C
  have hn : (0 : ℝ) < Fintype.card C + 1 := by positivity
  let e : C → ℝ := fun x => ((k x : ℕ) + 1) / (Fintype.card C + 1)
  have he : ∀ x, 0 < e x ∧ e x < 1 := by
    intro x
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn]
    have : ((k x : ℕ) : ℝ) < Fintype.card C := by exact_mod_cast (k x).2
    linarith
  have hinj : Function.Injective e := by
    intro x y h
    have h1 : ((k x : ℕ) : ℝ) + 1 = (k y : ℕ) + 1 := (div_left_inj' hn.ne').1 h
    have h2 : (k x : ℕ) = k y := by exact_mod_cast add_right_cancel h1
    exact k.injective (Fin.ext h2)
  let f : C → ℝ := fun x => if x = a then 0 else if x = b then 1 else 1 - ε * e x
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f, hab.symm]
  have hpos : ∀ x, 0 < ε * e x := fun x => mul_pos h0 (he x).1
  have hlt : ∀ x, ε * e x < ε := fun x => mul_lt_of_lt_one_right h0 (he x).2
  have hcl : ∀ x, (x = a ∧ f x = 0) ∨ (x = b ∧ f x = 1) ∨
      (f x = 1 - ε * e x ∧ 1 - ε < f x ∧ f x < 1) := by
    intro x
    by_cases h1 : x = a
    · exact Or.inl ⟨h1, h1 ▸ hfa⟩
    by_cases h2 : x = b
    · exact Or.inr (Or.inl ⟨h2, h2 ▸ hfb⟩)
    · have h3 : f x = 1 - ε * e x := by simp [f, h1, h2]
      have := hpos x
      have := hlt x
      exact Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩)
  refine ⟨⟨f, fun x y hxy => ?_⟩, hfa, hfb, fun x hx => ?_⟩
  · rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ <;>
      rcases hcl y with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k', k''⟩ <;>
      first
      | exact h.trans k.symm
      | (exfalso; linarith)
      | exact hinj (mul_left_cancel₀ h0.ne' (by linarith))
  · change 1 - ε ≤ f x ∧ f x ≤ 1
    rcases hcl x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
    · exact absurd h hx
    · rw [h']; exact ⟨by linarith, le_rfl⟩
    · exact ⟨h'.le, h''.le⟩

/-- A lottery whose probabilities are all at least as large as those of another one is the same
lottery. -/
theorem lottery_eq_of_le {X : Type*} [Finite X] {μ ν : Lottery X}
    (h : ∀ x, ν.weights x ≤ μ.weights x) : μ = ν := by
  have := Fintype.ofFinite X
  have h1 : ∀ κ : Lottery X, ∑ x, κ.weights x = 1 := fun κ => by
    have := expect_eq_sum κ fun _ => 1
    rw [expect_const] at this
    simp only [mul_one] at this
    exact this.symm
  have h2 := (Finset.sum_eq_sum_iff_of_le fun x _ => h x).1 ((h1 ν).trans (h1 μ).symm)
  exact Convexity.StdSimplex.ext (Finsupp.ext fun x => (h2 x (Finset.mem_univ x)).symm)

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {S : ι → Type*} {C : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A type who is certain of the types of the others does not gain by the strategy of another type
(the deviation in the proof of Proposition 10.14, Börgers, p. 199-200). -/
theorem outcome_ge_of_certain {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
    {M : Mechanism S C} {σ : StrategyProfile T S}
    (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) (τ : (i : ι) → T i) {i : ι} {y : T i}
    (hy : 𝒯.belief i y = dirac (others i τ)) :
    expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i y) ≤
      expect (M.outcomeAt σ (Function.update τ i y)) (typeUtility U 𝒯 i y) := by
  have h1 : ∀ z : T i, interimUtility (votingUtility U) 𝒯 M σ i y (σ i z) =
      expect (M.outcomeAt σ (Function.update τ i z)) (typeUtility U 𝒯 i y) := by
    intro z
    unfold interimUtility
    rw [hy, expect_dirac, ← combine_others, funext (votingUtility_combine i y _),
      Mechanism.outcomeAt, StrategyProfile.at_combine]
  have h2 := hσ i y (σ i (τ i))
  rwa [h1, h1, Function.update_eq_self] at h2

/-- **Proposition 10.14** (Börgers, pp. 199-200) for any number of agents, any finite number of
candidates (at least two), any weights `P` and any mechanism, on every type space in which each
payoff type is held with certainty about any types of the others. No mechanism with a Bayesian
equilibrium ex post Pareto dominates random dictatorship. -/
theorem proposition_10_14_general [Finite C] [Nontrivial C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.CertainOfTypes) {U : (i : ι) → Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) (M : Mechanism S C)
    {σ : StrategyProfile T S} (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) :
    ¬ RanksAbove (exPostParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship P) (dictatorStrategy U 𝒯) := by
  classical
  rw [ranksAbove_expost_iff]
  rintro ⟨hdom, τ, i, hτ⟩
  -- some candidate `a` has a smaller probability than in random dictatorship
  obtain ⟨a, ha⟩ : ∃ a, (M.outcomeAt σ τ).weights a <
      ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a := by
    by_contra! h
    rw [lottery_eq_of_le h] at hτ
    exact lt_irrefl _ hτ
  have hqa : ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a =
      expect P fun j => if bestOf (typeUtility U 𝒯 j (τ j)) = a then 1 else 0 := by
    rw [← expect_single, expect_dictatorship]
  set q := ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights a with hq
  have hq1 : q ≤ 1 := by
    rw [hqa]
    exact (expect_mono fun j _ => by split_ifs <;> norm_num).trans_eq (expect_const P 1)
  have hnn : ∀ τ', 0 ≤ (M.outcomeAt σ τ').weights a :=
    fun τ' => Convexity.StdSimplex.weights_nonneg a
  -- `a` is the best candidate of some agent `g`, and `b` is his second best
  obtain ⟨g, hg⟩ : ∃ g, bestOf (typeUtility U 𝒯 g (τ g)) = a := by
    by_contra! h
    have : q = 0 := by
      rw [hqa]
      exact (expect_congr fun j _ => by simp only [h j, ↓reduceIte]).trans (expect_const P 0)
    linarith [hnn τ]
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧
      ∀ x, x ≠ a → typeUtility U 𝒯 g (τ g) x ≤ typeUtility U 𝒯 g (τ g) b := by
    obtain ⟨z, hz⟩ := exists_ne a
    have : Nonempty {x // x ≠ a} := ⟨⟨z, hz⟩⟩
    exact ⟨_, (bestOf fun x : {x // x ≠ a} => typeUtility U 𝒯 g (τ g) x).2, fun x hx =>
      bestOf_spec (fun x : {x // x ≠ a} => typeUtility U 𝒯 g (τ g) x) ⟨x, hx⟩⟩
  -- replace the agents who do not like `a` best
  have key : ∀ K : Finset ι, ∃ τ' : (i : ι) → T i,
      (∀ j, j ∉ K ∨ bestOf (typeUtility U 𝒯 j (τ j)) = a → τ' j = τ j) ∧
      (∀ j ∈ K, bestOf (typeUtility U 𝒯 j (τ j)) ≠ a →
        bestOf (typeUtility U 𝒯 j (τ' j)) = b) ∧
      (M.outcomeAt σ τ').weights a < q := by
    intro K
    induction K using Finset.induction_on with
    | empty => exact ⟨τ, fun _ _ => rfl, fun j hj => absurd hj (Finset.notMem_empty j), ha⟩
    | insert k K hk ih =>
      obtain ⟨τ', h1, h2, h3⟩ := ih
      by_cases hka : bestOf (typeUtility U 𝒯 k (τ k)) = a
      · refine ⟨τ', fun j hj => h1 j (hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h')),
          fun j hj hja => h2 j ?_ hja, h3⟩
        exact (Finset.mem_insert.1 hj).resolve_left fun h => hja (h ▸ hka)
      · set ε := (q - (M.outcomeAt σ τ').weights a) / 2 with hε
        have hε0 : 0 < ε := by linarith
        have hε1 : ε < 1 := by linarith [hnn τ']
        obtain ⟨v, hva, hvb, hv⟩ := exists_blocking_utility hba.symm hε0 hε1
        obtain ⟨θ, hθ⟩ := hU k v
        obtain ⟨y, hy, hyb⟩ := h𝒯 k θ (others k τ')
        have huy : typeUtility U 𝒯 k y = v.1 := by rw [typeUtility, hy, hθ]
        refine ⟨Function.update τ' k y, fun j hj => ?_, fun j hj hja => ?_, ?_⟩
        · have hjk : j ≠ k := by
            rintro rfl
            exact hj.elim (fun h => h (Finset.mem_insert_self _ _)) hka
          rw [Function.update_of_ne hjk]
          exact h1 j (hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h'))
        · by_cases hjk : j = k
          · subst hjk
            rw [Function.update_self, huy]
            refine (eq_bestOf v.2 fun x => ?_).symm
            rw [hvb]
            by_cases hx : x = a
            · rw [hx, hva]; exact zero_le_one
            · exact (hv x hx).2
          · rw [Function.update_of_ne hjk]
            exact h2 j ((Finset.mem_insert.1 hj).resolve_left hjk) hja
        · have h4 := outcome_ge_of_certain hσ τ' hyb
          rw [huy] at h4
          have h5 : (1 - ε) * (1 - (M.outcomeAt σ τ').weights a) ≤
              expect (M.outcomeAt σ τ') v.1 := by
            rw [← expect_single, ← expect_const (M.outcomeAt σ τ') 1, ← expect_sub,
              ← expect_const_mul, expect_const]
            refine expect_mono fun x _ => ?_
            by_cases hx : x = a
            · rw [hx, hva]; simp
            · simpa only [hx, ↓reduceIte, sub_zero, mul_one] using (hv x hx).1
          have h6 : expect (M.outcomeAt σ (Function.update τ' k y)) v.1 ≤
              1 - (M.outcomeAt σ (Function.update τ' k y)).weights a := by
            rw [← expect_single, ← expect_const (M.outcomeAt σ (Function.update τ' k y)) 1,
              ← expect_sub, expect_const]
            refine expect_mono fun x _ => ?_
            by_cases hx : x = a
            · rw [hx, hva]; simp
            · simpa only [hx, ↓reduceIte, sub_zero] using (hv x hx).2
          have h7 : 0 ≤ ε * (M.outcomeAt σ τ').weights a := mul_nonneg hε0.le (hnn τ')
          nlinarith
  obtain ⟨τ', h1, h2, h3⟩ := key Finset.univ
  -- at `τ'` agent `g` prefers random dictatorship
  have h4 := hdom τ' g
  rw [h1 g (Or.inr hg), expect_dictatorship] at h4
  have hlt : typeUtility U 𝒯 g (τ g) b < typeUtility U 𝒯 g (τ g) a := by
    refine lt_of_le_of_ne ?_ fun h => hba (typeUtility_injective U 𝒯 g (τ g) h)
    rw [← hg]
    exact bestOf_spec _ b
  set u := typeUtility U 𝒯 g (τ g)
  have h5 : expect P (fun j => u (bestOf (typeUtility U 𝒯 j (τ' j)))) =
      u b + (u a - u b) * q := by
    rw [hqa, ← expect_const_mul, ← expect_const P (u b), ← expect_add, expect_const]
    refine expect_congr fun j _ => ?_
    by_cases hj : bestOf (typeUtility U 𝒯 j (τ j)) = a
    · rw [h1 j (Or.inr hj), hj]; simp
    · rw [h2 j (Finset.mem_univ j) hj]; simp [hj]
  have h6 : expect (M.outcomeAt σ τ') u ≤ u b + (u a - u b) * (M.outcomeAt σ τ').weights a := by
    rw [← expect_single, ← expect_const_mul, ← expect_const (M.outcomeAt σ τ') (u b),
      ← expect_add, expect_const]
    refine expect_mono fun x _ => ?_
    by_cases hx : x = a
    · rw [hx]; simp
    · simpa [hx] using hb x hx
  rw [h5] at h4
  have h7 := mul_lt_mul_of_pos_left h3 (sub_pos.2 hlt)
  linarith

/-- **Proposition 10.14** (Börgers, p. 199). Two agents, three candidates, the space of finite
types, and `p ∈ [0, 1]`: there is no mechanism with a Bayesian equilibrium which ex post Pareto
dominates `p`-random dictatorship. -/
theorem proposition_10_14 {Θ S : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ¬ ∃ (M : Mechanism S (Fin 3)) (σ : StrategyProfile (FiniteType Θ) S),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) M σ ∧
      RanksAbove (exPostParetoWelfare (votingUtility U)) (finiteTypes hΘ) M σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) := by
  rintro ⟨M, σ, hσ, h⟩
  exact proposition_10_14_general finiteTypes_isBeliefComplete.certainOfTypes hU _ M hσ h

end Borgers.RobustDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hylland's theorem for type spaces (Proposition 10.12)

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.12 (p. 196). The
theorem is proved in the project `BorgersRobertsHylland`, where beliefs are probability measures.
Here it is restated for the type spaces, mechanisms and equilibria of this project, in which beliefs
and mixed strategies are lotteries with finite support.

* `beliefMeasure`, `toCandidateLottery`: the translation; `isBayesianMechanismEquilibrium_of`.
* `proposition_10_12`: any number of agents, at least three candidates; `proposition_10_12_book`:
  two agents and three candidates, with one number `p`.
* `claim_10_11_belief_dependent`: a mechanism with a belief-independent equilibrium which satisfies
  the unanimity conditions does not interim Pareto dominate random dictatorship. So Proposition
  10.13 is a consequence of the use of strategies which depend on beliefs (p. 198).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility CandidateLottery IsBestCandidate IsWorstCandidate
  dictatorshipProb lotteryUtility mechanismOutcome joinStrategies)

universe w

/-! ## Translation -/

/-- A lottery on a finite set as a vector of probabilities. -/
noncomputable def toCandidateLottery {X : Type*} [Fintype X] (μ : Lottery X) : CandidateLottery X :=
  ⟨fun x => μ.weights x, fun _ => Convexity.StdSimplex.weights_nonneg _, by
    have := expect_eq_sum μ fun _ => 1
    rw [expect_const] at this
    simp only [mul_one] at this
    exact this.symm⟩

theorem exists_toCandidateLottery {X : Type*} [Fintype X] (m : CandidateLottery X) :
    ∃ μ : Lottery X, toCandidateLottery μ = m :=
  ⟨lotteryOf m.1 m.2.1 m.2.2, rfl⟩

theorem lotteryUtility_eq {X : Type*} [Fintype X] (μ : Lottery X) (u : X → ℝ) :
    lotteryUtility u (toCandidateLottery μ).1 = expect μ u := by
  rw [expect_eq_sum]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The measure which belongs to a lottery with finite support. -/
noncomputable def beliefMeasure {X : Type*} [MeasurableSpace X] (μ : Lottery X) :
    MeasureTheory.Measure X :=
  ∑ x ∈ μ.weights.support, ENNReal.ofReal (μ.weights x) • MeasureTheory.Measure.dirac x

theorem beliefMeasure_isProbability {X : Type*} [MeasurableSpace X] (μ : Lottery X) :
    MeasureTheory.IsProbabilityMeasure (beliefMeasure μ) := by
  refine ⟨?_⟩
  unfold beliefMeasure
  rw [MeasureTheory.Measure.finsetSum_apply]
  simp only [MeasureTheory.Measure.smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Convexity.StdSimplex.weights_nonneg _]
  have h : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
  rw [h, ENNReal.ofReal_one]

theorem integral_beliefMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Lottery X) (f : X → ℝ) : ∫ x, f x ∂beliefMeasure μ = expect μ f := by
  unfold beliefMeasure
  rw [MeasureTheory.integral_finsetSum_measure fun x _ =>
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (Convexity.StdSimplex.weights_nonneg _), smul_eq_mul]

theorem ae_beliefMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Lottery X} {q : X → Prop} (h : ∀ x ∈ μ.weights.support, q x) :
    ∀ᵐ x ∂beliefMeasure μ, q x := by
  rw [MeasureTheory.ae_iff]
  unfold beliefMeasure
  rw [MeasureTheory.Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
    Set.indicator_of_notMem (by simpa using h x hx), smul_zero]

variable {ι : Type*} {Θ T S : ι → Type*} {C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
  [∀ i, Fintype (S i)] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S}

/-- The lottery over candidates is the same in both formulations. -/
theorem mechanismOutcome_eq (M : Mechanism S C) (m : (i : ι) → Lottery (S i)) :
    mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
      (fun i => toCandidateLottery (m i)) = toCandidateLottery (M.mixedOutcome m) := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  change _ = (M.mixedOutcome m).weights x
  rw [← expect_single, Mechanism.mixedOutcome, expect_bind, expect_eq_sum]
  simp only [expect_single, independent_weights]
  rfl

/-- A Bayesian equilibrium in the sense of this project is one in the sense of
`BorgersRobertsHylland`. -/
theorem isBayesianMechanismEquilibrium_of [∀ i, MeasurableSpace (T i)]
    [∀ i, MeasurableSingletonClass (T i)] (h : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) :
    RobertsHylland.IsBayesianMechanismEquilibrium U 𝒯.payoffType
      (fun i x => beliefMeasure (𝒯.belief i x)) (fun s => toCandidateLottery (M.outcome s))
      fun i x => toCandidateLottery (σ i x) := by
  have key : ∀ i (x : T i) (ν : Lottery (S i)),
      ∫ t, lotteryUtility (U i (𝒯.payoffType i x)).1
        (mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
          (joinStrategies i (toCandidateLottery ν) fun j => toCandidateLottery (σ j (t j)))).1
        ∂beliefMeasure (𝒯.belief i x) = interimUtility (votingUtility U) 𝒯 M σ i x ν := by
    intro i x ν
    rw [integral_beliefMeasure]
    refine congrArg (expect (𝒯.belief i x)) (funext fun η => ?_)
    have h1 : joinStrategies i (toCandidateLottery ν)
        (fun j : {j // j ≠ i} => toCandidateLottery (σ j (η j))) =
        fun j => toCandidateLottery (combine i ν (σ.atOthers i η) j) :=
      (map_combine (fun j => toCandidateLottery (X := S j)) i ν (σ.atOthers i η)).symm
    rw [h1, mechanismOutcome_eq, lotteryUtility_eq, funext (votingUtility_combine i x η)]
    rfl
  intro i x m
  obtain ⟨ν, rfl⟩ := exists_toCandidateLottery m
  rw [key, key]
  exact h i x ν

omit [∀ i, Fintype (S i)] in
/-- **Proposition 10.12** (Börgers, p. 196; Hylland's theorem) for type spaces (Definition 10.2).
A finite mechanism with a belief-independent Bayesian equilibrium, on a type space with a large
variety of certainties, satisfies positive and negative unanimity if and only if it is a random
dictatorship. Any number of agents, any finite set of at least three candidates; every utility
function without ties belongs to a payoff type. -/
theorem proposition_10_12 [∀ i, Finite (S i)] (hC : 3 ≤ Fintype.card C)
    (hU : ∀ i, Function.Surjective (U i))
    (h𝒯 : 𝒯.LargeVarietyOfCertainties) (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) :
    PositiveUnanimity U 𝒯 M σ ∧ NegativeUnanimity U 𝒯 M σ ↔ IsDictatorial U 𝒯 M σ := by
  have := fun i => Fintype.ofFinite (S i)
  let _ : ∀ i, MeasurableSpace (T i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (T i) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ i x, MeasureTheory.IsProbabilityMeasure (beliefMeasure (𝒯.belief i x)) :=
    fun _ _ => beliefMeasure_isProbability _
  have hθ : RobertsHylland.HasLargeVarietyOfCertainties 𝒯.payoffType
      fun i x => beliefMeasure (𝒯.belief i x) := by
    intro i v
    obtain ⟨y, hy, hy'⟩ := h𝒯 i (v i) fun j => v j
    refine ⟨y, hy, ae_beliefMeasure fun η hη j => ?_⟩
    exact congrFun (prob_eq_one_iff.1 hy' η hη) j
  have h := RobertsHylland.proposition_10_12 hC hU hθ (isBayesianMechanismEquilibrium_of hσ)
    fun i x y hxy => congrArg toCandidateLottery (hb i x y hxy)
  have hout : ∀ (τ : (i : ι) → T i) (x : C),
      (mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
        fun i => toCandidateLottery (σ i (τ i))).1 x = (M.outcomeAt σ τ).weights x := by
    intro τ x
    rw [mechanismOutcome_eq M fun i => σ i (τ i)]
    rfl
  unfold RobertsHylland.MechanismPositiveUnanimity RobertsHylland.MechanismNegativeUnanimity
    RobertsHylland.IsMechanismRandomDictatorship at h
  simp only [hout] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨q, hq0, hq1, hq⟩
    exact ⟨lotteryOf q hq0 hq1, hq⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.weights, fun _ => Convexity.StdSimplex.weights_nonneg _,
      (toCandidateLottery P).2.2, hP⟩

omit [Fintype ι] [DecidableEq ι] [Fintype C] [∀ i, Fintype (S i)] in
/-- **Proposition 10.12** (Börgers, p. 196): two agents, three candidates, with **(10.11)**. -/
theorem proposition_10_12_book {Θ T S : Fin 2 → Type*} [∀ i, Finite (S i)]
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.LargeVarietyOfCertainties) {M : Mechanism S (Fin 3)}
    {σ : StrategyProfile T S} (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) :
    PositiveUnanimity U 𝒯 M σ ∧ NegativeUnanimity U 𝒯 M σ ↔
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : (i : Fin 2) → T i) (x : Fin 3),
        (M.outcomeAt σ τ).weights x =
          dictatorshipProb ![p, 1 - p] (fun i => typeUtility U 𝒯 i (τ i)) x :=
  (proposition_10_12 (by simp) hU h𝒯 hσ hb).trans isDictatorial_two_iff

omit [∀ i, Fintype (S i)] in
/-- The random dictatorship of Definition 10.19 satisfies positive and negative unanimity (Börgers,
p. 196), on the space of finite types. This is also an instance of Proposition 10.12: all its
hypotheses hold. -/
theorem proposition_10_12_instance [Nonempty C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} (hC : 3 ≤ Fintype.card C) (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    (finiteTypes hΘ).LargeVarietyOfCertainties ∧
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) ∧
      IsBeliefIndependent (finiteTypes hΘ) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) ∧
      NegativeUnanimity U (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) :=
  ⟨finiteTypes_largeVariety, randomDictatorship_equilibrium U _ P,
    randomDictatorship_beliefIndependent,
    (proposition_10_12 hC hU finiteTypes_largeVariety (randomDictatorship_equilibrium U _ P)
      randomDictatorship_beliefIndependent).2 (randomDictatorship_isDictatorial P)⟩

omit [∀ i, Fintype (S i)] in
/-- **The improvement of Proposition 10.13 needs strategies which depend on beliefs** (Börgers,
p. 198). On a type space with a large variety of certainties, a finite mechanism with a
belief-independent equilibrium which satisfies positive and negative unanimity is not ranked above
random dictatorship by interim Pareto welfare. -/
theorem claim_10_11_belief_dependent [∀ i, Finite (S i)] {T : ι → Type w} {𝒯 : TypeSpace Θ T}
    {σ : StrategyProfile T S} [Nonempty C]
    (hC : 3 ≤ Fintype.card C) (hU : ∀ i, Function.Surjective (U i))
    (h𝒯 : 𝒯.LargeVarietyOfCertainties) (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) (hpos : PositiveUnanimity U 𝒯 M σ)
    (hneg : NegativeUnanimity U 𝒯 M σ) (P : Lottery ι) :
    ¬ RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship P) (dictatorStrategy U 𝒯) := by
  classical
  rw [ranksAbove_interim_iff]
  rintro ⟨hall, i, x, hlt⟩
  obtain ⟨Q, hQ⟩ := claim_10_11_without_loss
    ((proposition_10_12 hC hU h𝒯 hσ hb).1 ⟨hpos, hneg⟩)
  by_cases hPQ : ∀ i, P.weights i ≤ Q.weights i
  · -- the same weights
    have h1 : Q = P := by
      have h2 : ∀ κ : Lottery ι, ∑ x, κ.weights x = 1 := fun κ => (toCandidateLottery κ).2.2
      have h3 := (Finset.sum_eq_sum_iff_of_le fun x _ => hPQ x).1 ((h2 P).trans (h2 Q).symm)
      exact Convexity.StdSimplex.ext (Finsupp.ext fun x => (h3 x (Finset.mem_univ x)).symm)
    subst h1
    rw [interimUtility_voting_self, interimUtility_voting_self] at hlt
    simp only [hQ] at hlt
    exact lt_irrefl _ hlt
  · -- agent `k` has a smaller weight, and the others like his worst candidate best
    push Not at hPQ
    obtain ⟨k, hk⟩ := hPQ
    obtain ⟨a, b, c, hab, hac, hbc⟩ :=
      Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
    obtain ⟨v, hva, -, hvc, hv⟩ := exists_medal_utility hab hac hbc (η := 1 / 2)
      (by norm_num) (by norm_num)
    obtain ⟨v', hvc', -, -, hv'⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := 1 / 2)
      (by norm_num) (by norm_num)
    have hbv : bestOf v.1 = a := (eq_bestOf v.2 fun z => by
      by_cases hz : z = a
      · rw [hz]
      · rw [hva]; linarith [(hv z hz).2]).symm
    have hbv' : bestOf v'.1 = c := (eq_bestOf v'.2 fun z => by
      by_cases hz : z = c
      · rw [hz]
      · rw [hvc']; linarith [(hv' z hz).2]).symm
    choose θ hθ using fun i => hU i (if i = k then v else v')
    obtain ⟨y, hy, hy'⟩ := h𝒯 k (θ k) fun j => θ j
    have huy : typeUtility U 𝒯 k y = v.1 :=
      typeUtility_eq hy (by rw [hθ]; simp only [↓reduceIte])
    have key : ∀ R : Lottery ι, (expect (𝒯.belief k y) fun η =>
        expect ((dictatorship R).outcomeAt (dictatorStrategy U 𝒯) (combine k y η))
          (typeUtility U 𝒯 k y)) = R.weights k := by
      intro R
      refine (expect_congr fun η hη => ?_).trans (expect_const _ _)
      have h1 := prob_eq_one_iff.1 hy' η hη
      rw [expect_dictatorship, ← expect_single]
      refine expect_congr fun j _ => ?_
      by_cases hj : j = k
      · subst hj
        rw [combine_same, huy, hbv, hva]; simp
      · have h2 : typeUtility U 𝒯 j (combine k y η j) = v'.1 := by
          rw [combine_ne _ _ _ hj]
          exact typeUtility_eq (congrFun h1 ⟨j, hj⟩) (by rw [hθ]; simp only [hj, ↓reduceIte])
        rw [h2, hbv', huy, hvc]; simp [hj]
    have h1 := hall k y
    rw [interimUtility_voting_self, interimUtility_voting_self] at h1
    simp only [hQ] at h1
    rw [key, key] at h1
    exact absurd h1 (not_le.2 hk)

end Borgers.RobustDesign

set_option linter.style.longLine false
#print axioms Borgers.RobustDesign.Lottery
#print axioms Borgers.RobustDesign.dirac
#print axioms Borgers.RobustDesign.expect
#print axioms Borgers.RobustDesign.bind
#print axioms Borgers.RobustDesign.prob
#print axioms Borgers.RobustDesign.expect_eq_support
#print axioms Borgers.RobustDesign.expect_eq_sum
#print axioms Borgers.RobustDesign.expect_eq_sum_of_subset
#print axioms Borgers.RobustDesign.weights_pos_iff
#print axioms Borgers.RobustDesign.expect_congr
#print axioms Borgers.RobustDesign.expect_mono
#print axioms Borgers.RobustDesign.expect_const
#print axioms Borgers.RobustDesign.expect_add
#print axioms Borgers.RobustDesign.expect_sub
#print axioms Borgers.RobustDesign.expect_neg
#print axioms Borgers.RobustDesign.expect_const_mul
#print axioms Borgers.RobustDesign.expect_sum
#print axioms Borgers.RobustDesign.expect_comm
#print axioms Borgers.RobustDesign.expect_dirac
#print axioms Borgers.RobustDesign.expect_lt
#print axioms Borgers.RobustDesign.exists_expect_le
#print axioms Borgers.RobustDesign.expect_map
#print axioms Borgers.RobustDesign.expect_join
#print axioms Borgers.RobustDesign.expect_bind
#print axioms Borgers.RobustDesign.expect_single
#print axioms Borgers.RobustDesign.lottery_ext_expect
#print axioms Borgers.RobustDesign.bind_dirac
#print axioms Borgers.RobustDesign.dirac_bind
#print axioms Borgers.RobustDesign.prob_nonneg
#print axioms Borgers.RobustDesign.prob_le_one
#print axioms Borgers.RobustDesign.prob_eq_one_iff
#print axioms Borgers.RobustDesign.prob_pos_iff
#print axioms Borgers.RobustDesign.mem_support_dirac
#print axioms Borgers.RobustDesign.eq_dirac_of_support
#print axioms Borgers.RobustDesign.mem_support_bind
#print axioms Borgers.RobustDesign.mem_support_map
#print axioms Borgers.RobustDesign.lotteryOf
#print axioms Borgers.RobustDesign.lotteryOf_weights
#print axioms Borgers.RobustDesign.expect_lotteryOf
#print axioms Borgers.RobustDesign.combine
#print axioms Borgers.RobustDesign.combine_same
#print axioms Borgers.RobustDesign.combine_ne
#print axioms Borgers.RobustDesign.others_combine
#print axioms Borgers.RobustDesign.combine_others
#print axioms Borgers.RobustDesign.update_combine
#print axioms Borgers.RobustDesign.combine_self
#print axioms Borgers.RobustDesign.map_combine
#print axioms Borgers.RobustDesign.independent
#print axioms Borgers.RobustDesign.independent_weights
#print axioms Borgers.RobustDesign.expect_independent
#print axioms Borgers.RobustDesign.mem_support_independent
#print axioms Borgers.RobustDesign.expect_independent_combine
#print axioms Borgers.RobustDesign.independent_dirac
#print axioms Borgers.RobustDesign.TypeSpace
#print axioms Borgers.RobustDesign.TypeSpace.mk
#print axioms Borgers.RobustDesign.TypeSpace.nonempty
#print axioms Borgers.RobustDesign.TypeSpace.payoffType
#print axioms Borgers.RobustDesign.TypeSpace.belief
#print axioms Borgers.RobustDesign.TypeSpace.payoffTypes
#print axioms Borgers.RobustDesign.TypeSpace.payoffTypesOthers
#print axioms Borgers.RobustDesign.TypeSpace.payoffTypes_apply
#print axioms Borgers.RobustDesign.TypeSpace.payoffTypes_combine
#print axioms Borgers.RobustDesign.TypeSpace.payoffTypes_update
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefClosed
#print axioms Borgers.RobustDesign.TypeSpace.isBeliefClosed_iff
#print axioms Borgers.RobustDesign.TypeSpace.marginal
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior
#print axioms Borgers.RobustDesign.TypeSpace.HasCommonPrior
#print axioms Borgers.RobustDesign.TypeSpace.EveryPayoffType
#print axioms Borgers.RobustDesign.TypeSpace.LargeVarietyOfCertainties
#print axioms Borgers.RobustDesign.TypeSpace.PayoffTypesFree
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefComplete
#print axioms Borgers.RobustDesign.TypeSpace.IsLocallyFinite
#print axioms Borgers.RobustDesign.Mechanism
#print axioms Borgers.RobustDesign.Mechanism.mk
#print axioms Borgers.RobustDesign.Mechanism.nonempty
#print axioms Borgers.RobustDesign.Mechanism.outcome
#print axioms Borgers.RobustDesign.DirectMechanism
#print axioms Borgers.RobustDesign.ReducedMechanism
#print axioms Borgers.RobustDesign.StrategyProfile
#print axioms Borgers.RobustDesign.StrategyProfile.at
#print axioms Borgers.RobustDesign.StrategyProfile.atOthers
#print axioms Borgers.RobustDesign.Mechanism.mixedOutcome
#print axioms Borgers.RobustDesign.Mechanism.outcomeAt
#print axioms Borgers.RobustDesign.interimUtility
#print axioms Borgers.RobustDesign.IsBayesianEquilibriumOn
#print axioms Borgers.RobustDesign.IsBayesianEquilibrium
#print axioms Borgers.RobustDesign.IsBeliefIndependent
#print axioms Borgers.RobustDesign.exPostUtility
#print axioms Borgers.RobustDesign.IsExPostEquilibrium
#print axioms Borgers.RobustDesign.StrategyProfile.at_combine
#print axioms Borgers.RobustDesign.StrategyProfile.update_at
#print axioms Borgers.RobustDesign.interimUtility_eq_expect
#print axioms Borgers.RobustDesign.expect_mixedOutcome_combine
#print axioms Borgers.RobustDesign.interimUtility_eq_pure
#print axioms Borgers.RobustDesign.exPostUtility_eq_pure
#print axioms Borgers.RobustDesign.isBayesianEquilibriumOn_iff_pure
#print axioms Borgers.RobustDesign.isBayesianEquilibriumOn_univ
#print axioms Borgers.RobustDesign.isBayesianEquilibrium_iff_pure
#print axioms Borgers.RobustDesign.isExPostEquilibrium_iff
#print axioms Borgers.RobustDesign.reportUtility
#print axioms Borgers.RobustDesign.interimPayment
#print axioms Borgers.RobustDesign.reportValue
#print axioms Borgers.RobustDesign.IsBayesianIC
#print axioms Borgers.RobustDesign.IsInterimIR
#print axioms Borgers.RobustDesign.reportUtility_eq
#print axioms Borgers.RobustDesign.quasiLinear
#print axioms Borgers.RobustDesign.transferMechanism
#print axioms Borgers.RobustDesign.truthful
#print axioms Borgers.RobustDesign.truthfulReduced
#print axioms Borgers.RobustDesign.mixedOutcome_dirac
#print axioms Borgers.RobustDesign.mixedOutcome_combine_dirac
#print axioms Borgers.RobustDesign.interimUtility_truthful
#print axioms Borgers.RobustDesign.isBayesianIC_iff
#print axioms Borgers.RobustDesign.isExPostEquilibrium_reduced_iff
#print axioms Borgers.RobustDesign.mapOthers
#print axioms Borgers.RobustDesign.mapOthers_apply
#print axioms Borgers.RobustDesign.map_congr_support
#print axioms Borgers.RobustDesign.lottery_eq_of_map_injOn
#print axioms Borgers.RobustDesign.BeliefStage
#print axioms Borgers.RobustDesign.BeliefStage.mk
#print axioms Borgers.RobustDesign.BeliefStage.Upto
#print axioms Borgers.RobustDesign.BeliefStage.Below
#print axioms Borgers.RobustDesign.BeliefStage.restrict
#print axioms Borgers.RobustDesign.BeliefStage.last
#print axioms Borgers.RobustDesign.firstStage
#print axioms Borgers.RobustDesign.mapSecond
#print axioms Borgers.RobustDesign.BeliefStage.next
#print axioms Borgers.RobustDesign.stage
#print axioms Borgers.RobustDesign.truncate
#print axioms Borgers.RobustDesign.Hierarchy
#print axioms Borgers.RobustDesign.Hierarchy.eq_of_le
#print axioms Borgers.RobustDesign.lottery_eq_of_levels
#print axioms Borgers.RobustDesign.TypeSpace.hierarchyUpto
#print axioms Borgers.RobustDesign.TypeSpace.hierarchy
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_first_order
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_higher_order
#print axioms Borgers.RobustDesign.TypeSpace.hierarchy_eq_of_morphism
#print axioms Borgers.RobustDesign.TypeSpace.typeBelief
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_hierarchy_determines
#print axioms Borgers.RobustDesign.TypeSpace.Certain
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_common_certainty
#print axioms Borgers.RobustDesign.TypeSpace.isBeliefClosed_of_certain
#print axioms Borgers.RobustDesign.TypeSpace.nonempty_lottery
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefComplete.everyPayoffType
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefComplete.payoffTypesFree
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefComplete.largeVariety
#print axioms Borgers.RobustDesign.TypeSpace.LargeVarietyOfCertainties.everyPayoffType
#print axioms Borgers.RobustDesign.TypeSpace.isBeliefClosed_iUnion
#print axioms Borgers.RobustDesign.TypeSpace.isBeliefClosed_univ
#print axioms Borgers.RobustDesign.TypeSpace.isLocallyFinite_of_finite
#print axioms Borgers.RobustDesign.TypeSpace.relabel
#print axioms Borgers.RobustDesign.TypeSpace.hierarchy_relabel
#print axioms Borgers.RobustDesign.IsFiniteType
#print axioms Borgers.RobustDesign.isFiniteType_of_finite
#print axioms Borgers.RobustDesign.FiniteType
#print axioms Borgers.RobustDesign.toFiniteType
#print axioms Borgers.RobustDesign.map_toFiniteType_eq
#print axioms Borgers.RobustDesign.singletonSpace
#print axioms Borgers.RobustDesign.finiteTypes
#print axioms Borgers.RobustDesign.finiteTypes_belief
#print axioms Borgers.RobustDesign.exists_toFiniteType
#print axioms Borgers.RobustDesign.finiteTypes_hierarchy
#print axioms Borgers.RobustDesign.isBeliefClosed_range
#print axioms Borgers.RobustDesign.exists_finite_closed
#print axioms Borgers.RobustDesign.finiteTypes_isLocallyFinite
#print axioms Borgers.RobustDesign.adjoin
#print axioms Borgers.RobustDesign.finiteTypes_isBeliefComplete
#print axioms Borgers.RobustDesign.finiteTypes_largeVariety
#print axioms Borgers.RobustDesign.condProb
#print axioms Borgers.RobustDesign.prob_eq_sum
#print axioms Borgers.RobustDesign.prob_singleton
#print axioms Borgers.RobustDesign.prob_univ
#print axioms Borgers.RobustDesign.prob_congr
#print axioms Borgers.RobustDesign.condProb_singleton
#print axioms Borgers.RobustDesign.uniform
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior.weights_eq
#print axioms Borgers.RobustDesign.TypeSpace.beliefEvent
#print axioms Borgers.RobustDesign.TypeSpace.payoffEvent
#print axioms Borgers.RobustDesign.TypeSpace.payoffEventAt
#print axioms Borgers.RobustDesign.TypeSpace.payoffEventOthers
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior.update_eq
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior.product_form
#print axioms Borgers.RobustDesign.TypeSpace.types_independent
#print axioms Borgers.RobustDesign.TypeSpace.proposition_10_1_general
#print axioms Borgers.RobustDesign.TypeSpace.beliefEvent_pos
#print axioms Borgers.RobustDesign.TypeSpace.proposition_10_1
#print axioms Borgers.RobustDesign.TypeSpace.equation_10_6
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior.condProb_type
#print axioms Borgers.RobustDesign.TypeSpace.equation_10_8
#print axioms Borgers.RobustDesign.TypeSpace.independentSpace
#print axioms Borgers.RobustDesign.TypeSpace.marginal_independent
#print axioms Borgers.RobustDesign.TypeSpace.independent_weights_eq
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_independent
#print axioms Borgers.RobustDesign.TypeSpace.independentSpace_isCommonPrior
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_one_belief
#print axioms Borgers.RobustDesign.TypeSpace.CremerMcLean
#print axioms Borgers.RobustDesign.TypeSpace.BeliefsConvexlyIndependent
#print axioms Borgers.RobustDesign.TypeSpace.CremerMcLean.injective
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_7_cremer_mclean_iff
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_deterministic
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_3_different
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_4_no_common_prior
#print axioms Borgers.RobustDesign.TypeSpace.claim_10_4_finite_types
#print axioms Borgers.RobustDesign.equation_10_8_printed_false
#print axioms Borgers.RobustDesign.commonKnowledgeSpace
#print axioms Borgers.RobustDesign.commonKnowledgeSpace_largeVariety
#print axioms Borgers.RobustDesign.claim_10_4_common_knowledge
#print axioms Borgers.RobustDesign.directOf
#print axioms Borgers.RobustDesign.interimUtility_directOf
#print axioms Borgers.RobustDesign.proposition_10_2
#print axioms Borgers.RobustDesign.reducedOf
#print axioms Borgers.RobustDesign.claim_10_6_choice_iff
#print axioms Borgers.RobustDesign.claim_10_6_choice_irrelevant
#print axioms Borgers.RobustDesign.mixedOutcome_reducedOf
#print axioms Borgers.RobustDesign.outcomeAt_reducedOf
#print axioms Borgers.RobustDesign.proposition_10_3
#print axioms Borgers.RobustDesign.interimUtility_of_certain
#print axioms Borgers.RobustDesign.proposition_10_4
#print axioms Borgers.RobustDesign.proposition_10_4_finite_types
#print axioms Borgers.RobustDesign.firstChooses
#print axioms Borgers.RobustDesign.expect_firstChooses
#print axioms Borgers.RobustDesign.matchUtility
#print axioms Borgers.RobustDesign.claim_10_6_guessing
#print axioms Borgers.RobustDesign.claim_10_6_own_type
#print axioms Borgers.RobustDesign.bind_weights
#print axioms Borgers.RobustDesign.bind_const
#print axioms Borgers.RobustDesign.independent_bind
#print axioms Borgers.RobustDesign.interimUtility_congr
#print axioms Borgers.RobustDesign.interimUtility_congr_others
#print axioms Borgers.RobustDesign.interimUtility_self
#print axioms Borgers.RobustDesign.patch
#print axioms Borgers.RobustDesign.patch_of_mem
#print axioms Borgers.RobustDesign.patch_of_notMem
#print axioms Borgers.RobustDesign.interimUtility_patch
#print axioms Borgers.RobustDesign.exists_equilibrium_extension
#print axioms Borgers.RobustDesign.proposition_10_5_general
#print axioms Borgers.RobustDesign.proposition_10_5
#print axioms Borgers.RobustDesign.proposition_10_5_finite
#print axioms Borgers.RobustDesign.problem_10_a
#print axioms Borgers.RobustDesign.isBeliefClosed_iInter
#print axioms Borgers.RobustDesign.smallestClosed
#print axioms Borgers.RobustDesign.claim_10_6_smallest
#print axioms Borgers.RobustDesign.claim_10_6_equilibrium_iff
#print axioms Borgers.RobustDesign.expect_mix
#print axioms Borgers.RobustDesign.exists_scoring
#print axioms Borgers.RobustDesign.IsPayoffTypeIC
#print axioms Borgers.RobustDesign.interimPayment_congr
#print axioms Borgers.RobustDesign.proposition_10_6
#print axioms Borgers.RobustDesign.proposition_10_6_iff
#print axioms Borgers.RobustDesign.claim_10_7_utility_unchanged
#print axioms Borgers.RobustDesign.TypeSpace.IsCommonPrior.expect_eq
#print axioms Borgers.RobustDesign.claim_10_7_expected_payment
#print axioms Borgers.RobustDesign.claim_10_7_no_full_extraction
#print axioms Borgers.RobustDesign.SellerType
#print axioms Borgers.RobustDesign.sellerPair
#print axioms Borgers.RobustDesign.sellerPair_self
#print axioms Borgers.RobustDesign.combine_sellerPair_zero
#print axioms Borgers.RobustDesign.combine_sellerPair_one
#print axioms Borgers.RobustDesign.finite_sellerType
#print axioms Borgers.RobustDesign.firstValue
#print axioms Borgers.RobustDesign.secondValue
#print axioms Borgers.RobustDesign.figure_10_1
#print axioms Borgers.RobustDesign.firstBelief
#print axioms Borgers.RobustDesign.secondBelief
#print axioms Borgers.RobustDesign.sellerSpace
#print axioms Borgers.RobustDesign.sellerPrior
#print axioms Borgers.RobustDesign.expect_sellerPrior
#print axioms Borgers.RobustDesign.expect_belief_zero
#print axioms Borgers.RobustDesign.expect_belief_one
#print axioms Borgers.RobustDesign.marginal_sellerPrior
#print axioms Borgers.RobustDesign.sellerPrior_weights
#print axioms Borgers.RobustDesign.belief_weights_zero
#print axioms Borgers.RobustDesign.belief_weights_one
#print axioms Borgers.RobustDesign.sellerSpace_isCommonPrior
#print axioms Borgers.RobustDesign.beliefsConvexlyIndependent_of_two
#print axioms Borgers.RobustDesign.claim_10_2_beliefs
#print axioms Borgers.RobustDesign.claim_10_2_cremer_mclean
#print axioms Borgers.RobustDesign.claim_10_2_not_independent
#print axioms Borgers.RobustDesign.buyerUtility
#print axioms Borgers.RobustDesign.IsSaleRule
#print axioms Borgers.RobustDesign.sellerRevenue
#print axioms Borgers.RobustDesign.ofTable
#print axioms Borgers.RobustDesign.payTable
#print axioms Borgers.RobustDesign.figure_10_2
#print axioms Borgers.RobustDesign.figure_10_3
#print axioms Borgers.RobustDesign.figure_10_4
#print axioms Borgers.RobustDesign.figure_10_5
#print axioms Borgers.RobustDesign.reportUtility_first
#print axioms Borgers.RobustDesign.reportUtility_second
#print axioms Borgers.RobustDesign.sellerRevenue_eq
#print axioms Borgers.RobustDesign.claim_10_2_two_types
#print axioms Borgers.RobustDesign.claim_10_2_probabilities
#print axioms Borgers.RobustDesign.claim_10_2_figure_3
#print axioms Borgers.RobustDesign.claim_10_2_figure_4
#print axioms Borgers.RobustDesign.claim_10_2_figure_5
#print axioms Borgers.RobustDesign.claim_10_2_feasible
#print axioms Borgers.RobustDesign.sellerRevenue_bound
#print axioms Borgers.RobustDesign.claim_10_2_optimal
#print axioms Borgers.RobustDesign.claim_10_2_unique
#print axioms Borgers.RobustDesign.claim_10_2_proposition_10_6
#print axioms Borgers.RobustDesign.claim_10_3_example
#print axioms Borgers.RobustDesign.claim_10_3_stochastic
#print axioms Borgers.RobustDesign.lottery_ext_prob
#print axioms Borgers.RobustDesign.irrelevantPrior
#print axioms Borgers.RobustDesign.expect_irrelevantPrior
#print axioms Borgers.RobustDesign.claim_10_3_payoff_irrelevant
#print axioms Borgers.RobustDesign.marginal_eq_sum
#print axioms Borgers.RobustDesign.TypeSpace.ofPrior
#print axioms Borgers.RobustDesign.claim_10_3_of_prior
#print axioms Borgers.RobustDesign.claim_10_3_payoff_irrelevant_instance
#print axioms Borgers.RobustDesign.infinite_lottery
#print axioms Borgers.RobustDesign.infinite_of_beliefComplete
#print axioms Borgers.RobustDesign.claim_10_4_infinite
#print axioms Borgers.RobustDesign.claim_10_12_linear_independence
#print axioms Borgers.RobustDesign.beliefsConvexlyIndependent_of_scoring
#print axioms Borgers.RobustDesign.cornerWeights
#print axioms Borgers.RobustDesign.cornerBelief
#print axioms Borgers.RobustDesign.cornerSpace
#print axioms Borgers.RobustDesign.claim_10_12_converse_false
#print axioms Borgers.RobustDesign.OthersTwo
#print axioms Borgers.RobustDesign.othersTwo
#print axioms Borgers.RobustDesign.TypeSpace.beliefProb
#print axioms Borgers.RobustDesign.TypeSpace.beliefCond
#print axioms Borgers.RobustDesign.beliefCond_eq
#print axioms Borgers.RobustDesign.typeEvent
#print axioms Borgers.RobustDesign.othersEvent
#print axioms Borgers.RobustDesign.mem_typeEvent
#print axioms Borgers.RobustDesign.mem_othersEvent
#print axioms Borgers.RobustDesign.othersTwo_combine_left
#print axioms Borgers.RobustDesign.othersTwo_combine_right
#print axioms Borgers.RobustDesign.TypeSpace.beliefProb_mono
#print axioms Borgers.RobustDesign.isBayesianIC_add
#print axioms Borgers.RobustDesign.sideBet
#print axioms Borgers.RobustDesign.sideBet_sum
#print axioms Borgers.RobustDesign.expect_bet
#print axioms Borgers.RobustDesign.interimPayment_sideBet_left
#print axioms Borgers.RobustDesign.interimPayment_sideBet_right
#print axioms Borgers.RobustDesign.interimPayment_sideBet_zero
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.mk
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.pos_left
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.pos_right
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.left_mem
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.left_notMem
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.right_mem
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.right_notMem
#print axioms Borgers.RobustDesign.beliefCond_mul
#print axioms Borgers.RobustDesign.beliefCond_mem_Icc
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.bounds
#print axioms Borgers.RobustDesign.bet_factor_pos
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.payment_left
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.payment_right
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.payment_truthful
#print axioms Borgers.RobustDesign.proposition_10_7_general
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingEvent.odds
#print axioms Borgers.RobustDesign.proposition_10_7
#print axioms Borgers.RobustDesign.claim_10_7_bet_attractive
#print axioms Borgers.RobustDesign.sideBet_scale
#print axioms Borgers.RobustDesign.claim_10_7_scaled_bet
#print axioms Borgers.RobustDesign.claim_10_7_unbounded_bet
#print axioms Borgers.RobustDesign.prob_compl
#print axioms Borgers.RobustDesign.beliefProb_univ
#print axioms Borgers.RobustDesign.exists_prob_lt
#print axioms Borgers.RobustDesign.claim_10_7_independent_beliefs
#print axioms Borgers.RobustDesign.commonPrior_expect
#print axioms Borgers.RobustDesign.commonPrior_sum
#print axioms Borgers.RobustDesign.claim_10_7_no_bet_common_prior
#print axioms Borgers.RobustDesign.claim_10_7_common_prior_no_event
#print axioms Borgers.RobustDesign.prob_dirac
#print axioms Borgers.RobustDesign.claim_10_7_belief_complete_no_event
#print axioms Borgers.RobustDesign.coin
#print axioms Borgers.RobustDesign.expect_coin
#print axioms Borgers.RobustDesign.betExampleProb
#print axioms Borgers.RobustDesign.betExampleProb_mem
#print axioms Borgers.RobustDesign.betExample
#print axioms Borgers.RobustDesign.expect_betExample
#print axioms Borgers.RobustDesign.betExample_event
#print axioms Borgers.RobustDesign.proposition_10_7_printed_false
#print axioms Borgers.RobustDesign.outcomeSet
#print axioms Borgers.RobustDesign.allocationSet
#print axioms Borgers.RobustDesign.claim_10_7_projection
#print axioms Borgers.RobustDesign.truthfulReduced_expost
#print axioms Borgers.RobustDesign.outcomeAt_truthfulReduced
#print axioms Borgers.RobustDesign.interimUtility_certain_payoffTypes
#print axioms Borgers.RobustDesign.proposition_10_8
#print axioms Borgers.RobustDesign.claim_10_7_expost_iff
#print axioms Borgers.RobustDesign.TypeSpace.HasSharedCertainties
#print axioms Borgers.RobustDesign.TypeSpace.LargeVarietyOfCertainties.shared
#print axioms Borgers.RobustDesign.TypeSpace.HasSharedCertainties.largeVariety
#print axioms Borgers.RobustDesign.finiteTypes_sharedCertainties
#print axioms Borgers.RobustDesign.reducedWithTransfers
#print axioms Borgers.RobustDesign.equilibriumPayment
#print axioms Borgers.RobustDesign.proposition_10_9
#print axioms Borgers.RobustDesign.proposition_10_9_finite_types
#print axioms Borgers.RobustDesign.reducedWithTransfers_dirac
#print axioms Borgers.RobustDesign.claim_10_7_expost_iff_transfers
#print axioms Borgers.RobustDesign.certaintyExampleUtility
#print axioms Borgers.RobustDesign.certaintyExample_equilibrium
#print axioms Borgers.RobustDesign.certaintyExample_allocation
#print axioms Borgers.RobustDesign.proposition_10_9_printed_false
#print axioms Borgers.RobustDesign.claim_10_7_projection_strict
#print axioms Borgers.RobustDesign.designerObjective
#print axioms Borgers.RobustDesign.IsBayesianIC.payoffTypeIC
#print axioms Borgers.RobustDesign.claim_10_8_two_steps
#print axioms Borgers.RobustDesign.claim_10_8_belief_vectors
#print axioms Borgers.RobustDesign.claim_10_8_shared_beliefs
#print axioms Borgers.RobustDesign.WelfareFunction
#print axioms Borgers.RobustDesign.claim_10_9_vector_order
#print axioms Borgers.RobustDesign.exPostParetoWelfare
#print axioms Borgers.RobustDesign.interimParetoWelfare
#print axioms Borgers.RobustDesign.revenueWelfare
#print axioms Borgers.RobustDesign.Dominates
#print axioms Borgers.RobustDesign.RanksAbove
#print axioms Borgers.RobustDesign.undominatedMechanisms
#print axioms Borgers.RobustDesign.claim_10_9_partial_order
#print axioms Borgers.RobustDesign.claim_10_9_any_belief
#print axioms Borgers.RobustDesign.interimParetoWelfare_eq
#print axioms Borgers.RobustDesign.interimParetoWelfare_directOf
#print axioms Borgers.RobustDesign.claim_10_9_expost_interim
#print axioms Borgers.RobustDesign.claim_10_9_incomplete_pareto
#print axioms Borgers.RobustDesign.claim_10_9_incomplete_types
#print axioms Borgers.RobustDesign.exists_equilibrium_prescribed
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.mk
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.ne
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.left_injective
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.right_injective
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.left_certain
#print axioms Borgers.RobustDesign.TypeSpace.IsBettingCycle.right_certain
#print axioms Borgers.RobustDesign.finiteTypes_bettingCycle
#print axioms Borgers.RobustDesign.matchBet
#print axioms Borgers.RobustDesign.matchBetMechanism
#print axioms Borgers.RobustDesign.paymentUtility
#print axioms Borgers.RobustDesign.matchBet_ge
#print axioms Borgers.RobustDesign.matchBet_sum
#print axioms Borgers.RobustDesign.expect_matchBet
#print axioms Borgers.RobustDesign.matchBet_equilibrium
#print axioms Borgers.RobustDesign.withPayments
#print axioms Borgers.RobustDesign.expect_withPayments
#print axioms Borgers.RobustDesign.interimUtility_withPayments
#print axioms Borgers.RobustDesign.withPayments_equilibrium
#print axioms Borgers.RobustDesign.withPayments_allocation
#print axioms Borgers.RobustDesign.exists_improvement
#print axioms Borgers.RobustDesign.incentiveCompatibleMechanisms
#print axioms Borgers.RobustDesign.feasibleMechanisms
#print axioms Borgers.RobustDesign.claim_10_10_other_problems
#print axioms Borgers.RobustDesign.claim_10_10_utility_unbounded
#print axioms Borgers.RobustDesign.claim_10_10_fees_unbounded
#print axioms Borgers.RobustDesign.claim_10_10_lump_sum
#print axioms Borgers.RobustDesign.unitAuctionUtility
#print axioms Borgers.RobustDesign.unitAuction_nonempty
#print axioms Borgers.RobustDesign.proposition_10_10
#print axioms Borgers.RobustDesign.proposition_10_11
#print axioms Borgers.RobustDesign.unitAuction_feasible_nonempty
#print axioms Borgers.RobustDesign.undominated_empty
#print axioms Borgers.RobustDesign.directOf_truthful
#print axioms Borgers.RobustDesign.proposition_10_10_empty
#print axioms Borgers.RobustDesign.proposition_10_11_empty
#print axioms Borgers.RobustDesign.surplusWelfare
#print axioms Borgers.RobustDesign.claim_10_10_surplus_transfers
#print axioms Borgers.RobustDesign.claim_10_10_surplus
#print axioms Borgers.RobustDesign.claim_10_10_surplus_auction
#print axioms Borgers.RobustDesign.claim_10_10_agents_sum
#print axioms Borgers.RobustDesign.tradeTypes
#print axioms Borgers.RobustDesign.tradeStrategies
#print axioms Borgers.RobustDesign.tradeOutcome
#print axioms Borgers.RobustDesign.tradeUtility
#print axioms Borgers.RobustDesign.tradeTypes_nonempty
#print axioms Borgers.RobustDesign.tradeTypes_seller
#print axioms Borgers.RobustDesign.buyerValue
#print axioms Borgers.RobustDesign.seller_utility
#print axioms Borgers.RobustDesign.buyer_utility
#print axioms Borgers.RobustDesign.fixedPriceMechanism
#print axioms Borgers.RobustDesign.priceChoiceMechanism
#print axioms Borgers.RobustDesign.lowPrice
#print axioms Borgers.RobustDesign.highPrice
#print axioms Borgers.RobustDesign.price_cases
#print axioms Borgers.RobustDesign.pricePure
#print axioms Borgers.RobustDesign.valueAt
#print axioms Borgers.RobustDesign.valueAt_mem
#print axioms Borgers.RobustDesign.fixedPrice_outcomeAt
#print axioms Borgers.RobustDesign.priceChoice_outcomeAt
#print axioms Borgers.RobustDesign.combine_seller
#print axioms Borgers.RobustDesign.combine_buyer
#print axioms Borgers.RobustDesign.seller_interim
#print axioms Borgers.RobustDesign.buyer_interim
#print axioms Borgers.RobustDesign.pricePure_equilibrium
#print axioms Borgers.RobustDesign.problem_10_b
#print axioms Borgers.RobustDesign.problem_10_b_finite_types
#print axioms Borgers.RobustDesign.problem_10_b_interim
#print axioms Borgers.RobustDesign.problem_10_b_never_expost
#print axioms Borgers.RobustDesign.SquareTypes
#print axioms Borgers.RobustDesign.squareUtility
#print axioms Borgers.RobustDesign.squareTypes_nonempty
#print axioms Borgers.RobustDesign.constantMechanism
#print axioms Borgers.RobustDesign.unanimityVote
#print axioms Borgers.RobustDesign.unanimityVote_veto
#print axioms Borgers.RobustDesign.unanimityVote_pivotal
#print axioms Borgers.RobustDesign.fin_two_succ_ne
#print axioms Borgers.RobustDesign.constant_interim
#print axioms Borgers.RobustDesign.problem_10_c_weak
#print axioms Borgers.RobustDesign.squareExtreme
#print axioms Borgers.RobustDesign.vote_interim
#print axioms Borgers.RobustDesign.problem_10_c_general
#print axioms Borgers.RobustDesign.problem_10_c
#print axioms Borgers.RobustDesign.votingUtility
#print axioms Borgers.RobustDesign.typeUtility
#print axioms Borgers.RobustDesign.typeUtility_injective
#print axioms Borgers.RobustDesign.bestOf
#print axioms Borgers.RobustDesign.bestOf_spec
#print axioms Borgers.RobustDesign.eq_bestOf
#print axioms Borgers.RobustDesign.worstOf
#print axioms Borgers.RobustDesign.worstOf_spec
#print axioms Borgers.RobustDesign.eq_worstOf
#print axioms Borgers.RobustDesign.worst_ne_best
#print axioms Borgers.RobustDesign.worstOf_ne_bestOf
#print axioms Borgers.RobustDesign.equityOf
#print axioms Borgers.RobustDesign.equityOf_eq_one
#print axioms Borgers.RobustDesign.equityOf_eq_zero
#print axioms Borgers.RobustDesign.equityOf_eq_half
#print axioms Borgers.RobustDesign.equityOf_le_half
#print axioms Borgers.RobustDesign.half_le_equityOf
#print axioms Borgers.RobustDesign.votingUtility_combine
#print axioms Borgers.RobustDesign.interimUtility_voting
#print axioms Borgers.RobustDesign.interimUtility_voting_self
#print axioms Borgers.RobustDesign.outcomeAt_of_dirac
#print axioms Borgers.RobustDesign.expect_outcomeAt
#print axioms Borgers.RobustDesign.PositiveUnanimity
#print axioms Borgers.RobustDesign.NegativeUnanimity
#print axioms Borgers.RobustDesign.equation_10_9
#print axioms Borgers.RobustDesign.IsDictatorial
#print axioms Borgers.RobustDesign.bookWeights
#print axioms Borgers.RobustDesign.expect_bookWeights
#print axioms Borgers.RobustDesign.isDictatorial_two_iff
#print axioms Borgers.RobustDesign.dictatorship
#print axioms Borgers.RobustDesign.dictatorStrategy
#print axioms Borgers.RobustDesign.definition_10_19_weights
#print axioms Borgers.RobustDesign.dictatorship_outcomeAt
#print axioms Borgers.RobustDesign.expect_dictatorship
#print axioms Borgers.RobustDesign.dictatorship_weights
#print axioms Borgers.RobustDesign.randomDictatorship_isDictatorial
#print axioms Borgers.RobustDesign.randomDictatorship_equilibrium
#print axioms Borgers.RobustDesign.randomDictatorship_beliefIndependent
#print axioms Borgers.RobustDesign.dictatorStrategy_unique
#print axioms Borgers.RobustDesign.outcomeAt_eq_of_dictatorial
#print axioms Borgers.RobustDesign.claim_10_11_without_loss
#print axioms Borgers.RobustDesign.equityWelfare
#print axioms Borgers.RobustDesign.exPostParetoWelfare_voting
#print axioms Borgers.RobustDesign.ranksAbove_expost_iff
#print axioms Borgers.RobustDesign.ranksAbove_interim_iff
#print axioms Borgers.RobustDesign.ranksAbove_equity_iff
#print axioms Borgers.RobustDesign.StrictRanking
#print axioms Borgers.RobustDesign.rankingOf
#print axioms Borgers.RobustDesign.StrictRanking.exists_top
#print axioms Borgers.RobustDesign.rankTop
#print axioms Borgers.RobustDesign.rankTop_mem
#print axioms Borgers.RobustDesign.rankTop_spec
#print axioms Borgers.RobustDesign.rankTop_eq
#print axioms Borgers.RobustDesign.CompromiseStrategy
#print axioms Borgers.RobustDesign.compromiseStrategy_finite
#print axioms Borgers.RobustDesign.agreed
#print axioms Borgers.RobustDesign.mem_agreed
#print axioms Borgers.RobustDesign.choiceSet
#print axioms Borgers.RobustDesign.choiceSet_of_nonempty
#print axioms Borgers.RobustDesign.choiceSet_of_empty
#print axioms Borgers.RobustDesign.choiceSet_congr
#print axioms Borgers.RobustDesign.choiceSet_nonempty
#print axioms Borgers.RobustDesign.pick
#print axioms Borgers.RobustDesign.compromise
#print axioms Borgers.RobustDesign.pick_eq
#print axioms Borgers.RobustDesign.pick_eq_iff
#print axioms Borgers.RobustDesign.pick_mem
#print axioms Borgers.RobustDesign.pick_mem_agreed
#print axioms Borgers.RobustDesign.pick_spec
#print axioms Borgers.RobustDesign.pick_congr
#print axioms Borgers.RobustDesign.definition_10_20_fallback
#print axioms Borgers.RobustDesign.definition_10_20_compromise
#print axioms Borgers.RobustDesign.definition_10_20_outside
#print axioms Borgers.RobustDesign.expect_compromise
#print axioms Borgers.RobustDesign.pick_add_best
#print axioms Borgers.RobustDesign.pick_drop_worst
#print axioms Borgers.RobustDesign.pick_true_ranking
#print axioms Borgers.RobustDesign.IsTruthful
#print axioms Borgers.RobustDesign.AvoidsWorst
#print axioms Borgers.RobustDesign.addBest
#print axioms Borgers.RobustDesign.reportTruth
#print axioms Borgers.RobustDesign.dropWorst
#print axioms Borgers.RobustDesign.improve
#print axioms Borgers.RobustDesign.dropWorst_of_best
#print axioms Borgers.RobustDesign.improve_truthful
#print axioms Borgers.RobustDesign.pick_addBest_le
#print axioms Borgers.RobustDesign.pick_dropWorst_le
#print axioms Borgers.RobustDesign.pick_reportTruth_le
#print axioms Borgers.RobustDesign.improve_le
#print axioms Borgers.RobustDesign.IsWeaklyDominatedBy
#print axioms Borgers.RobustDesign.isWeaklyDominatedBy_of_pick
#print axioms Borgers.RobustDesign.agreed_update_of_forall
#print axioms Borgers.RobustDesign.claim_10_11_add_best
#print axioms Borgers.RobustDesign.claim_10_11_true_ranking
#print axioms Borgers.RobustDesign.claim_10_11_true_ranking_zero_weight
#print axioms Borgers.RobustDesign.claim_10_11_drop_worst
#print axioms Borgers.RobustDesign.independent_map
#print axioms Borgers.RobustDesign.map_dirac
#print axioms Borgers.RobustDesign.exists_equilibrium_restricted
#print axioms Borgers.RobustDesign.IsTruthfulProfile
#print axioms Borgers.RobustDesign.AvoidsWorstProfile
#print axioms Borgers.RobustDesign.interimUtility_compromise
#print axioms Borgers.RobustDesign.interimUtility_dictatorship
#print axioms Borgers.RobustDesign.interimUtility_improve_le
#print axioms Borgers.RobustDesign.exists_truthful_equilibrium
#print axioms Borgers.RobustDesign.singletonStrategy
#print axioms Borgers.RobustDesign.singletonStrategy_truthful
#print axioms Borgers.RobustDesign.singletonStrategy_avoids
#print axioms Borgers.RobustDesign.pick_of_empty
#print axioms Borgers.RobustDesign.pick_singleton_ge
#print axioms Borgers.RobustDesign.pick_le_of_singletons
#print axioms Borgers.RobustDesign.claim_10_11_truthful_interim
#print axioms Borgers.RobustDesign.singletonProfile
#print axioms Borgers.RobustDesign.claim_10_11_singleton_equilibrium
#print axioms Borgers.RobustDesign.expect_outcomeAt_compromise
#print axioms Borgers.RobustDesign.weights_outcomeAt_compromise
#print axioms Borgers.RobustDesign.truthful_positiveUnanimity
#print axioms Borgers.RobustDesign.pick_ne_worst
#print axioms Borgers.RobustDesign.truthful_negativeUnanimity
#print axioms Borgers.RobustDesign.equityOf_pick_ge
#print axioms Borgers.RobustDesign.truthful_equity
#print axioms Borgers.RobustDesign.exists_unit_numbering
#print axioms Borgers.RobustDesign.exists_medal_utility
#print axioms Borgers.RobustDesign.TypeSpace.ContainsFiniteSpaces
#print axioms Borgers.RobustDesign.finiteTypes_containsFiniteSpaces
#print axioms Borgers.RobustDesign.exists_two_types
#print axioms Borgers.RobustDesign.interimUtility_certain
#print axioms Borgers.RobustDesign.exists_two_type_equilibrium
#print axioms Borgers.RobustDesign.expect_pick_le
#print axioms Borgers.RobustDesign.typeUtility_eq
#print axioms Borgers.RobustDesign.exists_compromise_equilibrium
#print axioms Borgers.RobustDesign.proposition_10_13_15_general
#print axioms Borgers.RobustDesign.proposition_10_13_general
#print axioms Borgers.RobustDesign.proposition_10_15_general
#print axioms Borgers.RobustDesign.proposition_10_13_all_weights
#print axioms Borgers.RobustDesign.proposition_10_13
#print axioms Borgers.RobustDesign.proposition_10_15
#print axioms Borgers.RobustDesign.exists_truthful_equilibrium_worst
#print axioms Borgers.RobustDesign.proposition_10_13_proof_printed_false
#print axioms Borgers.RobustDesign.proposition_10_15_proof_printed_false
#print axioms Borgers.RobustDesign.endnote_8_printed_false
#print axioms Borgers.RobustDesign.expect_eq_of_ge
#print axioms Borgers.RobustDesign.endnote_8_common_prior
#print axioms Borgers.RobustDesign.threeUtility
#print axioms Borgers.RobustDesign.agreementPayoffs
#print axioms Borgers.RobustDesign.certaintySpace
#print axioms Borgers.RobustDesign.ownUtility
#print axioms Borgers.RobustDesign.listProfile
#print axioms Borgers.RobustDesign.agreementSets
#print axioms Borgers.RobustDesign.bestOf_eq
#print axioms Borgers.RobustDesign.best_first
#print axioms Borgers.RobustDesign.best_second
#print axioms Borgers.RobustDesign.pick_agreement
#print axioms Borgers.RobustDesign.claim_10_11_agreement_outcome
#print axioms Borgers.RobustDesign.agreement_utility
#print axioms Borgers.RobustDesign.agreement_dictatorship
#print axioms Borgers.RobustDesign.claim_10_11_agreement_preferred_iff
#print axioms Borgers.RobustDesign.claim_10_11_agreement_equilibrium_iff
#print axioms Borgers.RobustDesign.claim_10_11_agreement_printed_false
#print axioms Borgers.RobustDesign.claim_10_11_agreement_degenerate
#print axioms Borgers.RobustDesign.claim_10_11_minimal_closed
#print axioms Borgers.RobustDesign.voting_model_instance
#print axioms Borgers.RobustDesign.claim_10_11_agreement_equity
#print axioms Borgers.RobustDesign.claim_10_11_printed_sets_false
#print axioms Borgers.RobustDesign.outcomeAt_of_common_best
#print axioms Borgers.RobustDesign.claim_10_11_common_best
#print axioms Borgers.RobustDesign.claim_10_11_common_worst
#print axioms Borgers.RobustDesign.claim_10_11_top_is_bottom
#print axioms Borgers.RobustDesign.claim_10_11_zero_welfare_printed_false
#print axioms Borgers.RobustDesign.claim_10_11_half_printed_false
#print axioms Borgers.RobustDesign.TypeSpace.CertainOfTypes
#print axioms Borgers.RobustDesign.TypeSpace.IsBeliefComplete.certainOfTypes
#print axioms Borgers.RobustDesign.exists_blocking_utility
#print axioms Borgers.RobustDesign.lottery_eq_of_le
#print axioms Borgers.RobustDesign.outcome_ge_of_certain
#print axioms Borgers.RobustDesign.proposition_10_14_general
#print axioms Borgers.RobustDesign.proposition_10_14
#print axioms Borgers.RobustDesign.toCandidateLottery
#print axioms Borgers.RobustDesign.exists_toCandidateLottery
#print axioms Borgers.RobustDesign.lotteryUtility_eq
#print axioms Borgers.RobustDesign.beliefMeasure
#print axioms Borgers.RobustDesign.beliefMeasure_isProbability
#print axioms Borgers.RobustDesign.integral_beliefMeasure
#print axioms Borgers.RobustDesign.ae_beliefMeasure
#print axioms Borgers.RobustDesign.mechanismOutcome_eq
#print axioms Borgers.RobustDesign.isBayesianMechanismEquilibrium_of
#print axioms Borgers.RobustDesign.proposition_10_12
#print axioms Borgers.RobustDesign.proposition_10_12_book
#print axioms Borgers.RobustDesign.proposition_10_12_instance
#print axioms Borgers.RobustDesign.claim_10_11_belief_dependent
