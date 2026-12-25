/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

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
