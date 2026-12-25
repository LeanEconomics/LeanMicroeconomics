import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import StrzaleckiLogitMixtures.EntropyCost
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiRandomUtility.Regularity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CEFoundations.IntegerAlternative
import StrzaleckiRandomUtility.SmallSets
import Mathlib.Data.Finset.Sort
import StrzaleckiRandomUtility.IdentificationPreferences
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive perturbed utility

Strzalecki, *Stochastic Choice Theory*, Definitions 3.34 and 3.37 and the text of p. 42.

* The cost of Definition 3.37 is `c_A(p) = ∑_{x ∈ A} φ(p(x))`, a sum over the menu, so it depends on
  the menu when `φ(0) ≠ 0`. `MenuPURep` is Definition 3.34 with such a cost; for a cost that does
  not depend on the menu it is `PURep` of project 02 (`puRep_iff_menu`).
* `φ` has values in `(-∞, ∞]`: it is a function with values in `EReal`, of which only the values on
  `[0, 1]` matter. It is finite on `(0, 1)`, strictly convex on `[0, 1]` and `C¹` on `(0, 1)`
  (`IsCost`). No continuity at `0` and `1` is assumed.
* Everything follows from one inequality, `IsBest.exchange`: moving a small probability from `y` to
  `x` does not pay.
* Proved here for every set `X`: APU implies Regularity, steep costs imply Positivity, the
  first-order condition, uniqueness of the solution, and the bus example.
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Definitions -/

/-- **Definition 3.34 with a cost that depends on the menu** (Strzalecki, pp. 41-42): for every menu
`A` the probability vector `ρ(·, A)` maximizes `∑_{x ∈ A} v(x) p(x) - c_A(p)` over `Δ(A)`. -/
structure MenuPURep (v : X → ℝ) (c : Finset X → (X → ℝ) → EReal) (ρ : SCF X) : Prop where
  cost_ne_bot : ∀ A p, IsProbOn A p → c A p ≠ ⊥
  isMax : ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p → ((∑ x ∈ A, v x * p x : ℝ) : EReal) -
    c A p ≤ ((∑ x ∈ A, v x * ρ.P A x : ℝ) : EReal) - c A (ρ.P A)

/-- For a cost that does not depend on the menu this is Definition 3.34. -/
theorem puRep_iff_menu {v : X → ℝ} {c : (X → ℝ) → EReal} {ρ : SCF X} :
    PURep v c ρ ↔ (∀ p, c p ≠ ⊥) ∧ MenuPURep v (fun _ => c) ρ :=
  ⟨fun h => ⟨h.cost_ne_bot, fun _ p _ => h.cost_ne_bot p, h.isMax⟩, fun h => ⟨h.1, h.2.isMax⟩⟩

/-- The functions `φ : [0, 1] → (-∞, ∞]` of **Definition 3.37** (Strzalecki, p. 42): strictly convex
on `[0, 1]`, finite and `C¹` on `(0, 1)`. -/
structure IsCost (φ : ℝ → EReal) : Prop where
  ne_bot : ∀ q ∈ Set.Icc (0 : ℝ) 1, φ q ≠ ⊥
  ne_top : ∀ q ∈ Set.Ioo (0 : ℝ) 1, φ q ≠ ⊤
  strictConvex : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, q ≠ r → ∀ a b : ℝ, 0 < a →
    0 < b → a + b = 1 → φ (a * q + b * r) < (a : EReal) * φ q + (b : EReal) * φ r
  contDiff : ContDiffOn ℝ 1 (fun q => (φ q).toReal) (Set.Ioo 0 1)

/-- The derivative `φ'` of the cost. -/
noncomputable def marginal (φ : ℝ → EReal) : ℝ → ℝ := deriv fun q => (φ q).toReal

/-- The cost is **steep** (Strzalecki, p. 42): `φ'(q) → -∞` for `q → 0`. -/
def IsSteep (φ : ℝ → EReal) : Prop := Tendsto (marginal φ) (𝓝[>] 0) atBot

/-- **Definition 3.37, additive perturbed utility** (Strzalecki, p. 42): a perturbed utility
representation with the cost `c_A(p) = ∑_{x ∈ A} φ(p(x))`. -/
structure APURep (v : X → ℝ) (φ : ℝ → EReal) (ρ : SCF X) : Prop where
  cost : IsCost φ
  rep : MenuPURep v (fun A p => ∑ x ∈ A, φ (p x)) ρ

/-- `ρ` has an additive perturbed utility representation. -/
def HasAPU (ρ : SCF X) : Prop := ∃ v φ, APURep v φ ρ

/-- `ρ` has an additive perturbed utility representation with steep cost. -/
def HasSteepAPU (ρ : SCF X) : Prop := ∃ v φ, APURep v φ ρ ∧ IsSteep φ

/-- `p` is a solution of the problem of Definition 3.37 for the menu `A`. -/
structure IsBest (v : X → ℝ) (φ : ℝ → EReal) (A : Finset X) (p : X → ℝ) : Prop where
  prob : IsProbOn A p
  isMax : ∀ q, IsProbOn A q → ((∑ x ∈ A, v x * q x : ℝ) : EReal) - ∑ x ∈ A, φ (q x) ≤
    ((∑ x ∈ A, v x * p x : ℝ) : EReal) - ∑ x ∈ A, φ (p x)

/-! ### Sums in the extended reals -/

theorem ereal_sum_ne_bot {A : Finset X} {f : X → EReal} (h : ∀ x ∈ A, f x ≠ ⊥) :
    ∑ x ∈ A, f x ≠ ⊥ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨h a (Finset.mem_insert_self a s),
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)⟩

theorem ereal_ne_top_of_sum {A : Finset X} {f : X → EReal} (h : ∀ x ∈ A, f x ≠ ⊥)
    (hs : ∑ x ∈ A, f x ≠ ⊤) : ∀ x ∈ A, f x ≠ ⊤ := by
  classical
  intro x hx hx'
  refine hs ?_
  rw [← Finset.add_sum_erase A f hx, hx']
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot fun y hy => h y (Finset.mem_of_mem_erase hy))

theorem ereal_coe_sum (A : Finset X) (f : X → ℝ) :
    ((∑ x ∈ A, f x : ℝ) : EReal) = ∑ x ∈ A, (f x : EReal) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem ereal_sum_eq_coe {A : Finset X} {f : X → EReal} (h : ∀ x ∈ A, f x ≠ ⊥)
    (h' : ∀ x ∈ A, f x ≠ ⊤) : ∑ x ∈ A, f x = ((∑ x ∈ A, (f x).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun x hx => (EReal.coe_toReal (h' x hx) (h x hx)).symm

/-! ### Properties of the cost -/

theorem IsCost.coe_toReal {φ : ℝ → EReal} (h : IsCost φ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (((φ q).toReal : ℝ) : EReal) = φ q :=
  EReal.coe_toReal (h.ne_top q hq) (h.ne_bot q (Set.Ioo_subset_Icc_self hq))

theorem IsCost.hasDerivAt {φ : ℝ → EReal} (h : IsCost φ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => (φ q).toReal) (marginal φ q) q :=
  ((h.contDiff.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioo.mem_nhds hq)).hasDerivAt

theorem IsCost.continuousOn_marginal {φ : ℝ → EReal} (h : IsCost φ) :
    ContinuousOn (marginal φ) (Set.Ioo 0 1) :=
  h.contDiff.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- Convexity between an interior point and a point with finite cost, in real numbers. -/
theorem IsCost.real_convex {φ : ℝ → EReal} (h : IsCost φ) {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hne : q ≠ p) (hfin : φ q ≠ ⊤) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (φ ((1 - t) * p + t * q)).toReal < (1 - t) * (φ p).toReal + t * (φ q).toReal := by
  have hm : (1 - t) * p + t * q ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨p0, p1⟩ := hp
    obtain ⟨q0, q1⟩ := hq
    constructor <;> nlinarith
  have h2 := h.strictConvex p (Set.Ioo_subset_Icc_self hp) q hq hne.symm (1 - t) t (by linarith) h0
    (by ring)
  rw [← h.coe_toReal hm, ← h.coe_toReal hp, ← EReal.coe_toReal hfin (h.ne_bot q hq),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
  exact h2

/-- The cost lies above its tangents, in real numbers. -/
theorem IsCost.tangent {φ : ℝ → EReal} (h : IsCost φ) {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hne : q ≠ p) (hfin : φ q ≠ ⊤) :
    (φ p).toReal + marginal φ p * (q - p) < (φ q).toReal := by
  have weak : ∀ r ∈ Set.Icc (0 : ℝ) 1, r ≠ p → φ r ≠ ⊤ →
      marginal φ p * (r - p) ≤ (φ r).toReal - (φ p).toReal := by
    intro r hr hrp hrf
    have h1 : HasDerivAt (fun t : ℝ => (φ (p + t * (r - p))).toReal)
        (marginal φ p * (r - p)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => p + t * (r - p)) (r - p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r - p)).const_add p
      have h3 : HasDerivAt (fun q => (φ q).toReal) (marginal φ p) (p + 0 * (r - p)) := by
        simpa using h.hasDerivAt hp
      exact h3.comp (0 : ℝ) h2
    refine le_of_tendsto h1.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h4 := h.real_convex hp hr hrp hrf ht.1 ht.2
    have h5 : (1 - t) * p + t * r = p + (0 + t) * (r - p) := by ring
    rw [h5] at h4
    simp only [zero_mul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := h.real_convex hp hq hne hfin hhalf (by norm_num)
  have hm : (1 - 1 / 2) * p + 1 / 2 * q ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨p0, p1⟩ := hp
    obtain ⟨q0, q1⟩ := hq
    constructor <;> linarith
  have h2 := weak _ (Set.Ioo_subset_Icc_self hm) (fun he => hne (by linarith)) (h.ne_top _ hm)
  have h3 : (1 - 1 / 2) * p + 1 / 2 * q - p = (q - p) / 2 := by ring
  rw [h3] at h2
  linarith

/-- The marginal cost is strictly increasing. -/
theorem IsCost.strictMonoOn_marginal {φ : ℝ → EReal} (h : IsCost φ) :
    StrictMonoOn (marginal φ) (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  have h1 := h.tangent hp (Set.Ioo_subset_Icc_self hq) hpq.ne' (h.ne_top q hq)
  have h2 := h.tangent hq (Set.Ioo_subset_Icc_self hp) hpq.ne (h.ne_top p hp)
  by_contra hn
  have h3 : marginal φ q ≤ marginal φ p := not_lt.1 hn
  nlinarith

/-! ### Solutions -/

theorem prob_le_one {A : Finset X} {p : X → ℝ} (h : IsProbOn A p) (x : X) : p x ≤ 1 := by
  by_cases hx : x ∈ A
  · rw [← h.sum_eq_one]
    exact Finset.single_le_sum (fun y _ => h.nonneg y) hx
  · rw [h.eq_zero x hx]
    exact zero_le_one

theorem prob_mem_Icc {A : Finset X} {p : X → ℝ} (h : IsProbOn A p) (x : X) :
    p x ∈ Set.Icc (0 : ℝ) 1 := ⟨h.nonneg x, prob_le_one h x⟩

theorem prob_pair_le {A : Finset X} {p : X → ℝ} (h : IsProbOn A p) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) : p x + p y ≤ 1 := by
  classical
  rw [← h.sum_eq_one, ← Finset.sum_pair hxy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx
    · exact Finset.mem_singleton.1 hz ▸ hy) fun z _ _ => h.nonneg z

theorem cost_sum_ne_bot {φ : ℝ → EReal} (h : IsCost φ) {A : Finset X} {p : X → ℝ}
    (hp : IsProbOn A p) : ∑ x ∈ A, φ (p x) ≠ ⊥ :=
  ereal_sum_ne_bot fun x _ => h.ne_bot _ (prob_mem_Icc hp x)

/-- An additive perturbed utility representation says that `ρ(·, A)` is a solution for every menu
`A`. -/
theorem apuRep_iff {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} :
    APURep v φ ρ ↔ IsCost φ ∧ ∀ A : Finset X, A.Nonempty → IsBest v φ A (ρ.P A) :=
  ⟨fun h => ⟨h.cost, fun A hA => ⟨isProbOn_scf ρ hA, h.rep.isMax A hA⟩⟩,
    fun h => ⟨h.1, fun _ _ hp => cost_sum_ne_bot h.1 hp, fun A hA => (h.2 A hA).isMax⟩⟩

theorem APURep.isBest {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (h : APURep v φ ρ) {A : Finset X}
    {x : X} (hx : x ∈ A) : IsBest v φ A (ρ.P A) := (apuRep_iff.1 h).2 A ⟨x, hx⟩

/-- If a menu has two alternatives, then every solution has finite cost. -/
theorem IsBest.ne_top {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (h : IsBest v φ A p) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∀ z ∈ A, φ (p z) ≠ ⊤ := by
  classical
  refine ereal_ne_top_of_sum (fun z _ => hφ.ne_bot _ (prob_mem_Icc h.prob z)) fun htop => ?_
  have hc : 1 < A.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
  have hc' : (1 : ℝ) < A.card := by exact_mod_cast hc
  let u : X → ℝ := fun z => if z ∈ A then (A.card : ℝ)⁻¹ else 0
  have hu : IsProbOn A u := by
    refine ⟨fun z => ?_, fun z hz => ite_eq_right hz, ?_⟩
    · simp only [u]
      split_ifs <;> positivity
    · rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by linarith)
  have hu' : ∀ z ∈ A, u z ∈ Set.Ioo (0 : ℝ) 1 := fun z hz => by
    have h1 : u z = (A.card : ℝ)⁻¹ := ite_eq_left hz
    rw [h1]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ hc'⟩
  have h1 := h.isMax u hu
  rw [htop, EReal.sub_top, le_bot_iff,
    ereal_sum_eq_coe (fun z _ => hφ.ne_bot _ (prob_mem_Icc hu z)) fun z hz =>
      hφ.ne_top _ (hu' z hz), ← EReal.coe_sub] at h1
  exact EReal.coe_ne_bot _ h1

/-- **The exchange inequality**: if probability `δ` is moved from `y` to `x`, the utility changes by
`(v(x) - v(y)) δ` and the cost by at most `(φ'(p(x) + δ) - φ'(p(y) - δ)) δ`. -/
theorem IsBest.exchange {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (h : IsBest v φ A p) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) {δ : ℝ} (h0 : 0 < δ)
    (hδ : δ < p y) : v x - v y ≤ marginal φ (p x + δ) - marginal φ (p y - δ) := by
  classical
  have hfin := h.ne_top hφ hx hy hxy
  have hpair := prob_pair_le h.prob hx hy hxy
  have hpx := h.prob.nonneg x
  have hpy := prob_le_one h.prob y
  have mx : p x + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have my : p y - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let q : X → ℝ := fun z => if z = x then p x + δ else if z = y then p y - δ else p z
  have qx : q x = p x + δ := ite_eq_left rfl
  have qy : q y = p y - δ := (ite_eq_right hxy.symm).trans (ite_eq_left rfl)
  have qz : ∀ z, z ≠ x → z ≠ y → q z = p z := fun z h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hq : IsProbOn A q := by
    refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
    · by_cases h1 : z = x
      · rw [h1, qx]; exact mx.1.le
      by_cases h2 : z = y
      · rw [h2, qy]; exact my.1.le
      rw [qz z h1 h2]
      exact h.prob.nonneg z
    · rw [qz z (fun he => hz (he ▸ hx)) fun he => hz (he ▸ hy)]
      exact h.prob.eq_zero z hz
    · have h1 : ∑ z ∈ A, (q z - p z) = (q x - p x) + (q y - p y) :=
        Finset.sum_eq_add_of_mem x y hx hy hxy fun z _ hz => by rw [qz z hz.1 hz.2, sub_self]
      rw [Finset.sum_sub_distrib, h.prob.sum_eq_one, qx, qy] at h1
      linarith
  have hqfin : ∀ z ∈ A, φ (q z) ≠ ⊤ := by
    intro z hz
    by_cases h1 : z = x
    · rw [h1, qx]; exact hφ.ne_top _ mx
    by_cases h2 : z = y
    · rw [h2, qy]; exact hφ.ne_top _ my
    rw [qz z h1 h2]
    exact hfin z hz
  have key := h.isMax q hq
  rw [ereal_sum_eq_coe (fun z _ => hφ.ne_bot _ (prob_mem_Icc hq z)) hqfin,
    ereal_sum_eq_coe (fun z _ => hφ.ne_bot _ (prob_mem_Icc h.prob z)) hfin, ← EReal.coe_sub,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← sub_nonneg, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem x y hx hy hxy fun z _ hz => by
      rw [qz z hz.1 hz.2, sub_self], qx, qy] at key
  have h1 := hφ.tangent mx (prob_mem_Icc h.prob x) (by linarith) (hfin x hx)
  have h2 := hφ.tangent my (prob_mem_Icc h.prob y) (by linarith) (hfin y hy)
  have h3 : (v x - v y) * δ ≤ (marginal φ (p x + δ) - marginal φ (p y - δ)) * δ := by linarith
  exact le_of_mul_le_mul_right h3 h0

/-- The more probable of two alternatives of a menu has the higher utility. -/
theorem IsBest.utility_lt {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (h : IsBest v φ A p) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hlt : p y < p x) : v y < v x := by
  have hxy : y ≠ x := fun he => absurd hlt (he ▸ lt_irrefl _)
  have hy0 := h.prob.nonneg y
  have hx1 := prob_le_one h.prob x
  have h1 := h.exchange hφ hy hx hxy (δ := (p x - p y) / 3) (by linarith) (by linarith)
  have h2 := hφ.strictMonoOn_marginal (a := p y + (p x - p y) / 3) (b := p x - (p x - p y) / 3)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- **Solutions are regular**: in a larger menu every alternative has a smaller probability. -/
theorem IsBest.antitone {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A B : Finset X} {p q : X → ℝ}
    (hA : IsBest v φ A p) (hB : IsBest v φ B q) (hAB : A ⊆ B) {x : X} (hx : x ∈ A) :
    q x ≤ p x := by
  by_contra hn
  have hx1 : p x < q x := not_le.1 hn
  have h1 : ∃ y ∈ A, q y < p y := by
    by_contra hc
    have hc' : ∀ y ∈ A, p y ≤ q y := fun y hy => not_lt.1 fun h => hc ⟨y, hy, h⟩
    have h2 := Finset.sum_lt_sum hc' ⟨x, hx, hx1⟩
    rw [hA.prob.sum_eq_one] at h2
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hAB fun z _ _ => hB.prob.nonneg z
    rw [hB.prob.sum_eq_one] at h3
    linarith
  obtain ⟨y, hy, hy1⟩ := h1
  have hxy : x ≠ y := fun he => absurd hx1 (not_lt.2 (he ▸ hy1.le))
  obtain ⟨δ, h0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < (q x - p x) / 2 ∧ δ < (p y - q y) / 2 := by
    obtain ⟨δ, h1, h2⟩ := exists_between
      (show (0 : ℝ) < min ((q x - p x) / 2) ((p y - q y) / 2) from
        lt_min (by linarith) (by linarith))
    exact ⟨δ, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have px := hA.prob.nonneg x
  have qy := hB.prob.nonneg y
  have qx := prob_le_one hB.prob x
  have py := prob_le_one hA.prob y
  have e1 := hA.exchange hφ hx hy hxy h0 (by linarith)
  have e2 := hB.exchange hφ (hAB hy) (hAB hx) hxy.symm h0 (by linarith)
  have m1 := hφ.strictMonoOn_marginal (a := p x + δ) (b := q x - δ) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  have m2 := hφ.strictMonoOn_marginal (a := q y + δ) (b := p y - δ) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- The problem of Definition 3.37 has at most one solution. -/
theorem IsBest.unique {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p q : X → ℝ}
    (hp : IsBest v φ A p) (hq : IsBest v φ A q) : p = q := by
  funext x
  by_cases hx : x ∈ A
  · exact le_antisymm (hq.antitone hφ hp subset_rfl hx) (hp.antitone hφ hq subset_rfl hx)
  · rw [hp.prob.eq_zero x hx, hq.prob.eq_zero x hx]

/-- With steep cost every alternative has positive probability. -/
theorem IsBest.pos {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) (hs : IsSteep φ) {A : Finset X}
    {p : X → ℝ} (h : IsBest v φ A p) {x : X} (hx : x ∈ A) : 0 < p x := by
  by_contra hn
  have hx0 : p x = 0 := le_antisymm (not_lt.1 hn) (h.prob.nonneg x)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A, 0 < p y := by
    by_contra hc
    have h1 : ∑ z ∈ A, p z ≤ 0 := Finset.sum_nonpos fun z hz => not_lt.1 fun h => hc ⟨z, hz, h⟩
    rw [h.prob.sum_eq_one] at h1
    linarith
  have hxy : x ≠ y := fun he => absurd hy0 (he ▸ hn)
  have hy1 := prob_le_one h.prob y
  have h1 := (hs.eventually (eventually_lt_atBot (v x - v y + marginal φ (p y / 2)))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < p y / 2 by linarith))
  obtain ⟨δ, h2, h3, h4⟩ := h1.exists
  have h5 := h.exchange hφ hx hy hxy h3 (by linarith)
  rw [hx0, zero_add] at h5
  have h6 := hφ.strictMonoOn_marginal (a := p y / 2) (b := p y - δ) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- The first-order condition for two alternatives with positive probability. -/
theorem IsBest.foc {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (h : IsBest v φ A p) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hx0 : 0 < p x)
    (hy0 : 0 < p y) : v x - v y = marginal φ (p x) - marginal φ (p y) := by
  have hle : ∀ {a b : X}, a ∈ A → b ∈ A → a ≠ b → 0 < p a → 0 < p b →
      v a - v b ≤ marginal φ (p a) - marginal φ (p b) := by
    intro a b ha hb hab ha0 hb0
    have hpair := prob_pair_le h.prob ha hb hab
    have hc : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 → ContinuousAt (marginal φ) r := fun hr =>
      hφ.continuousOn_marginal.continuousAt (isOpen_Ioo.mem_nhds hr)
    have h1 : Tendsto (fun δ : ℝ => marginal φ (p a + δ) - marginal φ (p b - δ)) (𝓝[>] 0)
        (𝓝 (marginal φ (p a) - marginal φ (p b))) := by
      have h2 : Tendsto (fun δ : ℝ => p a + δ) (𝓝 0) (𝓝 (p a)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h3 : Tendsto (fun δ : ℝ => p b - δ) (𝓝 0) (𝓝 (p b)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact (((hc ⟨ha0, by linarith⟩).tendsto.comp h2).sub
        ((hc ⟨hb0, by linarith⟩).tendsto.comp h3)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hb0] with δ hδ
    exact h.exchange hφ ha hb hab hδ.1 hδ.2
  refine le_antisymm (hle hx hy hxy hx0 hy0) ?_
  have h1 := hle hy hx hxy.symm hy0 hx0
  linarith

/-- **Sufficient conditions for a solution**: a multiplier `l` such that `v(x) + l` is the slope of
a line below the cost at `p(x)`. -/
theorem isBest_of_support {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (hp : IsProbOn A p) (hfin : ∀ x ∈ A, φ (p x) ≠ ⊤) (l : ℝ)
    (hl : ∀ x ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, φ r ≠ ⊤ →
      (φ (p x)).toReal + (v x + l) * (r - p x) ≤ (φ r).toReal) : IsBest v φ A p := by
  refine ⟨hp, fun q hq => ?_⟩
  by_cases htop : ∑ x ∈ A, φ (q x) = ⊤
  · rw [htop, EReal.sub_top]
    exact bot_le
  have hqfin := ereal_ne_top_of_sum (fun x _ => hφ.ne_bot _ (prob_mem_Icc hq x)) htop
  rw [ereal_sum_eq_coe (fun z _ => hφ.ne_bot _ (prob_mem_Icc hq z)) hqfin,
    ereal_sum_eq_coe (fun z _ => hφ.ne_bot _ (prob_mem_Icc hp z)) hfin, ← EReal.coe_sub,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h1 := Finset.sum_le_sum fun x hx => hl x hx (q x) (prob_mem_Icc hq x) (hqfin x hx)
  have h2 : ∑ x ∈ A, ((φ (p x)).toReal + (v x + l) * (q x - p x)) =
      ∑ x ∈ A, (φ (p x)).toReal + (∑ x ∈ A, v x * q x - ∑ x ∈ A, v x * p x) +
        l * (∑ x ∈ A, q x - ∑ x ∈ A, p x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, hq.sum_eq_one, hp.sum_eq_one] at h1
  linarith

/-- The first-order condition is sufficient. -/
theorem isBest_of_foc {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X} {p : X → ℝ}
    (hp : IsProbOn A p) (hin : ∀ x ∈ A, p x ∈ Set.Ioo (0 : ℝ) 1) (l : ℝ)
    (hl : ∀ x ∈ A, v x + l = marginal φ (p x)) : IsBest v φ A p := by
  refine isBest_of_support hφ hp (fun x hx => hφ.ne_top _ (hin x hx)) l fun x hx r hr hrf => ?_
  rw [hl x hx]
  by_cases h : r = p x
  · rw [h, sub_self, mul_zero, add_zero]
  · exact (hφ.tangent (hin x hx) hr h hrf).le

/-- On a one-element menu the only probability vector is a solution. -/
theorem isBest_singleton {v : X → ℝ} {φ : ℝ → EReal} {x : X} {p : X → ℝ}
    (hp : IsProbOn {x} p) : IsBest v φ {x} p := by
  refine ⟨hp, fun q hq => le_of_eq ?_⟩
  have h : q = p := by
    funext y
    by_cases hy : y = x
    · have h1 := hq.sum_eq_one
      have h2 := hp.sum_eq_one
      rw [Finset.sum_singleton] at h1 h2
      rw [hy, h1, h2]
    · have hy' : y ∉ ({x} : Finset X) := fun h => hy (Finset.mem_singleton.1 h)
      rw [hq.eq_zero y hy', hp.eq_zero y hy']
  rw [h]

/-! ### The claims of p. 42 -/

/-- **APU always satisfies Regularity** (Strzalecki, p. 42). The set `X` is arbitrary and the cost
need not be steep. -/
theorem claim_3_8_regularity {ρ : SCF X} (h : HasAPU ρ) : Regularity ρ := by
  obtain ⟨v, φ, h⟩ := h
  exact fun A B hAB x hx => (h.isBest hx).antitone h.cost (h.isBest (hAB hx)) hAB hx

/-- **Steep cost implies Positivity** (Strzalecki, p. 42); `X` is arbitrary. -/
theorem claim_3_8_steep_positivity {ρ : SCF X} (h : HasSteepAPU ρ) : Positivity ρ := by
  obtain ⟨v, φ, h, hs⟩ := h
  exact fun A x hx => (h.isBest hx).pos h.cost hs hx

/-- The stochastic choice function is determined by `v` and `φ`. -/
theorem claim_3_8_solution_unique {v : X → ℝ} {φ : ℝ → EReal} {ρ τ : SCF X} (h : APURep v φ ρ)
    (h' : APURep v φ τ) : ρ = τ :=
  SCF.ext_of_mem fun _ x hx => congrFun ((h.isBest hx).unique h.cost (h'.isBest hx)) x

/-- For a menu with at least two alternatives and positive probabilities, all probabilities are in
`(0, 1)`. -/
theorem positivity_mem_Ioo {ρ : SCF X} (h : Positivity ρ) {A : Finset X} (hA : 1 < A.card) {x : X}
    (hx : x ∈ A) : ρ.P A x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne hA x
  have h1 := prob_pair_le (isProbOn_scf ρ ⟨x, hx⟩) hx hy hne.symm
  have h2 := h A y hy
  exact ⟨h A x hx, by linarith⟩

/-- **The first-order condition** (Strzalecki, p. 42): `ρ` has the additive perturbed utility
representation with utility `v` and steep cost `φ` iff it satisfies Positivity and
`v(x) + l(A) = φ'(ρ(x, A))` for some multipliers `l(A)`, for all menus `A` with at least two
alternatives. For `A = {x}` the probability is `1`, where `φ` need not have a derivative. -/
theorem claim_3_8_foc {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) (hs : IsSteep φ) (ρ : SCF X) :
    APURep v φ ρ ↔ Positivity ρ ∧ ∃ l : Finset X → ℝ, ∀ A : Finset X, 1 < A.card → ∀ x ∈ A,
      v x + l A = marginal φ (ρ.P A x) := by
  classical
  constructor
  · intro h
    have hpos : Positivity ρ := claim_3_8_steep_positivity ⟨v, φ, h, hs⟩
    refine ⟨hpos, ?_⟩
    have h1 : ∀ A : Finset X, ∃ l : ℝ, 1 < A.card → ∀ x ∈ A, v x + l = marginal φ (ρ.P A x) := by
      intro A
      by_cases hA : A.Nonempty
      · obtain ⟨y, hy⟩ := hA
        refine ⟨marginal φ (ρ.P A y) - v y, fun _ x hx => ?_⟩
        by_cases hxy : x = y
        · rw [hxy]; ring
        · have h2 := (h.isBest hx).foc hφ hx hy hxy (hpos A x hx) (hpos A y hy)
          linarith
      · exact ⟨0, fun _ x hx => absurd ⟨x, hx⟩ hA⟩
    choose l hl using h1
    exact ⟨l, hl⟩
  · rintro ⟨hpos, l, hl⟩
    refine apuRep_iff.2 ⟨hφ, fun A hA => ?_⟩
    rcases (Nat.succ_le_of_lt hA.card_pos).eq_or_lt with h1 | h1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1.symm
      exact isBest_singleton (isProbOn_scf ρ hA)
    · exact isBest_of_foc hφ (isProbOn_scf ρ hA) (fun x hx => positivity_mem_Ioo hpos h1 hx) (l A)
        (hl A h1)

/-- **The ranking of the alternatives and of the menus** (Strzalecki, p. 43): with steep cost,
`ρ(x, A) ≥ ρ(y, A)` iff `v(x) ≥ v(y)`, and `ρ(x, A) ≥ ρ(x, B)` iff `l(A) ≥ l(B)` for the multipliers
of the first-order condition. -/
theorem claim_3_8_rankings {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (hφ : IsCost φ)
    (hpos : Positivity ρ) {l : Finset X → ℝ}
    (hl : ∀ A : Finset X, 1 < A.card → ∀ x ∈ A, v x + l A = marginal φ (ρ.P A x)) :
    (∀ A : Finset X, ∀ x ∈ A, ∀ y ∈ A, ρ.P A y ≤ ρ.P A x ↔ v y ≤ v x) ∧
      ∀ A B : Finset X, 1 < A.card → 1 < B.card → ∀ x ∈ A, x ∈ B →
        (ρ.P B x ≤ ρ.P A x ↔ l B ≤ l A) := by
  constructor
  · intro A x hx y hy
    by_cases hxy : x = y
    · subst hxy
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    have hA : 1 < A.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
    rw [← hφ.strictMonoOn_marginal.le_iff_le (positivity_mem_Ioo hpos hA hy)
      (positivity_mem_Ioo hpos hA hx), ← hl A hA x hx, ← hl A hA y hy, add_le_add_iff_right]
  · intro A B hA hB x hxA hxB
    rw [← hφ.strictMonoOn_marginal.le_iff_le (positivity_mem_Ioo hpos hB hxB)
      (positivity_mem_Ioo hpos hA hxA), ← hl A hA x hxA, ← hl B hB x hxB, add_le_add_iff_left]

/-- Two alternatives that are chosen fifty-fifty from the pair have equal probabilities in every
menu (the cost need not be steep). -/
theorem apu_eq_of_half [DecidableEq X] {ρ : SCF X} (h : HasAPU ρ) {x y : X} (hxy : x ≠ y)
    (hh : ρ.P {x, y} x = 1 / 2) {A : Finset X} (hx : x ∈ A) (hy : y ∈ A) :
    ρ.P A x = ρ.P A y := by
  obtain ⟨v, φ, h⟩ := h
  have mx : x ∈ ({x, y} : Finset X) := Finset.mem_insert_self _ _
  have my : y ∈ ({x, y} : Finset X) := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have h1 : ρ.P {x, y} y = 1 / 2 := by
    have := ρ.pair_add hxy
    linarith
  have h2 := (h.isBest mx).foc h.cost mx my hxy (by rw [hh]; norm_num) (by rw [h1]; norm_num)
  rw [hh, h1, sub_self] at h2
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · have := (h.isBest hx).utility_lt h.cost hx hy hlt
    linarith
  · have := (h.isBest hx).utility_lt h.cost hy hx hlt
    linarith

/-- **APU and the buses** (Strzalecki, p. 43; Example 3.11): if the train is chosen with probability
`1/2` against each of the two buses, then in an additive perturbed utility model it is chosen with
probability `1/3` from all three, and not with probability `1/2`. -/
theorem claim_3_8_buses [DecidableEq X] {ρ : SCF X} (h : HasAPU ρ) {t bb rb : X} (h1 : t ≠ bb)
    (h2 : t ≠ rb) (h3 : bb ≠ rb) (hb : ρ.P {t, bb} t = 1 / 2) (hr : ρ.P {t, rb} t = 1 / 2) :
    ρ.P {t, bb, rb} t = 1 / 3 := by
  have e1 := apu_eq_of_half h h1 hb (A := {t, bb, rb}) (by simp) (by simp)
  have e2 := apu_eq_of_half h h2 hr (A := {t, bb, rb}) (by simp) (by simp)
  have h4 := ρ.sum_eq_one {t, bb, rb} ⟨t, by simp⟩
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, ← e1, ← e2] at h4
  linarith

/-- The bus shares of Section 3.2.3 are not those of an additive perturbed utility model. -/
theorem claim_3_8_bus_shares {ρ : SCF (Fin 3)} (h : BusShares ρ) : ¬ HasAPU ρ := fun ha => by
  have h1 := claim_3_8_buses ha (t := 0) (bb := 1) (rb := 2) (by decide) (by decide) (by decide)
    h.1 h.2.1
  rw [h.2.2.2.1] at h1
  norm_num at h1

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of costs

Strzalecki, *Stochastic Choice Theory*, p. 42.

* `claim_3_8_exists`: for a lower semicontinuous cost `φ` every utility `v` defines a stochastic
  choice function (the maximum is attained, by compactness).
* The entropy cost `φ(t) = t log t` gives logit, so logit is an APU with steep cost as well as an
  additive random utility.
* Harsanyi's logarithmic cost `φ(t) = -log t`, with `φ(0) = ∞`, is steep.
* The quadratic cost `φ(t) = t²` is not steep and Positivity can fail; the solution is the
  projection of `v/2` on the simplex (sparsemax).
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Existence -/

theorem ereal_sub_le_sub {a b : ℝ} {c d : EReal} (hc : c ≠ ⊥) (hd : d ≠ ⊥)
    (h : c + ((-a : ℝ) : EReal) ≤ d + ((-b : ℝ) : EReal)) : (b : EReal) - d ≤ (a : EReal) - c := by
  induction d with
  | bot => exact absurd rfl hd
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | coe d =>
    induction c with
    | bot => exact absurd rfl hc
    | top =>
      rw [EReal.top_add_coe, ← EReal.coe_add, top_le_iff] at h
      exact absurd h (EReal.coe_ne_top _)
    | coe c =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

theorem lowerSemicontinuousOn_ereal_sum {E ι : Type*} [TopologicalSpace E] {S : Set E}
    (s : Finset ι) {f : ι → E → EReal} (h : ∀ i ∈ s, LowerSemicontinuousOn (f i) S)
    (hb : ∀ i ∈ s, ∀ e ∈ S, f i e ≠ ⊥) : LowerSemicontinuousOn (fun e => ∑ i ∈ s, f i e) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact lowerSemicontinuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (h a (Finset.mem_insert_self a s)).add'
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        fun i hi => hb i (Finset.mem_insert_of_mem hi)) fun e he => ?_
    exact EReal.continuousAt_add
      (.inr (ereal_sum_ne_bot fun i hi => hb i (Finset.mem_insert_of_mem hi) e he))
      (.inl (hb a (Finset.mem_insert_self a s) e he))

/-- The probability vectors on a finite set `ι`. -/
def probVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {e | (∀ x, 0 ≤ e x) ∧ ∑ x, e x = 1}

theorem probVectors_mem_Icc {ι : Type*} [Fintype ι] {e : ι → ℝ} (he : e ∈ probVectors ι) (x : ι) :
    e x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨he.1 x, ?_⟩
  rw [← he.2]
  exact Finset.single_le_sum (fun y _ => he.1 y) (Finset.mem_univ x)

theorem isCompact_probVectors (ι : Type*) [Fintype ι] : IsCompact (probVectors ι) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun e he x _ => probVectors_mem_Icc he x
  have h2 : IsClosed {e : ι → ℝ | ∀ x, 0 ≤ e x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  exact h2.inter (isClosed_eq (by fun_prop) continuous_const)

/-- On every menu there is a solution if the cost is lower semicontinuous. -/
theorem exists_isBest {φ : ℝ → EReal} (hφ : IsCost φ)
    (hc : LowerSemicontinuousOn φ (Set.Icc 0 1)) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    ∃ p, IsBest v φ A p := by
  classical
  have hmem : ∀ e ∈ probVectors A, ∀ x : A, e x ∈ Set.Icc (0 : ℝ) 1 := fun e he x =>
    probVectors_mem_Icc he x
  have h1 : LowerSemicontinuousOn (fun e : A → ℝ => (∑ x : A, φ (e x)) +
      ((-∑ x : A, v x * e x : ℝ) : EReal)) (probVectors A) := by
    refine LowerSemicontinuousOn.add' (lowerSemicontinuousOn_ereal_sum _ (fun x _ => ?_)
      fun x _ e he => hφ.ne_bot _ (hmem e he x)) ?_ fun e _ => ?_
    · intro e he y hy
      have h2 : Tendsto (fun e : A → ℝ => e x) (𝓝[probVectors A] e) (𝓝[Set.Icc 0 1] (e x)) :=
        ((continuous_apply x).continuousWithinAt).tendsto_nhdsWithin fun e' he' => hmem e' he' x
      exact h2.eventually (hc (e x) (hmem e he x) y hy)
    · exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousOn.lowerSemicontinuousOn
    · exact EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hne : (probVectors A).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    refine ⟨fun y => if y = ⟨x, hx⟩ then 1 else 0, fun y => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  obtain ⟨e, he, hmin⟩ := h1.exists_isMinOn hne (isCompact_probVectors A)
  let p : X → ℝ := fun x => if h : x ∈ A then e ⟨x, h⟩ else 0
  have hpe : ∀ x : A, p x = e x := fun x => dite_eq_left x.2
  have hp0 : ∀ x ∉ A, p x = 0 := fun x hx => dite_eq_right hx
  have hp : IsProbOn A p := by
    refine ⟨fun x => ?_, hp0, ?_⟩
    · by_cases hx : x ∈ A
      · rw [hpe ⟨x, hx⟩]; exact he.1 _
      · exact (hp0 x hx).ge
    · rw [← Finset.sum_coe_sort A p, ← he.2]
      exact Finset.sum_congr rfl fun x _ => hpe x
  refine ⟨p, hp, fun q hq => ?_⟩
  have hq' : (fun x : A => q x) ∈ probVectors A :=
    ⟨fun x => hq.nonneg x, (Finset.sum_coe_sort A q).trans hq.sum_eq_one⟩
  have h2 := isMinOn_iff.1 hmin _ hq'
  refine ereal_sub_le_sub (cost_sum_ne_bot hφ hp) (cost_sum_ne_bot hφ hq) ?_
  have s1 : ∀ r : X → ℝ, ∑ x : A, φ (r x) = ∑ x ∈ A, φ (r x) := fun r =>
    Finset.sum_coe_sort A fun x => φ (r x)
  have s2 : ∀ r : X → ℝ, ∑ x : A, v x * r x = ∑ x ∈ A, v x * r x := fun r =>
    Finset.sum_coe_sort A fun x => v x * r x
  rw [← s1, ← s1, ← s2, ← s2]
  simp only [hpe]
  exact h2

/-- **Additive perturbed utility models exist**: for a cost that is lower semicontinuous on `[0, 1]`
every utility `v` defines exactly one stochastic choice function; `X` is arbitrary. -/
theorem claim_3_8_exists {φ : ℝ → EReal} (hφ : IsCost φ)
    (hc : LowerSemicontinuousOn φ (Set.Icc 0 1)) (v : X → ℝ) : ∃! ρ : SCF X, APURep v φ ρ := by
  classical
  have h : ∀ A : Finset X, ∃ p, A.Nonempty → IsBest v φ A p := fun A => by
    by_cases hA : A.Nonempty
    · exact (exists_isBest hφ hc v hA).imp fun p hp _ => hp
    · exact ⟨0, fun h => absurd h hA⟩
  choose p hp using h
  let ρ : SCF X := SCF.mk' p (fun A x hx => (hp A ⟨x, hx⟩).prob.nonneg x)
    fun A hA => (hp A hA).prob.sum_eq_one
  have h1 : ∀ A : Finset X, A.Nonempty → ρ.P A = p A := fun A hA => by
    funext x
    by_cases hx : x ∈ A
    · exact SCF.mk'_apply hx
    · rw [ρ.eq_zero A x hx, (hp A hA).prob.eq_zero x hx]
  have h2 : APURep v φ ρ := apuRep_iff.2 ⟨hφ, fun A hA => by rw [h1 A hA]; exact hp A hA⟩
  exact ⟨ρ, h2, fun τ hτ => claim_3_8_solution_unique hτ h2⟩

/-! ### Real-valued costs -/

/-- A real-valued function that is strictly convex on `[0, 1]` and `C¹` on `(0, 1)` is a cost. -/
theorem isCost_of_real {f : ℝ → ℝ} (h1 : StrictConvexOn ℝ (Set.Icc 0 1) f)
    (h2 : ContDiffOn ℝ 1 f (Set.Ioo 0 1)) : IsCost fun q => (f q : EReal) where
  ne_bot q _ := EReal.coe_ne_bot _
  ne_top q _ := EReal.coe_ne_top _
  strictConvex q hq r hr hne a b ha hb hab := by
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact h1.2 hq hr hne ha hb hab
  contDiff := by simpa only [EReal.toReal_coe] using h2

theorem marginal_of_real (f : ℝ → ℝ) : marginal (fun q => (f q : EReal)) = deriv f := by
  simp only [marginal, EReal.toReal_coe]

/-- Real-valued continuous costs are lower semicontinuous. -/
theorem lowerSemicontinuousOn_of_real {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1)) :
    LowerSemicontinuousOn (fun q => (f q : EReal)) (Set.Icc 0 1) :=
  (continuous_coe_real_ereal.comp_continuousOn h).lowerSemicontinuousOn

/-! ### The entropy cost -/

/-- The entropy cost `φ(t) = t log t`. -/
noncomputable def entropyCost : ℝ → EReal := fun q => ((q * Real.log q : ℝ) : EReal)

/-- The entropy cost is a cost function in the sense of Definition 3.37 and it is steep. -/
theorem claim_3_8_entropy_steep : IsCost entropyCost ∧ IsSteep entropyCost := by
  constructor
  · refine isCost_of_real (Real.strictConvexOn_mul_log.subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1)) fun q hq => ?_
    exact (contDiffAt_id.mul (Real.contDiffAt_log.2 hq.1.ne')).contDiffWithinAt
  · rw [IsSteep, show marginal entropyCost = deriv fun q => q * Real.log q from
      marginal_of_real _]
    have h1 : Tendsto (fun q => Real.log q + 1) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_right _ _ Real.tendsto_log_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (Real.deriv_mul_log (ne_of_gt hq)).symm

/-- **Logit is additive perturbed utility with the entropy cost** (Strzalecki, p. 42): the cost
`-H` of Proposition 3.36 is `∑_{x ∈ A} p(x) log p(x)`. -/
theorem claim_3_8_logit (v : X → ℝ) (ρ : SCF X) :
    HasLogit 1 v ρ ↔ APURep v entropyCost ρ := by
  have hsum : ∀ {A : Finset X} {p : X → ℝ}, IsProbOn A p →
      ∑ x ∈ A, entropyCost (p x) = ((-entropy p : ℝ) : EReal) := by
    intro A p hp
    rw [hp.entropy_eq, ← Finset.sum_neg_distrib, ereal_coe_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [entropyCost, Real.negMulLog, neg_mul, neg_neg]
  rw [proposition_3_36, puRep_iff_menu]
  constructor
  · rintro ⟨-, -, h⟩
    refine apuRep_iff.2 ⟨claim_3_8_entropy_steep.1, fun A hA => ⟨isProbOn_scf ρ hA, fun q hq => ?_⟩⟩
    rw [hsum hq, hsum (isProbOn_scf ρ hA)]
    exact h A hA q hq
  · intro h
    refine ⟨fun p => EReal.coe_ne_bot _, fun _ p _ => EReal.coe_ne_bot _, fun A hA q hq => ?_⟩
    have h1 := h.rep.isMax A hA q hq
    rwa [hsum hq, hsum (isProbOn_scf ρ hA)] at h1

/-- **Logit is in the intersection of APU and ARU** (Strzalecki, p. 42), and the entropy cost is
steep. -/
theorem claim_3_8_logit_intersection {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    HasSteepAPU ρ ∧ HasARU ρ := by
  refine ⟨⟨v, entropyCost, (claim_3_8_logit v ρ).1 h, claim_3_8_entropy_steep.2⟩, ?_⟩
  obtain ⟨Ω, m, P, ε, h, -⟩ := h
  exact ⟨Ω, m, P, v, _, h⟩

/-! ### The logarithmic cost -/

open Classical in
/-- The logarithmic cost `φ(t) = -log t`, with `φ(0) = ∞` (Strzalecki, p. 42; Harsanyi). -/
noncomputable def logCost : ℝ → EReal := fun q => if q ≤ 0 then ⊤ else ((-Real.log q : ℝ) : EReal)

theorem logCost_zero : logCost 0 = ⊤ := ite_eq_left le_rfl

theorem logCost_of_pos {q : ℝ} (hq : 0 < q) : logCost q = ((-Real.log q : ℝ) : EReal) :=
  ite_eq_right (not_le.2 hq)

theorem logCost_toReal {q : ℝ} (hq : 0 < q) :
    (fun q => (logCost q).toReal) =ᶠ[𝓝 q] fun q => -Real.log q := by
  filter_upwards [lt_mem_nhds hq] with r hr
  rw [logCost_of_pos hr, EReal.toReal_coe]

theorem isCost_logCost : IsCost logCost where
  ne_bot q _ := by
    by_cases h : q ≤ 0
    · rw [logCost, ite_eq_left h]
      exact bot_ne_top.symm
    · rw [logCost_of_pos (not_le.1 h)]
      exact EReal.coe_ne_bot _
  ne_top q hq := by
    rw [logCost_of_pos hq.1]
    exact EReal.coe_ne_top _
  strictConvex q hq r hr hne a b ha hb hab := by
    have hpos : 0 < a * q + b * r := by
      rcases hq.1.eq_or_lt with h | h
      · have : 0 < r := lt_of_le_of_ne hr.1 (h ▸ hne)
        rw [← h]
        nlinarith [mul_pos hb this]
      · nlinarith [mul_pos ha h, mul_nonneg hb.le hr.1]
    rw [logCost_of_pos hpos]
    rcases hq.1.eq_or_lt with h | h
    · have h1 : 0 < r := lt_of_le_of_ne hr.1 (h ▸ hne)
      rw [← h, logCost_zero, logCost_of_pos h1, EReal.mul_top_of_pos (EReal.coe_pos.2 ha),
        ← EReal.coe_mul, EReal.top_add_coe]
      exact EReal.coe_lt_top _
    rcases hr.1.eq_or_lt with h' | h'
    · rw [← h', logCost_zero, logCost_of_pos h, EReal.mul_top_of_pos (EReal.coe_pos.2 hb),
        ← EReal.coe_mul, EReal.coe_add_top]
      exact EReal.coe_lt_top _
    rw [logCost_of_pos h, logCost_of_pos h', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    have h1 := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 h) (Set.mem_Ioi.2 h') hne ha hb hab
    simp only [smul_eq_mul] at h1
    linarith
  contDiff := fun q hq => (((Real.contDiffAt_log.2 hq.1.ne').neg).congr_of_eventuallyEq
    (logCost_toReal hq.1)).contDiffWithinAt

theorem lowerSemicontinuousOn_logCost : LowerSemicontinuousOn logCost (Set.Icc 0 1) := by
  intro q hq y hy
  rcases hq.1.eq_or_lt with h | h
  · rw [← h, logCost_zero] at hy
    obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    refine mem_nhdsWithin_of_mem_nhds ?_
    rw [← h]
    filter_upwards [gt_mem_nhds (Real.exp_pos (-r))] with s hs
    by_cases h0 : s ≤ 0
    · rw [logCost, ite_eq_left h0]
      exact hy
    · rw [logCost_of_pos (not_le.1 h0)]
      refine hr.trans (EReal.coe_lt_coe_iff.2 ?_)
      have := (Real.log_lt_iff_lt_exp (not_le.1 h0)).2 hs
      linarith
  · have h1 : ContinuousAt logCost q := by
      have h2 : ContinuousAt (fun q => ((-Real.log q : ℝ) : EReal)) q :=
        continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log h.ne').neg
      refine h2.congr ?_
      filter_upwards [lt_mem_nhds h] with r hr
      exact (logCost_of_pos hr).symm
    exact h1.continuousWithinAt.lowerSemicontinuousWithinAt y hy

/-- **Logarithmic costs are steep** (Strzalecki, p. 42; Harsanyi). -/
theorem claim_3_8_log_steep : IsCost logCost ∧ IsSteep logCost := by
  refine ⟨isCost_logCost, ?_⟩
  have h1 : Tendsto (fun q : ℝ => -q⁻¹) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [marginal, (logCost_toReal hq).deriv_eq, deriv.fun_neg, Real.deriv_log]

/-- The logarithmic cost gives a stochastic choice function for every utility `v`, and it satisfies
Positivity. -/
theorem claim_3_8_log_instance (v : X → ℝ) : ∃ ρ : SCF X, APURep v logCost ρ ∧ Positivity ρ := by
  obtain ⟨ρ, hρ, -⟩ := claim_3_8_exists isCost_logCost lowerSemicontinuousOn_logCost v
  exact ⟨ρ, hρ, claim_3_8_steep_positivity ⟨v, _, hρ, claim_3_8_log_steep.2⟩⟩

/-! ### The quadratic cost -/

/-- The quadratic cost `φ(t) = t²` (Strzalecki, p. 42). -/
noncomputable def quadCost : ℝ → EReal := fun q => ((q ^ 2 : ℝ) : EReal)

theorem isCost_quadCost : IsCost quadCost :=
  isCost_of_real ((even_two.strictConvexOn_pow two_ne_zero).subset (Set.subset_univ _)
    (convex_Icc 0 1)) (contDiff_id.pow 2).contDiffOn

theorem marginal_quadCost (q : ℝ) : marginal quadCost q = 2 * q := by
  rw [show marginal quadCost = deriv fun q => q ^ 2 from marginal_of_real _]
  simp

/-- **The quadratic cost is not steep** (Strzalecki, p. 42). -/
theorem claim_3_8_quadratic_not_steep : IsCost quadCost ∧ ¬ IsSteep quadCost := by
  refine ⟨isCost_quadCost, fun h => ?_⟩
  obtain ⟨q, h1, h2⟩ := ((h.eventually (eventually_lt_atBot 0)).and self_mem_nhdsWithin).exists
  rw [marginal_quadCost] at h1
  have : (0 : ℝ) < q := h2
  linarith

/-- With the quadratic cost, an alternative whose utility is smaller by at least `2` is never
chosen. -/
theorem claim_3_8_quadratic_zero {v : X → ℝ} {ρ : SCF X} (h : APURep v quadCost ρ) {A : Finset X}
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hv : v y + 2 ≤ v x) : ρ.P A y = 0 := by
  by_contra hne
  have h0 : 0 < ρ.P A y := lt_of_le_of_ne (ρ.nonneg A y) (Ne.symm hne)
  have hxy : x ≠ y := fun he => by rw [he] at hv; linarith
  have h1 := (h.isBest hx).exchange h.cost hx hy hxy (δ := ρ.P A y / 4) (by linarith) (by linarith)
  have h2 := prob_pair_le (h.isBest hx).prob hx hy hxy
  rw [marginal_quadCost, marginal_quadCost] at h1
  linarith

/-- The quadratic cost defines a stochastic choice function for every utility `v`. -/
theorem claim_3_8_quadratic_exists (v : X → ℝ) : ∃! ρ : SCF X, APURep v quadCost ρ :=
  claim_3_8_exists isCost_quadCost
    (lowerSemicontinuousOn_of_real (by fun_prop)) v

/-- **With the quadratic cost choices can violate Positivity** (Strzalecki, p. 42). -/
theorem claim_3_8_quadratic_positivity : ∃ (v : Fin 2 → ℝ) (ρ : SCF (Fin 2)),
    APURep v quadCost ρ ∧ ¬ Positivity ρ ∧ ¬ HasSteepAPU ρ := by
  obtain ⟨ρ, hρ, -⟩ := claim_3_8_quadratic_exists (![2, 0] : Fin 2 → ℝ)
  have h1 : ρ.P {0, 1} 1 = 0 :=
    claim_3_8_quadratic_zero hρ (x := 0) (by simp) (by simp) (by simp)
  have h2 : ¬ Positivity ρ := fun h => (h {0, 1} 1 (by simp)).ne' h1
  exact ⟨_, ρ, hρ, h2, fun h => h2 (claim_3_8_steep_positivity h)⟩

/-- **Sparsemax** (Strzalecki, p. 42; Martins and Astudillo): the quadratic cost means that
`ρ(·, A)` is the point of `Δ(A)` that is closest to the vector `v/2` in the Euclidean norm. -/
theorem claim_3_8_sparsemax (v : X → ℝ) (ρ : SCF X) :
    APURep v quadCost ρ ↔ ∀ A : Finset X, A.Nonempty → ∀ p, IsProbOn A p →
      ∑ x ∈ A, (ρ.P A x - v x / 2) ^ 2 ≤ ∑ x ∈ A, (p x - v x / 2) ^ 2 := by
  have key : ∀ (A : Finset X) (p : X → ℝ), ((∑ x ∈ A, v x * p x : ℝ) : EReal) -
      ∑ x ∈ A, quadCost (p x) =
        ((∑ x ∈ A, (v x / 2) ^ 2 - ∑ x ∈ A, (p x - v x / 2) ^ 2 : ℝ) : EReal) := by
    intro A p
    simp only [quadCost]
    rw [← ereal_coe_sum, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  rw [apuRep_iff]
  constructor
  · intro h A hA p hp
    have h1 := (h.2 A hA).isMax p hp
    rw [key, key, EReal.coe_le_coe_iff] at h1
    linarith
  · refine fun h => ⟨isCost_quadCost, fun A hA => ⟨isProbOn_scf ρ hA, fun p hp => ?_⟩⟩
    rw [key, key, EReal.coe_le_coe_iff]
    have := h A hA p hp
    linarith

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Costs with given marginal costs at finitely many points

Tools for Theorem 3.39 (Strzalecki, p. 43). A strictly increasing function on a finite subset of
`(0, 1)` is the derivative of a steep cost `φ`; a strictly increasing function on a finite subset of
`[0, 1]` consists of slopes of supporting lines of a cost `φ`. In both cases `φ` is real-valued and
continuous on `[0, 1]`.
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology

/-- A weakly increasing function on a finite set of reals extends to a continuous and weakly
increasing function on the line. -/
theorem exists_monotone_extension (f : ℝ → ℝ) (s : Finset ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a ≤ f b) :
    ∃ h : ℝ → ℝ, Continuous h ∧ Monotone h ∧ ∀ a ∈ s, h a = f a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, continuous_const, monotone_const, fun a ha => by simp at ha⟩
  | insert a s ha ih =>
    obtain ⟨h, hc, hm, he⟩ := ih fun b hb c hc => hf b (Finset.mem_insert_of_mem hb) c
      (Finset.mem_insert_of_mem hc)
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have hms : m ∈ s := s.max'_mem hs
      have hma : m < a := ha m hms
      have hfm : f m ≤ f a := hf m (Finset.mem_insert_of_mem hms) a (Finset.mem_insert_self a s) hma
      have hc0 : 0 ≤ (f a - f m) / (a - m) := div_nonneg (by linarith) (by linarith)
      refine ⟨fun q => h (min q m) + (f a - f m) / (a - m) * max 0 (q - m), by fun_prop, ?_, ?_⟩
      · intro q r hqr
        exact add_le_add (hm (min_le_min_right m hqr))
          (mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hc0)
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · dsimp only
          rw [min_eq_right hma.le, max_eq_right (by linarith), he m hms,
            div_mul_cancel₀ _ (by linarith)]
          ring
        · have hbm : b ≤ m := s.le_max' b hb
          dsimp only
          rw [min_eq_left hbm, max_eq_left (by linarith), mul_zero, add_zero, he b hb]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨fun _ => f a, continuous_const, monotone_const, fun b hb => ?_⟩
      have hba : b = a := by simpa using hb
      rw [hba]

/-- The strictly increasing values `f` leave room for a small multiple of `u`. -/
theorem exists_small_slope (f u : ℝ → ℝ) (s : Finset ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → f a - ε * u a ≤ f b - ε * u b := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ s, ∀ b ∈ s, a < b → f a - ε * u a ≤ f b - ε * u b := by
    refine (Filter.eventually_all_finset s).2 fun a ha =>
      (Filter.eventually_all_finset s).2 fun b hb => ?_
    by_cases hab : a < b
    · have h2 : Tendsto (fun ε : ℝ => f b - ε * u b - (f a - ε * u a)) (𝓝 0) (𝓝 (f b - f a)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h3 := h2.eventually (lt_mem_nhds (sub_pos.2 (hf a ha b hb hab)))
      exact (h3.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => by linarith
    · exact Eventually.of_forall fun ε h => absurd h hab
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

/-- A continuous function whose derivative on `(0, 1)` is continuous and strictly increasing is a
cost, and its marginal cost is this derivative. -/
theorem isCost_of_hasDerivAt {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g q) q) (hg : ContinuousOn g (Set.Ioo 0 1))
    (hm : StrictMonoOn g (Set.Ioo 0 1)) : IsCost (fun q => (f q : EReal)) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, marginal (fun q => (f q : EReal)) q = g q := by
  have h1 : Set.EqOn (deriv f) g (Set.Ioo 0 1) := fun q hq => (hd q hq).deriv
  refine ⟨isCost_of_real ?_ ?_, fun q hq => ?_⟩
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hc ?_
    rw [interior_Icc]
    exact hm.congr h1.symm
  · refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).2
      ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hg.congr h1)
  · rw [marginal_of_real]
    exact h1 hq

theorem hasDerivAt_primitive {h : ℝ → ℝ} (hc : Continuous h) (q : ℝ) :
    HasDerivAt (fun q => ∫ t in (0 : ℝ)..q, h t) (h q) q :=
  (hc.integral_hasStrictDerivAt 0 q).hasDerivAt

/-- **A steep cost with given marginal costs** at finitely many points of `(0, 1)`. -/
theorem exists_steep_cost (w : ℝ → ℝ) (s : Finset ℝ) (hs : ∀ a ∈ s, a ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a < b → w a < w b) : ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧
      IsCost (fun q => (f q : EReal)) ∧ IsSteep (fun q => (f q : EReal)) ∧
        ∀ a ∈ s, marginal (fun q => (f q : EReal)) a = w a := by
  obtain ⟨ε, hε, h1⟩ := exists_small_slope w Real.log s hw
  obtain ⟨h, hc, hm, he⟩ := exists_monotone_extension (fun q => w q - ε * Real.log q) s h1
  let f : ℝ → ℝ := fun q => ε * (q * Real.log q - q) + ∫ t in (0 : ℝ)..q, h t
  have hcf : Continuous f :=
    (continuous_const.mul (Real.continuous_mul_log.sub continuous_id)).add
      (continuous_iff_continuousAt.2 fun q => (hasDerivAt_primitive hc q).continuousAt)
  have hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (ε * Real.log q + h q) q := by
    intro q hq
    have h2 := (((Real.hasDerivAt_mul_log hq.1.ne').sub (hasDerivAt_id q)).const_mul ε).add
      (hasDerivAt_primitive hc q)
    have h3 : ε * Real.log q + h q = ε * (Real.log q + 1 - 1) + h q := by ring
    rw [h3]
    exact h2
  have hg : ContinuousOn (fun q => ε * Real.log q + h q) (Set.Ioo 0 1) := fun q hq =>
    ((continuousAt_const.mul (Real.continuousAt_log hq.1.ne')).add
      hc.continuousAt).continuousWithinAt
  have hgm : StrictMonoOn (fun q => ε * Real.log q + h q) (Set.Ioo 0 1) := fun a ha b _ hab =>
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Real.log_lt_log ha.1 hab) hε) (hm hab.le)
  obtain ⟨h3, h4⟩ := isCost_of_hasDerivAt hcf.continuousOn hd hg hgm
  refine ⟨f, hcf.continuousOn, h3, ?_, fun a ha => ?_⟩
  · have h5 : Tendsto (fun q => ε * Real.log q + h q) (𝓝[>] 0) atBot :=
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hε).atBot_add
        (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine h5.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (h4 q hq).symm
  · rw [h4 a (hs a ha), he a ha]
    ring

/-- **A cost with given supporting lines** at finitely many points of `[0, 1]`, the end points
included. -/
theorem exists_cost_support (w : ℝ → ℝ) (s : Finset ℝ)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a < b → w a < w b) : ∃ f : ℝ → ℝ, Continuous f ∧
      IsCost (fun q => (f q : EReal)) ∧ ∀ a ∈ s, ∀ r, f a + w a * (r - a) ≤ f r := by
  obtain ⟨ε, hε, h1⟩ := exists_small_slope w id s hw
  obtain ⟨h, hc, hm, he⟩ := exists_monotone_extension (fun q => w q - ε * id q) s h1
  let g : ℝ → ℝ := fun q => ε * q + h q
  have hgc : Continuous g := by fun_prop
  have hgm : StrictMono g := fun a b hab =>
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hε) (hm hab.le)
  let f : ℝ → ℝ := fun q => ∫ t in (0 : ℝ)..q, g t
  have hd : ∀ q, HasDerivAt f (g q) q := hasDerivAt_primitive hgc
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun q => (hd q).continuousAt
  refine ⟨f, hcf, (isCost_of_hasDerivAt hcf.continuousOn (fun q _ => hd q) hgc.continuousOn
    (hgm.strictMonoOn _)).1, fun a ha r => ?_⟩
  have hga : g a = w a := by
    simp only [g]
    rw [he a ha, id]
    ring
  rw [← hga]
  rcases lt_trichotomy a r with h2 | h2 | h2
  · obtain ⟨c, hcm, h3⟩ := exists_hasDerivAt_eq_slope f g h2 hcf.continuousOn fun q _ => hd q
    have h4 := hgm hcm.1
    rw [h3, lt_div_iff₀ (by linarith)] at h4
    linarith
  · rw [h2, sub_self, mul_zero, add_zero]
  · obtain ⟨c, hcm, h3⟩ := exists_hasDerivAt_eq_slope f g h2 hcf.continuousOn fun q _ => hd q
    have h4 := hgm hcm.2
    rw [h3, div_lt_iff₀ (by linarith)] at h4
    linarith

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Acyclicity and additive representations

Strzalecki, *Stochastic Choice Theory*, Axiom 3.38 and the text after it (pp. 42-43).

* `Acyclicity` is Axiom 3.38. The pairs `(x_k, A_k)`, `k = 1, …, n`, are indexed by `Fin (n + 1)`,
  so the first pair has index `0` and the last one `Fin.last n`; every `n ≥ 1` of the book is
  covered.
* `HasAdditiveRep` says that the relation `(x, A) ≽* (y, B)` iff `ρ(x, A) ≥ ρ(y, B)` is represented
  by a sum `v(x) + l(A)`.
* `exists_additive_of_noCycle` is the theorem of the alternative behind Theorem 3.39: on a finite
  set `X`, relations on item-menu pairs without cycles have an additive representation. It is stated
  for a family of menus, since it is also used for binary menus.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The axiom -/

/-- **Axiom 3.38, Acyclicity, for the menus of the family `𝒜`.** -/
def AcyclicOn (𝒜 : Set (Finset X)) (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, A k ∈ 𝒜) → (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n → ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k)) →
    ρ.P (A (Fin.last n)) (x (Fin.last n)) < ρ.P (A (g (Fin.last n))) (x (f (Fin.last n)))

/-- **Axiom 3.38, Acyclicity** (Strzalecki, p. 42): for pairs `x_k ∈ A_k` and permutations `f`, `g`
with `x_{f(k)} ∈ A_{g(k)}`, if `ρ(x_1, A_1) > ρ(x_{f(1)}, A_{g(1)})` and
`ρ(x_k, A_k) ≥ ρ(x_{f(k)}, A_{g(k)})` for `1 < k < n`, then
`ρ(x_n, A_n) < ρ(x_{f(n)}, A_{g(n)})`. -/
def Acyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n → ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k)) →
    ρ.P (A (Fin.last n)) (x (Fin.last n)) < ρ.P (A (g (Fin.last n))) (x (f (Fin.last n)))

theorem acyclicity_iff_univ (ρ : SCF X) : Acyclicity ρ ↔ AcyclicOn Set.univ ρ :=
  ⟨fun h n x A f g _ => h n x A f g, fun h n x A f g => h n x A f g fun _ => trivial⟩

/-- There is no cycle for the weak relation `ge` with a step for the strict relation `gt`. -/
def NoCycle (𝒜 : Set (Finset X)) (ge gt : X × Finset X → X × Finset X → Prop) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, A k ∈ 𝒜) → (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    (∀ k, ge (x k, A k) (x (f k), A (g k))) → ¬ gt (x 0, A 0) (x (f 0), A (g 0))

/-- Axiom 3.38 forbids the cycles with one strict step. -/
theorem AcyclicOn.noCycle {𝒜 : Set (Finset X)} {ρ : SCF X} (h : AcyclicOn 𝒜 ρ) :
    NoCycle 𝒜 (fun a b => ρ.P b.2 b.1 ≤ ρ.P a.2 a.1) fun a b => ρ.P b.2 b.1 < ρ.P a.2 a.1 :=
  fun n x A f g h1 h2 h3 h4 =>
    absurd (h n x A f g h1 h2 h4 fun k _ _ => h3 k) (not_lt.2 (h3 (Fin.last n)))

/-- **The xylophones and the accordions** (Strzalecki, p. 43): the sum of the weights
`v(x) + l(A)` does not depend on how the items and the menus are paired up. -/
theorem claim_3_8_instruments {n : ℕ} (v : X → ℝ) (l : Finset X → ℝ) (x : Fin n → X)
    (A : Fin n → Finset X) (f g : Equiv.Perm (Fin n)) :
    ∑ k, (v (x (f k)) + l (A (g k))) = ∑ k, (v (x k) + l (A k)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp f fun k => v (x k),
    Equiv.sum_comp g fun k => l (A k)]

/-- Additive weights cannot decrease weakly along a cycle and strictly at one step. -/
theorem no_cycle_of_weights {n : ℕ} {v : X → ℝ} {l : Finset X → ℝ} {x : Fin n → X}
    {A : Fin n → Finset X} {f g : Equiv.Perm (Fin n)}
    (h : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k)) (k₀ : Fin n) :
    ¬ v (x (f k₀)) + l (A (g k₀)) < v (x k₀) + l (A k₀) := fun hlt =>
  absurd (claim_3_8_instruments v l x A f g)
    (Finset.sum_lt_sum (fun k _ => h k) ⟨k₀, Finset.mem_univ _, hlt⟩).ne

/-! ### Consequences of the axiom -/

/-- **No menu effects** (Strzalecki, p. 43): under Acyclicity `ρ(x, A) ≥ ρ(y, A)` iff
`ρ(x, B) ≥ ρ(y, B)`, for `x, y ∈ A ∩ B`. The set `X` is arbitrary. -/
theorem claim_3_8_no_reversal {ρ : SCF X} (h : Acyclicity ρ) {A B : Finset X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    ρ.P A y ≤ ρ.P A x ↔ ρ.P B y ≤ ρ.P B x := by
  have key : ∀ {A B : Finset X}, x ∈ A → y ∈ A → x ∈ B → y ∈ B →
      ρ.P A y ≤ ρ.P A x → ρ.P B y ≤ ρ.P B x := by
    intro A B hxA hyA hxB hyB hle
    by_contra hn
    have h1 := h 1 ![y, x] ![B, A] (Equiv.swap 0 1) 1 (fun k => by
      fin_cases k
      · exact ⟨hyB, hxB⟩
      · exact ⟨hxA, hyA⟩) (not_le.1 hn) (fun k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1)
    exact absurd h1 (not_lt.2 hle)
  exact ⟨key hxA hyA hxB hyB, key hxB hyB hxA hyA⟩

/-- **The ranking of menus** (Strzalecki, p. 43): under Acyclicity `ρ(x, A) ≥ ρ(x, B)` iff
`ρ(y, A) ≥ ρ(y, B)`, for `x, y ∈ A ∩ B`; the menus need not be nested. -/
theorem claim_3_8_menu_ranking {ρ : SCF X} (h : Acyclicity ρ) {A B : Finset X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    ρ.P B x ≤ ρ.P A x ↔ ρ.P B y ≤ ρ.P A y := by
  have key : ∀ {x y : X}, x ∈ A → y ∈ A → x ∈ B → y ∈ B →
      ρ.P B x ≤ ρ.P A x → ρ.P B y ≤ ρ.P A y := by
    intro x y hxA hyA hxB hyB hle
    by_contra hn
    have h1 := h 1 ![y, x] ![B, A] 1 (Equiv.swap 0 1) (fun k => by
      fin_cases k
      · exact ⟨hyB, hyA⟩
      · exact ⟨hxA, hxB⟩) (not_le.1 hn) (fun k h0 h1 => by
      fin_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1)
    exact absurd h1 (not_lt.2 hle)
  exact ⟨key hxA hyA hxB hyB, key hyA hxA hyB hxB⟩

/-- **Example 2.5 violates Acyclicity** (Strzalecki, p. 43): the decoy reverses the ranking of two
alternatives. -/
theorem claim_3_8_example_2_5 : ¬ Acyclicity decoyChoice := fun h => by
  have h1 : decoyChoice.P {0, 1} 1 = 5 / 10 := example_2_5_instance.1
  have h2 : decoyChoice.P {0, 1, 2} 1 = 6 / 10 := example_2_5_instance.2.1
  have h3 := decoyChoice.pair_add (show (0 : Fin 3) ≠ 1 by decide)
  have h4 := decoyChoice.sum_eq_one {0, 1, 2} ⟨0, by decide⟩
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
  have h5 := decoyChoice.nonneg {0, 1, 2} 2
  have h6 := (claim_3_8_no_reversal h (A := {0, 1}) (B := {0, 1, 2}) (x := 0) (y := 1) (by decide)
    (by decide) (by decide) (by decide)).1 (by linarith)
  linarith

/-! ### The additive representation -/

/-- `ρ` has an **additive representation** (Strzalecki, p. 42): the relation `(x, A) ≽* (y, B)` iff
`ρ(x, A) ≥ ρ(y, B)` is represented by `v(x) + l(A)`. -/
def HasAdditiveRep (ρ : SCF X) : Prop := ∃ (v : X → ℝ) (l : Finset X → ℝ),
  ∀ (A B : Finset X) (x y : X), x ∈ A → y ∈ B →
    (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A)

/-- An additive representation gives Acyclicity, for every set `X`. -/
theorem HasAdditiveRep.acyclicity {ρ : SCF X} (h : HasAdditiveRep ρ) : Acyclicity ρ := by
  obtain ⟨v, l, h⟩ := h
  intro n x A f g hm h0 hk
  by_contra hn
  have h1 : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k) := fun k => by
    refine (h _ _ _ _ (hm k).1 (hm k).2).1 ?_
    by_cases hk0 : k = 0
    · rw [hk0]; exact h0.le
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact not_lt.1 hn
    exact hk k hk0 hkn
  refine no_cycle_of_weights h1 0 (not_le.1 fun hle => ?_)
  exact absurd ((h _ _ _ _ (hm 0).2 (hm 0).1).2 hle) (not_le.2 h0)

/-- Two finite sequences in which every element occurs equally often differ by a permutation. -/
theorem exists_perm_of_count {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α)
    (h : ∀ a, (Finset.univ.filter fun k => y k = a).card =
      (Finset.univ.filter fun k => x k = a).card) : ∃ f : Equiv.Perm (Fin n), ∀ k, x (f k) = y k :=
  ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, h a]),
    fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- **Additive representations of relations without cycles.** `X` is finite; the relations are
considered on pairs `(x, A)` with `x ∈ A` and `A ∈ 𝒜`. -/
theorem exists_additive_of_noCycle [Finite X] {𝒜 : Set (Finset X)}
    {ge gt : X × Finset X → X × Finset X → Prop} (hsub : ∀ a b, gt a b → ge a b)
    (h : NoCycle 𝒜 ge gt) : ∃ (v : X → ℝ) (l : Finset X → ℝ),
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ B,
        (ge (x, A) (y, B) → v y + l B ≤ v x + l A) ∧
          (gt (x, A) (y, B) → v y + l B < v x + l A) := by
  classical
  have := Fintype.ofFinite X
  let I := {i : (X × Finset X) × (X × Finset X) // (i.1.2 ∈ 𝒜 ∧ i.1.1 ∈ i.1.2) ∧
    (i.2.2 ∈ 𝒜 ∧ i.2.1 ∈ i.2.2) ∧ ge i.1 i.2}
  let M : I → X ⊕ Finset X → ℚ := fun i => Sum.elim
    (fun z => (if i.1.1.1 = z then 1 else 0) - if i.1.2.1 = z then 1 else 0)
    fun C => (if i.1.1.2 = C then 1 else 0) - if i.1.2.2 = C then 1 else 0
  have hdot : ∀ (i : I) (θ : X ⊕ Finset X → ℝ), (fun k => (M i k : ℝ)) ⬝ᵥ θ =
      (θ (.inl i.1.1.1) + θ (.inr i.1.1.2)) - (θ (.inl i.1.2.1) + θ (.inr i.1.2.2)) := by
    intro i θ
    have hc : ∀ (p : Prop) [Decidable p],
        ((if p then 1 else 0 : ℚ) : ℝ) = if p then 1 else 0 := by
      intro p _
      split_ifs <;> simp
    simp only [dotProduct, Fintype.sum_sum_type, M, Sum.elim_inl, Sum.elim_inr, Rat.cast_sub,
      hc, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have key := (CE.Foundations.integer_marked ℝ M fun i => gt i.1.1 i.1.2).2 ?_
  · obtain ⟨θ, h1, h2⟩ := key
    refine ⟨fun x => θ (.inl x), fun A => θ (.inr A), fun A hA B hB x hx y hy => ⟨fun hg => ?_,
      fun hg => ?_⟩⟩
    · let i : I := ⟨((x, A), (y, B)), ⟨hA, hx⟩, ⟨hB, hy⟩, hg⟩
      by_cases hs : gt (x, A) (y, B)
      · have h3 := h2 i hs
        rw [hdot] at h3
        exact (sub_pos.1 h3).le
      · have h3 := h1 i hs
        rw [hdot] at h3
        exact sub_nonneg.1 h3
    · let i : I := ⟨((x, A), (y, B)), ⟨hA, hx⟩, ⟨hB, hy⟩, hsub _ _ hg⟩
      have h3 := h2 i hg
      rw [hdot] at h3
      exact sub_pos.1 h3
  · rintro ⟨z, h0, i₀, hs, hz⟩
    let J := Σ i : I, Fin (z i)
    let j₀ : J := ⟨i₀, ⟨0, hz⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 :=
      ⟨Fintype.card J - 1, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨j₀⟩)).symm⟩
    let e₀ : Fin (n + 1) ≃ J := (Fintype.equivFinOfCardEq hn).symm
    let e : Fin (n + 1) ≃ J := (Equiv.swap 0 (e₀.symm j₀)).trans e₀
    have he : e 0 = j₀ := by simp [e]
    have hcount : ∀ {α : Type u} [DecidableEq α] (F G : I → α) (a : α),
        ∑ i, (z i : ℚ) * ((if F i = a then 1 else 0) - if G i = a then 1 else 0) = 0 →
        (Finset.univ.filter fun k : Fin (n + 1) => G (e k).1 = a).card =
          (Finset.univ.filter fun k : Fin (n + 1) => F (e k).1 = a).card := by
      intro α _ F G a hs
      have h1 : ∀ F : I → α, ((Finset.univ.filter fun k : Fin (n + 1) => F (e k).1 = a).card : ℚ) =
          ∑ i, (z i : ℚ) * if F i = a then 1 else 0 := by
        intro F
        rw [Finset.card_filter]
        push_cast
        rw [Equiv.sum_comp e fun j : J => if F j.1 = a then (1 : ℚ) else 0, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ _y : Fin (z i), (if F i = a then (1 : ℚ) else 0) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib] at hs
      rw [← h1, ← h1] at hs
      exact_mod_cast (sub_eq_zero.1 hs).symm
    obtain ⟨f, hf⟩ := exists_perm_of_count (fun k => (e k).1.1.1.1) (fun k => (e k).1.1.2.1)
      fun a => hcount (fun i => i.1.1.1) (fun i => i.1.2.1) a (h0 (.inl a))
    obtain ⟨g, hg⟩ := exists_perm_of_count (fun k => (e k).1.1.1.2) (fun k => (e k).1.1.2.2)
      fun C => hcount (fun i => i.1.1.2) (fun i => i.1.2.2) C (h0 (.inr C))
    refine h n (fun k => (e k).1.1.1.1) (fun k => (e k).1.1.1.2) f g (fun k => (e k).1.2.1.1)
      (fun k => ⟨(e k).1.2.1.2, ?_⟩) (fun k => ?_) ?_
    · rw [hf, hg]
      exact (e k).1.2.2.1.2
    · rw [hf, hg]
      exact (e k).1.2.2.2
    · rw [hf, hg, he]
      exact hs

/-- **Acyclicity is an additive representation** (Strzalecki, pp. 42-43): for a finite set `X`, `ρ`
satisfies Axiom 3.38 iff the relation `≽*` has an additive representation. -/
theorem claim_3_8_additive_iff [Finite X] (ρ : SCF X) : Acyclicity ρ ↔ HasAdditiveRep ρ := by
  refine ⟨fun h => ?_, HasAdditiveRep.acyclicity⟩
  obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (fun _ _ h => le_of_lt h)
    ((acyclicity_iff_univ ρ).1 h).noCycle
  refine ⟨v, l, fun A B x y hx hy => ⟨(h1 A trivial B trivial x hx y hy).1, fun hle => ?_⟩⟩
  by_contra hn
  exact absurd ((h1 B trivial A trivial y hy x hx).2 (not_le.1 hn)) (not_lt.2 hle)

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Acyclicity characterizes additive perturbed utility

Strzalecki, *Stochastic Choice Theory*, Theorem 3.39 (p. 43; Fudenberg, Iijima and Strzalecki) and
the text around it.

* Necessity of Acyclicity (`claim_3_8_steep_acyclicity`) holds for every set `X`. One-element menus
  are outside the first-order condition, since `ρ(x, {x}) = 1`; in a given cycle they are given a
  weight above all the others.
* Sufficiency for a finite `X`: the additive representation of `Acyclicity` prescribes `φ'` at the
  finitely many choice probabilities, and `φ'` is then interpolated. The cost that is found is
  real-valued and continuous on `[0, 1]`.
* "Positivity can be dropped by weakening Acyclicity" (p. 43): the book gives no axiom. In our
  `WeakAcyclicity` a weak step with equal probabilities counts only if they are in `(0, 1)`.
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Multipliers -/

/-- **Lagrange multipliers without Positivity**: `v(x) + l` lies between the marginal costs to the
left and to the right of `p(x)`. -/
theorem IsBest.exists_multiplier {v : X → ℝ} {φ : ℝ → EReal} (hφ : IsCost φ) {A : Finset X}
    {p : X → ℝ} (h : IsBest v φ A p) (hA : 1 < A.card) : ∃ l : ℝ, ∀ x ∈ A,
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, p x < q → v x + l ≤ marginal φ q) ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < p x → marginal φ q ≤ v x + l := by
  let S : Set ℝ := {t | ∃ x ∈ A, ∃ q ∈ Set.Ioo (0 : ℝ) 1, q < p x ∧ t = marginal φ q - v x}
  let T : Set ℝ := {t | ∃ x ∈ A, ∃ q ∈ Set.Ioo (0 : ℝ) 1, p x < q ∧ t = marginal φ q - v x}
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ A, 0 < p y := by
    by_contra hc
    have h1 : ∑ z ∈ A, p z ≤ 0 := Finset.sum_nonpos fun z hz => not_lt.1 fun h => hc ⟨z, hz, h⟩
    rw [h.prob.sum_eq_one] at h1
    linarith
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hA y
  have hz1 : p z < 1 := by
    have := prob_pair_le h.prob hz hy hzy
    linarith
  have hy1 := prob_le_one h.prob y
  have hz0 := h.prob.nonneg z
  have hS : S.Nonempty := ⟨_, y, hy, p y / 2, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
  have hT : T.Nonempty := ⟨_, z, hz, (p z + 1) / 2, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
  obtain ⟨l, h1, h2⟩ := exists_between_of_forall_le hS hT (by
    rintro s ⟨a, ha, q, hq, hqa, rfl⟩ t ⟨b, hb, r, hr, hrb, rfl⟩
    by_cases hab : b = a
    · subst hab
      have := hφ.strictMonoOn_marginal hq hr (hqa.trans hrb)
      linarith
    · obtain ⟨δ, d0, d1⟩ := exists_between
        (show (0 : ℝ) < min (r - p b) (p a - q) from lt_min (by linarith) (by linarith))
      have d2 := d1.trans_le (min_le_left _ _)
      have d3 := d1.trans_le (min_le_right _ _)
      have hb0 := h.prob.nonneg b
      have ha1 := prob_le_one h.prob a
      have h3 := h.exchange hφ hb ha hab d0 (by linarith [hq.1])
      have h4 := hφ.strictMonoOn_marginal (a := p b + δ) (b := r)
        ⟨by linarith, by linarith [hr.2]⟩ hr (by linarith)
      have h5 := hφ.strictMonoOn_marginal (a := q) (b := p a - δ) hq
        ⟨by linarith [hq.1], by linarith⟩ (by linarith)
      linarith)
  refine ⟨l, fun x hx => ⟨fun q hq hlt => ?_, fun q hq hlt => ?_⟩⟩
  · have := h2 ⟨x, hx, q, hq, hlt, rfl⟩
    linarith
  · have := h1 ⟨x, hx, q, hq, hlt, rfl⟩
    linarith

/-- For a probability in `(0, 1)` the two bounds give the first-order condition. -/
theorem eq_marginal_of_bounds {φ : ℝ → EReal} (hφ : IsCost φ) {p c : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (h1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, p < q → c ≤ marginal φ q)
    (h2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < p → marginal φ q ≤ c) : c = marginal φ p := by
  have hc : ContinuousAt (marginal φ) p :=
    hφ.continuousOn_marginal.continuousAt (isOpen_Ioo.mem_nhds hp)
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi p))) ?_
    filter_upwards [Ioo_mem_nhdsGT hp.2] with q hq
    exact h1 q ⟨hp.1.trans hq.1, hq.2⟩ hq.1
  · refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio p))) ?_
    filter_upwards [Ioo_mem_nhdsLT hp.1] with q hq
    exact h2 q ⟨hq.1, hq.2.trans hp.2⟩ hq.2

/-! ### Necessity -/

/-- A weak step between probabilities `s` and `t`: `s > t`, or `s = t` and this number is in
`(0, 1)`. -/
def StepAbove (s t : ℝ) : Prop := t < s ∨ (s = t ∧ 0 < s ∧ s < 1)

/-- A one-element menu `A ∋ x` is `{x}`. -/
theorem eq_singleton_of_card {A : Finset X} (hA : ¬ 1 < A.card) {x : X} (hx : x ∈ A) :
    A = {x} := Finset.eq_singleton_iff_unique_mem.2
  ⟨hx, fun _ hy => Finset.card_le_one.1 (not_lt.1 hA) _ hy _ hx⟩

/-- **There are no cycles in an additive perturbed utility model.** The set `X` is arbitrary. A step
is allowed if it is a step in the sense of `StepAbove` or if both menus have one element. -/
theorem APURep.no_cycle {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (h : APURep v φ ρ) {n : ℕ}
    {x : Fin n → X} {A : Fin n → Finset X} {f g : Equiv.Perm (Fin n)}
    (hm : ∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k))
    (hk : ∀ k, StepAbove (ρ.P (A k) (x k)) (ρ.P (A (g k)) (x (f k))) ∨
      (¬ 1 < (A k).card ∧ ¬ 1 < (A (g k)).card)) (k₀ : Fin n) :
    ¬ ρ.P (A (g k₀)) (x (f k₀)) < ρ.P (A k₀) (x k₀) := by
  classical
  have hφ := h.cost
  have hex : ∀ B : Finset X, ∃ l : ℝ, 1 < B.card → ∀ y ∈ B,
      (∀ q ∈ Set.Ioo (0 : ℝ) 1, ρ.P B y < q → v y + l ≤ marginal φ q) ∧
        ∀ q ∈ Set.Ioo (0 : ℝ) 1, q < ρ.P B y → marginal φ q ≤ v y + l := by
    intro B
    by_cases hB : 1 < B.card
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (zero_lt_one.trans hB)
      obtain ⟨l, hl⟩ := (h.isBest hy).exists_multiplier hφ hB
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose l hl using hex
  let M : ℝ := 1 + ∑ k, |v (x (f k)) + l (A (g k))|
  have hM : ∀ k, v (x (f k)) + l (A (g k)) < M := fun k => by
    have h1 := Finset.single_le_sum (f := fun k => |v (x (f k)) + l (A (g k))|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 := le_abs_self (v (x (f k)) + l (A (g k)))
    simp only [M]
    linarith
  let l' : Finset X → ℝ := fun B => if 1 < B.card then l B else M - ∑ z ∈ B, v z
  have hl1 : ∀ B : Finset X, 1 < B.card → l' B = l B := fun B hB => ite_eq_left hB
  have hl2 : ∀ B : Finset X, ¬ 1 < B.card → ∀ y ∈ B, v y + l' B = M := fun B hB y hy => by
    have h1 : l' B = M - ∑ z ∈ B, v z := ite_eq_right hB
    rw [h1, eq_singleton_of_card hB hy, Finset.sum_singleton]
    ring
  have hone : ∀ B : Finset X, ¬ 1 < B.card → ∀ y ∈ B, ρ.P B y = 1 := fun B hB y hy => by
    rw [eq_singleton_of_card hB hy]
    exact ρ.singleton y
  have hstrict : ∀ k, ρ.P (A (g k)) (x (f k)) < ρ.P (A k) (x k) →
      v (x (f k)) + l' (A (g k)) < v (x k) + l' (A k) := by
    intro k hlt
    by_cases hB : 1 < (A (g k)).card
    · rw [hl1 _ hB]
      by_cases hA : 1 < (A k).card
      · rw [hl1 _ hA]
        obtain ⟨r₁, a1, a2⟩ := exists_between hlt
        obtain ⟨r₂, a3, a4⟩ := exists_between a2
        have b1 := ρ.nonneg (A (g k)) (x (f k))
        have b2 := ρ.le_one (A k) (x k)
        have m1 : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have m2 : r₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ((hl _ hB _ (hm k).2).1 r₁ m1 a1).trans_lt
          ((hφ.strictMonoOn_marginal m1 m2 a3).trans_le ((hl _ hA _ (hm k).1).2 r₂ m2 a4))
      · rw [hl2 _ hA _ (hm k).1]
        exact hM k
    · rw [hone _ hB _ (hm k).2] at hlt
      exact absurd hlt (not_lt.2 (ρ.le_one _ _))
  have hweak : ∀ k, v (x (f k)) + l' (A (g k)) ≤ v (x k) + l' (A k) := by
    intro k
    rcases hk k with (h1 | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩
    · exact (hstrict k h1).le
    · have hA : 1 < (A k).card := by
        by_contra hA
        exact h3.ne (hone _ hA _ (hm k).1)
      have hB : 1 < (A (g k)).card := by
        by_contra hB
        exact h3.ne (h1.trans (hone _ hB _ (hm k).2))
      rw [hl1 _ hA, hl1 _ hB,
        eq_marginal_of_bounds hφ ⟨h2, h3⟩ (hl _ hA _ (hm k).1).1 (hl _ hA _ (hm k).1).2,
        eq_marginal_of_bounds hφ (h1 ▸ ⟨h2, h3⟩) (hl _ hB _ (hm k).2).1 (hl _ hB _ (hm k).2).2, h1]
    · rw [hl2 _ h1 _ (hm k).1, hl2 _ h2 _ (hm k).2]
  exact fun hlt => no_cycle_of_weights hweak k₀ (hstrict k₀ hlt)

/-- Under Positivity every additive perturbed utility model satisfies Acyclicity; the cost need not
be steep and `X` is arbitrary. -/
theorem claim_3_8_positive_acyclicity {ρ : SCF X} (hpos : Positivity ρ) (h : HasAPU ρ) :
    Acyclicity ρ := by
  obtain ⟨v, φ, h⟩ := h
  intro n x A f g hm h0 hk
  by_contra hn
  refine h.no_cycle hm (fun k => ?_) 0 h0
  have h1 : ρ.P (A (g k)) (x (f k)) ≤ ρ.P (A k) (x k) := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact h0.le
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact not_lt.1 hn
    exact hk k hk0 hkn
  rcases h1.lt_or_eq with h2 | h2
  · exact .inl (.inl h2)
  by_cases hA : 1 < (A k).card
  · have h3 := positivity_mem_Ioo hpos hA (hm k).1
    exact .inl (.inr ⟨h2.symm, h3.1, h3.2⟩)
  · refine .inr ⟨hA, fun hB => ?_⟩
    have h3 := positivity_mem_Ioo hpos hB (hm k).2
    rw [h2, eq_singleton_of_card hA (hm k).1, ρ.singleton] at h3
    exact lt_irrefl _ h3.2

/-- **Steep additive perturbed utility implies Acyclicity**, the "only if" part of Theorem 3.39, for
every set `X`. -/
theorem claim_3_8_steep_acyclicity {ρ : SCF X} (h : HasSteepAPU ρ) : Acyclicity ρ := by
  have hpos := claim_3_8_steep_positivity h
  obtain ⟨v, φ, h, -⟩ := h
  exact claim_3_8_positive_acyclicity hpos ⟨v, φ, h⟩

/-! ### Sufficiency -/

/-- From an additive representation to a steep cost, with a continuous real-valued `φ` and the same
utility `v`. -/
theorem exists_steep_of_additive [Finite X] {ρ : SCF X} (hpos : Positivity ρ) {v : X → ℝ}
    {l : Finset X → ℝ} (h : ∀ (A B : Finset X) (x y : X), x ∈ A → y ∈ B →
      (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ IsSteep (fun q => (f q : EReal)) ∧
      APURep v (fun q => (f q : EReal)) ρ := by
  classical
  have := Fintype.ofFinite X
  let P : Finset (X × Finset X) := Finset.univ.filter fun a => a.1 ∈ a.2 ∧ 1 < a.2.card
  have hP : ∀ {a : X × Finset X}, a ∈ P ↔ a.1 ∈ a.2 ∧ 1 < a.2.card := by simp [P]
  have hex : ∀ q : ℝ, ∃ W : ℝ, ∀ a ∈ P, ρ.P a.2 a.1 = q → v a.1 + l a.2 = W := by
    intro q
    by_cases hq : ∃ a ∈ P, ρ.P a.2 a.1 = q
    · obtain ⟨a, ha, haq⟩ := hq
      refine ⟨v a.1 + l a.2, fun b hb hbq => ?_⟩
      have h1 := h _ _ _ _ (hP.1 ha).1 (hP.1 hb).1
      have h2 := h _ _ _ _ (hP.1 hb).1 (hP.1 ha).1
      rw [haq, hbq] at h1 h2
      exact le_antisymm (h1.1 le_rfl) (h2.1 le_rfl)
    · exact ⟨0, fun a ha haq => absurd ⟨a, ha, haq⟩ hq⟩
  choose w hw using hex
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_steep_cost w (P.image fun a => ρ.P a.2 a.1)
    (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      exact positivity_mem_Ioo hpos (hP.1 ha).2 (hP.1 ha).1)
    (fun q hq r hr hqr => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
      rw [← hw _ a ha rfl, ← hw _ b hb rfl, ← not_le,
        ← h _ _ _ _ (hP.1 ha).1 (hP.1 hb).1]
      exact not_le.2 hqr)
  refine ⟨f, h1, h3, (claim_3_8_foc h2 h3 ρ).2 ⟨hpos, l, fun A hA x hx => ?_⟩⟩
  have ha : (x, A) ∈ P := hP.2 ⟨hx, hA⟩
  rw [h4 _ (Finset.mem_image.2 ⟨_, ha, rfl⟩)]
  exact hw _ _ ha rfl

/-- **Theorem 3.39, "if", with a continuous real-valued cost.** -/
theorem theorem_3_39_cost [Finite X] {ρ : SCF X} (hpos : Positivity ρ) (h : Acyclicity ρ) :
    ∃ (v : X → ℝ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) ∧
      IsSteep (fun q => (f q : EReal)) ∧ APURep v (fun q => (f q : EReal)) ρ := by
  obtain ⟨v, l, h1⟩ := (claim_3_8_additive_iff ρ).1 h
  exact ⟨v, exists_steep_of_additive hpos h1⟩

/-- **Theorem 3.39** (Fudenberg, Iijima and Strzalecki; Strzalecki, p. 43). Let `X` be finite and
let `ρ` satisfy Positivity. Then `ρ` has an additive perturbed utility representation with steep
cost iff it satisfies Acyclicity. -/
theorem theorem_3_39 [Finite X] {ρ : SCF X} (hpos : Positivity ρ) :
    HasSteepAPU ρ ↔ Acyclicity ρ := by
  refine ⟨claim_3_8_steep_acyclicity, fun h => ?_⟩
  obtain ⟨v, f, -, h1, h2⟩ := theorem_3_39_cost hpos h
  exact ⟨v, _, h2, h1⟩

/-- Under Positivity it does not matter whether the cost is required to be steep. -/
theorem theorem_3_39_not_steep [Finite X] {ρ : SCF X} (hpos : Positivity ρ) :
    HasAPU ρ ↔ Acyclicity ρ :=
  ⟨claim_3_8_positive_acyclicity hpos, fun h => by
    obtain ⟨v, φ, h, -⟩ := (theorem_3_39 hpos).2 h
    exact ⟨v, φ, h⟩⟩

/-- **The first-order condition as an additive representation** (Strzalecki, p. 42): for a finite
set `X`, `ρ` satisfies APU with steep costs iff it satisfies Positivity and `≽*` has an additive
representation. The book does not mention Positivity here; see
`claim_3_8_additive_printed_false`. -/
theorem claim_3_8_additive [Finite X] (ρ : SCF X) :
    HasSteepAPU ρ ↔ Positivity ρ ∧ HasAdditiveRep ρ := by
  rw [← claim_3_8_additive_iff]
  exact ⟨fun h => ⟨claim_3_8_steep_positivity h, claim_3_8_steep_acyclicity h⟩,
    fun h => (theorem_3_39 h.1).2 h.2⟩

/-- **Positivity is needed on p. 42**: the choice of alternative `0` whenever it is available has an
additive representation, but it is not an additive perturbed utility model with steep cost. -/
theorem claim_3_8_additive_printed_false :
    ∃ ρ : SCF (Fin 2), HasAdditiveRep ρ ∧ ¬ HasSteepAPU ρ := by
  let v : Fin 2 → ℝ := ![1, 0]
  let l : Finset (Fin 2) → ℝ := fun A => if A = {1} then 1 else 0
  have hA : ∀ A : Finset (Fin 2), A.Nonempty → A = {0} ∨ A = {1} ∨ A = {0, 1} := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h02 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  let ρ : SCF (Fin 2) := SCF.mk' (fun A x => v x + l A)
    (fun A x _ => by
      have h1 : 0 ≤ v x := by fin_cases x <;> simp [v]
      have h2 : 0 ≤ l A := by simp only [l]; split_ifs <;> norm_num
      exact add_nonneg h1 h2)
    fun A h => by
      rcases hA A h with rfl | rfl | rfl
      · simp [v, l, h01]
      · simp [v, l]
      · rw [Finset.sum_pair (by decide)]
        simp [v, l, h02]
  have hρ : ∀ A : Finset (Fin 2), ∀ x ∈ A, ρ.P A x = v x + l A := fun A x hx => SCF.mk'_apply hx
  refine ⟨ρ, ⟨v, l, fun A B x y hx hy => by rw [hρ A x hx, hρ B y hy]⟩, fun h => ?_⟩
  have h1 := claim_3_8_steep_positivity h {0, 1} 1 (by decide)
  rw [hρ _ _ (by decide)] at h1
  simp [v, l, h02] at h1

/-! ### Without Positivity -/

/-- **Weak Acyclicity**, our version of the axiom that the book only mentions (Strzalecki, p. 43):
Acyclicity in which a step with equal probabilities counts only if they are in `(0, 1)`. -/
def WeakAcyclicity (ρ : SCF X) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → X) (A : Fin (n + 1) → Finset X) (f g : Equiv.Perm (Fin (n + 1))),
    (∀ k, x k ∈ A k ∧ x (f k) ∈ A (g k)) →
    ρ.P (A (g 0)) (x (f 0)) < ρ.P (A 0) (x 0) →
    (∀ k, k ≠ 0 → k ≠ Fin.last n →
      StepAbove (ρ.P (A k) (x k)) (ρ.P (A (g k)) (x (f k)))) →
    ¬ StepAbove (ρ.P (A (Fin.last n)) (x (Fin.last n)))
      (ρ.P (A (g (Fin.last n))) (x (f (Fin.last n))))

/-- Weak Acyclicity is weaker than Acyclicity. -/
theorem Acyclicity.weak {ρ : SCF X} (h : Acyclicity ρ) : WeakAcyclicity ρ := by
  intro n x A f g hm h0 hk hn
  have hle : ∀ {s t : ℝ}, StepAbove s t → t ≤ s := fun h => h.elim le_of_lt fun h => h.1.ge
  exact absurd (h n x A f g hm h0 fun k h1 h2 => hle (hk k h1 h2)) (not_lt.2 (hle hn))

/-- **Theorem 3.39 without Positivity** (Strzalecki, p. 43, "Positivity can be dropped by weakening
Acyclicity"; the weaker axiom is ours). For a finite set `X`, `ρ` has an additive perturbed utility
representation, with steep cost or not, iff it satisfies Weak Acyclicity. -/
theorem claim_3_8_without_positivity [Finite X] (ρ : SCF X) : HasAPU ρ ↔ WeakAcyclicity ρ := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨v, φ, h⟩ n x A f g hm h0 hk hn
    refine h.no_cycle hm (fun k => .inl ?_) 0 h0
    by_cases hk0 : k = 0
    · rw [hk0]; exact .inl h0
    by_cases hkn : k = Fin.last n
    · rw [hkn]; exact hn
    exact hk k hk0 hkn
  · intro h
    obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (𝒜 := Set.univ)
      (ge := fun a b => StepAbove (ρ.P a.2 a.1) (ρ.P b.2 b.1))
      (gt := fun a b => ρ.P b.2 b.1 < ρ.P a.2 a.1) (fun _ _ h => .inl h)
      fun n x A f g _ hm hk h0 => h n x A f g hm h0 (fun k _ _ => hk k) (hk (Fin.last n))
    let P : Finset (X × Finset X) := Finset.univ.filter fun a => a.1 ∈ a.2
    have hP : ∀ {a : X × Finset X}, a ∈ P ↔ a.1 ∈ a.2 := by simp [P]
    let u : X × Finset X → ℝ := fun a => v a.1 + l a.2
    have hlt : ∀ a ∈ P, ∀ b ∈ P, ρ.P b.2 b.1 < ρ.P a.2 a.1 → u b < u a := fun a ha b hb =>
      (h1 a.2 trivial b.2 trivial a.1 (hP.1 ha) b.1 (hP.1 hb)).2
    have heq : ∀ a ∈ P, ∀ b ∈ P, ρ.P a.2 a.1 = ρ.P b.2 b.1 → 0 < ρ.P a.2 a.1 →
        ρ.P a.2 a.1 < 1 → u b ≤ u a := fun a ha b hb e e0 e1 =>
      (h1 a.2 trivial b.2 trivial a.1 (hP.1 ha) b.1 (hP.1 hb)).1 (.inr ⟨e, e0, e1⟩)
    have hex : ∀ q : ℝ, ∃ W : ℝ, (∃ a ∈ P, ρ.P a.2 a.1 = q) →
        (∃ a ∈ P, ρ.P a.2 a.1 = q ∧ u a = W) ∧
          (q < 1 → ∀ b ∈ P, ρ.P b.2 b.1 = q → u b ≤ W) ∧
            (0 < q → ∀ b ∈ P, ρ.P b.2 b.1 = q → W ≤ u b) := by
      intro q
      by_cases hq : ∃ a ∈ P, ρ.P a.2 a.1 = q
      · obtain ⟨a₀, ha₀, he₀⟩ := hq
        have hne : (P.filter fun a => ρ.P a.2 a.1 = q).Nonempty :=
          ⟨a₀, Finset.mem_filter.2 ⟨ha₀, he₀⟩⟩
        by_cases hq0 : 0 < q
        · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ u hne
          obtain ⟨ha, hea⟩ := Finset.mem_filter.1 ha
          refine ⟨u a, fun _ => ⟨⟨a, ha, hea, rfl⟩, fun hq1 b hb heb => ?_, fun _ b hb heb =>
            hmin b (Finset.mem_filter.2 ⟨hb, heb⟩)⟩⟩
          exact heq a ha b hb (hea.trans heb.symm) (hea ▸ hq0) (hea ▸ hq1)
        · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ u hne
          obtain ⟨ha, hea⟩ := Finset.mem_filter.1 ha
          exact ⟨u a, fun _ => ⟨⟨a, ha, hea, rfl⟩, fun _ b hb heb =>
            hmax b (Finset.mem_filter.2 ⟨hb, heb⟩), fun h => absurd h hq0⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose w hw using hex
    obtain ⟨f, hc, hf, hs⟩ := exists_cost_support w (P.image fun a => ρ.P a.2 a.1)
      (fun q hq r hr hqr => by
        obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hq
        obtain ⟨b, hb, he'⟩ := Finset.mem_image.1 hr
        obtain ⟨a', ha', h2, h3⟩ := (hw q ⟨a, ha, he⟩).1
        obtain ⟨b', hb', h4, h5⟩ := (hw r ⟨b, hb, he'⟩).1
        rw [← h3, ← h5]
        exact hlt b' hb' a' ha' (by rw [h2, h4]; exact hqr))
    refine ⟨v, fun q => (f q : EReal), apuRep_iff.2 ⟨hf, fun A hA => ?_⟩⟩
    refine isBest_of_support hf (isProbOn_scf ρ hA) (fun x _ => EReal.coe_ne_top _) (l A)
      fun x hx r hr _ => ?_
    rw [EReal.toReal_coe, EReal.toReal_coe]
    have ha : (x, A) ∈ P := hP.2 hx
    obtain ⟨-, h2, h3⟩ := hw (ρ.P A x) ⟨_, ha, rfl⟩
    refine le_trans ?_ (hs _ (Finset.mem_image.2 ⟨_, ha, rfl⟩) r)
    have h4 : (v x + l A) * (r - ρ.P A x) ≤ w (ρ.P A x) * (r - ρ.P A x) := by
      rcases lt_trichotomy r (ρ.P A x) with h5 | h5 | h5
      · exact mul_le_mul_of_nonpos_right (h3 (hr.1.trans_lt h5) _ ha rfl) (by linarith)
      · rw [h5, sub_self, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (h2 (h5.trans_le hr.2) _ ha rfl) (by linarith)
    linarith

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perturbed utility, binary menus and additive random utility

Strzalecki, *Stochastic Choice Theory*, pp. 42-43.

* On binary menus an additive perturbed utility model with positive probabilities is Fechnerian
  (`claim_3_8_apu_fechnerian`); and for a finite set `X` Acyclicity for the binary menus is
  equivalent to a Fechnerian representation (`claim_3_8_binary_acyclicity`). The book mentions
  Positivity and technical conditions here; for finite `X` none are needed.
* APU and ARU are different classes: `claim_3_8_aru_not_apu` and `claim_3_8_apu_not_aru`.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u}

/-! ### Fechnerian representations -/

/-- **Definition 3.16, a Fechnerian representation** (Strzalecki, p. 37), used on p. 43:
`ρ(x, y) = F(v(x) - v(y))` where `F` is strictly increasing on `D = {v(x) - v(y)}` and
`F(-k) = 1 - F(k)` for `k ∈ D`. -/
structure IsFechnerian (v : X → ℝ) (F : ℝ → ℝ) (ρ : SCF X) : Prop where
  binary_eq : ∀ x y, ρ.binary x y = F (v x - v y)
  strictMono : StrictMonoOn F {k | ∃ x y, k = v x - v y}
  symmetric : ∀ k ∈ {k | ∃ x y, k = v x - v y}, F (-k) = 1 - F k

/-- A Fechnerian representation with utility `v` exists iff the binary choice probabilities are
ordered as the utility differences. -/
theorem isFechnerian_iff_order (v : X → ℝ) (ρ : SCF X) : (∃ F, IsFechnerian v F ρ) ↔
    ∀ x y z w, ρ.binary x y ≤ ρ.binary z w ↔ v x - v y ≤ v z - v w := by
  classical
  constructor
  · rintro ⟨F, h⟩ x y z w
    rw [h.binary_eq, h.binary_eq, h.strictMono.le_iff_le ⟨x, y, rfl⟩ ⟨z, w, rfl⟩]
  · intro h
    have hex : ∀ k : ℝ, ∃ t : ℝ, ∀ x y, k = v x - v y → ρ.binary x y = t := by
      intro k
      by_cases hk : ∃ x y, k = v x - v y
      · obtain ⟨x, y, hxy⟩ := hk
        refine ⟨ρ.binary x y, fun z w hzw => ?_⟩
        exact le_antisymm ((h _ _ _ _).2 (by linarith)) ((h _ _ _ _).2 (by linarith))
      · exact ⟨0, fun x y hxy => absurd ⟨x, y, hxy⟩ hk⟩
    choose F hF using hex
    refine ⟨F, fun x y => hF _ x y rfl, ?_, ?_⟩
    · rintro k ⟨x, y, hk⟩ m ⟨z, w, hm⟩ hkm
      rw [← hF k x y hk, ← hF m z w hm, ← not_le, h]
      linarith
    · rintro k ⟨x, y, hk⟩
      rw [← hF k x y hk, ← hF (-k) y x (by linarith)]
      have := ρ.binary_add x y
      linarith

/-- **The Fechnerian property of APU** (Strzalecki, p. 43): on binary menus an additive perturbed
utility model with positive probabilities has a Fechnerian representation with the same utility. The
set `X` is arbitrary. -/
theorem claim_3_8_apu_fechnerian {v : X → ℝ} {φ : ℝ → EReal} {ρ : SCF X} (h : APURep v φ ρ)
    (hpos : Positivity ρ) : ∃ F, IsFechnerian v F ρ := by
  classical
  have hφ := h.cost
  let d : ℝ → ℝ := fun p => marginal φ p - marginal φ (1 - p)
  have hd : StrictMonoOn d (Set.Ioo 0 1) := by
    intro p hp q hq hpq
    have h1 := hφ.strictMonoOn_marginal hp hq hpq
    have h2 := hφ.strictMonoOn_marginal (a := 1 - q) (b := 1 - p)
      ⟨by linarith [hq.2], by linarith [hq.1]⟩ ⟨by linarith [hp.2], by linarith [hp.1]⟩
      (by linarith)
    simp only [d]
    linarith
  have key : ∀ x y, ρ.binary x y ∈ Set.Ioo (0 : ℝ) 1 ∧ v x - v y = d (ρ.binary x y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [ρ.binary_self]
      refine ⟨by norm_num, ?_⟩
      simp only [d]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, sub_self]
    · have mx : x ∈ ({x, y} : Finset X) := Finset.mem_insert_self _ _
      have my : y ∈ ({x, y} : Finset X) := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have h1 := ρ.pair_add hxy
      have h2 := hpos _ x mx
      have h3 := hpos _ y my
      rw [ρ.binary_of_ne hxy]
      refine ⟨⟨h2, by linarith⟩, ?_⟩
      rw [(h.isBest mx).foc hφ mx my hxy h2 h3]
      simp only [d]
      rw [show 1 - ρ.P {x, y} x = ρ.P {x, y} y by linarith]
  refine (isFechnerian_iff_order v ρ).2 fun x y z w => ?_
  rw [(key x y).2, (key z w).2, hd.le_iff_le (key x y).1 (key z w).1]

/-- Fechnerian representations exist for every utility `v`. -/
theorem claim_3_8_fechnerian_instance (v : X → ℝ) : ∃ (ρ : SCF X) (F : ℝ → ℝ),
    IsFechnerian v F ρ := by
  obtain ⟨ρ, h1, h2⟩ := claim_3_8_log_instance v
  exact ⟨ρ, claim_3_8_apu_fechnerian h1 h2⟩

/-- **Acyclicity on binary menus** (Strzalecki, p. 43): for a finite set `X` the axiom restricted to
the menus with two alternatives holds iff there is a Fechnerian representation. -/
theorem claim_3_8_binary_acyclicity [Finite X] (ρ : SCF X) :
    AcyclicOn {A | A.card = 2} ρ ↔ ∃ v F, IsFechnerian v F ρ := by
  classical
  have hmem : ∀ {x y : X}, x ≠ y → ({x, y} : Finset X) ∈ {A : Finset X | A.card = 2} :=
    fun h => Finset.card_pair h
  constructor
  · intro h
    obtain ⟨v, l, h1⟩ := exists_additive_of_noCycle (fun _ _ h => le_of_lt h) h.noCycle
    refine ⟨v, (isFechnerian_iff_order v ρ).2 ?_⟩
    have key : ∀ {x y z w : X}, x ≠ y → z ≠ w →
        (ρ.P {x, y} x ≤ ρ.P {z, w} z → v x - v y ≤ v z - v w) ∧
          (ρ.P {x, y} x < ρ.P {z, w} z → v x - v y < v z - v w) := by
      intro x y z w hxy hzw
      have e1 := ρ.pair_add hxy
      have e2 := ρ.pair_add hzw
      have a1 := h1 _ (hmem hzw) _ (hmem hxy) z (by simp) x (by simp)
      have a2 := h1 _ (hmem hxy) _ (hmem hzw) y (by simp) w (by simp)
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · have b1 := a1.1 hle
        have b2 := a2.1 (show ρ.P {z, w} w ≤ ρ.P {x, y} y by linarith)
        linarith
      · have b1 := a1.2 hlt
        have b2 := a2.2 (show ρ.P {z, w} w < ρ.P {x, y} y by linarith)
        linarith
    have half : ∀ {x y : X}, x ≠ y → (ρ.P {x, y} x ≤ 1 / 2 → v x - v y ≤ 0) ∧
        (ρ.P {x, y} x < 1 / 2 → v x - v y < 0) ∧ (1 / 2 ≤ ρ.P {x, y} x → 0 ≤ v x - v y) ∧
          (1 / 2 < ρ.P {x, y} x → 0 < v x - v y) := by
      intro x y hxy
      have e1 := ρ.pair_add hxy
      have e2 : ρ.P {y, x} y = ρ.P {x, y} y := by rw [Finset.pair_comm]
      have a1 := key hxy hxy.symm
      have a2 := key hxy.symm hxy
      rw [e2] at a1 a2
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := a1.1 (by linarith); linarith
      · have := a1.2 (by linarith); linarith
      · have := a2.1 (by linarith); linarith
      · have := a2.2 (by linarith); linarith
    intro x y z w
    by_cases hxy : x = y
    · subst hxy
      rw [ρ.binary_self, sub_self]
      by_cases hzw : z = w
      · subst hzw
        rw [ρ.binary_self, sub_self]
        simp
      · rw [ρ.binary_of_ne hzw]
        refine ⟨(half hzw).2.2.1, fun h => ?_⟩
        by_contra hn
        have := (half hzw).2.1 (not_le.1 hn)
        linarith
    · rw [ρ.binary_of_ne hxy]
      by_cases hzw : z = w
      · subst hzw
        rw [ρ.binary_self, sub_self]
        refine ⟨(half hxy).1, fun h => ?_⟩
        by_contra hn
        have := (half hxy).2.2.2 (not_le.1 hn)
        linarith
      · rw [ρ.binary_of_ne hzw]
        refine ⟨(key hxy hzw).1, fun h => ?_⟩
        by_contra hn
        have := (key hzw hxy).2 (not_le.1 hn)
        linarith
  · rintro ⟨v, F, hF⟩
    have ho := (isFechnerian_iff_order v ρ).1 ⟨F, hF⟩
    let l : Finset X → ℝ := fun A => -(∑ z ∈ A, v z) / 2
    have key : ∀ (A B : Finset X) (x y : X), A.card = 2 → B.card = 2 → x ∈ A → y ∈ B →
        (ρ.P B y ≤ ρ.P A x ↔ v y + l B ≤ v x + l A) := by
      have hpair : ∀ (A : Finset X) (x : X), A.card = 2 → x ∈ A → ∃ y, x ≠ y ∧ A = {x, y} := by
        intro A x hA hx
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨b, hab, rfl⟩
        · rw [Finset.mem_singleton.1 hx]
          exact ⟨a, hab.symm, Finset.pair_comm _ _⟩
      intro A B x y hA hB hx hy
      obtain ⟨x', hx', rfl⟩ := hpair A x hA hx
      obtain ⟨y', hy', rfl⟩ := hpair B y hB hy
      rw [← ρ.binary_of_ne hx', ← ρ.binary_of_ne hy', ho]
      simp only [l]
      rw [Finset.sum_pair hx', Finset.sum_pair hy']
      constructor <;> intro h <;> linarith
    intro n x A f g hA hm h0 hk
    by_contra hn
    have h1 : ∀ k, v (x (f k)) + l (A (g k)) ≤ v (x k) + l (A k) := fun k => by
      refine (key _ _ _ _ (hA k) (hA (g k)) (hm k).1 (hm k).2).1 ?_
      by_cases hk0 : k = 0
      · rw [hk0]; exact h0.le
      by_cases hkn : k = Fin.last n
      · rw [hkn]; exact not_lt.1 hn
      exact hk k hk0 hkn
    refine no_cycle_of_weights h1 0 (not_le.1 fun hle => ?_)
    exact absurd ((key _ _ _ _ (hA (g 0)) (hA 0) (hm 0).2 (hm 0).1).2 hle) (not_le.2 h0)

/-! ### APU and ARU are different classes -/

/-- **An additive random utility that is not APU** (Strzalecki, p. 42): the distribution of
Example 3.13 with a train and two buses. -/
theorem claim_3_8_aru_not_apu : ∃ ρ : SCF (Fin 3), HasARU ρ ∧ ¬ HasAPU ρ := by
  obtain ⟨ρ, -, h1, -, h2⟩ := example_3_13
  exact ⟨ρ, h2, claim_3_8_bus_shares h1⟩

/-- Choice probabilities on four alternatives, multiplied by `600`; alternatives `1`, `2`, `3` are
treated symmetrically. -/
def fourWeight (A : Finset (Fin 4)) (x : Fin 4) : ℕ :=
  if x ∈ A then
    if x = 0 then [0, 600, 360, 300, 204].getD A.card 0
    else if 0 ∈ A then [0, 0, 240, 150, 132].getD A.card 0
    else [0, 600, 300, 200].getD A.card 0
  else 0

/-- The multipliers of `fourWeight` for the utility `(10, 0, 0, 0)`. -/
def fourMultiplier (A : Finset (Fin 4)) : ℕ :=
  if 0 ∈ A then [0, 90, 12, 5, 0].getD A.card 0 else [0, 100, 15, 7].getD A.card 0

/-- The stochastic choice function on four alternatives with probabilities `fourWeight / 600`. -/
noncomputable def fourExample : SCF (Fin 4) where
  P A x := (fourWeight A x : ℝ) / 600
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [fourWeight, hx]
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 4), A.Nonempty → ∑ x ∈ A, fourWeight A x = 600 := by decide +kernel
    rw [← Finset.sum_div, ← Nat.cast_sum, h A hA]
    norm_num

/-- **An additive perturbed utility model that is not ARU** (Strzalecki, p. 42). Its cost is steep.
With `ρ(0, {0, 1}) = 0.6`, `ρ(0, {0, 1, 2}) = ρ(0, {0, 1, 3}) = 0.5` and `ρ(0, X) = 0.34` it
violates Supermodularity. -/
theorem claim_3_8_apu_not_aru : HasSteepAPU fourExample ∧ ¬ HasARU fourExample := by
  have hpos : Positivity fourExample := by
    have h : ∀ A : Finset (Fin 4), ∀ x ∈ A, 0 < fourWeight A x := by decide +kernel
    exact fun A x hx => div_pos (Nat.cast_pos.2 (h A x hx)) (by norm_num)
  constructor
  · refine (claim_3_8_additive _).2 ⟨hpos, fun x => ((if x = 0 then 10 else 0 : ℕ) : ℝ),
      fun A => (fourMultiplier A : ℝ), fun A B x y hx hy => ?_⟩
    have h : ∀ A B : Finset (Fin 4), ∀ x ∈ A, ∀ y ∈ B, (fourWeight B y ≤ fourWeight A x ↔
        (if y = 0 then 10 else 0) + fourMultiplier B ≤
          (if x = 0 then 10 else 0) + fourMultiplier A) := by decide +kernel
    change (fourWeight B y : ℝ) / 600 ≤ (fourWeight A x : ℝ) / 600 ↔ _
    rw [div_le_div_iff_of_pos_right (by norm_num), Nat.cast_le, h A B x hx y hy, ← Nat.cast_add,
      ← Nat.cast_add, Nat.cast_le]
  · intro h
    have h1 := claim_2_3_supermodularity h.hasRU {0, 1, 2} {0, 1, 3} 0 (by decide)
    have h2 : ∀ A : Finset (Fin 4), fourExample.P A 0 = (fourWeight A 0 : ℝ) / 600 := fun _ => rfl
    rw [h2, h2, h2, h2, show fourWeight {0, 1, 2} 0 = 300 by decide,
      show fourWeight {0, 1, 3} 0 = 300 by decide,
      show fourWeight ({0, 1, 2} ∪ {0, 1, 3}) 0 = 204 by decide,
      show fourWeight ({0, 1, 2} ∩ {0, 1, 3}) 0 = 360 by decide] at h1
    norm_num at h1

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Single-crossing random utility: definition, necessity and uniqueness

Strzalecki, *Stochastic Choice Theory*, Section 3.9 (p. 43): single-crossing random utility (SCRU),
Axiom 3.40 (Centrality), and the "only if" and uniqueness parts of Theorem 3.41.

* `X` is finite and linearly ordered. A strict preference is stored as its rank function, so
  `x ≽ y` is `o y ≤ o x`.
* `scruRep_iff_chain`: that the preferences in the support can be listed in a single-crossing order
  means that any two of them are comparable in the order `Shifts`.
* The uniqueness is among SCRU representations. The same `ρ` can have other random utility
  representations: `claim_3_9_other_representation` shows this with Example 2.14.
-/

namespace Strzalecki.PerturbedUtility

open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility IsPreferenceDistribution)

universe u

variable {X : Type u} [Fintype X] [LinearOrder X]

/-! ### Definitions -/

/-- The preferences `P 0, P 1, …` are in **single-crossing order** (Strzalecki, p. 43): for all
`x > y`, if `x ≽_n y` then `x ≽_{n+1} y`. -/
def SingleCrossing {m : ℕ} (P : Fin m → StrictUtility X) : Prop :=
  ∀ (n : ℕ) (h : n + 1 < m) (x y : X), y < x →
    P ⟨n, Nat.lt_of_succ_lt h⟩ y ≤ P ⟨n, Nat.lt_of_succ_lt h⟩ x → P ⟨n + 1, h⟩ y ≤ P ⟨n + 1, h⟩ x

/-- **Single-crossing random utility, SCRU** (Strzalecki, p. 43): a distribution `μ` over strict
preferences represents `ρ`, and with probability one the preference belongs to a finite list of
preferences in single-crossing order. -/
structure SCRURep (μ : StrictUtility X → ℝ) (ρ : SCF X) : Prop where
  rep : PreferenceRep μ ρ
  crossing : ∃ (m : ℕ) (P : Fin m → StrictUtility X), SingleCrossing P ∧
    ∀ o, μ o ≠ 0 → ∃ n, P n = o

/-- **Axiom 3.40, Centrality** (Strzalecki, p. 43): if `x > y > z` and `ρ(y, {x, y, z}) > 0`, then
`ρ(x, {x, y, z}) = ρ(x, {x, y})` and `ρ(z, {x, y, z}) = ρ(z, {y, z})`. -/
def Centrality (ρ : SCF X) : Prop := ∀ x y z : X, y < x → z < y → 0 < ρ.P {x, y, z} y →
  ρ.P {x, y, z} x = ρ.P {x, y} x ∧ ρ.P {x, y, z} z = ρ.P {y, z} z

/-! ### The order on preferences -/

/-- `τ` likes higher alternatives more than `o`: whenever `x > y` and `o` prefers `x` to `y`, so
does `τ`. -/
def Shifts (o τ : StrictUtility X) : Prop := ∀ x y : X, y < x → o y < o x → τ y < τ x

/-- The number of pairs that `o` ranks as the order of `X` does. -/
def agreement (o : StrictUtility X) : ℕ :=
  (Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ o p.2 < o p.1).card

theorem Shifts.agreement_le {o τ : StrictUtility X} (h : Shifts o τ) :
    agreement o ≤ agreement τ := Finset.card_le_card fun p hp => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, h _ _ hp.1 hp.2⟩

omit [LinearOrder X] in
theorem not_rank_lt_iff {o : StrictUtility X} {x y : X} (h : x ≠ y) :
    ¬ o y < o x ↔ o x < o y :=
  ⟨fun h1 => lt_of_le_of_ne (not_lt.1 h1) fun he => h (o.injective he), fun h1 => h1.asymm⟩

/-- Two preferences that agree on all pairs `x > y` are equal. -/
theorem eq_of_agree {o τ : StrictUtility X} (h : ∀ x y : X, y < x → (o y < o x ↔ τ y < τ x)) :
    o = τ := by
  refine CE.StochasticChoice.strictUtility_ext_of_lt fun x y => ?_
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact h y x h1
  · subst h1
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · rw [← not_rank_lt_iff h1.ne', ← not_rank_lt_iff h1.ne', h x y h1]

theorem Shifts.eq_of_agreement {o τ : StrictUtility X} (h : Shifts o τ)
    (he : agreement τ ≤ agreement o) : o = τ := by
  have hsub : (Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ o p.2 < o p.1) ⊆
      Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ τ p.2 < τ p.1 := fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, h _ _ hp.1 hp.2⟩
  have h1 := Finset.eq_of_subset_of_card_le hsub he
  refine eq_of_agree fun x y hxy => ⟨h x y hxy, fun hτ => ?_⟩
  have h2 : (x, y) ∈ Finset.univ.filter fun p : X × X => p.2 < p.1 ∧ τ p.2 < τ p.1 := by
    simp [hxy, hτ]
  rw [← h1] at h2
  exact (Finset.mem_filter.1 h2).2.2

theorem shifts_refl (o : StrictUtility X) : Shifts o o := fun _ _ _ h => h

/-- For comparable preferences the order can be read off from the number of agreements. -/
theorem shifts_of_agreement_le {o τ : StrictUtility X} (h : Shifts o τ ∨ Shifts τ o)
    (hle : agreement o ≤ agreement τ) : Shifts o τ := by
  rcases h with h | h
  · exact h
  · rw [h.eq_of_agreement hle]
    exact shifts_refl _

/-- In a single-crossing list all later preferences are higher in the order `Shifts`. -/
theorem SingleCrossing.shifts {m : ℕ} {P : Fin m → StrictUtility X} (h : SingleCrossing P) :
    ∀ i j : Fin m, i ≤ j → Shifts (P i) (P j) := by
  have key : ∀ (d i : ℕ) (hi : i + d < m), Shifts (P ⟨i, by omega⟩) (P ⟨i + d, hi⟩) := by
    intro d
    induction d with
    | zero => exact fun i hi => shifts_refl _
    | succ d ih =>
      intro i hi x y hxy ho
      have h1 := ih i (by omega) x y hxy ho
      exact lt_of_le_of_ne (h (i + d) hi x y hxy h1.le) fun he =>
        hxy.ne ((P _).injective he)
  intro i j hij
  have h1 := key (j - i) i (by omega)
  have h2 : (⟨(i : ℕ) + (j - i), by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rwa [h2] at h1

/-- **The support is a chain.** A representation is single-crossing iff any two preferences with
positive probability are comparable. -/
theorem scruRep_iff_chain {μ : StrictUtility X → ℝ} {ρ : SCF X} :
    SCRURep μ ρ ↔ PreferenceRep μ ρ ∧
      ∀ o τ, μ o ≠ 0 → μ τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
  classical
  constructor
  · rintro ⟨h, m, P, hP, hs⟩
    refine ⟨h, fun o τ ho hτ => ?_⟩
    obtain ⟨i, rfl⟩ := hs o ho
    obtain ⟨j, rfl⟩ := hs τ hτ
    exact (le_total i j).imp (hP.shifts i j) (hP.shifts j i)
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    let S : Finset (StrictUtility X) := Finset.univ.filter fun o => μ o ≠ 0
    have hS : ∀ {o}, o ∈ S ↔ μ o ≠ 0 := by simp [S]
    let T : Finset ℕ := S.image agreement
    let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    have hex : ∀ n, ∃ o ∈ S, agreement o = e n := fun n =>
      Finset.mem_image.1 (T.orderEmbOfFin_mem rfl n)
    choose P hPS hPe using hex
    refine ⟨T.card, P, fun n hn x y hxy ho => ?_, fun o ho => ?_⟩
    · have hlt : e ⟨n, Nat.lt_of_succ_lt hn⟩ < e ⟨n + 1, hn⟩ :=
        e.lt_iff_lt.2 (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))
      have h1 := shifts_of_agreement_le (hc _ _ (hS.1 (hPS ⟨n, Nat.lt_of_succ_lt hn⟩))
        (hS.1 (hPS ⟨n + 1, hn⟩))) (by rw [hPe, hPe]; exact hlt.le)
      exact (h1 x y hxy (lt_of_le_of_ne ho fun he => hxy.ne (Equiv.injective _ he))).le
    · have h1 : agreement o ∈ T := Finset.mem_image_of_mem _ (hS.2 ho)
      have h2 : agreement o ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact h1
      obtain ⟨n, hn⟩ := h2
      refine ⟨n, ?_⟩
      have h3 : agreement (P n) = agreement o := (hPe n).trans hn
      exact (shifts_of_agreement_le (hc _ _ (hS.1 (hPS n)) ho) h3.le).eq_of_agreement h3.ge

/-! ### Necessity -/

/-- Two events have the same probability if they agree on the support. -/
theorem sum_filter_congr_support (μ : StrictUtility X → ℝ) (p q : StrictUtility X → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ o, μ o ≠ 0 → (p o ↔ q o)) :
    ∑ o with p o, μ o = ∑ o with q o, μ o := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : μ o = 0
  · simp [ho]
  · exact if_congr (h o ho) rfl rfl

theorem best_pair {o : StrictUtility X} {x y : X} :
    (∀ w ∈ ({x, y} : Finset X), o w ≤ o x) ↔ o y ≤ o x := by simp

theorem best_pair_right {o : StrictUtility X} {x y : X} :
    (∀ w ∈ ({x, y} : Finset X), o w ≤ o y) ↔ o x ≤ o y := by simp

theorem best_triple {o : StrictUtility X} {x y z a : X} :
    (∀ w ∈ ({x, y, z} : Finset X), o w ≤ o a) ↔ o x ≤ o a ∧ o y ≤ o a ∧ o z ≤ o a := by simp

/-- **SCRU implies Regularity** (as every random utility model). -/
theorem SCRURep.regularity {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ) :
    Regularity ρ := CE.StochasticChoice.observation_7_1 ⟨μ, h.rep⟩

/-- **SCRU implies Centrality**, the "only if" part of Theorem 3.41. -/
theorem SCRURep.centrality {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ) :
    Centrality ρ := by
  obtain ⟨hr, hc⟩ := scruRep_iff_chain.1 h
  intro x y z hyx hzy hpos
  have h1 : ∑ o : StrictUtility X with ∀ w ∈ ({x, y, z} : Finset X), o w ≤ o y, μ o ≠ 0 := by
    rw [← hr.2 _ trivial y (by simp)]
    exact hpos.ne'
  obtain ⟨σ, hσ, hσ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [Finset.mem_filter, best_triple] at hσ
  have s1 : σ x < σ y := lt_of_le_of_ne hσ.2.1 fun he => hyx.ne' (σ.injective he)
  have s2 : σ z < σ y := lt_of_le_of_ne hσ.2.2.2 fun he => hzy.ne (σ.injective he)
  have key : ∀ o, μ o ≠ 0 → (o y ≤ o x → o z ≤ o y) ∧ (o y ≤ o z → o x ≤ o y) := by
    intro o ho
    rcases hc o σ ho hσ0 with hs | hs
    · have h2 : ¬ o y < o x := fun h2 => absurd (hs x y hyx h2) (not_lt.2 s1.le)
      exact ⟨fun hle => absurd (o.injective (le_antisymm hle (not_lt.1 h2))) hyx.ne,
        fun _ => not_lt.1 h2⟩
    · have h2 := hs y z hzy s2
      exact ⟨fun _ => h2.le, fun hle => absurd h2 (not_lt.2 hle)⟩
  constructor
  · rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair]
    exact ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, ((key o ho).1 h).trans h⟩⟩
  · rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair_right]
    exact ⟨fun h => h.2.1, fun h => ⟨((key o ho).2 h).trans h, h, le_rfl⟩⟩

/-! ### Uniqueness -/

/-- In a single-crossing model, if a preference of the support ranks `x > y` in this order but not
`x' > y'`, then `ρ(x', y') < ρ(x, y)`. -/
theorem SCRURep.pair_lt {μ : StrictUtility X → ℝ} {ρ : SCF X} (h : SCRURep μ ρ)
    {o : StrictUtility X} (ho : μ o ≠ 0) {x y x' y' : X} (hxy : y < x) (hxy' : y' < x')
    (h1 : o y < o x) (h2 : ¬ o y' < o x') : ρ.P {x', y'} x' < ρ.P {x, y} x := by
  obtain ⟨hr, hc⟩ := scruRep_iff_chain.1 h
  rw [← claim_2_4_pairs hr hxy.ne', ← claim_2_4_pairs hr hxy'.ne', Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_lt_sum (fun σ _ => ?_) ⟨o, Finset.mem_univ _, ?_⟩
  · by_cases h3 : σ y' < σ x'
    · rw [ite_eq_left h3]
      by_cases hσ : μ σ = 0
      · simp [hσ]
      · have h4 : σ y < σ x := by
          rcases hc o σ ho hσ with hs | hs
          · exact hs x y hxy h1
          · exact absurd (hs x' y' hxy' h3) h2
        rw [ite_eq_left h4]
    · rw [ite_eq_right h3]
      split_ifs
      · exact hr.1.1 σ
      · exact le_rfl
  · rw [ite_eq_right h2, ite_eq_left h1]
    exact lt_of_le_of_ne (hr.1.1 o) (Ne.symm ho)

/-- **Theorem 3.41, uniqueness** (Apesteguia, Ballester and Lu; Strzalecki, p. 43): two
single-crossing random utility representations of the same `ρ` are equal. -/
theorem theorem_3_41_unique {μ₁ μ₂ : StrictUtility X → ℝ} {ρ : SCF X} (h₁ : SCRURep μ₁ ρ)
    (h₂ : SCRURep μ₂ ρ) : μ₁ = μ₂ := by
  classical
  obtain ⟨r1, c1⟩ := scruRep_iff_chain.1 h₁
  obtain ⟨r2, c2⟩ := scruRep_iff_chain.1 h₂
  have not_shifts : ∀ {o τ : StrictUtility X}, ¬ Shifts o τ →
      ∃ x y : X, y < x ∧ o y < o x ∧ ¬ τ y < τ x := by
    intro o τ h
    simp only [Shifts, not_forall] at h
    obtain ⟨x, y, h1, h2, h3⟩ := h
    exact ⟨x, y, h1, h2, h3⟩
  have cross : ∀ o τ, μ₁ o ≠ 0 → μ₂ τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
    intro o τ ho hτ
    by_contra hn
    obtain ⟨hn1, hn2⟩ := not_or.1 hn
    obtain ⟨x, y, a1, a2, a3⟩ := not_shifts hn1
    obtain ⟨x', y', b1, b2, b3⟩ := not_shifts hn2
    exact lt_asymm (h₁.pair_lt ho a1 b1 a2 b3) (h₂.pair_lt hτ b1 a1 b2 a3)
  let ν : StrictUtility X → ℝ := fun o => μ₁ o - μ₂ o
  have hν : ∀ o, ν o ≠ 0 → μ₁ o ≠ 0 ∨ μ₂ o ≠ 0 := by
    intro o h
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h (by simp only [ν]; rw [not_not.1 h1, not_not.1 h2, sub_zero])
  have chain : ∀ o τ, ν o ≠ 0 → ν τ ≠ 0 → Shifts o τ ∨ Shifts τ o := by
    intro o τ ho hτ
    rcases hν o ho with h1 | h1 <;> rcases hν τ hτ with h2 | h2
    · exact c1 o τ h1 h2
    · exact cross o τ h1 h2
    · exact (cross τ o h2 h1).symm
    · exact c2 o τ h1 h2
  have tot : ∑ o, ν o = 0 := by
    rw [Finset.sum_sub_distrib, r1.1.2, r2.1.2, sub_self]
  have pairs : ∀ x y : X, y < x → ∑ o with o y < o x, ν o = 0 := by
    intro x y hxy
    rw [Finset.sum_sub_distrib, claim_2_4_pairs r1 hxy.ne', claim_2_4_pairs r2 hxy.ne', sub_self]
  by_contra hne
  obtain ⟨o₀, ho₀⟩ : ∃ o, ν o ≠ 0 := by
    by_contra hn
    exact hne (funext fun o => sub_eq_zero.1 (not_not.1 fun h => hn ⟨o, h⟩))
  let S : Finset (StrictUtility X) := Finset.univ.filter fun o => ν o ≠ 0
  have hS : ∀ {o}, o ∈ S ↔ ν o ≠ 0 := by simp [S]
  obtain ⟨o, ho, hmin⟩ := S.exists_min_image agreement ⟨o₀, hS.2 ho₀⟩
  have ho' := hS.1 ho
  by_cases hE : (S.erase o).Nonempty
  · obtain ⟨σ, hσ, hmin'⟩ := (S.erase o).exists_min_image agreement hE
    obtain ⟨hσo, hσS⟩ := Finset.mem_erase.1 hσ
    have h1 : ¬ Shifts σ o := fun h => hσo (h.eq_of_agreement (hmin σ hσS))
    obtain ⟨x, y, a1, a2, a3⟩ := not_shifts h1
    have h2 := pairs x y a1
    have h3 : ∑ τ with τ y < τ x, ν τ = ∑ τ, ν τ - ν o := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ o), Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ (fun τ => if τ y < τ x then ν τ else 0)
          (Finset.mem_univ o), ite_eq_right a3, zero_add]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      by_cases h0 : ν τ = 0
      · simp [h0]
      · have h4 := shifts_of_agreement_le (chain σ τ (hS.1 hσS) h0)
          (hmin' τ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hτ).1, hS.2 h0⟩))
        exact ite_eq_left (h4 x y a1 a2)
    rw [h2, tot] at h3
    exact ho' (by linarith)
  · have h1 : ∑ τ, ν τ = ν o := Finset.sum_eq_single_of_mem o (Finset.mem_univ o) fun τ _ hτ => by
      by_contra h0
      exact hE ⟨τ, Finset.mem_erase.2 ⟨hτ, hS.2 h0⟩⟩
    exact ho' (h1.symm.trans tot)

/-! ### Example 2.14 again -/

/-- **The uniqueness is among SCRU representations only.** With the natural order on four
alternatives the first distribution of Example 2.14 is a SCRU representation of `ρ`; the second one
is another random utility representation of the same `ρ`, and it is not single-crossing. -/
theorem claim_3_9_other_representation : ∃ ρ : SCF (Fin 4), SCRURep fishburnLaw₁ ρ ∧
    PreferenceRep fishburnLaw₂ ρ ∧ fishburnLaw₁ ≠ fishburnLaw₂ ∧ ¬ SCRURep fishburnLaw₂ ρ := by
  obtain ⟨⟨ρ, h1, h2⟩, -, hne, -⟩ := example_2_14
  have h3 : SCRURep fishburnLaw₁ ρ := by
    refine ⟨h1, 2, ![fishburnOrder 1, fishburnOrder 0], ?_, fun o ho => ?_⟩
    · intro n hn
      obtain rfl : n = 0 := by omega
      change ∀ x y : Fin 4, y < x → fishburnOrder 1 y ≤ fishburnOrder 1 x →
        fishburnOrder 0 y ≤ fishburnOrder 0 x
      decide
    · have ho1 : ∑ i : Fin 2, (if (![fishburnOrder 0, fishburnOrder 1] :
          Fin 2 → StrictUtility (Fin 4)) i = o then (1 / 2 : ℝ) else 0) ≠ 0 := ho
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho1
      have hi' : (![fishburnOrder 0, fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = o := by
        by_contra hc
        exact hi (ite_eq_right hc)
      rw [← hi']
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  exact ⟨ρ, h3, h2, hne, fun h => hne (theorem_3_41_unique h3 h)⟩

end Strzalecki.PerturbedUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regularity and Centrality characterize single-crossing random utility

Strzalecki, *Stochastic Choice Theory*, Theorem 3.41 and the last paragraph of Section 3.9 (p. 43).

The proof of sufficiency is our own. Draw `t` uniformly from `[0, 1)` and let `R_t` be the relation
that ranks `y` above `x > y` iff `t < ρ(y, {x, y})`. The main step is `central_cumulative`: if
`ρ(x, B) > 0` and `y ∈ B`, `y > x`, then the cumulative probability `∑_{z ≤ x} ρ(z, B)` is at most
`ρ(x, {x, y})`. With the mirror image of this inequality, the `t`-quantile of `ρ(·, B)` is the best
element of `B` for `R_t`. So `R_t` has a best element on every menu, it is a strict preference, and
the distribution of `R_t` represents `ρ`. The preferences `R_t` are in single-crossing order.
-/

namespace Strzalecki.PerturbedUtility

open MeasureTheory Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility IsPreferenceDistribution)

universe u

variable {X : Type u}

/-! ### The cumulative probabilities -/

/-- **The main inequality**, for a strict linear order `r` on a finite set: the probability in `B`
of all alternatives up to `x` is at most `ρ(x, {x, y})`, if `x` has positive probability and `y ∈ B`
is after `x`. It is stated for a relation, to be used for the order of `X` and for its reverse. -/
theorem central_cumulative [Finite X] [DecidableEq X] {ρ : SCF X} (hreg : Regularity ρ)
    (r : X → X → Prop) [DecidableRel r] [IsStrictTotalOrder X r]
    (hc : ∀ a b c, r a b → r b c → 0 < ρ.P {a, b, c} b →
      ρ.P {a, b, c} a = ρ.P {a, b} a ∧ ρ.P {a, b, c} c = ρ.P {b, c} c)
    {B : Finset X} (x : X) : x ∈ B → 0 < ρ.P B x → ∀ y ∈ B, r x y →
      ∑ z ∈ B with r z x ∨ z = x, ρ.P B z ≤ ρ.P {x, y} x := by
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have hwf' : WellFounded (Function.swap r) := by
    have h1 : IsTrans X (Function.swap r) := ⟨fun _ _ _ h1 h2 => _root_.trans (r := r) h2 h1⟩
    have h2 : Std.Irrefl (Function.swap r) := ⟨fun a h => _root_.irrefl (r := r) a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction x using hwf.induction with
  | _ x ih =>
    intro hx hpos y hy hxy
    have hne : x ≠ y := fun he => _root_.irrefl (r := r) y (he ▸ hxy)
    have hpair : ({x, y} : Finset X) ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · exact Finset.mem_singleton.1 hz ▸ hy
    by_cases hW : ∃ w, w ∈ B ∧ 0 < ρ.P B w ∧ r w x
    · obtain ⟨w, ⟨hw, hw0, hwx⟩, hmax⟩ := hwf'.has_min {w | w ∈ B ∧ 0 < ρ.P B w ∧ r w x} hW
      have hwy : r w y := _root_.trans hwx hxy
      have hwx' : w ≠ x := fun he => _root_.irrefl (r := r) x (he ▸ hwx)
      have hwy' : w ≠ y := fun he => _root_.irrefl (r := r) y (he ▸ hwy)
      -- the step from `w` to `x`
      have h2 : ∑ z ∈ B with r z x ∨ z = x, ρ.P B z =
          ∑ z ∈ B with r z w ∨ z = w, ρ.P B z + ρ.P B x := by
        have h3 : ρ.P B x = ∑ z ∈ B, if z = x then ρ.P B z else 0 := by
          rw [Finset.sum_ite_eq' B x, ite_eq_left hx]
        rw [Finset.sum_filter, Finset.sum_filter]
        conv_rhs => rw [h3]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        by_cases hzx : z = x
        · subst hzx
          have h4 : ¬ (r z w ∨ z = w) := fun h => h.elim
            (fun h => _root_.asymm (r := r) h hwx) fun h => hwx' h.symm
          rw [ite_eq_left (Or.inr rfl), ite_eq_right h4, ite_eq_left rfl, zero_add]
        · rw [ite_eq_right hzx, add_zero]
          by_cases hzr : r z x
          · rw [ite_eq_left (Or.inl hzr)]
            by_cases hz0 : 0 < ρ.P B z
            · have h4 : ¬ r w z := hmax z ⟨hz, hz0, hzr⟩
              have h5 : r z w ∨ z = w := by
                by_contra hn
                obtain ⟨n1, n2⟩ := not_or.1 hn
                exact n2 (Std.Trichotomous.trichotomous (r := r) z w n1 h4)
              rw [ite_eq_left h5]
            · have h4 : ρ.P B z = 0 := le_antisymm (not_lt.1 hz0) (ρ.nonneg B z)
              rw [h4, ite_self]
          · have h4 : ¬ (r z w ∨ z = w) := fun h => h.elim
              (fun h => hzr (_root_.trans h hwx)) fun h => hzr (h ▸ hwx)
            rw [ite_eq_right h4, ite_eq_right (not_or.2 ⟨hzr, hzx⟩)]
      have htri : ({w, x, y} : Finset X) ⊆ B := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hw
        · exact hpair hz
      have h3 := hreg _ _ htri x (by simp)
      have h4 := hc w x y hwx hxy (hpos.trans_le h3)
      have h5 := ρ.sum_eq_one {w, x, y} ⟨w, by simp⟩
      rw [Finset.sum_insert (by simp [hwx', hwy']), Finset.sum_pair hne, h4.1, h4.2] at h5
      have h6 := ρ.pair_add hne
      have h7 : ∑ z ∈ B with r z w ∨ z = w, ρ.P B z ≤ ρ.P {w, x} w := ih w hwx hw hw0 x hx hwx
      rw [h2]
      linarith
    · have h1 : ∑ z ∈ B with r z x ∨ z = x, ρ.P B z = ρ.P B x := by
        refine Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx, .inr rfl⟩) fun z hz hzx => ?_
        obtain ⟨hzB, hz1⟩ := Finset.mem_filter.1 hz
        by_contra h0
        exact hW ⟨z, hzB, lt_of_le_of_ne (ρ.nonneg B z) (Ne.symm h0), hz1.resolve_right hzx⟩
      rw [h1]
      exact hreg _ _ hpair x (Finset.mem_insert_self _ _)

variable [LinearOrder X]

/-- `P(z < x)` for the choice from `B`. -/
def cumBelow (ρ : SCF X) (B : Finset X) (x : X) : ℝ := ∑ z ∈ B with z < x, ρ.P B z

theorem cumBelow_nonneg (ρ : SCF X) (B : Finset X) (x : X) : 0 ≤ cumBelow ρ B x :=
  Finset.sum_nonneg fun z _ => ρ.nonneg B z

theorem sum_le_eq (ρ : SCF X) {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ z ∈ B with z < x ∨ z = x, ρ.P B z = cumBelow ρ B x + ρ.P B x := by
  classical
  have h1 : (B.filter fun z => z < x ∨ z = x) = insert x (B.filter fun z => z < x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl h2
    · rintro (h | h)
      · exact ⟨h ▸ hx, .inr h⟩
      · exact ⟨h.1, .inl h.2⟩
  rw [h1, Finset.sum_insert (by simp), cumBelow, add_comm]

theorem sum_ge_eq (ρ : SCF X) {B : Finset X} {x : X} (hx : x ∈ B) :
    ∑ z ∈ B with x < z ∨ z = x, ρ.P B z = 1 - cumBelow ρ B x := by
  have h1 := Finset.sum_filter_add_sum_filter_not B (fun z => z < x) (ρ.P B)
  rw [ρ.sum_eq_one B ⟨x, hx⟩] at h1
  have h2 : (B.filter fun z => x < z ∨ z = x) = B.filter fun z => ¬ z < x := by
    refine Finset.filter_congr fun z _ => ?_
    rw [not_lt, le_iff_lt_or_eq]
    exact or_congr_right eq_comm
  rw [h2, cumBelow]
  linarith

/-- `P(z ≤ x)` is at most `ρ(x, {x, y})` for `y > x`. -/
theorem cum_le_pair [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x y : X} (hx : x ∈ B) (hy : y ∈ B) (hpos : 0 < ρ.P B x) (hxy : x < y) :
    cumBelow ρ B x + ρ.P B x ≤ ρ.P {x, y} x := by
  have h := central_cumulative hreg (fun a b : X => a < b) (fun a b c hab hbc h0 => by
    have e : ({c, b, a} : Finset X) = {a, b, c} := by ext z; simp; tauto
    have h1 := hc c b a hbc hab (by rwa [e])
    rw [e, Finset.pair_comm c b, Finset.pair_comm b a] at h1
    exact h1.symm) x hx hpos y hy hxy
  rw [← sum_le_eq ρ hx]
  convert h

/-- `P(z ≥ x)` is at most `ρ(x, {x, y})` for `y < x`. -/
theorem pair_le_cum [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x y : X} (hx : x ∈ B) (hy : y ∈ B) (hpos : 0 < ρ.P B x) (hxy : y < x) :
    1 - cumBelow ρ B x ≤ ρ.P {x, y} x := by
  have h := central_cumulative hreg (fun a b : X => b < a) (fun a b c hab hbc h0 =>
    hc a b c hab hbc h0) x hx hpos y hy hxy
  rw [← sum_ge_eq ρ hx]
  convert h

/-! ### The random preference -/

/-- The relation `R_t`: for `x < y`, `x` is better than `y` iff `t < ρ(x, {x, y})`. -/
def Wins (ρ : SCF X) (t : ℝ) (x y : X) : Prop :=
  (x < y ∧ t < ρ.P {x, y} x) ∨ (y < x ∧ ρ.P {y, x} y ≤ t)

theorem Wins.ne {ρ : SCF X} {t : ℝ} {x y : X} (h : Wins ρ t x y) : x ≠ y := by
  rcases h with h | h
  · exact h.1.ne
  · exact h.1.ne'

theorem Wins.asymm {ρ : SCF X} {t : ℝ} {x y : X} (h : Wins ρ t x y) : ¬ Wins ρ t y x := by
  rintro (h' | h') <;> rcases h with h | h
  · exact lt_asymm h.1 h'.1
  · exact absurd h'.2 (not_lt.2 h.2)
  · exact absurd h.2 (not_lt.2 h'.2)
  · exact lt_asymm h.1 h'.1

theorem wins_total (ρ : SCF X) (t : ℝ) {x y : X} (h : x ≠ y) : Wins ρ t x y ∨ Wins ρ t y x := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rcases lt_or_ge t (ρ.P {x, y} x) with h2 | h2
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1, h2⟩)
  · rcases lt_or_ge t (ρ.P {y, x} y) with h2 | h2
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inl (.inr ⟨h1, h2⟩)

/-- The `t`-quantile of `ρ(·, B)` exists. -/
theorem exists_quantile (ρ : SCF X) {B : Finset X} (hB : B.Nonempty) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) : ∃ x ∈ B, cumBelow ρ B x ≤ t ∧ t < cumBelow ρ B x + ρ.P B x := by
  let S : Finset X := B.filter fun x => t < cumBelow ρ B x + ρ.P B x
  have hS : S.Nonempty := by
    refine ⟨B.max' hB, Finset.mem_filter.2 ⟨B.max'_mem hB, ?_⟩⟩
    rw [← sum_le_eq ρ (B.max'_mem hB), Finset.filter_true_of_mem fun z hz =>
      (B.le_max' z hz).lt_or_eq, ρ.sum_eq_one B hB]
    exact h1
  let x := S.min' hS
  obtain ⟨hxB, hx⟩ := Finset.mem_filter.1 (S.min'_mem hS)
  refine ⟨x, hxB, ?_, hx⟩
  by_cases hL : (B.filter fun z => z < x).Nonempty
  · let w := (B.filter fun z => z < x).max' hL
    obtain ⟨hwB, hwx⟩ := Finset.mem_filter.1 ((B.filter fun z => z < x).max'_mem hL)
    have h2 : ¬ t < cumBelow ρ B w + ρ.P B w := fun h =>
      absurd (S.min'_le w (Finset.mem_filter.2 ⟨hwB, h⟩)) (not_le.2 hwx)
    rw [← sum_le_eq ρ hwB] at h2
    have h3 : (B.filter fun z => z < x) = B.filter fun z => z < w ∨ z = w := by
      refine Finset.filter_congr fun z hz => ⟨fun h => ?_, fun h => ?_⟩
      · exact ((B.filter fun z => z < x).le_max' z (Finset.mem_filter.2 ⟨hz, h⟩)).lt_or_eq
      · rcases h with h | h
        · exact h.trans hwx
        · exact h ▸ hwx
    rw [cumBelow, h3]
    exact not_lt.1 h2
  · rw [cumBelow, Finset.not_nonempty_iff_eq_empty.1 hL, Finset.sum_empty]
    exact h0

/-- **The quantile is the best alternative for `R_t`.** -/
theorem quantile_wins [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {B : Finset X} {x : X} (hx : x ∈ B) {t : ℝ} (h1 : cumBelow ρ B x ≤ t)
    (h2 : t < cumBelow ρ B x + ρ.P B x) {y : X}
    (hy : y ∈ B) (hne : y ≠ x) : Wins ρ t x y := by
  have hpos : 0 < ρ.P B x := by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · refine .inr ⟨h, ?_⟩
    have h3 := pair_le_cum hreg hc hx hy hpos h
    have h4 := ρ.pair_add hne
    rw [Finset.pair_comm x y] at h3
    linarith
  · exact .inl ⟨h, h2.trans_le (cum_le_pair hreg hc hx hy hpos h)⟩

/-- `R_t` is a strict total order for `0 ≤ t < 1`. -/
theorem isStrictTotalOrder_wins [Finite X] {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : IsStrictTotalOrder X (Wins ρ t) where
  irrefl x h := h.ne rfl
  trichotomous x y hxy hyx := by
    by_contra hne
    exact (wins_total ρ t hne).elim hxy hyx
  trans x y z hxy hyz := by
    obtain ⟨a, ha, h2, h3⟩ := exists_quantile ρ (B := {x, y, z}) ⟨x, by simp⟩ h0 h1
    have hw : ∀ b ∈ ({x, y, z} : Finset X), b ≠ a → Wins ρ t a b := fun b hb hne =>
      quantile_wins hreg hc ha h2 h3 hb hne
    have hxz : x ≠ z := fun he => hxy.asymm (he ▸ hyz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hw z (by simp) hxz.symm
    · exact absurd (hw x (by simp) hxy.ne) hxy.asymm
    · exact absurd (hw y (by simp) hyz.ne) hyz.asymm

variable [Fintype X]

/-- The relations `R_t` as strict preferences. -/
theorem exists_threshold_preference {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ) :
    ∃ o : ℝ → StrictUtility X, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x y, Wins ρ t x y ↔ o t y < o t x := by
  have h : ∀ t : ℝ, ∃ o : StrictUtility X, t ∈ Set.Ico (0 : ℝ) 1 →
      ∀ x y, Wins ρ t x y ↔ o y < o x := by
    intro t
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
    · have := isStrictTotalOrder_wins hreg hc ht.1 ht.2
      obtain ⟨o, ho, -⟩ := CE.StochasticChoice.claim_7_1_strict_preferences (Wins ρ t)
      exact ⟨o, fun _ => ho⟩
    · obtain ⟨o⟩ := CE.StochasticChoice.strictUtility_nonempty (X := X)
      exact ⟨o, fun h => absurd h ht⟩
  choose o ho using h
  exact ⟨o, ho⟩

omit [Fintype X] in
theorem measurableSet_wins (ρ : SCF X) (x y : X) : MeasurableSet {t : ℝ | Wins ρ t x y} := by
  have h : {t : ℝ | Wins ρ t x y} = (if x < y then Set.Iio (ρ.P {x, y} x) else ∅) ∪
      if y < x then Set.Ici (ρ.P {y, x} y) else ∅ := by
    ext t
    by_cases h1 : x < y <;> by_cases h2 : y < x <;> simp [Wins, h1, h2]
  rw [h]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs
  exacts [measurableSet_Iio, MeasurableSet.empty, measurableSet_Ici, MeasurableSet.empty]

/-- **Theorem 3.41, existence** (Strzalecki, p. 43): Regularity and Centrality give a
single-crossing random utility representation. -/
theorem theorem_3_41_exists {ρ : SCF X} (hreg : Regularity ρ) (hc : Centrality ρ) :
    ∃ μ, SCRURep μ ρ := by
  classical
  obtain ⟨o, ho⟩ := exists_threshold_preference hreg hc
  let E : StrictUtility X → Set ℝ := fun σ => {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ o t = σ}
  have hE : ∀ σ, E σ ⊆ Set.Ico (0 : ℝ) 1 := fun σ t ht => ht.1
  have hfin : ∀ σ, volume (E σ) ≠ ⊤ := fun σ =>
    ((measure_mono (hE σ)).trans_lt measure_Ico_lt_top).ne
  have hmeas : ∀ σ, MeasurableSet (E σ) := by
    intro σ
    have h1 : E σ = Set.Ico (0 : ℝ) 1 ∩ ⋂ x : X, ⋂ y : X,
        if σ y < σ x then {t | Wins ρ t x y} else {t | Wins ρ t x y}ᶜ := by
      ext t
      simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine and_congr_right fun ht => ⟨fun he x y => ?_, fun h => ?_⟩
      · split_ifs with hs
        · exact (ho t ht x y).2 (he ▸ hs)
        · exact fun hw => hs (he ▸ (ho t ht x y).1 hw)
      · refine CE.StochasticChoice.strictUtility_ext_of_lt fun y x => ?_
        rw [← ho t ht x y]
        have h2 := h x y
        split_ifs at h2 with hs
        · exact ⟨fun _ => hs, fun _ => h2⟩
        · exact ⟨fun hw => absurd hw h2, fun h => absurd h hs⟩
    rw [h1]
    refine measurableSet_Ico.inter (MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_)
    split_ifs
    · exact measurableSet_wins ρ x y
    · exact (measurableSet_wins ρ x y).compl
  have hsum : ∀ (q : StrictUtility X → Prop) [DecidablePred q],
      ∑ σ with q σ, volume.real (E σ) = volume.real {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ q (o t)} := by
    intro q _
    rw [← measureReal_biUnion_finset (fun σ _ τ _ hne => Set.disjoint_left.2 fun t h1 h2 =>
      hne (h1.2.symm.trans h2.2)) (fun σ _ => hmeas σ) fun σ _ => hfin σ]
    congr 1
    ext t
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, E,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨σ, h1, h2, h3⟩ => ⟨h2, h3 ▸ h1⟩, fun ⟨h1, h2⟩ => ⟨o t, h2, h1, rfl⟩⟩
  refine ⟨fun σ => volume.real (E σ), scruRep_iff_chain.2 ⟨⟨⟨fun σ => measureReal_nonneg, ?_⟩,
    fun B _ x hx => ?_⟩, fun σ τ hσ hτ => ?_⟩⟩
  · have h1 := hsum fun _ => True
    simp only [Finset.filter_true, and_true] at h1
    rw [h1]
    exact (Real.volume_real_Ico_of_le zero_le_one).trans (sub_zero 1)
  · rw [hsum fun σ => ∀ y ∈ B, σ y ≤ σ x]
    have h1 : {t | t ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ y ∈ B, o t y ≤ o t x} =
        Set.Ico (cumBelow ρ B x) (cumBelow ρ B x + ρ.P B x) := by
      ext t
      constructor
      · rintro ⟨ht, hb⟩
        obtain ⟨a, ha, h2, h3⟩ := exists_quantile ρ ⟨x, hx⟩ ht.1 ht.2
        by_cases hax : x = a
        · exact hax ▸ ⟨h2, h3⟩
        · have h4 := (ho t ht a x).1 (quantile_wins hreg hc ha h2 h3 hx hax)
          exact absurd (hb a ha) (not_le.2 h4)
      · rintro ⟨h2, h3⟩
        have h4 : cumBelow ρ B x + ρ.P B x ≤ 1 := by
          rw [← sum_le_eq ρ hx, ← ρ.sum_eq_one B ⟨x, hx⟩]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun z _ _ => ρ.nonneg B z
        have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨(cumBelow_nonneg ρ B x).trans h2, h3.trans_le h4⟩
        refine ⟨ht, fun y hy => ?_⟩
        by_cases hyx : y = x
        · rw [hyx]
        · exact ((ho t ht x y).1 (quantile_wins hreg hc hx h2 h3 hy hyx)).le
    rw [h1, Real.volume_real_Ico_of_le (by linarith [ρ.nonneg B x])]
    ring
  · have hne : ∀ {σ}, volume.real (E σ) ≠ 0 → ∃ t, t ∈ E σ := by
      intro σ h
      by_contra hn
      refine h ?_
      rw [Set.eq_empty_iff_forall_notMem.2 fun t ht => hn ⟨t, ht⟩, measureReal_empty]
    have key : ∀ {s t : ℝ}, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 → s ≤ t →
        Shifts (o s) (o t) := by
      intro s t hs ht hst x y hxy h
      refine (ho t ht x y).1 ?_
      rcases (ho s hs x y).2 h with h1 | h1
      · exact absurd h1.1 (lt_asymm hxy)
      · exact .inr ⟨h1.1, h1.2.trans hst⟩
    obtain ⟨s, hs, rfl⟩ := hne hσ
    obtain ⟨t, ht, rfl⟩ := hne hτ
    exact (le_total s t).imp (key hs ht) (key ht hs)

/-- **Theorem 3.41** (Apesteguia, Ballester and Lu; Strzalecki, p. 43). Let `X` be finite and
linearly ordered. A stochastic choice function `ρ` has a single-crossing random utility
representation iff it satisfies Regularity and Centrality. -/
theorem theorem_3_41 (ρ : SCF X) : (∃ μ, SCRURep μ ρ) ↔ Regularity ρ ∧ Centrality ρ :=
  ⟨fun ⟨_, h⟩ => ⟨h.regularity, h.centrality⟩, fun h => theorem_3_41_exists h.1 h.2⟩

/-- **Theorem 3.41 with uniqueness** (Strzalecki, p. 43): under Regularity and Centrality there is
exactly one single-crossing random utility representation. -/
theorem theorem_3_41_existsUnique (ρ : SCF X) :
    (∃! μ, SCRURep μ ρ) ↔ Regularity ρ ∧ Centrality ρ := by
  rw [← theorem_3_41]
  exact ⟨fun ⟨μ, h, _⟩ => ⟨μ, h⟩, fun ⟨μ, h⟩ => ⟨μ, h, fun _ h' => theorem_3_41_unique h' h⟩⟩

/-! ### Single-peaked preferences -/

/-- The preference `o` is **single-peaked**: there is a best alternative `p`, and closer to `p` on
the same side is better. -/
def SinglePeaked (o : StrictUtility X) : Prop := ∃ p : X,
  (∀ x y, x < y → y ≤ p → o x < o y) ∧ ∀ x y, p ≤ y → y < x → o x < o y

/-- **Strong Centrality** (Strzalecki, p. 43): Axiom 3.40 without the premise
`ρ(y, {x, y, z}) > 0`. -/
def StrongCentrality (ρ : SCF X) : Prop := ∀ x y z : X, y < x → z < y →
  ρ.P {x, y, z} x = ρ.P {x, y} x ∧ ρ.P {x, y, z} z = ρ.P {y, z} z

omit [Fintype X] in
theorem StrongCentrality.centrality {ρ : SCF X} (h : StrongCentrality ρ) : Centrality ρ :=
  fun x y z h1 h2 _ => h x y z h1 h2

/-- A strict preference is single-peaked iff the middle one of three alternatives is never the
worst. -/
theorem singlePeaked_iff [Nonempty X] (o : StrictUtility X) :
    SinglePeaked o ↔ ∀ x y z : X, y < x → z < y → ¬ (o y < o x ∧ o y < o z) := by
  constructor
  · rintro ⟨p, h1, h2⟩ x y z hyx hzy ⟨h3, h4⟩
    rcases le_total y p with h | h
    · exact lt_asymm h4 (h1 z y hzy h)
    · exact lt_asymm h3 (h2 x y h hyx)
  · intro h
    obtain ⟨p, hp⟩ := Finite.exists_max o
    have hp' : ∀ x, x ≠ p → o x < o p := fun x hx =>
      lt_of_le_of_ne (hp x) fun he => hx (o.injective he)
    refine ⟨p, fun x y hxy hy => ?_, fun x y hy hxy => ?_⟩
    · rcases hy.eq_or_lt with rfl | hy
      · exact hp' x hxy.ne
      · refine (not_rank_lt_iff hxy.ne).1 fun h1 => ?_
        exact h p y x hy hxy ⟨hp' y hy.ne, h1⟩
    · rcases hy.eq_or_lt with rfl | hy
      · exact hp' x hxy.ne'
      · refine (not_rank_lt_iff hxy.ne').1 fun h1 => ?_
        exact h x y p hxy hy ⟨h1, hp' y hy.ne'⟩

/-- A random utility model with single-peaked preferences satisfies Strong Centrality. -/
theorem strongCentrality_of_singlePeaked [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (hr : PreferenceRep μ ρ) (hs : ∀ o, μ o ≠ 0 → SinglePeaked o) : StrongCentrality ρ := by
  intro x y z hyx hzy
  constructor
  · rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair]
    refine ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, not_lt.1 fun h1 => ?_⟩⟩
    have h2 : o y < o x := lt_of_le_of_ne h fun he => hyx.ne (o.injective he)
    exact (singlePeaked_iff o).1 (hs o ho) x y z hyx hzy ⟨h2, h2.trans h1⟩
  · rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)]
    refine sum_filter_congr_support μ _ _ fun o ho => ?_
    rw [best_triple, best_pair_right]
    refine ⟨fun h => h.2.1, fun h => ⟨not_lt.1 fun h1 => ?_, h, le_rfl⟩⟩
    have h2 : o y < o z := lt_of_le_of_ne h fun he => hzy.ne' (o.injective he)
    exact (singlePeaked_iff o).1 (hs o ho) x y z hyx hzy ⟨h2.trans h1, h2⟩

/-- Under Strong Centrality every random utility representation is on single-peaked preferences. -/
theorem singlePeaked_of_strongCentrality [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (hr : PreferenceRep μ ρ) (hc : StrongCentrality ρ) : ∀ o, μ o ≠ 0 → SinglePeaked o := by
  -- a preference in a larger event with the same probability has probability zero
  have key : ∀ (p q : StrictUtility X → Prop) [DecidablePred p] [DecidablePred q],
      (∀ o, p o → q o) → ∑ o with p o, μ o = ∑ o with q o, μ o → ∀ o, q o → ¬ p o → μ o = 0 := by
    intro p q _ _ hpq he o hq hp
    rw [Finset.sum_filter, Finset.sum_filter] at he
    have h1 : ∀ σ ∈ Finset.univ, (if p σ then μ σ else 0) ≤ if q σ then μ σ else 0 := by
      intro σ _
      by_cases h2 : p σ
      · rw [ite_eq_left h2, ite_eq_left (hpq σ h2)]
      · rw [ite_eq_right h2]
        split_ifs
        · exact hr.1.1 σ
        · exact le_rfl
    have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 he o (Finset.mem_univ o)
    rw [ite_eq_right hp, ite_eq_left hq] at h2
    exact h2.symm
  refine fun o ho => (singlePeaked_iff o).2 fun x y z hyx hzy ⟨h1, h2⟩ => ho ?_
  obtain ⟨c1, c2⟩ := hc x y z hyx hzy
  rw [hr.2 _ trivial x (by simp), hr.2 _ trivial x (by simp)] at c1
  rw [hr.2 _ trivial z (by simp), hr.2 _ trivial z (by simp)] at c2
  rcases lt_or_gt_of_ne (fun he => (hzy.trans hyx).ne' (o.injective he) : o x ≠ o z) with h3 | h3
  · exact key _ _ (fun σ h => best_pair.2 (best_triple.1 h).2.1) c1 o (best_pair.2 h1.le)
      fun h => absurd (best_triple.1 h).2.2 (not_le.2 h3)
  · exact key _ _ (fun σ h => best_pair_right.2 (best_triple.1 h).2.1) c2 o
      (best_pair_right.2 h2.le) fun h => absurd (best_triple.1 h).1 (not_le.2 h3)

/-- **Strong Centrality and single-peaked preferences** (Apesteguia, Ballester and Lu; Strzalecki,
p. 43): for a finite, nonempty, linearly ordered `X` the following are equivalent: Regularity and
Strong Centrality; random utility with single-peaked preferences; single-crossing random utility
with single-peaked preferences. -/
theorem claim_3_9_single_peaked [Nonempty X] (ρ : SCF X) :
    List.TFAE [Regularity ρ ∧ StrongCentrality ρ,
      ∃ μ, PreferenceRep μ ρ ∧ ∀ o, μ o ≠ 0 → SinglePeaked o,
      ∃ μ, SCRURep μ ρ ∧ ∀ o, μ o ≠ 0 → SinglePeaked o] := by
  tfae_have 1 → 3 := fun ⟨h1, h2⟩ => by
    obtain ⟨μ, h⟩ := theorem_3_41_exists h1 h2.centrality
    exact ⟨μ, h, singlePeaked_of_strongCentrality h.rep h2⟩
  tfae_have 3 → 2 := fun ⟨μ, h1, h2⟩ => ⟨μ, h1.rep, h2⟩
  tfae_have 2 → 1 := fun ⟨μ, h1, h2⟩ =>
    ⟨CE.StochasticChoice.observation_7_1 ⟨μ, h1⟩, strongCentrality_of_singlePeaked h1 h2⟩
  tfae_finish

/-- The preferences `2 ≻ 1 ≻ 0` and `0 ≻ 1 ≻ 2` on three alternatives. -/
def peakOrder : Fin 2 → StrictUtility (Fin 3) := ![Equiv.refl _, Equiv.swap 0 2]

theorem peakOrder_singlePeaked (i : Fin 2) : SinglePeaked (peakOrder i) := by
  have key : ∀ i : Fin 2, ∀ x y z : Fin 3, y < x → z < y →
      ¬ (peakOrder i y < peakOrder i x ∧ peakOrder i y < peakOrder i z) := by decide
  exact (singlePeaked_iff _).2 (key i)

/-- A model with two single-peaked preferences on three alternatives, `2 ≻ 1 ≻ 0` and `0 ≻ 1 ≻ 2`,
with probability one half each. -/
theorem claim_3_9_single_peaked_instance : ∃ ρ : SCF (Fin 3), Regularity ρ ∧ StrongCentrality ρ ∧
    ρ.P {0, 1, 2} 0 = 1 / 2 ∧ ρ.P {0, 1, 2} 2 = 1 / 2 := by
  have hd : IsPreferenceDistribution (mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  obtain ⟨ρ, hr⟩ : ∃ ρ : SCF (Fin 3),
      PreferenceRep (mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder) ρ :=
    ⟨_, CE.StochasticChoice.inducedSystem_rationalizes _ hd⟩
  have key : ∀ x ∈ ({0, 1, 2} : Finset (Fin 3)), (Finset.univ.filter fun i : Fin 2 =>
      ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)), peakOrder i y ≤ peakOrder i x).card = 1 →
        ρ.P {0, 1, 2} x = 1 / 2 := by
    intro x hx hc
    have h1 : ∑ i : Fin 2 with ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)),
        peakOrder i y ≤ peakOrder i x, (1 / 2 : ℝ) = 1 / 2 := by
      rw [Finset.sum_const, hc, one_smul]
    refine (hr.2 _ trivial x hx).trans (Eq.trans ?_ h1)
    convert sum_mixPreference (fun _ => (1 / 2 : ℝ)) peakOrder
      fun o => ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)), o y ≤ o x
  have hs : ∀ o, mixPreference (fun _ : Fin 2 => (1 / 2 : ℝ)) peakOrder o ≠ 0 →
      SinglePeaked o := by
    intro o ho
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
    have hi' : peakOrder i = o := by
      by_contra hc
      exact hi (ite_eq_right hc)
    exact hi' ▸ peakOrder_singlePeaked i
  exact ⟨ρ, CE.StochasticChoice.observation_7_1 ⟨_, hr⟩, strongCentrality_of_singlePeaked hr hs,
    key 0 (by decide) (by decide), key 2 (by decide) (by decide)⟩

/-- **Strong Centrality is stronger than Centrality** (Strzalecki, p. 43): the single-crossing
representation of Example 2.14 is not on single-peaked preferences. -/
theorem claim_3_9_strong_is_stronger : ∃ ρ : SCF (Fin 4),
    Regularity ρ ∧ Centrality ρ ∧ ¬ StrongCentrality ρ := by
  obtain ⟨ρ, h, -⟩ := claim_3_9_other_representation
  refine ⟨ρ, h.regularity, h.centrality, fun hs => ?_⟩
  have h1 : fishburnLaw₁ (fishburnOrder 0) ≠ 0 := by
    have h2 : fishburnOrder 1 ≠ fishburnOrder 0 := by decide
    have h3 : fishburnLaw₁ (fishburnOrder 0) = ∑ i : Fin 2, if (![fishburnOrder 0,
      fishburnOrder 1] : Fin 2 → StrictUtility (Fin 4)) i = fishburnOrder 0 then (1 / 2 : ℝ)
        else 0 := rfl
    rw [h3, Fin.sum_univ_two]
    simp [h2]
  have h4 := (singlePeaked_iff _).1 (singlePeaked_of_strongCentrality h.rep hs _ h1) 3 2 1
    (by decide) (by decide)
  exact h4 (by decide)

end Strzalecki.PerturbedUtility

set_option linter.style.longLine false
#print axioms Strzalecki.PerturbedUtility.MenuPURep
#print axioms Strzalecki.PerturbedUtility.MenuPURep.mk
#print axioms Strzalecki.PerturbedUtility.MenuPURep.cost_ne_bot
#print axioms Strzalecki.PerturbedUtility.MenuPURep.isMax
#print axioms Strzalecki.PerturbedUtility.puRep_iff_menu
#print axioms Strzalecki.PerturbedUtility.IsCost
#print axioms Strzalecki.PerturbedUtility.IsCost.mk
#print axioms Strzalecki.PerturbedUtility.IsCost.ne_bot
#print axioms Strzalecki.PerturbedUtility.IsCost.ne_top
#print axioms Strzalecki.PerturbedUtility.IsCost.strictConvex
#print axioms Strzalecki.PerturbedUtility.IsCost.contDiff
#print axioms Strzalecki.PerturbedUtility.marginal
#print axioms Strzalecki.PerturbedUtility.IsSteep
#print axioms Strzalecki.PerturbedUtility.APURep
#print axioms Strzalecki.PerturbedUtility.APURep.mk
#print axioms Strzalecki.PerturbedUtility.APURep.cost
#print axioms Strzalecki.PerturbedUtility.APURep.rep
#print axioms Strzalecki.PerturbedUtility.HasAPU
#print axioms Strzalecki.PerturbedUtility.HasSteepAPU
#print axioms Strzalecki.PerturbedUtility.IsBest
#print axioms Strzalecki.PerturbedUtility.IsBest.mk
#print axioms Strzalecki.PerturbedUtility.IsBest.prob
#print axioms Strzalecki.PerturbedUtility.IsBest.isMax
#print axioms Strzalecki.PerturbedUtility.ereal_sum_ne_bot
#print axioms Strzalecki.PerturbedUtility.ereal_ne_top_of_sum
#print axioms Strzalecki.PerturbedUtility.ereal_coe_sum
#print axioms Strzalecki.PerturbedUtility.ereal_sum_eq_coe
#print axioms Strzalecki.PerturbedUtility.IsCost.coe_toReal
#print axioms Strzalecki.PerturbedUtility.IsCost.hasDerivAt
#print axioms Strzalecki.PerturbedUtility.IsCost.continuousOn_marginal
#print axioms Strzalecki.PerturbedUtility.IsCost.real_convex
#print axioms Strzalecki.PerturbedUtility.IsCost.tangent
#print axioms Strzalecki.PerturbedUtility.IsCost.strictMonoOn_marginal
#print axioms Strzalecki.PerturbedUtility.prob_le_one
#print axioms Strzalecki.PerturbedUtility.prob_mem_Icc
#print axioms Strzalecki.PerturbedUtility.prob_pair_le
#print axioms Strzalecki.PerturbedUtility.cost_sum_ne_bot
#print axioms Strzalecki.PerturbedUtility.apuRep_iff
#print axioms Strzalecki.PerturbedUtility.APURep.isBest
#print axioms Strzalecki.PerturbedUtility.IsBest.ne_top
#print axioms Strzalecki.PerturbedUtility.IsBest.exchange
#print axioms Strzalecki.PerturbedUtility.IsBest.utility_lt
#print axioms Strzalecki.PerturbedUtility.IsBest.antitone
#print axioms Strzalecki.PerturbedUtility.IsBest.unique
#print axioms Strzalecki.PerturbedUtility.IsBest.pos
#print axioms Strzalecki.PerturbedUtility.IsBest.foc
#print axioms Strzalecki.PerturbedUtility.isBest_of_support
#print axioms Strzalecki.PerturbedUtility.isBest_of_foc
#print axioms Strzalecki.PerturbedUtility.isBest_singleton
#print axioms Strzalecki.PerturbedUtility.claim_3_8_regularity
#print axioms Strzalecki.PerturbedUtility.claim_3_8_steep_positivity
#print axioms Strzalecki.PerturbedUtility.claim_3_8_solution_unique
#print axioms Strzalecki.PerturbedUtility.positivity_mem_Ioo
#print axioms Strzalecki.PerturbedUtility.claim_3_8_foc
#print axioms Strzalecki.PerturbedUtility.claim_3_8_rankings
#print axioms Strzalecki.PerturbedUtility.apu_eq_of_half
#print axioms Strzalecki.PerturbedUtility.claim_3_8_buses
#print axioms Strzalecki.PerturbedUtility.claim_3_8_bus_shares
#print axioms Strzalecki.PerturbedUtility.ereal_sub_le_sub
#print axioms Strzalecki.PerturbedUtility.lowerSemicontinuousOn_ereal_sum
#print axioms Strzalecki.PerturbedUtility.probVectors
#print axioms Strzalecki.PerturbedUtility.probVectors_mem_Icc
#print axioms Strzalecki.PerturbedUtility.isCompact_probVectors
#print axioms Strzalecki.PerturbedUtility.exists_isBest
#print axioms Strzalecki.PerturbedUtility.claim_3_8_exists
#print axioms Strzalecki.PerturbedUtility.isCost_of_real
#print axioms Strzalecki.PerturbedUtility.marginal_of_real
#print axioms Strzalecki.PerturbedUtility.lowerSemicontinuousOn_of_real
#print axioms Strzalecki.PerturbedUtility.entropyCost
#print axioms Strzalecki.PerturbedUtility.claim_3_8_entropy_steep
#print axioms Strzalecki.PerturbedUtility.claim_3_8_logit
#print axioms Strzalecki.PerturbedUtility.claim_3_8_logit_intersection
#print axioms Strzalecki.PerturbedUtility.logCost
#print axioms Strzalecki.PerturbedUtility.logCost_zero
#print axioms Strzalecki.PerturbedUtility.logCost_of_pos
#print axioms Strzalecki.PerturbedUtility.logCost_toReal
#print axioms Strzalecki.PerturbedUtility.isCost_logCost
#print axioms Strzalecki.PerturbedUtility.lowerSemicontinuousOn_logCost
#print axioms Strzalecki.PerturbedUtility.claim_3_8_log_steep
#print axioms Strzalecki.PerturbedUtility.claim_3_8_log_instance
#print axioms Strzalecki.PerturbedUtility.quadCost
#print axioms Strzalecki.PerturbedUtility.isCost_quadCost
#print axioms Strzalecki.PerturbedUtility.marginal_quadCost
#print axioms Strzalecki.PerturbedUtility.claim_3_8_quadratic_not_steep
#print axioms Strzalecki.PerturbedUtility.claim_3_8_quadratic_zero
#print axioms Strzalecki.PerturbedUtility.claim_3_8_quadratic_exists
#print axioms Strzalecki.PerturbedUtility.claim_3_8_quadratic_positivity
#print axioms Strzalecki.PerturbedUtility.claim_3_8_sparsemax
#print axioms Strzalecki.PerturbedUtility.exists_monotone_extension
#print axioms Strzalecki.PerturbedUtility.exists_small_slope
#print axioms Strzalecki.PerturbedUtility.isCost_of_hasDerivAt
#print axioms Strzalecki.PerturbedUtility.hasDerivAt_primitive
#print axioms Strzalecki.PerturbedUtility.exists_steep_cost
#print axioms Strzalecki.PerturbedUtility.exists_cost_support
#print axioms Strzalecki.PerturbedUtility.AcyclicOn
#print axioms Strzalecki.PerturbedUtility.Acyclicity
#print axioms Strzalecki.PerturbedUtility.acyclicity_iff_univ
#print axioms Strzalecki.PerturbedUtility.NoCycle
#print axioms Strzalecki.PerturbedUtility.AcyclicOn.noCycle
#print axioms Strzalecki.PerturbedUtility.claim_3_8_instruments
#print axioms Strzalecki.PerturbedUtility.no_cycle_of_weights
#print axioms Strzalecki.PerturbedUtility.claim_3_8_no_reversal
#print axioms Strzalecki.PerturbedUtility.claim_3_8_menu_ranking
#print axioms Strzalecki.PerturbedUtility.claim_3_8_example_2_5
#print axioms Strzalecki.PerturbedUtility.HasAdditiveRep
#print axioms Strzalecki.PerturbedUtility.HasAdditiveRep.acyclicity
#print axioms Strzalecki.PerturbedUtility.exists_perm_of_count
#print axioms Strzalecki.PerturbedUtility.exists_additive_of_noCycle
#print axioms Strzalecki.PerturbedUtility.claim_3_8_additive_iff
#print axioms Strzalecki.PerturbedUtility.IsBest.exists_multiplier
#print axioms Strzalecki.PerturbedUtility.eq_marginal_of_bounds
#print axioms Strzalecki.PerturbedUtility.StepAbove
#print axioms Strzalecki.PerturbedUtility.eq_singleton_of_card
#print axioms Strzalecki.PerturbedUtility.APURep.no_cycle
#print axioms Strzalecki.PerturbedUtility.claim_3_8_positive_acyclicity
#print axioms Strzalecki.PerturbedUtility.claim_3_8_steep_acyclicity
#print axioms Strzalecki.PerturbedUtility.exists_steep_of_additive
#print axioms Strzalecki.PerturbedUtility.theorem_3_39_cost
#print axioms Strzalecki.PerturbedUtility.theorem_3_39
#print axioms Strzalecki.PerturbedUtility.theorem_3_39_not_steep
#print axioms Strzalecki.PerturbedUtility.claim_3_8_additive
#print axioms Strzalecki.PerturbedUtility.claim_3_8_additive_printed_false
#print axioms Strzalecki.PerturbedUtility.WeakAcyclicity
#print axioms Strzalecki.PerturbedUtility.Acyclicity.weak
#print axioms Strzalecki.PerturbedUtility.claim_3_8_without_positivity
#print axioms Strzalecki.PerturbedUtility.IsFechnerian
#print axioms Strzalecki.PerturbedUtility.IsFechnerian.mk
#print axioms Strzalecki.PerturbedUtility.IsFechnerian.binary_eq
#print axioms Strzalecki.PerturbedUtility.IsFechnerian.strictMono
#print axioms Strzalecki.PerturbedUtility.IsFechnerian.symmetric
#print axioms Strzalecki.PerturbedUtility.isFechnerian_iff_order
#print axioms Strzalecki.PerturbedUtility.claim_3_8_apu_fechnerian
#print axioms Strzalecki.PerturbedUtility.claim_3_8_fechnerian_instance
#print axioms Strzalecki.PerturbedUtility.claim_3_8_binary_acyclicity
#print axioms Strzalecki.PerturbedUtility.claim_3_8_aru_not_apu
#print axioms Strzalecki.PerturbedUtility.fourWeight
#print axioms Strzalecki.PerturbedUtility.fourMultiplier
#print axioms Strzalecki.PerturbedUtility.fourExample
#print axioms Strzalecki.PerturbedUtility.claim_3_8_apu_not_aru
#print axioms Strzalecki.PerturbedUtility.SingleCrossing
#print axioms Strzalecki.PerturbedUtility.SCRURep
#print axioms Strzalecki.PerturbedUtility.SCRURep.mk
#print axioms Strzalecki.PerturbedUtility.SCRURep.rep
#print axioms Strzalecki.PerturbedUtility.SCRURep.crossing
#print axioms Strzalecki.PerturbedUtility.Centrality
#print axioms Strzalecki.PerturbedUtility.Shifts
#print axioms Strzalecki.PerturbedUtility.agreement
#print axioms Strzalecki.PerturbedUtility.Shifts.agreement_le
#print axioms Strzalecki.PerturbedUtility.not_rank_lt_iff
#print axioms Strzalecki.PerturbedUtility.eq_of_agree
#print axioms Strzalecki.PerturbedUtility.Shifts.eq_of_agreement
#print axioms Strzalecki.PerturbedUtility.shifts_refl
#print axioms Strzalecki.PerturbedUtility.shifts_of_agreement_le
#print axioms Strzalecki.PerturbedUtility.SingleCrossing.shifts
#print axioms Strzalecki.PerturbedUtility.scruRep_iff_chain
#print axioms Strzalecki.PerturbedUtility.sum_filter_congr_support
#print axioms Strzalecki.PerturbedUtility.best_pair
#print axioms Strzalecki.PerturbedUtility.best_pair_right
#print axioms Strzalecki.PerturbedUtility.best_triple
#print axioms Strzalecki.PerturbedUtility.SCRURep.regularity
#print axioms Strzalecki.PerturbedUtility.SCRURep.centrality
#print axioms Strzalecki.PerturbedUtility.SCRURep.pair_lt
#print axioms Strzalecki.PerturbedUtility.theorem_3_41_unique
#print axioms Strzalecki.PerturbedUtility.claim_3_9_other_representation
#print axioms Strzalecki.PerturbedUtility.central_cumulative
#print axioms Strzalecki.PerturbedUtility.cumBelow
#print axioms Strzalecki.PerturbedUtility.cumBelow_nonneg
#print axioms Strzalecki.PerturbedUtility.sum_le_eq
#print axioms Strzalecki.PerturbedUtility.sum_ge_eq
#print axioms Strzalecki.PerturbedUtility.cum_le_pair
#print axioms Strzalecki.PerturbedUtility.pair_le_cum
#print axioms Strzalecki.PerturbedUtility.Wins
#print axioms Strzalecki.PerturbedUtility.Wins.ne
#print axioms Strzalecki.PerturbedUtility.Wins.asymm
#print axioms Strzalecki.PerturbedUtility.wins_total
#print axioms Strzalecki.PerturbedUtility.exists_quantile
#print axioms Strzalecki.PerturbedUtility.quantile_wins
#print axioms Strzalecki.PerturbedUtility.isStrictTotalOrder_wins
#print axioms Strzalecki.PerturbedUtility.exists_threshold_preference
#print axioms Strzalecki.PerturbedUtility.measurableSet_wins
#print axioms Strzalecki.PerturbedUtility.theorem_3_41_exists
#print axioms Strzalecki.PerturbedUtility.theorem_3_41
#print axioms Strzalecki.PerturbedUtility.theorem_3_41_existsUnique
#print axioms Strzalecki.PerturbedUtility.SinglePeaked
#print axioms Strzalecki.PerturbedUtility.StrongCentrality
#print axioms Strzalecki.PerturbedUtility.StrongCentrality.centrality
#print axioms Strzalecki.PerturbedUtility.singlePeaked_iff
#print axioms Strzalecki.PerturbedUtility.strongCentrality_of_singlePeaked
#print axioms Strzalecki.PerturbedUtility.singlePeaked_of_strongCentrality
#print axioms Strzalecki.PerturbedUtility.claim_3_9_single_peaked
#print axioms Strzalecki.PerturbedUtility.peakOrder
#print axioms Strzalecki.PerturbedUtility.peakOrder_singlePeaked
#print axioms Strzalecki.PerturbedUtility.claim_3_9_single_peaked_instance
#print axioms Strzalecki.PerturbedUtility.claim_3_9_strong_is_stronger
