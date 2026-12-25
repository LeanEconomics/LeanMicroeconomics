/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import StrzaleckiLogitMixtures.EntropyCost
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiRandomUtility.Regularity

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
