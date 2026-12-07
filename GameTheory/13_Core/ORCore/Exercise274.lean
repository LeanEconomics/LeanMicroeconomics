/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Replica

/-!
# Exercise 274.1: a linear and a Leontief trader (O&R, §13.6.2, p. 274)

The economy `ex274Economy`: two goods, two agents; agent 1 has `ω₁ = (1, 0)` and utility
`x₁ + x₂` (`ex274Lin`), agent 2 has `ω₂ = (0, 1)` and utility `min{x₁, x₂}` (`ex274Min`).
In `kE` the agents are `(t, m)`, `t ∈ {0, 1}` the type (book's agents 1 and 2), `m < k`.

**Competitive equilibria of `kE`, every `k ≥ 1`** (`exercise_274_1_compEq`): the price vector
is proportional to `(1, 1)` (`p₁ = p₂ > 0`), every type-2 agent consumes `(1/2, 1/2)` and the
type-1 agent `m` consumes `(a_m, 1 - a_m)` with `a_m ∈ [0, 1]`, `∑_m a_m = k/2`
(`Ex274Form`). So the competitive allocations are exactly the profiles of this form
(`exercise_274_1_compAlloc`); for `k = 1` there is a single one, `((1/2, 1/2), (1/2, 1/2))`
(`exercise_274_1_compAlloc_one`).

**Core of `kE`.** For `k = 1` the core is `{((a, a), (1 - a, 1 - a)) : a ∈ [1/2, 1]}`
(`exercise_274_1_core_one`), strictly larger than the set of competitive allocations
(`claim_13_6_k`, "in a two-good two-agent economy the core may be large"). For `k ≥ 2` the core
of `kE` is the set of competitive allocations (`exercise_274_1_core`); it does not have the
equal-treatment property. The proof uses a sufficient condition for a coalition with type-1
members `A` and type-2 members `B` to improve on `x` (`ex274_blocks`) and five coalitions:
single type-1 agents, the grand coalition (type-2 bundles are diagonal), all agents but one of
type 2 (`min ≤ 1/2`), pairs (all type-2 agents get the same utility) and, for `k ≥ 2`, one
type-1 agent with two type-2 agents (`min = 1/2`).

**Claim 13.6 p is false as printed** (`claim_13_6_p_printed_false`): in `2E` the profile with
type-1 bundles `(1, 0)` and `(0, 1)` is a competitive allocation without equal treatment.
Agent 1's preferences are not strictly quasi-concave (`ex274_not_strictlyConvex`), so neither
Lemma 272.2 nor the corrected `claim_13_6_p` applies.
-/

namespace OR.Core

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.WelfareTheorems MWG.CoreFoundations
open Kreps.PreferenceProperties

/-! ### The economy -/

/-- Agent 1's utility `x₁ + x₂` (O&R, Exercise 274.1). -/
def ex274Lin (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

/-- Agent 2's utility `min{x₁, x₂}` (O&R, Exercise 274.1). -/
noncomputable def ex274Min (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1)

/-- The utilities of Exercise 274.1. -/
noncomputable def ex274U : Fin 2 → (Fin 2 → ℝ) → ℝ := ![ex274Lin, ex274Min]

/-- A utility with `a·u(y) + b·u(z) ≤ u(a•y + b•z)` for `a, b ≥ 0` gives quasi-concave
preferences. -/
theorem ex274_prefConvex {u : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ y z : Fin 2 → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * u y + b * u z ≤ u (a • y + b • z)) :
    PrefConvex (nonnegOrthant 2) (utilityPref u) := by
  intro x _ y hy z hz a b ha hb hab
  refine ⟨convex_nonnegOrthant 2 hy.1 hz.1 ha hb hab, ?_⟩
  have h1 : u x ≤ u y := hy.2
  have h2 : u x ≤ u z := hz.2
  change u x ≤ u (a • y + b • z)
  have hx : a * u x + b * u x = u x := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb, hu y z a b ha hb]

/-- Each utility of Exercise 274.1 satisfies `a·u(y) + b·u(z) ≤ u(a•y + b•z)` for `a, b ≥ 0`. -/
theorem ex274U_concave (i : Fin 2) (y z : Fin 2 → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * ex274U i y + b * ex274U i z ≤ ex274U i (a • y + b • z) := by
  fin_cases i
  · change a * ex274Lin y + b * ex274Lin z ≤ ex274Lin (a • y + b • z)
    simp only [ex274Lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · change a * ex274Min y + b * ex274Min z ≤ ex274Min (a • y + b • z)
    simp only [ex274Min, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine le_min ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (y 0) (y 1)) ha,
        mul_le_mul_of_nonneg_left (min_le_left (z 0) (z 1)) hb]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (y 0) (y 1)) ha,
        mul_le_mul_of_nonneg_left (min_le_right (z 0) (z 1)) hb]

/-- Each utility of Exercise 274.1 is continuous. -/
theorem ex274U_continuous (i : Fin 2) : Continuous (ex274U i) := by
  fin_cases i
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact (continuous_apply 0).min (continuous_apply 1)

/-- Each utility of Exercise 274.1 is nondecreasing. -/
theorem ex274U_mono (i : Fin 2) {x y : Fin 2 → ℝ} (h : ∀ l, x l < y l) :
    ex274U i x ≤ ex274U i y := by
  fin_cases i
  · change ex274Lin x ≤ ex274Lin y
    simp only [ex274Lin]
    linarith [h 0, h 1]
  · change ex274Min x ≤ ex274Min y
    exact min_le_min (h 0).le (h 1).le

/-- **Exercise 274.1** (O&R, p. 274). The exchange economy with two goods and two agents:
`ω₁ = (1, 0)`, `u₁ = x₁ + x₂`; `ω₂ = (0, 1)`, `u₂ = min{x₁, x₂}`. -/
noncomputable def ex274Economy : ExchangeEconomy (Fin 2) 2 where
  hℓ := by norm_num
  ω := exchUnitEndow
  ω_mem := exchUnitEndow_mem
  total_pos := exchUnitEndow_total
  pref := fun i => utilityPref (ex274U i)
  pref_rational := fun _ => rationalOn_utilityPref _ _
  pref_nondecreasing := fun i _ _ _ _ h => ex274U_mono i h
  pref_cont := fun i => prefContinuous_utilityPref (ex274U_continuous i).continuousOn
  pref_quasiConcave := fun i => ex274_prefConvex (ex274U_concave i)

/-- Agent 1's preferences are not strictly quasi-concave: `(1, 0)` and `(0, 1)` are indifferent
and so is their midpoint. -/
theorem ex274_not_strictlyConvex :
    ¬ PrefStrictlyConvex (nonnegOrthant 2) (ex274Economy.pref 0) := by
  intro h
  have hmem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (![a, b] : Fin 2 → ℝ) ∈ nonnegOrthant 2 :=
    fun a b ha hb l => by fin_cases l <;> simpa
  have := h ![1, 0] (hmem 1 0 zero_le_one le_rfl) ![1, 0] (hmem 1 0 zero_le_one le_rfl)
    ![0, 1] (hmem 0 1 le_rfl zero_le_one) le_rfl
    (show ex274Lin ![1, 0] ≤ ex274Lin ![0, 1] by simp [ex274Lin])
    (fun he => by simpa using congrFun he 0) (1 / 2) (by norm_num) (by norm_num)
  apply this.2
  change ex274Lin _ ≤ ex274Lin _
  simp [ex274Lin]

/-! ### Bookkeeping in `kE` -/

/-- The agents `(t, m)` of type `t`. -/
def ex274Emb (k : ℕ) (t : Fin 2) : Fin k ↪ Fin 2 × Fin k :=
  ⟨fun m => (t, m), fun _ _ h => (Prod.mk.inj h).2⟩

/-- A sum over the agents of `kE`, split by type. -/
theorem ex274_sum_apply {k : ℕ} (f : Fin 2 × Fin k → Fin 2 → ℝ) (l : Fin 2) :
    (∑ j, f j) l = ∑ m, f (0, m) l + ∑ m, f (1, m) l := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A sum over the coalition with type-1 members `A` and type-2 members `B`. -/
theorem ex274_sum_coalition {k : ℕ} {M : Type*} [AddCommMonoid M] (A B : Finset (Fin k))
    (f : Fin 2 × Fin k → M) :
    ∑ j ∈ A.map (ex274Emb k 0) ∪ B.map (ex274Emb k 1), f j =
      ∑ m ∈ A, f (0, m) + ∑ m ∈ B, f (1, m) := by
  classical
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨m', -, h⟩ := Finset.mem_map.1 hj'
    exact absurd (Prod.mk.inj h).1 (by decide)

/-- In an allocation of `kE` each good's total is `k`. -/
theorem ex274_total {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hal : (ex274Economy.replica k hk).IsAllocation x) (l : Fin 2) :
    ∑ m, x (0, m) l + ∑ m, x (1, m) l = k := by
  have h := congrFun hal.2 l
  rw [ex274_sum_apply, ex274_sum_apply] at h
  rw [h]
  fin_cases l <;> simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow]

/-- In an allocation of `kE` the total utility of type 1 and the total coordinate sum of
type 2 add up to `2k`. -/
theorem ex274_total_lin {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hal : (ex274Economy.replica k hk).IsAllocation x) :
    ∑ m, ex274Lin (x (0, m)) + ∑ m, ex274Lin (x (1, m)) = 2 * k := by
  have h0 := ex274_total hk hal 0
  have h1 := ex274_total hk hal 1
  simp only [ex274Lin, Finset.sum_add_distrib]
  linarith

/-- Strict preference of a type-1 agent of `kE`. -/
theorem ex274_strict0 {k : ℕ} (hk : 0 < k) (m : Fin k) (y z : Fin 2 → ℝ) :
    Strict ((ex274Economy.replica k hk).pref (0, m)) y z ↔ ex274Lin z < ex274Lin y :=
  ⟨fun h => lt_of_not_ge h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-- Strict preference of a type-2 agent of `kE`. -/
theorem ex274_strict1 {k : ℕ} (hk : 0 < k) (m : Fin k) (y z : Fin 2 → ℝ) :
    Strict ((ex274Economy.replica k hk).pref (1, m)) y z ↔ ex274Min z < ex274Min y :=
  ⟨fun h => lt_of_not_ge h.2, fun h => ⟨h.le, not_le.2 h⟩⟩

/-! ### Competitive equilibria of `kE` -/

/-- The competitive allocations of `kE` (derived answer): type-2 agents get `(1/2, 1/2)`, the
type-1 agent `m` gets `(a_m, 1 - a_m)` with `a_m ∈ [0, 1]` and `∑_m a_m = k/2`. -/
def Ex274Form (k : ℕ) (x : Fin 2 × Fin k → Fin 2 → ℝ) : Prop :=
  ∃ a : Fin k → ℝ, (∀ m, 0 ≤ a m ∧ a m ≤ 1) ∧ ∑ m, a m = k / 2 ∧
    ∀ m, x (0, m) = ![a m, 1 - a m] ∧ x (1, m) = ![1 / 2, 1 / 2]

/-- `Ex274Form` in terms of allocations and bundles. -/
theorem ex274Form_iff {k : ℕ} (hk : 0 < k) (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    Ex274Form k x ↔ (ex274Economy.replica k hk).IsAllocation x ∧
      (∀ m, ex274Lin (x (0, m)) = 1) ∧ ∀ m, x (1, m) = ![1 / 2, 1 / 2] := by
  constructor
  · rintro ⟨a, ha, hsum, hx⟩
    refine ⟨⟨fun j l => ?_, ?_⟩, fun m => ?_, fun m => (hx m).2⟩
    · obtain ⟨t, m⟩ := j
      fin_cases t
      · change 0 ≤ x (0, m) l
        rw [(hx m).1]
        fin_cases l <;> simp [(ha m).1, (ha m).2]
      · change 0 ≤ x (1, m) l
        rw [(hx m).2]
        fin_cases l <;> norm_num
    · funext l
      rw [ex274_sum_apply, ex274_sum_apply]
      simp only [fun m => (hx m).1, fun m => (hx m).2]
      fin_cases l
      · simp [hsum, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
        ring
      · simp [Finset.sum_sub_distrib, hsum, ExchangeEconomy.replica, ex274Economy,
          exchUnitEndow]
        ring
    · rw [ex274Lin, (hx m).1]
      simp
  · rintro ⟨hal, hlin, hx1⟩
    refine ⟨fun m => x (0, m) 0, fun m => ⟨hal.1 (0, m) 0, ?_⟩, ?_, fun m => ⟨?_, hx1 m⟩⟩
    · have := hlin m
      have := hal.1 (0, m) 1
      simp only [ex274Lin] at *
      linarith
    · have h := ex274_total hk hal 0
      simp only [hx1] at h
      simp at h
      linarith
    · have := hlin m
      simp only [ex274Lin] at this
      funext l
      fin_cases l
      · simp
      · simp
        linarith

/-- Budget and optimality of a type-1 agent at prices `p` in a competitive equilibrium. -/
theorem ex274_opt0 {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) (m : Fin k) :
    p 0 * x (0, m) 0 + p 1 * x (0, m) 1 ≤ p 0 ∧ ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
      p 0 * y 0 + p 1 * y 1 ≤ p 0 → y 0 + y 1 ≤ x (0, m) 0 + x (0, m) 1 := by
  obtain ⟨-, -, -, hopt⟩ := h
  have hω : p ⬝ᵥ (ex274Economy.replica k hk).ω (0, m) = p 0 := by
    simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow, dotProduct, Fin.sum_univ_two]
  have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * y 0 + p 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun y h0 h1 hb => ?_⟩
  · have := (hopt (0, m)).1
    rwa [hω, hdot] at this
  · have hy : y ∈ nonnegOrthant 2 := fun l => by fin_cases l <;> assumption
    exact (hopt (0, m)).2 y hy (by rw [hω, hdot]; exact hb)

/-- Budget and optimality of a type-2 agent at prices `p` in a competitive equilibrium. -/
theorem ex274_opt1 {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) (m : Fin k) :
    p 0 * x (1, m) 0 + p 1 * x (1, m) 1 ≤ p 1 ∧ ∀ y : Fin 2 → ℝ, 0 ≤ y 0 → 0 ≤ y 1 →
      p 0 * y 0 + p 1 * y 1 ≤ p 1 → min (y 0) (y 1) ≤ min (x (1, m) 0) (x (1, m) 1) := by
  obtain ⟨-, -, -, hopt⟩ := h
  have hω : p ⬝ᵥ (ex274Economy.replica k hk).ω (1, m) = p 1 := by
    simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow, dotProduct, Fin.sum_univ_two]
  have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * y 0 + p 1 * y 1 := fun y => by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun y h0 h1 hb => ?_⟩
  · have := (hopt (1, m)).1
    rwa [hω, hdot] at this
  · have hy : y ∈ nonnegOrthant 2 := fun l => by fin_cases l <;> assumption
    exact (hopt (1, m)).2 y hy (by rw [hω, hdot]; exact hb)

/-- In a competitive equilibrium of `kE` both prices are positive and equal; type-1 agents get
utility `1` and type-2 agents `(1/2, 1/2)`. -/
theorem ex274_compEq_imp {k : ℕ} (hk : 0 < k) {p : Fin 2 → ℝ} {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (h : (ex274Economy.replica k hk).IsCompEq p x) :
    (0 < p 0 ∧ p 1 = p 0) ∧ (∀ m, ex274Lin (x (0, m)) = 1) ∧
      ∀ m, x (1, m) = ![1 / 2, 1 / 2] := by
  have hp : ∀ l, 0 ≤ p l := h.1
  have hal := h.2.2.1
  have hx := hal.1
  let m0 : Fin k := ⟨0, hk⟩
  have hx00 := hx (0, m0) 0
  have hx01 := hx (0, m0) 1
  -- both prices are positive
  have hpos1 : 0 < p 1 := by
    rcases (hp 1).lt_or_eq with h1 | h1
    · exact h1
    exfalso
    have := (ex274_opt0 hk h m0).2 ![0, x (0, m0) 0 + x (0, m0) 1 + 1] (by simp)
      (show (0 : ℝ) ≤ x (0, m0) 0 + x (0, m0) 1 + 1 by linarith) (by simp [← h1, hp 0])
    simp at this
    linarith
  have hpos0 : 0 < p 0 := by
    rcases (hp 0).lt_or_eq with h0 | h0
    · exact h0
    exfalso
    have := (ex274_opt0 hk h m0).2 ![x (0, m0) 0 + x (0, m0) 1 + 1, 0]
      (show (0 : ℝ) ≤ x (0, m0) 0 + x (0, m0) 1 + 1 by linarith)
      (by simp) (by simp [← h0])
    simp at this
    linarith
  -- the prices are equal
  have heq : p 1 = p 0 := by
    rcases lt_trichotomy (p 0) (p 1) with hlt | heq | hgt
    · -- type-1 agents only buy good 1, type-2 agents get more than `1/2` of it
      exfalso
      have h1 : ∀ m, 1 ≤ x (0, m) 0 := fun m => by
        have hb := (ex274_opt0 hk h m).1
        have ho := (ex274_opt0 hk h m).2 ![1, 0] (by simp) (by simp) (by simp)
        simp at ho
        nlinarith [hx (0, m) 0, hx (0, m) 1]
      have h2 : ∀ m, 1 / 2 < x (1, m) 0 := fun m => by
        have ho := (ex274_opt1 hk h m).2 ![p 1 / (p 0 + p 1), p 1 / (p 0 + p 1)]
          (show (0 : ℝ) ≤ p 1 / (p 0 + p 1) by positivity)
          (show (0 : ℝ) ≤ p 1 / (p 0 + p 1) by positivity)
          (show p 0 * (p 1 / (p 0 + p 1)) + p 1 * (p 1 / (p 0 + p 1)) ≤ p 1 by
            rw [← add_mul, mul_div_cancel₀ _ (by positivity)])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at ho
        have ht : 1 / 2 < p 1 / (p 0 + p 1) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        exact ht.trans_le (ho.trans (min_le_left _ _))
      have htot := ex274_total hk hal 0
      have hs1 : (k : ℝ) ≤ ∑ m, x (0, m) 0 := by
        have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h1 m
        simpa using this
      have hs2 : 0 < ∑ m, x (1, m) 0 :=
        Finset.sum_pos (fun m _ => (by norm_num : (0 : ℝ) < 1 / 2).trans (h2 m))
          ⟨m0, Finset.mem_univ _⟩
      linarith
    · exact heq.symm
    · -- type-1 agents only buy good 2, and each gets more than `1` of it
      exfalso
      have h1 : ∀ m, 1 < x (0, m) 1 := fun m => by
        have hb := (ex274_opt0 hk h m).1
        have ho := (ex274_opt0 hk h m).2 ![0, p 0 / p 1] (by simp)
          (show (0 : ℝ) ≤ p 0 / p 1 by positivity)
          (show p 0 * 0 + p 1 * (p 0 / p 1) ≤ p 0 by rw [mul_div_cancel₀ _ hpos1.ne']; linarith)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at ho
        have hq : p 0 ≤ p 1 * (x (0, m) 0 + x (0, m) 1) := by
          have := mul_le_mul_of_nonneg_left ho hpos1.le
          rwa [mul_div_cancel₀ _ hpos1.ne'] at this
        have ha : x (0, m) 0 = 0 := by nlinarith [hx (0, m) 0, hx (0, m) 1]
        rw [ha] at hq
        nlinarith
      have htot := ex274_total hk hal 1
      have hs1 : (k : ℝ) < ∑ m, x (0, m) 1 := by
        have := Finset.sum_lt_sum_of_nonempty ⟨m0, Finset.mem_univ _⟩
          fun m (_ : m ∈ Finset.univ) => h1 m
        simpa using this
      have hs2 : 0 ≤ ∑ m, x (1, m) 1 := Finset.sum_nonneg fun m _ => hx (1, m) 1
      linarith
  refine ⟨⟨hpos0, heq⟩, fun m => ?_, fun m => ?_⟩
  · have hb := (ex274_opt0 hk h m).1
    have ho := (ex274_opt0 hk h m).2 ![1, 0] (by simp) (by simp) (by simp)
    simp at ho
    rw [heq] at hb
    have : x (0, m) 0 + x (0, m) 1 ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    simp only [ex274Lin]
    linarith
  · have hb := (ex274_opt1 hk h m).1
    have ho := (ex274_opt1 hk h m).2 ![1 / 2, 1 / 2] (by simp) (by simp)
      (show p 0 * (1 / 2) + p 1 * (1 / 2) ≤ p 1 by rw [heq]; linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at ho
    rw [heq] at hb
    have hs : x (1, m) 0 + x (1, m) 1 ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have ha := ho.trans (min_le_left _ _)
    have hb' := ho.trans (min_le_right _ _)
    funext l
    fin_cases l
    · simp
      linarith
    · simp
      linarith

/-- **Exercise 274.1** (O&R, p. 274), competitive equilibria of `kE` for every `k ≥ 1`:
`(p, x)` is a competitive equilibrium iff `p₁ = p₂ > 0` and `x` has the form `Ex274Form`
(type-2 agents `(1/2, 1/2)`, type-1 agent `m` gets `(a_m, 1 - a_m)`, `∑ a_m = k/2`). -/
theorem exercise_274_1_compEq {k : ℕ} (hk : 0 < k) (p : Fin 2 → ℝ)
    (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    (ex274Economy.replica k hk).IsCompEq p x ↔ (0 < p 0 ∧ p 1 = p 0) ∧ Ex274Form k x := by
  constructor
  · intro h
    obtain ⟨hp, hlin, hx1⟩ := ex274_compEq_imp hk h
    exact ⟨hp, (ex274Form_iff hk x).2 ⟨h.2.2.1, hlin, hx1⟩⟩
  · rintro ⟨⟨hp0, hp1⟩, hform⟩
    obtain ⟨hal, hlin, hx1⟩ := (ex274Form_iff hk x).1 hform
    have hdot : ∀ y : Fin 2 → ℝ, p ⬝ᵥ y = p 0 * (y 0 + y 1) := fun y => by
      simp [dotProduct, Fin.sum_univ_two, hp1]
      ring
    refine ⟨fun l => by fin_cases l <;> simp [hp1, hp0.le], fun h => ?_, hal,
      fun j => ?_⟩
    · have := congrFun h 0
      simp at this
      linarith
    obtain ⟨t, m⟩ := j
    fin_cases t
    · refine ⟨?_, fun y hy hb => ?_⟩
      · change p ⬝ᵥ x (0, m) ≤ p ⬝ᵥ exchUnitEndow 0
        rw [hdot, hdot]
        have := hlin m
        simp only [ex274Lin] at this
        simp [this, exchUnitEndow]
      · change p ⬝ᵥ y ≤ p ⬝ᵥ exchUnitEndow 0 at hb
        rw [hdot, hdot] at hb
        simp [exchUnitEndow] at hb
        change ex274Lin y ≤ ex274Lin (x (0, m))
        rw [hlin m, ex274Lin]
        nlinarith
    · refine ⟨?_, fun y hy hb => ?_⟩
      · change p ⬝ᵥ x (1, m) ≤ p ⬝ᵥ exchUnitEndow 1
        rw [hdot, hdot, hx1 m]
        simp [exchUnitEndow]
        norm_num
      · change p ⬝ᵥ y ≤ p ⬝ᵥ exchUnitEndow 1 at hb
        rw [hdot, hdot] at hb
        simp [exchUnitEndow] at hb
        change ex274Min y ≤ ex274Min (x (1, m))
        rw [hx1 m]
        simp only [ex274Min, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
        have hs : y 0 + y 1 ≤ 1 := by
          by_contra hc
          push Not at hc
          nlinarith
        have := min_le_left (y 0) (y 1)
        have := min_le_right (y 0) (y 1)
        linarith

/-- **Exercise 274.1** (O&R, p. 274): the competitive allocations of `kE` (every `k ≥ 1`) are
exactly the profiles of the form `Ex274Form`. -/
theorem exercise_274_1_compAlloc {k : ℕ} (hk : 0 < k) (x : Fin 2 × Fin k → Fin 2 → ℝ) :
    (ex274Economy.replica k hk).IsCompAlloc x ↔ Ex274Form k x := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((exercise_274_1_compEq hk p x).1 hp).2
  · intro hx
    exact ⟨fun _ => 1, (exercise_274_1_compEq hk _ x).2 ⟨⟨one_pos, rfl⟩, hx⟩⟩

/-- **Exercise 274.1** (O&R, p. 274), `k = 1`: the unique competitive allocation gives each
agent `(1/2, 1/2)`. -/
theorem exercise_274_1_compAlloc_one (x : Fin 2 × Fin 1 → Fin 2 → ℝ) :
    (ex274Economy.replica 1 one_pos).IsCompAlloc x ↔ x = fun _ => ![1 / 2, 1 / 2] := by
  rw [exercise_274_1_compAlloc]
  constructor
  · rintro ⟨a, -, hsum, hx⟩
    have ha : a 0 = 1 / 2 := by simpa using hsum
    funext j
    obtain ⟨t, m⟩ := j
    obtain rfl : m = 0 := Subsingleton.elim _ _
    fin_cases t
    · change x (0, 0) = _
      rw [(hx 0).1, ha]
      norm_num
    · exact (hx 0).2
  · rintro rfl
    refine ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp, fun m => ⟨?_, rfl⟩⟩
    funext l
    fin_cases l <;> norm_num

/-! ### A sufficient condition for blocking in `kE` -/

/-- A coalition of `kE` with type-1 members `A ≠ ∅` and type-2 members `B` improves on `x` if
there are utility levels `v_m > min(x_{(2,m)})` for `m ∈ B` with `∑_B v ≤ |A|`, `∑_B v ≤ |B|`
and `∑_A (x₁ + x₂)_{(1,m)} < |A| + |B| - 2 ∑_B v`: give each `m ∈ B` the bundle `(v_m, v_m)` and
share the rest among `A`. -/
theorem ex274_blocks {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hx : ∀ j, x j ∈ nonnegOrthant 2) (A B : Finset (Fin k)) (hA : A.Nonempty)
    (v : Fin k → ℝ) (hv : ∀ m ∈ B, ex274Min (x (1, m)) < v m)
    (h1 : ∑ m ∈ B, v m ≤ A.card) (h2 : ∑ m ∈ B, v m ≤ B.card)
    (hw : ∑ m ∈ A, ex274Lin (x (0, m)) < A.card + B.card - 2 * ∑ m ∈ B, v m) :
    (ex274Economy.replica k hk).Blocks (A.map (ex274Emb k 0) ∪ B.map (ex274Emb k 1)) x := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, ∑ m ∈ B, v m = V := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∑ m ∈ A, ex274Lin (x (0, m)) = W := ⟨_, rfl⟩
  rw [hV] at h1 h2 hw
  rw [hW] at hw
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hlin0 : ∀ m, 0 ≤ ex274Lin (x (0, m)) := fun m => add_nonneg (hx _ 0) (hx _ 1)
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun m _ => hlin0 m
  obtain ⟨T, hT⟩ : ∃ T : ℝ, (A.card : ℝ) + B.card - 2 * V = T := ⟨_, rfl⟩
  rw [hT] at hw
  have hT0 : 0 < T := lt_of_le_of_lt hW0 hw
  obtain ⟨ε, hε⟩ : ∃ ε, (T - W) / A.card = ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos (by linarith) hA0
  have hAε : (A.card : ℝ) * ε = T - W := by rw [← hε, mul_div_cancel₀ _ hA0.ne']
  have hv0 : ∀ m ∈ B, 0 ≤ v m := fun m hm =>
    le_trans (le_min (hx (1, m) 0) (hx (1, m) 1)) (hv m hm).le
  let R : Fin 2 → ℝ := ![(A.card : ℝ) - V, (B.card : ℝ) - V]
  let θ : Fin k → ℝ := fun m => (ex274Lin (x (0, m)) + ε) / T
  let y : Fin 2 × Fin k → Fin 2 → ℝ := fun j => if j.1 = 0 then θ j.2 • R else ![v j.2, v j.2]
  have hy0 : ∀ m, y (0, m) = θ m • R := fun m => by simp [y]
  have hy1 : ∀ m, y (1, m) = ![v m, v m] := fun m => by simp [y]
  have hθ0 : ∀ m, 0 ≤ θ m := fun m => div_nonneg (by linarith [hlin0 m]) hT0.le
  have hθsum : ∑ m ∈ A, θ m = 1 := by
    have hs : ∑ m ∈ A, (ex274Lin (x (0, m)) + ε) = T := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hW, hAε]
      ring
    simp only [θ]
    rw [← Finset.sum_div, hs, div_self hT0.ne']
  have hR : ∀ l, 0 ≤ R l := fun l => by
    fin_cases l <;> simp [R] <;> linarith
  refine ⟨(hA.map).mono Finset.subset_union_left, y, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
      change y (0, m) ∈ nonnegOrthant 2
      rw [hy0]
      exact fun l => mul_nonneg (hθ0 m) (hR l)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
      change y (1, m) ∈ nonnegOrthant 2
      rw [hy1]
      exact fun l => by fin_cases l <;> simpa using hv0 m hm
  · rw [ex274_sum_coalition, ex274_sum_coalition]
    simp only [hy0, hy1]
    rw [← Finset.sum_smul, hθsum, one_smul]
    funext l
    simp only [Pi.add_apply, Finset.sum_apply]
    fin_cases l
    · simp [R, hV, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
    · simp [R, hV, ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
  · intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hj
      change Strict ((ex274Economy.replica k hk).pref (0, m)) (y (0, m)) (x (0, m))
      rw [ex274_strict0, hy0]
      have hlin : ex274Lin (θ m • R) = θ m * T := by
        simp only [ex274Lin, Pi.smul_apply, smul_eq_mul, R, Matrix.cons_val_zero,
          Matrix.cons_val_one, ← hT]
        ring
      rw [hlin]
      simp only [θ]
      rw [div_mul_cancel₀ _ hT0.ne']
      linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
      change Strict ((ex274Economy.replica k hk).pref (1, m)) (y (1, m)) (x (1, m))
      rw [ex274_strict1, hy1]
      simpa [ex274Min] using hv m hm

/-! ### The core of `kE` -/

/-- In a core allocation of `kE` every type-1 agent gets utility at least `1` (his endowment). -/
theorem ex274_core_lin_ge {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) : 1 ≤ ex274Lin (x (0, m)) := by
  rw [ExchangeEconomy.mem_core_iff] at hc
  by_contra h
  push Not at h
  exact hc.2 _ (ex274_blocks hk hc.1.1 {m} ∅ (Finset.singleton_nonempty m) 0 (by simp)
    (by simp) (by simp) (by simpa using h))

/-- In a core allocation of `kE` every type-2 agent gets a diagonal bundle (else the grand
coalition improves on `x`). -/
theorem ex274_core_diag {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) :
    ex274Lin (x (1, m)) = 2 * ex274Min (x (1, m)) := by
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  have hgap : ∀ m, 0 ≤ ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) := fun m => by
    simp only [ex274Lin, ex274Min]
    linarith [min_le_left (x (1, m) 0) (x (1, m) 1), min_le_right (x (1, m) 0) (x (1, m) 1)]
  by_contra hne
  have hd : 0 < ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) :=
    lt_of_le_of_ne (hgap m) (fun h => hne (by linarith))
  set d := ex274Lin (x (1, m)) - 2 * ex274Min (x (1, m)) with hddef
  have hD : d ≤ ∑ m', (ex274Lin (x (1, m')) - 2 * ex274Min (x (1, m'))) :=
    Finset.single_le_sum (f := fun m' => ex274Lin (x (1, m')) - 2 * ex274Min (x (1, m')))
      (fun m' _ => hgap m') (Finset.mem_univ m)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hD
  have htot := ex274_total_lin hk hc'.1
  have hW : (k : ℝ) ≤ ∑ m', ex274Lin (x (0, m')) := by
    have := Finset.sum_le_sum fun m' (_ : m' ∈ Finset.univ) => ex274_core_lin_ge hk hc m'
    simpa using this
  have hU0 : 0 ≤ ∑ m', ex274Min (x (1, m')) :=
    Finset.sum_nonneg fun m' _ => le_min (hx (1, m') 0) (hx (1, m') 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set δ := d / (4 * k) with hδ
  have hkδ : (k : ℝ) * δ = d / 4 := by
    rw [hδ]
    field_simp
  have hδ0 : 0 < δ := by positivity
  have hsumv : ∑ m', (ex274Min (x (1, m')) + δ) = ∑ m', ex274Min (x (1, m')) + k * δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine hc'.2 _ (ex274_blocks hk hx Finset.univ Finset.univ ⟨m, Finset.mem_univ _⟩
    (fun m' => ex274Min (x (1, m')) + δ) (fun m' _ => by linarith) ?_ ?_ ?_)
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin]
    linarith

/-- In a core allocation of `kE` the type-1 utilities add up to `2k - 2 ∑ min(x_{(2,m)})`. -/
theorem ex274_core_sum {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) :
    ∑ m, ex274Lin (x (0, m)) = 2 * k - 2 * ∑ m, ex274Min (x (1, m)) := by
  have htot := ex274_total_lin hk ((ExchangeEconomy.mem_core_iff _ x).1 hc).1
  simp only [ex274_core_diag hk hc, ← Finset.mul_sum] at htot
  linarith

/-- In a core allocation of `kE` every type-2 agent gets utility at most `1/2` (else all agents
but him improve on `x`). -/
theorem ex274_core_min_le {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m : Fin k) :
    ex274Min (x (1, m)) ≤ 1 / 2 := by
  classical
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  by_contra hgt
  push Not at hgt
  have hsum := ex274_core_sum hk hc
  have hW : (k : ℝ) ≤ ∑ m', ex274Lin (x (0, m')) := by
    have := Finset.sum_le_sum fun m' (_ : m' ∈ Finset.univ) => ex274_core_lin_ge hk hc m'
    simpa using this
  have hu0 : ∀ m', 0 ≤ ex274Min (x (1, m')) := fun m' => le_min (hx (1, m') 0) (hx (1, m') 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have herase := Finset.add_sum_erase Finset.univ (fun m' => ex274Min (x (1, m')))
    (Finset.mem_univ m)
  have hcard : ((Finset.univ.erase m).card : ℝ) + 1 = k := by
    have := Finset.card_erase_add_one (Finset.mem_univ m)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  set u := ex274Min (x (1, m)) with hu
  set δ := (2 * u - 1) / (4 * k) with hδ
  have hkδ : (k : ℝ) * δ = (2 * u - 1) / 4 := by
    rw [hδ]
    field_simp
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hsumv : ∑ m' ∈ Finset.univ.erase m, (ex274Min (x (1, m')) + δ) =
      ∑ m' ∈ Finset.univ.erase m, ex274Min (x (1, m')) + ((Finset.univ.erase m).card : ℝ) * δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcδ : ((Finset.univ.erase m).card : ℝ) * δ = k * δ - δ := by
    rw [← hcard]
    ring
  refine hc'.2 _ (ex274_blocks hk hx Finset.univ (Finset.univ.erase m) ⟨m, Finset.mem_univ _⟩
    (fun m' => ex274Min (x (1, m')) + δ) (fun m' _ => by linarith) ?_ ?_ ?_)
  · rw [hsumv, Finset.card_univ, Fintype.card_fin, hcδ]
    linarith
  · rw [hsumv, hcδ]
    linarith
  · rw [hsumv, Finset.card_univ, Fintype.card_fin, hcδ]
    linarith

/-- In a core allocation of `kE`, `x₁ + x₂ ≥ 2 - 2 min(x_{(2,m')})` for every type-1 agent `m`
and type-2 agent `m'` (else the pair improves on `x`). -/
theorem ex274_core_pair {k : ℕ} (hk : 0 < k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k hk).core) (m m' : Fin k) :
    2 - 2 * ex274Min (x (1, m')) ≤ ex274Lin (x (0, m)) := by
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  by_contra hlt
  push Not at hlt
  have hle := ex274_core_min_le hk hc m'
  have hge := ex274_core_lin_ge hk hc m
  set u := ex274Min (x (1, m')) with hu
  set δ := (2 - 2 * u - ex274Lin (x (0, m))) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine hc'.2 _ (ex274_blocks hk hc'.1.1 {m} {m'} (Finset.singleton_nonempty m)
    (fun _ => u + δ) (fun m'' hm'' => ?_) ?_ ?_ ?_)
  · rw [Finset.mem_singleton.1 hm'']
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith
  · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    rw [hδ]
    linarith

/-- In a core allocation of `kE` with `k ≥ 2` every type-2 agent gets utility exactly `1/2`. -/
theorem ex274_core_min_eq {k : ℕ} (hk2 : 2 ≤ k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k (by omega)).core) (m : Fin k) :
    ex274Min (x (1, m)) = 1 / 2 := by
  classical
  have hk : 0 < k := by omega
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := ex274_core_sum hk hc
  -- all type-2 agents get the same utility
  have hge : ∀ m', ∑ m'', ex274Min (x (1, m'')) ≤ k * ex274Min (x (1, m')) := fun m' => by
    have := Finset.sum_le_sum fun m'' (_ : m'' ∈ Finset.univ) => ex274_core_pair hk hc m'' m'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hall : ∀ m', k * ex274Min (x (1, m')) = ∑ m'', ex274Min (x (1, m'')) := by
    have hz : ∑ m', (k * ex274Min (x (1, m')) - ∑ m'', ex274Min (x (1, m''))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    intro m'
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m'' _ => sub_nonneg.2 (hge m'')).1 hz m'
      (Finset.mem_univ _)
    linarith
  set c := ex274Min (x (1, m)) with hcdef
  have hsame : ∀ m', ex274Min (x (1, m')) = c := fun m' => by
    have h1 := hall m'
    have h2 := hall m
    rw [← hcdef] at h2
    have : (k : ℝ) * (ex274Min (x (1, m')) - c) = 0 := by rw [mul_sub]; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk0.ne'
    · linarith
  have hU : ∑ m', ex274Min (x (1, m')) = k * c := by
    rw [Finset.sum_congr rfl fun m' _ => hsame m', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine le_antisymm (ex274_core_min_le hk hc m) (not_lt.1 fun hlt => ?_)
  -- one type-1 agent and two type-2 agents improve on `x`
  obtain ⟨ms, -, hms⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun m' => ex274Lin (x (0, m'))) (g := fun _ => 2 - 2 * c) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (by
      rw [hsum, hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring))
  let m0 : Fin k := ⟨0, by omega⟩
  let m1 : Fin k := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := fun h => by simpa [m0, m1] using congrArg Fin.val h
  set δ := (1 - 2 * c) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hB : ∑ _m' ∈ ({m0, m1} : Finset (Fin k)), (c + δ) = 2 * (c + δ) := by
    rw [Finset.sum_const, Finset.card_pair hm01, nsmul_eq_mul]
    norm_num
  have hBc : (({m0, m1} : Finset (Fin k)).card : ℝ) = 2 := by
    rw [Finset.card_pair hm01]
    norm_num
  refine hc'.2 _ (ex274_blocks hk hc'.1.1 {ms} {m0, m1} (Finset.singleton_nonempty ms)
    (fun _ => c + δ) (fun m' _ => by rw [hsame m']; linarith) ?_ ?_ ?_)
  · rw [hB, Finset.card_singleton, Nat.cast_one, hδ]
    linarith
  · rw [hB, hBc, hδ]
    linarith
  · rw [hB, hBc, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, hδ]
    linarith

/-- **Exercise 274.1** (O&R, p. 274), `k ≥ 2`: every core allocation of `kE` is competitive. -/
theorem exercise_274_1_core_subset {k : ℕ} (hk2 : 2 ≤ k) {x : Fin 2 × Fin k → Fin 2 → ℝ}
    (hc : x ∈ (ex274Economy.replica k (by omega)).core) :
    (ex274Economy.replica k (by omega)).IsCompAlloc x := by
  have hk : 0 < k := by omega
  have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
  have hx := hc'.1.1
  have hmin := ex274_core_min_eq hk2 hc
  have hx1 : ∀ m, x (1, m) = ![1 / 2, 1 / 2] := fun m => by
    have hd := ex274_core_diag hk hc m
    have hu := hmin m
    rw [hu] at hd
    simp only [ex274Lin] at hd
    simp only [ex274Min] at hu
    have h0 := min_le_left (x (1, m) 0) (x (1, m) 1)
    have h1 := min_le_right (x (1, m) 0) (x (1, m) 1)
    funext l
    fin_cases l
    · simp
      linarith
    · simp
      linarith
  have hsum := ex274_core_sum hk hc
  rw [Finset.sum_congr rfl fun m _ => hmin m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlin : ∀ m, ex274Lin (x (0, m)) = 1 := by
    have hz : ∑ m, (ex274Lin (x (0, m)) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    intro m
    have := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ =>
      sub_nonneg.2 (ex274_core_lin_ge hk hc m')).1 hz m (Finset.mem_univ _)
    linarith
  exact (exercise_274_1_compAlloc hk x).2 ((ex274Form_iff hk x).2 ⟨hc'.1, hlin, hx1⟩)

/-- **Exercise 274.1** (O&R, p. 274), `k ≥ 2`: the core of `kE` is the set of competitive
allocations of `kE` (Proposition 272.1 for one inclusion), i.e. the profiles `Ex274Form`. -/
theorem exercise_274_1_core {k : ℕ} (hk2 : 2 ≤ k) :
    (ex274Economy.replica k (by omega)).core =
      {x | (ex274Economy.replica k (by omega)).IsCompAlloc x} :=
  Set.Subset.antisymm (fun _ hc => exercise_274_1_core_subset hk2 hc)
    fun _ hx => proposition_272_1_alloc _ hx

/-- A sum over a coalition of `1E`. -/
theorem ex274_sum_one {M : Type*} [AddCommMonoid M] (S : Finset (Fin 2 × Fin 1))
    (f : Fin 2 × Fin 1 → M) :
    ∑ j ∈ S, f j = (if (0, 0) ∈ S then f (0, 0) else 0) + (if (1, 0) ∈ S then f (1, 0) else 0) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j.1 = 0)]
  have h0 : S.filter (fun j => j.1 = 0) = if (0, 0) ∈ S then {(0, 0)} else ∅ := by
    ext ⟨t, m⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    split_ifs with h <;> fin_cases t <;> simp [h]
  have h1 : S.filter (fun j => ¬ j.1 = 0) = if (1, 0) ∈ S then {(1, 0)} else ∅ := by
    ext ⟨t, m⟩
    obtain rfl : m = 0 := Subsingleton.elim _ _
    split_ifs with h <;> fin_cases t <;> simp [h]
  rw [h0, h1]
  split_ifs <;> simp

/-- **Exercise 274.1** (O&R, p. 274), `k = 1`: the core of `1E` is
`{((a, a), (1 - a, 1 - a)) : a ∈ [1/2, 1]}`. -/
theorem exercise_274_1_core_one (x : Fin 2 × Fin 1 → Fin 2 → ℝ) :
    x ∈ (ex274Economy.replica 1 one_pos).core ↔
      ∃ a : ℝ, 1 / 2 ≤ a ∧ a ≤ 1 ∧ x (0, 0) = ![a, a] ∧ x (1, 0) = ![1 - a, 1 - a] := by
  constructor
  · intro hc
    have hc' := (ExchangeEconomy.mem_core_iff _ x).1 hc
    have hx := hc'.1.1
    have hd := ex274_core_diag one_pos hc 0
    have hle := ex274_core_min_le one_pos hc 0
    have h0 := ex274_total one_pos hc'.1 0
    have h1 := ex274_total one_pos hc'.1 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one] at h0 h1
    simp only [ex274Lin, ex274Min] at hd hle
    have hm0 := min_le_left (x (1, 0) 0) (x (1, 0) 1)
    have hm1 := min_le_right (x (1, 0) 0) (x (1, 0) 1)
    have he : x (1, 0) 0 = x (1, 0) 1 := by
      rcases min_choice (x (1, 0) 0) (x (1, 0) 1) with h | h <;> rw [h] at hd <;> linarith
    refine ⟨1 - x (1, 0) 0, ?_, ?_, ?_, ?_⟩
    · rw [← he, min_self] at hle
      linarith
    · linarith [hx (1, 0) 0]
    · funext l
      fin_cases l
      · simp
        linarith
      · simp
        linarith
    · funext l
      fin_cases l
      · simp
      · simp
        linarith
  · rintro ⟨a, ha1, ha2, hx0, hx1⟩
    have hal : (ex274Economy.replica 1 one_pos).IsAllocation x := by
      refine ⟨fun j l => ?_, ?_⟩
      · obtain ⟨t, m⟩ := j
        obtain rfl : m = 0 := Subsingleton.elim _ _
        fin_cases t
        · change 0 ≤ x (0, 0) l
          rw [hx0]
          fin_cases l <;> simp <;> linarith
        · change 0 ≤ x (1, 0) l
          rw [hx1]
          fin_cases l <;> simp <;> linarith
      · funext l
        rw [ex274_sum_apply, ex274_sum_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rw [hx0, hx1]
        fin_cases l <;> simp [ExchangeEconomy.replica, ex274Economy, exchUnitEndow]
    refine (ExchangeEconomy.mem_core_iff _ x).2 ⟨hal, ?_⟩
    rintro S ⟨⟨j, hj⟩, y, hy, hsum, hstr⟩
    rw [ex274_sum_one, ex274_sum_one] at hsum
    have hω0 : (ex274Economy.replica 1 one_pos).ω (0, 0) = ![1, 0] := rfl
    have hω1 : (ex274Economy.replica 1 one_pos).ω (1, 0) = ![0, 1] := rfl
    by_cases h0 : ((0 : Fin 2), (0 : Fin 1)) ∈ S <;> by_cases h1 : ((1 : Fin 2), (0 : Fin 1)) ∈ S
    · simp only [h0, h1, ↓reduceIte, hω0, hω1] at hsum
      have hs0 := (ex274_strict0 one_pos 0 _ _).1 (hstr _ h0)
      have hs1 := (ex274_strict1 one_pos 0 _ _).1 (hstr _ h1)
      rw [hx0] at hs0
      rw [hx1] at hs1
      simp only [ex274Lin, ex274Min, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_self, lt_min_iff] at hs0 hs1
      have e0 := congrFun hsum 0
      have e1 := congrFun hsum 1
      simp at e0 e1
      linarith
    · simp only [h0, h1, ↓reduceIte, hω0, add_zero] at hsum
      have hs0 := (ex274_strict0 one_pos 0 _ _).1 (hstr _ h0)
      rw [hx0, hsum] at hs0
      simp [ex274Lin] at hs0
      linarith
    · simp only [h0, h1, ↓reduceIte, hω1, zero_add] at hsum
      have hs1 := (ex274_strict1 one_pos 0 _ _).1 (hstr _ h1)
      rw [hx1, hsum] at hs1
      simp [ex274Min] at hs1
      linarith
    · obtain ⟨t, m⟩ := j
      obtain rfl : m = 0 := Subsingleton.elim _ _
      fin_cases t
      · exact h0 hj
      · exact h1 hj

/-- **Claim** (O&R, §13.6.2, p. 272): "in a two-good two-agent economy the core may be large".
In `1E` of Exercise 274.1 the set of competitive allocations is a proper subset of the core
(the core is the segment `a ∈ [1/2, 1]`, the competitive allocation is `a = 1/2`). -/
theorem claim_13_6_k :
    {x | (ex274Economy.replica 1 one_pos).IsCompAlloc x} ⊂
      (ex274Economy.replica 1 one_pos).core := by
  refine ⟨fun _ hx => proposition_272_1_alloc _ hx, fun hsub => ?_⟩
  let x : Fin 2 × Fin 1 → Fin 2 → ℝ := fun j => if j.1 = 0 then ![1, 1] else ![0, 0]
  have hx : x ∈ (ex274Economy.replica 1 one_pos).core :=
    (exercise_274_1_core_one x).2 ⟨1, by norm_num, le_rfl, by simp [x], by
      funext l
      simp [x]⟩
  have := congrFun (congrFun ((exercise_274_1_compAlloc_one x).1 (hsub hx)) (1, 0)) 0
  simp [x] at this

/-- **Claim** (O&R, §13.6.2, p. 274) as printed: "in any competitive equilibrium of `kE` all
agents of the same type consume the same bundle". False: in `2E` of Exercise 274.1 the prices
`(1, 1)` with type-1 bundles `(1, 0)`, `(0, 1)` and type-2 bundles `(1/2, 1/2)` form a
competitive equilibrium without equal treatment (agent 1's preferences are not strictly
quasi-concave; the corrected statement is `claim_13_6_p`). -/
theorem claim_13_6_p_printed_false :
    ∃ p x, (ex274Economy.replica 2 two_pos).IsCompEq p x ∧ ¬ EqualTreatment x := by
  let a : Fin 2 → ℝ := ![1, 0]
  let x : Fin 2 × Fin 2 → Fin 2 → ℝ := fun j =>
    if j.1 = 0 then ![a j.2, 1 - a j.2] else ![1 / 2, 1 / 2]
  refine ⟨fun _ => 1, x, (exercise_274_1_compEq two_pos _ x).2 ⟨⟨one_pos, rfl⟩,
    ⟨a, fun m => ?_, ?_, fun m => ⟨by simp [x], by simp [x]⟩⟩⟩, fun h => ?_⟩
  · fin_cases m <;> simp [a]
  · simp [a, Fin.sum_univ_two]
  · have := congrFun (h 0 0 1) 0
    simp [x, a] at this

/-- Instance of `Ex274Form` (and of `exercise_274_1_compAlloc`) for every `k ≥ 1`: every
agent gets `(1/2, 1/2)`. -/
theorem ex274Form_half (k : ℕ) : Ex274Form k fun _ => ![1 / 2, 1 / 2] := by
  refine ⟨fun _ => 1 / 2, fun _ => by norm_num, ?_, fun m => ⟨?_, rfl⟩⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  funext l
  fin_cases l <;> norm_num

end OR.Core
