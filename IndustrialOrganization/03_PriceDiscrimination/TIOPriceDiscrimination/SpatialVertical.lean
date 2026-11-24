/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.ThirdDegree
import TIOMonopoly.PricingExercises

/-!
# Spatial discrimination and vertical controls

Tirole, §3.2.3-§3.2.4, pp. 140-142, with the Answers and Hints to Exercise 3.2, p. 163.

**Spatial discrimination (§3.2.3.1).** A monopolist at a plant sells to customers at distance
`x`; transport costs `tx` per unit, production costs `c` per unit, all customers have demand
`D(p)` at the delivered price `p`. At `x` he maximises `(p − tx − c)D(p)`, a monopoly problem
with marginal cost `c + tx` (`claim_3_2_3_1_a`; the transport cost is an excise tax).
* `claim_3_2_3_1_b`: exponential demand `Ke^{-λp}`: the unique optimal delivered price is
  `c + tx + 1/λ`, `dp = t dx`, and the f.o.b. price is the same for every customer.
* `claim_3_2_3_1_c`: linear demand `max(0, a − bp)`: the unique optimal delivered price is
  `(a/b + c + tx)/2`, `dp = t dx/2` (freight absorption), the f.o.b. price falls with `x`.
* `claim_3_2_3_1_d`: constant elasticity `Kp^{-ε}`: the unique optimal delivered price is
  `(c + tx)/(1 − 1/ε)`, `dp = t dx/(1 − 1/ε) > t dx`, the f.o.b. price rises with `x`.
* `claim_3_2_3_1_e`: arbitrage with the monopolist's transport technology: the exponential and
  linear schedules are arbitrage-proof, the constant-elasticity schedule is not.

**Exercise 3.2** (linear demand `a − b(p + tx)` at the f.o.b. price `p`, customers uniform on
`[0, 1]`): `exercise_3_2_i` (discriminatory f.o.b. prices, 50 percent freight absorption),
`exercise_3_2_ii` (uniform f.o.b. price `a/2b + c/2 − t/4` when the whole market is served),
`exercise_3_2_ii_cross` (cross-subsidisation from distant to local customers; the uniform price
is the average discriminatory price), `exercise_3_2_iii`, `exercise_3_2_iii_served`,
`exercise_3_2_iii_hint` (discrimination serves the larger market).

**Vertical controls (§3.2.3.2).** Two (or any number of) competitive downstream industries with
one-for-one technology and constant-elasticity demands: the optimal input prices are exactly
`pᵢ* = c/(1 − 1/εᵢ)` (`claim_3_2_3_2_a`), so `ε₂ > ε₁` gives `p₂* < p₁*` (`claim_3_2_3_2_b`).

Departures (docs/corrections.md): prices are restricted to be positive (as in Ch. 1's
`IsMonopolyPrice`); linear demands are truncated at zero; Exercise 3.2 (ii) maximises over the
uniform prices that serve the whole market; (iii) is proved for every optimal uniform price.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### Spatial discrimination (§3.2.3.1) -/

/-- The monopolist's profit from customers at distance `x` at the delivered price `p`:
`(p − tx − c) D(p)` (Tirole, §3.2.3.1, p. 140). -/
def spatialProfit (D : ℝ → ℝ) (c t x p : ℝ) : ℝ := (p - t * x - c) * D p

/-- `p` is an optimal delivered price at distance `x`: it maximises `spatialProfit` over
positive prices (Tirole, §3.2.3.1, p. 140). -/
def IsSpatialPrice (D : ℝ → ℝ) (c t x p : ℝ) : Prop :=
  0 < p ∧ ∀ q, 0 < q → spatialProfit D c t x q ≤ spatialProfit D c t x p

/-- **Claim** (Tirole, §3.2.3.1, p. 140). The transportation cost is analogous to an excise
tax: the spatial profit is Ch. 1's monopoly profit with marginal cost `c + tx`, and an
optimal delivered price is a monopoly price (`TIO.Monopoly.IsMonopolyPrice`) for it. -/
theorem claim_3_2_3_1_a (D : ℝ → ℝ) (c t x p : ℝ) :
    spatialProfit D c t x p = Monopoly.priceProfit D (fun q => (c + t * x) * q) p ∧
      (IsSpatialPrice D c t x p ↔ Monopoly.IsMonopolyPrice D (fun q => (c + t * x) * q) p) := by
  have h : ∀ q, spatialProfit D c t x q = Monopoly.priceProfit D (fun q => (c + t * x) * q) q :=
    fun q => by unfold spatialProfit Monopoly.priceProfit; ring
  refine ⟨h p, ?_⟩
  unfold IsSpatialPrice Monopoly.IsMonopolyPrice
  simp only [h]

/-- **Claim** (Tirole, §3.2.3.1, p. 140), exponential demand `D(p) = Ke^{-λp}` (`K, λ > 0`).
The unique optimal delivered price at distance `x ≥ 0` is `p(x) = c + tx + 1/λ`; hence
`dp = t dx` and the f.o.b. price `p(x) − tx = c + 1/λ` is the same for all customers (no
price discrimination). -/
theorem claim_3_2_3_1_b {K lam c t x : ℝ} (hK : 0 < K) (hlam : 0 < lam) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (∀ p, IsSpatialPrice (fun q => K * Real.exp (-(lam * q))) c t x p ↔
      p = c + t * x + 1 / lam) ∧
      HasDerivAt (fun y => c + t * y + 1 / lam) t x ∧
      ∀ y, (c + t * y + 1 / lam) - t * y = c + 1 / lam := by
  set m := c + t * x with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  set ps := c + t * x + 1 / lam with hps
  have hps0 : 0 < ps := by rw [hps]; positivity
  -- strict optimality of `ps`
  have key : ∀ q, q ≠ ps → spatialProfit (fun q => K * Real.exp (-(lam * q))) c t x q <
      spatialProfit (fun q => K * Real.exp (-(lam * q))) c t x ps := by
    intro q hq
    unfold spatialProfit
    have hu : lam * (q - m) - 1 ≠ 0 := by
      intro h0
      apply hq
      rw [hps]
      field_simp at h0 ⊢
      linarith
    have h := Real.add_one_lt_exp hu
    have he : Real.exp (lam * (q - m) - 1) * Real.exp (-(lam * q)) =
        Real.exp (-(lam * ps)) := by
      rw [← Real.exp_add, hps]
      congr 1
      field_simp
      ring
    have hE : 0 < Real.exp (-(lam * q)) := Real.exp_pos _
    have h2 := mul_lt_mul_of_pos_right h hE
    rw [he] at h2
    have h3 := mul_lt_mul_of_pos_left h2 (div_pos hK hlam)
    have e1 : (q - t * x - c) * (K * Real.exp (-(lam * q))) =
        K / lam * ((lam * (q - m) - 1 + 1) * Real.exp (-(lam * q))) := by
      rw [hm]; field_simp; ring
    have e2 : (ps - t * x - c) * (K * Real.exp (-(lam * ps))) =
        K / lam * Real.exp (-(lam * ps)) := by
      rw [hps]; field_simp; ring
    rw [e1, e2]
    exact h3
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun y => by ring⟩
  · by_contra hne
    exact absurd (hp.2 ps hps0) (not_le.2 (key p hne))
  · rw [hp]
    refine ⟨hps0, fun q _ => ?_⟩
    rcases eq_or_ne q ps with h | h
    · rw [h]
    · exact (key q h).le
  · simpa using ((hasDerivAt_id x).const_mul t).const_add c |>.add_const (1 / lam)

/-- The linear-demand profit `(P − m)·max(0, a − bP)` is maximised exactly at
`P* = (a/b + m)/2` when `a − bm > 0`, where the demand and the profit are positive. -/
theorem sv_linear_max {a b m : ℝ} (hb : 0 < b) (hv : 0 < a - b * m) :
    0 < a - b * ((a / b + m) / 2) ∧ 0 < ((a / b + m) / 2 - m) * (a - b * ((a / b + m) / 2)) ∧
      ∀ P, P ≠ (a / b + m) / 2 →
        (P - m) * max 0 (a - b * P) < ((a / b + m) / 2 - m) * (a - b * ((a / b + m) / 2)) := by
  set ps := (a / b + m) / 2 with hps
  have ha : a = b * (2 * ps - m) := by rw [hps]; field_simp; ring
  have hd : 0 < ps - m := by
    have : 0 < b * (ps - m) := by nlinarith
    exact pos_of_mul_pos_right this hb.le
  have hdem : 0 < a - b * ps := by rw [ha]; nlinarith
  have hopt : (ps - m) * (a - b * ps) = b * (ps - m) ^ 2 := by rw [ha]; ring
  refine ⟨hdem, by rw [hopt]; positivity, fun P hP => ?_⟩
  rw [hopt]
  rcases le_total (a - b * P) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h, ha]
    have : 0 < (P - ps) ^ 2 := by
      have : P - ps ≠ 0 := sub_ne_zero.2 hP
      positivity
    nlinarith

/-- **Claim** (Tirole, §3.2.3.1, p. 140), linear demand `D(p) = max(0, a − bp)` (`a, b > 0`),
at a distance `x ≥ 0` where the customers are worth serving (`a − b(c + tx) > 0`). The unique
optimal delivered price is `p(x) = (a/b + c + tx)/2`; hence `dp = t dx/2` (the consumer does not
pay the full transportation cost: freight absorption), and the f.o.b. price `p(x) − tx` is
strictly decreasing in `x` when `t > 0` (discrimination against the nearest customers). -/
theorem claim_3_2_3_1_c {a b c t x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hv : 0 < a - b * (c + t * x)) :
    (∀ p, IsSpatialPrice (fun q => max 0 (a - b * q)) c t x p ↔
      p = (a / b + c + t * x) / 2) ∧
      HasDerivAt (fun y => (a / b + c + t * y) / 2) (t / 2) x ∧
      (0 < t → StrictAnti (fun y => (a / b + c + t * y) / 2 - t * y)) := by
  obtain ⟨_, _, hlt⟩ := sv_linear_max hb hv
  have hps : (a / b + (c + t * x)) / 2 = (a / b + c + t * x) / 2 := by ring
  rw [hps] at hlt
  set ps := (a / b + c + t * x) / 2 with hpsd
  have hps0 : 0 < ps := by rw [hpsd]; have := div_pos ha hb; positivity
  have key : ∀ q, q ≠ ps → spatialProfit (fun q => max 0 (a - b * q)) c t x q <
      spatialProfit (fun q => max 0 (a - b * q)) c t x ps := by
    intro q hq
    have h := hlt q hq
    have hpos : 0 < a - b * ps := by
      obtain ⟨h1, _, _⟩ := sv_linear_max hb hv
      rw [hps] at h1
      exact h1
    unfold spatialProfit
    simp only
    rw [max_eq_right hpos.le]
    have e1 : q - t * x - c = q - (c + t * x) := by ring
    have e2 : ps - t * x - c = ps - (c + t * x) := by ring
    rw [e1, e2]
    exact h
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun htp => ?_⟩
  · by_contra hne
    exact absurd (hp.2 ps hps0) (not_le.2 (key p hne))
  · rw [hp]
    refine ⟨hps0, fun q _ => ?_⟩
    rcases eq_or_ne q ps with h | h
    · rw [h]
    · exact (key q h).le
  · have := (((hasDerivAt_id x).const_mul t).const_add (a / b + c)).div_const 2
    simpa [add_assoc] using this
  · intro y z hyz
    simp only
    nlinarith

/-- **Claim** (Tirole, §3.2.3.1, p. 140), constant-elasticity demand `D(p) = Kp^{-ε}`
(`K > 0`, `ε > 1`), unit cost `c > 0`. The unique optimal delivered price at distance `x ≥ 0`
is `p(x) = (c + tx)/(1 − 1/ε)`; hence `dp = t dx/(1 − 1/ε)`, which exceeds `t dx` when
`t > 0`, and the f.o.b. price `p(x) − tx` is strictly increasing in `x` (discrimination against
the farthest customers). The existence part is Ch. 1's `TIO.Monopoly.cePm_isMonopolyPrice`, the
uniqueness the constant-Lerner-index rule `TIO.Monopoly.claim_1_1_1_1_b` (both imported). -/
theorem claim_3_2_3_1_d {K ε c t x : ℝ} (hK : 0 < K) (hε : 1 < ε) (hc : 0 < c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) :
    (∀ p, IsSpatialPrice (fun q => K * q ^ (-ε)) c t x p ↔ p = (c + t * x) / (1 - 1 / ε)) ∧
      HasDerivAt (fun y => (c + t * y) / (1 - 1 / ε)) (t / (1 - 1 / ε)) x ∧
      (0 < t → t < t / (1 - 1 / ε) ∧
        StrictMono (fun y => (c + t * y) / (1 - 1 / ε) - t * y)) := by
  have hε0 : 0 < ε := by linarith
  have h1ε : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one hε0).2 hε
    linarith
  have h1ε' : 1 - 1 / ε < 1 := by
    have : 0 < 1 / ε := by positivity
    linarith
  set m := c + t * x with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  have hcePm : Monopoly.cePm ε m = m / (1 - 1 / ε) := by
    unfold Monopoly.cePm; field_simp
  obtain ⟨hpm, hmax⟩ := Monopoly.cePm_isMonopolyPrice hε hm0
  rw [hcePm] at hpm hmax
  have hsp : ∀ q, spatialProfit (fun q => K * q ^ (-ε)) c t x q = K * ((q - m) * q ^ (-ε)) :=
    fun q => by unfold spatialProfit; rw [hm]; ring
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun htp => ⟨?_, ?_⟩⟩
  · have hmon := ((claim_3_2_3_1_a _ c t x p).2).1 hp
    have hC : HasDerivAt (fun q => (c + t * x) * q) (c + t * x) (K * p ^ (-ε)) := by
      simpa using (hasDerivAt_id (K * p ^ (-ε))).const_mul (c + t * x)
    have h := Monopoly.claim_1_1_1_1_b hK hε0 hmon hC
    have hp0 := hp.1
    rw [← hm] at h
    field_simp at h
    rw [eq_div_iff h1ε.ne']
    field_simp
    linarith
  · rw [hp]
    refine ⟨hpm, fun q hq => ?_⟩
    rw [hsp, hsp]
    exact mul_le_mul_of_nonneg_left (hmax q hq) hK.le
  · simpa using (((hasDerivAt_id x).const_mul t).const_add c).div_const (1 - 1 / ε)
  · rw [lt_div_iff₀ h1ε]
    nlinarith
  · intro y z hyz
    simp only
    have h2 : t * (z - y) < t * (z - y) / (1 - 1 / ε) := by
      rw [lt_div_iff₀ h1ε]
      have : 0 < t * (z - y) := mul_pos htp (by linarith)
      nlinarith
    have e : (c + t * z) / (1 - 1 / ε) - (c + t * y) / (1 - 1 / ε) =
        t * (z - y) / (1 - 1 / ε) := by field_simp; ring
    linarith

/-- A delivered-price schedule `P` on `x ≥ 0` is immune to arbitrage when the arbitrageurs can
use the monopolist's transport technology (cost `t` per unit and unit distance): no customer can
buy at `x` and ship to `y` more cheaply than the delivered price at `y`. -/
def IsArbitrageProof (P : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → P y ≤ P x + t * |y - x|

/-- **Claim** (Tirole, §3.2.3.1, p. 140). If the transport technology used by the monopolist is
commonly available, arbitrage invalidates the constant-elasticity schedule (customers near the
factory buy and resell farther away), while freight absorption (linear demand) is immune to
arbitrage, and so is the uniform f.o.b. schedule of exponential demand. The schedules are the
optimal ones of `claim_3_2_3_1_b`, `claim_3_2_3_1_c`, `claim_3_2_3_1_d`. -/
theorem claim_3_2_3_1_e {a b c t lam ε : ℝ} (ht : 0 ≤ t) (hε : 1 < ε) :
    IsArbitrageProof (fun x => c + t * x + 1 / lam) t ∧
      IsArbitrageProof (fun x => (a / b + c + t * x) / 2) t ∧
      (0 < t → 0 < c → ¬ IsArbitrageProof (fun x => (c + t * x) / (1 - 1 / ε)) t) := by
  refine ⟨fun x y _ _ => ?_, fun x y _ _ => ?_, fun htp hc hA => ?_⟩
  · have := le_abs_self (y - x)
    have := mul_le_mul_of_nonneg_left this ht
    simp only
    linarith
  · have h1 := le_abs_self (y - x)
    have h2 := abs_nonneg (y - x)
    have := mul_le_mul_of_nonneg_left h1 ht
    have := mul_nonneg ht h2
    simp only
    linarith
  · have hε0 : 0 < ε := by linarith
    have h1ε : 0 < 1 - 1 / ε := by
      have : 1 / ε < 1 := (div_lt_one hε0).2 hε
      linarith
    have h1ε' : 1 - 1 / ε < 1 := by
      have : 0 < 1 / ε := by positivity
      linarith
    have h := hA 0 1 le_rfl zero_le_one
    simp only [mul_zero, add_zero, sub_zero, abs_one, mul_one] at h
    rw [add_div] at h
    have : t < t / (1 - 1 / ε) := by rw [lt_div_iff₀ h1ε]; nlinarith
    linarith

/-! ### Exercise 3.2 -/

/-- The profit from the customers at `x` at the f.o.b. price `p` when the customer pays the
transport (linear demand `max(0, a − b(p + tx))`) (Tirole, Exercise 3.2, p. 141; Answers,
p. 163). -/
def fobProfit (a b c t x p : ℝ) : ℝ := (p - c) * max 0 (a - b * (p + t * x))

/-- The profit from a uniform f.o.b. price `p̄`, customers uniform on `[0, 1]`:
`∫₀¹ (p̄ − c) max(0, a − b(p̄ + tx)) dx` (Tirole, Answers, p. 163). -/
noncomputable def uniformFobProfit (a b c t p : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, fobProfit a b c t x p

/-- **Exercise 3.2 (i)** (Tirole, p. 141; Answers, p. 163). With discrimination, at each
`x` where the customers are worth serving (`a − b(c + tx) > 0`), the unique optimal f.o.b.
price is `p(x) = a/2b + c/2 − tx/2`; the delivered price is `a/2b + c/2 + tx/2`, which rises by
`t dx/2` (50 percent freight absorption). -/
theorem exercise_3_2_i {a b c t x : ℝ} (hb : 0 < b) (hv : 0 < a - b * (c + t * x)) :
    (∀ p, p ≠ a / (2 * b) + c / 2 - t * x / 2 →
      fobProfit a b c t x p < fobProfit a b c t x (a / (2 * b) + c / 2 - t * x / 2)) ∧
      (a / (2 * b) + c / 2 - t * x / 2) + t * x = a / (2 * b) + c / 2 + t * x / 2 ∧
      HasDerivAt (fun y => a / (2 * b) + c / 2 + t * y / 2) (t / 2) x := by
  have hv' : 0 < (a - b * t * x) - b * c := by linarith
  obtain ⟨hdem, _, hlt⟩ := sv_linear_max hb hv'
  have hps : ((a - b * t * x) / b + c) / 2 = a / (2 * b) + c / 2 - t * x / 2 := by
    field_simp; ring
  rw [hps] at hdem hlt
  refine ⟨fun p hp => ?_, by ring, ?_⟩
  · have h := hlt p hp
    unfold fobProfit
    have e : ∀ q, a - b * (q + t * x) = a - b * t * x - b * q := fun q => by ring
    rw [e, e, max_eq_right hdem.le]
    exact h
  · have := ((hasDerivAt_id x).const_mul t).div_const 2 |>.const_add (a / (2 * b) + c / 2)
    simpa using this

/-- When the whole market is served at `p̄` (`a − b(p̄ + t) ≥ 0`, `t ≥ 0`), the uniform f.o.b.
profit is `(p̄ − c)(a − bp̄ − bt/2)` (Tirole, Answers, p. 163). -/
theorem uniformFobProfit_eq {a b c t p : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hw : 0 ≤ a - b * (p + t)) :
    uniformFobProfit a b c t p = (p - c) * (a - b * p - b * t / 2) := by
  unfold uniformFobProfit fobProfit
  have hcongr : Set.EqOn (fun x => (p - c) * max 0 (a - b * (p + t * x)))
      (fun x => (p - c) * (a - b * p) - ((p - c) * b * t) * x) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1 : t * x ≤ t := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ a - b * (p + t * x) := by nlinarith
    simp only
    rw [max_eq_right h2]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  · simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- **Exercise 3.2 (ii)** (Tirole, p. 141; Answers, p. 163). With competitive transport at
unit cost `t ≥ 0`, among the uniform f.o.b. prices that serve the whole market the optimal one
is `p̄ = a/2b + c/2 − t/4` (provided it serves the whole market itself); the delivered price is
`p̄ + tx = a/2b + c/2 + tx − t/4`. -/
theorem exercise_3_2_ii {a b c t : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hw : 0 ≤ a - b * ((a / (2 * b) + c / 2 - t / 4) + t)) :
    ∀ p, 0 ≤ a - b * (p + t) →
      uniformFobProfit a b c t p ≤ uniformFobProfit a b c t (a / (2 * b) + c / 2 - t / 4) := by
  intro p hp
  rw [uniformFobProfit_eq ht hb hp, uniformFobProfit_eq ht hb hw]
  have ha : a = b * (2 * (a / (2 * b))) := by field_simp
  set A := a / (2 * b)
  rw [ha]
  nlinarith [sq_nonneg (p - (A + c / 2 - t / 4)), hb]

/-- **Exercise 3.2 (ii)**, cross-subsidisation (Tirole, p. 141; Answers, p. 163). The uniform
delivered price minus the discriminatory one is `t(x − 1/2)/2`: under discrimination the
delivered price is higher for `x < 1/2` and lower for `x > 1/2`, so uniform pricing involves a
cross-subsidisation from distant customers to local ones. The uniform f.o.b. price is the
average over `[0, 1]` of the discriminatory f.o.b. prices. -/
theorem exercise_3_2_ii_cross (a b c t x : ℝ) :
    ((a / (2 * b) + c / 2 - t / 4) + t * x) - ((a / (2 * b) + c / 2 - t * x / 2) + t * x) =
      t * (x - 1 / 2) / 2 ∧
      (0 < t → (x < 1 / 2 → (a / (2 * b) + c / 2 - t / 4) + t * x <
          (a / (2 * b) + c / 2 - t * x / 2) + t * x) ∧
        (1 / 2 < x → (a / (2 * b) + c / 2 - t * x / 2) + t * x <
          (a / (2 * b) + c / 2 - t / 4) + t * x)) ∧
      ∫ y in (0 : ℝ)..1, (a / (2 * b) + c / 2 - t * y / 2) = a / (2 * b) + c / 2 - t / 4 := by
  refine ⟨by ring, fun htp => ⟨fun hx => by nlinarith, fun hx => by nlinarith⟩, ?_⟩
  have e : (fun y : ℝ => a / (2 * b) + c / 2 - t * y / 2) =
      fun y => (a / (2 * b) + c / 2) - (t / 2) * y := by
    funext y; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- **Exercise 3.2 (iii)**, who is served under discrimination (Tirole, p. 141). At the optimal
discriminatory f.o.b. price the customers at `x` buy a positive quantity if
`a − b(c + tx) > 0`; if `a − b(c + tx) ≤ 0`, every profit-maximising f.o.b. price sells
nothing there. -/
theorem exercise_3_2_iii_served {a b c t x : ℝ} (hb : 0 < b) :
    (0 < a - b * (c + t * x) →
      0 < a - b * ((a / (2 * b) + c / 2 - t * x / 2) + t * x)) ∧
      (a - b * (c + t * x) ≤ 0 → ∀ p, (∀ q, fobProfit a b c t x q ≤ fobProfit a b c t x p) →
        max 0 (a - b * (p + t * x)) = 0) := by
  refine ⟨fun hv => ?_, fun hv p hp => ?_⟩
  · have e : a - b * ((a / (2 * b) + c / 2 - t * x / 2) + t * x) =
        (a - b * (c + t * x)) / 2 := by field_simp; ring
    rw [e]; linarith
  · have h0 := hp c
    unfold fobProfit at h0
    rw [sub_self, zero_mul] at h0
    rcases le_or_gt (a - b * (p + t * x)) 0 with h | h
    · exact max_eq_left h
    · exfalso
      rw [max_eq_right h.le] at h0
      have hpc : p < c := by nlinarith
      nlinarith

/-- The integrand of the uniform f.o.b. profit is continuous in the location. -/
theorem fobProfit_continuous (a b c t p : ℝ) : Continuous (fun x => fobProfit a b c t x p) := by
  unfold fobProfit
  fun_prop

/-- **Exercise 3.2 (iii)** (Tirole, p. 141; Answers, p. 163), precise version. Let `b, t > 0`
and let the nearest customers be worth serving (`a − bc > 0`). Every optimal uniform f.o.b.
price `p̄` (maximising `uniformFobProfit` over all prices) exceeds `c`; hence every customer
served under uniform pricing is served under discrimination (`exercise_3_2_iii_served`), and if
uniform pricing leaves some customer in `[0, 1]` unserved, some customer in `[0, 1]` is served
under discrimination but not under uniform pricing. Discrimination serves the larger market. -/
theorem exercise_3_2_iii {a b c t p : ℝ} (hb : 0 < b) (ht : 0 < t) (hv : 0 < a - b * c)
    (hopt : ∀ q, uniformFobProfit a b c t q ≤ uniformFobProfit a b c t p) :
    c < p ∧ (∀ x, 0 < a - b * (p + t * x) → 0 < a - b * (c + t * x)) ∧
      ((∃ x ∈ Set.Icc (0 : ℝ) 1, a - b * (p + t * x) ≤ 0) →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < a - b * (c + t * x) ∧ a - b * (p + t * x) ≤ 0) := by
  have hcp : c < p := by
    by_contra hle'
    have hle := not_lt.1 hle'
    have hU : uniformFobProfit a b c t p ≤ 0 := by
      unfold uniformFobProfit
      have h := intervalIntegral.integral_mono_on zero_le_one
        ((fobProfit_continuous a b c t p).intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) (fun x _ => by
          unfold fobProfit
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _))
      simpa using h
    set δ := (a - b * c) / (2 * b) with hδ
    have hδ0 : 0 < δ := div_pos hv (by positivity)
    have hbδ : b * δ = (a - b * c) / 2 := by rw [hδ]; field_simp
    set s := min 1 ((a - b * c) / (4 * b * t)) with hs
    have hs0 : 0 < s := lt_min one_pos (div_pos hv (by positivity))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hst : b * t * s ≤ (a - b * c) / 4 := by
      have h1 : s ≤ (a - b * c) / (4 * b * t) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hb ht).le
      have e : b * t * ((a - b * c) / (4 * b * t)) = (a - b * c) / 4 := by field_simp
      linarith
    have hint := fun u v =>
      (fobProfit_continuous a b c t (c + δ)).intervalIntegrable (μ := volume) u v
    have hpos : 0 < uniformFobProfit a b c t (c + δ) := by
      unfold uniformFobProfit
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
      have h2 : 0 ≤ ∫ x in s..1, fobProfit a b c t x (c + δ) := by
        refine intervalIntegral.integral_nonneg hs1 (fun x _ => ?_)
        unfold fobProfit
        exact mul_nonneg (by linarith) (le_max_left _ _)
      have h1 : ∫ _ in (0 : ℝ)..s, δ * ((a - b * c) / 4) ≤
          ∫ x in (0 : ℝ)..s, fobProfit a b c t x (c + δ) := by
        refine intervalIntegral.integral_mono_on hs0.le intervalIntegrable_const (hint 0 s)
          (fun x hx => ?_)
        unfold fobProfit
        have hx1 : b * t * x ≤ b * t * s := mul_le_mul_of_nonneg_left hx.2 (by positivity)
        have hy : (a - b * c) / 4 ≤ a - b * (c + δ + t * x) := by nlinarith
        have := le_trans hy (le_max_right 0 _)
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left this hδ0.le
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have : 0 < s * (δ * ((a - b * c) / 4)) := by positivity
      linarith
    linarith [hopt (c + δ)]
  refine ⟨hcp, fun x hx => by nlinarith, fun ⟨x0, hx0, hy0⟩ => ?_⟩
  rcases le_or_gt (a - b * p) 0 with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hv, by simpa using h⟩
  · refine ⟨(a - b * p) / (b * t), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx0.2 (mul_pos hb ht).le]
    · have e : a - b * (c + t * ((a - b * p) / (b * t))) = b * (p - c) := by
        field_simp; ring
      rw [e]; nlinarith
    · have e : a - b * (p + t * ((a - b * p) / (b * t))) = 0 := by
        field_simp; ring
      rw [e]

/-- **Exercise 3.2 (iii)**, the Answers' remark (Tirole, p. 163): the delivered price for the
customer at `x = 1` is higher by `t/4` under the uniform f.o.b. price of (ii) than under
discrimination, so his demand is lower by `bt/4`. -/
theorem exercise_3_2_iii_hint (a b c t : ℝ) :
    ((a / (2 * b) + c / 2 - t / 4) + t * 1) - ((a / (2 * b) + c / 2 - t * 1 / 2) + t * 1) =
      t / 4 ∧
      (a - b * ((a / (2 * b) + c / 2 - t * 1 / 2) + t * 1)) -
        (a - b * ((a / (2 * b) + c / 2 - t / 4) + t * 1)) = b * t / 4 := by
  constructor <;> ring

/-! ### Vertical controls as an instrument of discrimination (§3.2.3.2) -/

/-- **Claim** (Tirole, §3.2.3.2, p. 141). Competitive downstream industries `i` with one-for-one
technology price their final goods at the input price, so the monopolist in effect sells to the
final consumers, with demands `Kᵢp^{-εᵢ}` (`Kᵢ > 0`, `εᵢ > 1`), at unit cost `c > 0`. The
input prices `pᵢ` are optimal (`IsDiscriminatoryOptimum`) if and only if
`pᵢ = c/(1 − 1/εᵢ)` for every `i`. Optimality uses Ch. 1's `TIO.Monopoly.cePm_isMonopolyPrice`,
uniqueness the inverse elasticity rule `claim_3_2_1_a`. -/
theorem claim_3_2_3_2_a {ι : Type*} [Fintype ι] {K ε : ι → ℝ} {c : ℝ} (hK : ∀ i, 0 < K i)
    (hε : ∀ i, 1 < ε i) (hc : 0 < c) (p : ι → ℝ) :
    IsDiscriminatoryOptimum (fun i q => K i * q ^ (-ε i)) (fun q => c * q) p ↔
      ∀ i, p i = c / (1 - 1 / ε i) := by
  have h1ε : ∀ i, 0 < 1 - 1 / ε i := fun i => by
    have : 1 / ε i < 1 := (div_lt_one (by linarith [hε i])).2 (hε i)
    linarith
  have hce : ∀ i, Monopoly.cePm (ε i) c = c / (1 - 1 / ε i) := fun i => by
    have : ε i - 1 ≠ 0 := by linarith [hε i]
    have : ε i ≠ 0 := by linarith [hε i]
    unfold Monopoly.cePm; field_simp
  constructor
  · intro hopt i
    have hp := hopt.1
    have hD : ∀ j, HasDerivAt ((fun i q => K i * q ^ (-ε i)) j)
        (K j * (-ε j * p j ^ (-ε j - 1))) (p j) :=
      fun j => Monopoly.hasDerivAt_constElast (hp j)
    have hC : HasDerivAt (fun q => c * q) c (∑ j, K j * p j ^ (-ε j)) := by
      simpa using (hasDerivAt_id (∑ j, K j * p j ^ (-ε j))).const_mul c
    have hD' : ∀ j, K j * (-ε j * p j ^ (-ε j - 1)) < 0 := fun j => by
      have := Real.rpow_pos_of_pos (hp j) (-ε j - 1)
      have := mul_pos (hK j) (mul_pos (by linarith [hε j] : (0 : ℝ) < ε j) this)
      linarith
    have hpos : ∀ j, 0 < K j * p j ^ (-ε j) := fun j =>
      mul_pos (hK j) (Real.rpow_pos_of_pos (hp j) _)
    have h := claim_3_2_1_a hopt hD hC hD' hpos i
    rw [Monopoly.elasticity_constElast (hK i) (hp i)] at h
    have hpi := hp i
    have hεi : ε i ≠ 0 := by linarith [hε i]
    rw [eq_div_iff (h1ε i).ne']
    field_simp at h ⊢
    linarith
  · intro hp
    have hpos : ∀ i, 0 < p i := fun i => by rw [hp i]; exact div_pos hc (h1ε i)
    refine ⟨hpos, fun q hq => ?_⟩
    rw [multimarketProfit_crs, multimarketProfit_crs]
    refine Finset.sum_le_sum (fun i _ => ?_)
    obtain ⟨_, hmax⟩ := Monopoly.cePm_isMonopolyPrice (hε i) hc
    rw [hce i] at hmax
    have h := mul_le_mul_of_nonneg_left (hmax (q i) (hq i)) (hK i).le
    rw [hp i]
    linarith

/-- **Claim** (Tirole, §3.2.3.2, p. 141). With two downstream industries and `ε₂ > ε₁ > 1`, the
optimal input prices satisfy `p₂* = c/(1 − 1/ε₂) < p₁* = c/(1 − 1/ε₁)` (industries indexed
`0, 1` for `1, 2`). -/
theorem claim_3_2_3_2_b {K ε : Fin 2 → ℝ} {c : ℝ} {p : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hε : ∀ i, 1 < ε i) (hc : 0 < c) (h12 : ε 0 < ε 1)
    (hopt : IsDiscriminatoryOptimum (fun i q => K i * q ^ (-ε i)) (fun q => c * q) p) :
    p 1 = c / (1 - 1 / ε 1) ∧ p 0 = c / (1 - 1 / ε 0) ∧ p 1 < p 0 := by
  have h := (claim_3_2_3_2_a hK hε hc p).1 hopt
  refine ⟨h 1, h 0, ?_⟩
  rw [h 0, h 1]
  have h1ε : 0 < 1 - 1 / ε 0 := by
    have : 1 / ε 0 < 1 := (div_lt_one (by linarith [hε 0])).2 (hε 0)
    linarith
  have hinv : 1 / ε 1 < 1 / ε 0 := one_div_lt_one_div_of_lt (by linarith [hε 0]) h12
  exact div_lt_div_of_pos_left hc h1ε (by linarith)

/-- A concrete instance of §3.2.3.2: `K = 1`, `ε₁ = 2`, `ε₂ = 3`, `c = 1`; the prices
`p₁* = 2`, `p₂* = 3/2` are optimal. -/
theorem claim_3_2_3_2_example :
    IsDiscriminatoryOptimum (fun i q => (1 : ℝ) * q ^ (-(![2, 3] : Fin 2 → ℝ) i))
      (fun q => 1 * q) ![2, 3 / 2] := by
  refine (claim_3_2_3_2_a (K := fun _ => 1) (fun _ => one_pos) (fun i => ?_) one_pos _).2
    (fun i => ?_)
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

end TIO.PriceDiscrimination
