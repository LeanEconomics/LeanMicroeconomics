/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.CircularCity

/-!
# The circular city: the kinked equilibrium (Exercise 7.4)

Tirole, *The Theory of Industrial Organization*, §7.1.2.1, Exercise 7.4, p. 285 (Answer, p. 301:
"See Salop 1979"), in the model of `TIOProductDifferentiation.CircularCity`.

When `f ≥ f̄ = 4(s̄ − c)²/(9t)` the competitive Salop equilibrium of §7.1.2.1 no longer covers
the market. The exercise asks for an equilibrium in which firms charge `p̄ = s̄ − t/(2n)`, the
price at which the consumer halfway between two firms is just indifferent between buying and
not buying.

* `exercise_7_4_a`: the residual demand of firm `i` when its rivals charge `p̄`: competitive
  branch `(p̄ + t/n − pᵢ)/t`, local-monopoly branch `2(s̄ − pᵢ)/t`, zero above `s̄`.
* `exercise_7_4_b`: the kink at `p̄`: one-sided derivatives `−1/t` and `−2/t`.
* `exercise_7_4_c`: the isoprofit/demand picture's content: `p̄` is a (global) best response
  iff `t/(2n) ≤ p̄ − c ≤ t/n`.
* `exercise_7_4`: with free entry (zero profit), `f ≥ f̄` and `n ≥ t/(s̄ − c)` the kinked
  price is an equilibrium with zero profit and every consumer served; `exercise_7_4_instance`.
* `exercise_7_4_d`: `nᶜ`, `pᶜ` as functions of `f` and `t` (real `n`), and uniqueness.
* `exercise_7_4_e`: the "counterintuitive" comparative statics: `pᶜ` falls with `f` and with
  `t`, and `nᶜ` falls with `t` (contrast `claim_7_1_m`). The explanation is verbal.

Departures (see `docs/corrections.md`): "small enough that the market remains covered" is pinned
down as `f ≤ (s̄ − c)²/(2t)` together with the larger zero-profit root `n ≥ t/(s̄ − c)`; the
isoprofit curve (graphical) is replaced by the best-response characterisation.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-- The kinked price `p̄ = s̄ − t/(2n)` (Tirole, Exercise 7.4, p. 285). -/
noncomputable def kinkPrice (sbar t : ℝ) (n : ℕ) : ℝ := sbar - t / (2 * n)

/-- **Exercise 7.4** (Tirole, p. 285), residual demand. When the other firms charge
`p̄ = s̄ − t/(2n)`, firm `i`'s demand `Dᵢ(pᵢ | p₋ᵢ)` is `(p̄ + t/n − pᵢ)/t` for
`p̄ − t/n < pᵢ ≤ p̄` (it competes with its neighbours), `2(s̄ − pᵢ)/t` for `p̄ ≤ pᵢ ≤ s̄`
(local monopoly: the marginal consumers drop out of the market rather than switch), and `0`
for `pᵢ ≥ s̄`. -/
theorem exercise_7_4_a {t sbar q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    (kinkPrice sbar t n - t / n < q → q ≤ kinkPrice sbar t n →
      salopDemand (linT t) sbar n q (kinkPrice sbar t n) =
        (kinkPrice sbar t n + t / n - q) / t) ∧
    (kinkPrice sbar t n ≤ q → q ≤ sbar →
      salopDemand (linT t) sbar n q (kinkPrice sbar t n) = 2 * (sbar - q) / t) ∧
    (sbar ≤ q → salopDemand (linT t) sbar n q (kinkPrice sbar t n) = 0) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / (2 * n) := by positivity
  have hta : t / n = 2 * (t / (2 * n)) := by field_simp
  have h1n : (1 : ℝ) / n = 2 * (t / (2 * n)) / t := by field_simp
  unfold kinkPrice
  refine ⟨fun h1 h2 => claim_7_1_k_demand ht hn h1 (by linarith) (by linarith),
    fun h1 h2 => ?_, fun h1 => ?_⟩
  · have hr0 : 0 ≤ (sbar - q) / t := div_nonneg (by linarith) ht.le
    have hr1 : (sbar - q) / t ≤ 1 / n := by
      rw [h1n]; exact div_le_div_of_nonneg_right (by linarith) ht.le
    have htr : t * ((sbar - q) / t) = sbar - q := by field_simp
    rw [salop_demand_eq (linT_mono ht.le) hn hr0 hr1 ?_ ?_]
    · ring
    · rintro s ⟨_, hs1⟩
      have := mul_le_mul_of_nonneg_left hs1 ht.le
      simp only [linT]
      have : t * (1 / n - s) = t / n - t * s := by ring
      constructor <;> linarith
    · intro s _ hs _
      simp only [linT] at hs
      rw [le_div_iff₀ ht]; linarith
  · have hup := salop_demand_le (linT_mono ht.le) hn (q := q) (p := sbar - t / (2 * n))
      (sbar := sbar) (r := (sbar - q) / t) (fun s _ hs _ => by
        simp only [linT] at hs; rw [le_div_iff₀ ht]; linarith)
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le), mul_zero] at hup
    exact le_antisymm hup (salopDemand_nonneg _ _ _ _ _)

/-- **Exercise 7.4** (Tirole, p. 285), the kink. The residual demand is continuous at
`p̄ = s̄ − t/(2n)` with value `1/n`, has left derivative `−1/t` and right derivative `−2/t`
there: it is kinked (steeper above `p̄`). -/
theorem exercise_7_4_b {t sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    salopDemand (linT t) sbar n (kinkPrice sbar t n) (kinkPrice sbar t n) = 1 / n ∧
      HasDerivWithinAt (fun q => salopDemand (linT t) sbar n q (kinkPrice sbar t n)) (-1 / t)
        (Set.Iic (kinkPrice sbar t n)) (kinkPrice sbar t n) ∧
      HasDerivWithinAt (fun q => salopDemand (linT t) sbar n q (kinkPrice sbar t n)) (-2 / t)
        (Set.Ici (kinkPrice sbar t n)) (kinkPrice sbar t n) ∧
      (-2 / t < -1 / t) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have ha : 0 < t / (2 * n) := by positivity
  set pb := kinkPrice sbar t n with hpb
  have hpbs : pb < sbar := by rw [hpb, kinkPrice]; linarith
  have hA := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).1
  have hB := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.1
  have hD : salopDemand (linT t) sbar n pb pb = 1 / n := by
    rw [hA pb (by linarith) le_rfl]; field_simp; ring
  refine ⟨hD, ?_, ?_, by rw [div_lt_div_iff_of_pos_right ht]; norm_num⟩
  · have hg : HasDerivAt (fun q => (pb + t / n - q) / t) (-1 / t) pb :=
      ((hasDerivAt_id' pb).const_sub (pb + t / n)).div_const t
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hD]; field_simp; ring)
    filter_upwards [Ioc_mem_nhdsLE (show pb - t / n < pb by linarith)] with q hq
    exact hA q hq.1 hq.2
  · have hg : HasDerivAt (fun q => 2 * (sbar - q) / t) (-2 / t) pb := by
      have := (((hasDerivAt_id' pb).const_sub sbar).const_mul 2).div_const t
      convert this using 1; ring
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hpbs] with q hq
      exact hB q hq.1 hq.2.le
    · rw [hD, hpb, kinkPrice]; field_simp; ring

/-- A best response at `p̄` gives the profit comparison with any deviation `q`. -/
theorem kink_br_ineq {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (h : IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n)
      (kinkPrice sbar t n)) (q : ℝ) :
    (q - c) * salopDemand (linT t) sbar n q (kinkPrice sbar t n) ≤
      (kinkPrice sbar t n - c) * (1 / n) := by
  have hq := h q
  unfold salopProfit at hq
  rw [(exercise_7_4_b (sbar := sbar) ht hn).1] at hq
  linarith

/-- **Exercise 7.4** (Tirole, p. 285), best response at the kink. (The exercise asks to draw
the isoprofit curve in the `(Dᵢ, pᵢ)` space; its content is that the isoprofit curve through
the kink stays above the residual demand curve.) Precisely: `p̄ = s̄ − t/(2n)` is a global best
response of firm `i` to rivals charging `p̄` iff `t/(2n) ≤ p̄ − c ≤ t/n`, i.e. iff the left
derivative of profit at the kink is `≥ 0` and the right derivative `≤ 0`. -/
theorem exercise_7_4_c {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n) (kinkPrice sbar t n) ↔
      t / (2 * n) ≤ kinkPrice sbar t n - c ∧ kinkPrice sbar t n - c ≤ t / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / (2 * n) := by positivity
  have hta : t / n = 2 * (t / (2 * n)) := by field_simp
  have h1n : (1 : ℝ) / n = 2 * (t / (2 * n)) / t := by field_simp
  have hA := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).1
  have hB := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.1
  have hC := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.2
  have hsb : sbar = kinkPrice sbar t n + t / (2 * n) := by rw [kinkPrice]; ring
  set pb := kinkPrice sbar t n
  set a := t / (2 * n)
  -- the competitive and monopoly branches, multiplied by `t`
  have brA : ∀ q, pb - t / n < q → q ≤ pb →
      ((q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) ↔
        (q - c) * (pb + 2 * a - q) ≤ (pb - c) * (2 * a)) := by
    intro q h1 h2
    rw [hA q h1 h2, h1n, hta,
      show (q - c) * ((pb + 2 * a - q) / t) = (q - c) * (pb + 2 * a - q) / t by ring,
      show (pb - c) * (2 * a / t) = (pb - c) * (2 * a) / t by ring,
      div_le_div_iff_of_pos_right ht]
  have brB : ∀ q, pb ≤ q → q ≤ sbar →
      ((q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) ↔
        (q - c) * (pb + a - q) ≤ (pb - c) * a) := by
    intro q h1 h2
    rw [hB q h1 h2, h1n,
      show (q - c) * (2 * (sbar - q) / t) = (q - c) * (2 * (sbar - q)) / t by ring,
      show (pb - c) * (2 * a / t) = (pb - c) * (2 * a) / t by ring,
      div_le_div_iff_of_pos_right ht, hsb]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hbr := kink_br_ineq ht hn h
    by_contra hcon
    rcases not_and_or.1 hcon with h1 | h1
    · push Not at h1
      set δ := min ((a - (pb - c)) / 2) a
      have hδ0 : 0 < δ := lt_min (by linarith) ha
      have hδ1 : δ ≤ (a - (pb - c)) / 2 := min_le_left _ _
      have hδ2 : δ ≤ a := min_le_right _ _
      have := (brB (pb + δ) (by linarith) (by linarith)).1 (hbr (pb + δ))
      nlinarith
    · push Not at h1
      set δ := min ((pb - c - 2 * a) / 2) a
      have hδ0 : 0 < δ := lt_min (by linarith) ha
      have hδ1 : δ ≤ (pb - c - 2 * a) / 2 := min_le_left _ _
      have hδ2 : δ ≤ a := min_le_right _ _
      have := (brA (pb - δ) (by linarith) (by linarith)).1 (hbr (pb - δ))
      nlinarith
  · rintro ⟨h1, h2⟩ q
    unfold salopProfit
    rw [(exercise_7_4_b (sbar := sbar) ht hn).1]
    suffices (q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) by linarith
    have hD0 := salopDemand_nonneg (linT t) sbar n q pb
    have hR : 0 ≤ (pb - c) * (1 / n) := mul_nonneg (by linarith) (by positivity)
    rcases le_or_gt q (pb - t / n) with hq | hq
    · have := mul_nonpos_of_nonpos_of_nonneg (show q - c ≤ 0 by linarith) hD0
      linarith
    rcases le_or_gt q pb with hq' | hq'
    · rw [brA q hq hq']
      nlinarith [mul_nonneg (sub_nonneg.2 hq') (show 0 ≤ 2 * a - (pb - c) + (pb - q) by linarith)]
    rcases le_or_gt q sbar with hq'' | hq''
    · rw [brB q hq'.le hq'']
      nlinarith [mul_nonneg (sub_nonneg.2 hq'.le) (show 0 ≤ pb - c - a + (q - pb) by linarith)]
    · rw [hC q hq''.le, mul_zero]; exact hR

/-- **Exercise 7.4** (Tirole, p. 285). If `f ≥ f̄ = 4(s̄ − c)²/(9t)` but `f` is small enough
that the market remains covered, there is a free-entry equilibrium in which firms charge
`p = s̄ − t/(2n)`. Precisely: with `n ≥ 2` firms, `n ≥ t/(s̄ − c)` (the larger zero-profit
root) and zero profit `(p̄ − c)/n = f`, the kinked price is a symmetric (global) equilibrium,
every firm serves `1/n` (the market is covered, the halfway consumer being indifferent) and
profit is zero. -/
theorem exercise_7_4 {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (hc : c < sbar)
    (hf : 4 / (9 * t) * (sbar - c) ^ 2 ≤ f) (hnt : t / (sbar - c) ≤ n)
    (hzero : (kinkPrice sbar t n - c) * (1 / n) = f) :
    IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n) (kinkPrice sbar t n) ∧
      salopDemand (linT t) sbar n (kinkPrice sbar t n) (kinkPrice sbar t n) = 1 / n ∧
      salopProfit (linT t) sbar n c f (kinkPrice sbar t n) (kinkPrice sbar t n) = 0 ∧
      kinkPrice sbar t n + linT t (1 / (2 * n)) = sbar := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD := (exercise_7_4_b (sbar := sbar) ht hn).1
  refine ⟨(exercise_7_4_c ht hn).2 ?_, hD, by unfold salopProfit; rw [hD, hzero]; ring,
    by unfold kinkPrice linT; field_simp; ring⟩
  -- with `u = 1/n` and `x = s̄ − c`: `f = xu − tu²/2`, `tu ≤ x`
  set x := sbar - c with hx
  have hx0 : 0 < x := by linarith
  set u := (1 : ℝ) / n with hu
  have hu0 : 0 < u := by positivity
  have hkp : kinkPrice sbar t n - c = x - t * u / 2 := by
    rw [kinkPrice, hx, hu]; field_simp; ring
  have htu : t * u ≤ x := by
    rw [div_le_iff₀ hx0] at hnt
    rw [hu, mul_one_div, div_le_iff₀ hnr]; linarith
  have hf' : f = x * u - t * u ^ 2 / 2 := by rw [← hzero, hkp]; ring
  have h2 : t / (2 * n) = t * u / 2 := by rw [hu]; field_simp
  have h3 : t / n = t * u := by rw [hu]; field_simp
  rw [hkp, h2, h3]
  refine ⟨by linarith, ?_⟩
  by_contra hcon
  push Not at hcon
  -- then `u < 2x/(3t)` and `f < f̄`
  have hf2 : 4 / (9 * t) * x ^ 2 * (9 * t) = 4 * x ^ 2 := by field_simp
  have key : f * (9 * t) - 4 * x ^ 2 = -(9 / 2) * (t * u - 2 / 3 * x) * (t * u - 4 / 3 * x) := by
    rw [hf']; ring
  have : f * (9 * t) - 4 * x ^ 2 < 0 := by
    rw [key]; nlinarith
  have : 4 / (9 * t) * x ^ 2 * (9 * t) ≤ f * (9 * t) :=
    mul_le_mul_of_nonneg_right hf (by positivity)
  linarith

/-- The hypotheses of `exercise_7_4` hold at `t = 1`, `s̄ = 1/2`, `c = 0`, `n = 2`,
`f = 1/8` (where `f̄ = 1/9`). -/
theorem exercise_7_4_instance :
    IsBestResp (salopProfit (linT 1) (1 / 2) 2 0 (1 / 8)) (kinkPrice (1 / 2) 1 2)
      (kinkPrice (1 / 2) 1 2) := by
  refine (exercise_7_4 (c := 0) one_pos le_rfl (by norm_num) ?_ ?_ ?_).1 <;>
    norm_num [kinkPrice]

/-- The kinked free-entry number of firms `nᶜ = ((s̄ − c) + √((s̄ − c)² − 2tf))/(2f)`. -/
noncomputable def kinkNc (sbar c t f : ℝ) : ℝ :=
  ((sbar - c) + √((sbar - c) ^ 2 - 2 * t * f)) / (2 * f)

/-- The kinked free-entry price `pᶜ = (s̄ + c)/2 + √((s̄ − c)² − 2tf)/2`. -/
noncomputable def kinkPc (sbar c t f : ℝ) : ℝ :=
  (sbar + c) / 2 + √((sbar - c) ^ 2 - 2 * t * f) / 2

/-- **Exercise 7.4** (Tirole, p. 285), `nᶜ` and `pᶜ` as functions of `f` and `t` (`n` real).
For `0 < f ≤ (s̄ − c)²/(2t)`: `pᶜ = s̄ − t/(2nᶜ)`, profit `(pᶜ − c)/nᶜ − f = 0`, and if
`f ≥ f̄` the best-response condition `t/(2nᶜ) ≤ pᶜ − c ≤ t/nᶜ` of `exercise_7_4_c` holds.
Conversely `nᶜ` is the only `n > 0` with zero profit at the kinked price and
`t/(2n) ≤ s̄ − t/(2n) − c`. -/
theorem exercise_7_4_d {t c f sbar : ℝ} (ht : 0 < t) (hf : 0 < f) (hc : c < sbar)
    (hcov : 2 * t * f ≤ (sbar - c) ^ 2) :
    0 < kinkNc sbar c t f ∧ kinkPc sbar c t f = sbar - t / (2 * kinkNc sbar c t f) ∧
      (kinkPc sbar c t f - c) * (1 / kinkNc sbar c t f) - f = 0 ∧
      (4 / (9 * t) * (sbar - c) ^ 2 ≤ f → t / (2 * kinkNc sbar c t f) ≤ kinkPc sbar c t f - c ∧
        kinkPc sbar c t f - c ≤ t / kinkNc sbar c t f) ∧
      (∀ n : ℝ, 0 < n → (sbar - t / (2 * n) - c) * (1 / n) = f →
        t / (2 * n) ≤ sbar - t / (2 * n) - c → n = kinkNc sbar c t f) := by
  set x := sbar - c with hx
  have hx0 : 0 < x := by linarith
  set R := √(x ^ 2 - 2 * t * f) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = x ^ 2 - 2 * t * f := Real.sq_sqrt (by linarith)
  have hRx : R < x := by nlinarith [mul_pos ht hf]
  have hprod : (x + R) * (x - R) = 2 * t * f := by nlinarith
  have hnc0 : 0 < kinkNc sbar c t f := by unfold kinkNc; rw [← hx, ← hR]; positivity
  have hnc : kinkNc sbar c t f = (x + R) / (2 * f) := by unfold kinkNc; rw [← hx, ← hR]
  have hpc : kinkPc sbar c t f = c + (x + R) / 2 := by unfold kinkPc; rw [← hx, ← hR, hx]; ring
  have htnc : t / kinkNc sbar c t f = x - R := by
    rw [hnc, div_div_eq_mul_div, div_eq_iff (by positivity)]; linarith
  have ht2nc : t / (2 * kinkNc sbar c t f) = (x - R) / 2 := by
    rw [mul_comm, ← div_div, htnc]
  refine ⟨hnc0, by rw [ht2nc, hpc, hx]; ring, ?_, fun hfb => ?_, fun n hn hz hl => ?_⟩
  · rw [hpc, hnc]; field_simp; ring
  · rw [ht2nc, htnc, hpc]
    refine ⟨by linarith, ?_⟩
    -- `(x + R)/2 ≤ x − R` iff `3R ≤ x` iff `f ≥ f̄`
    have h9 : 4 / (9 * t) * x ^ 2 * (9 * t) = 4 * x ^ 2 := by field_simp
    have : 4 / (9 * t) * x ^ 2 * (9 * t) ≤ f * (9 * t) :=
      mul_le_mul_of_nonneg_right hfb (by positivity)
    have h3R : 3 * R ≤ x := by nlinarith
    linarith
  · set u := 1 / n with hu
    have hu0 : 0 < u := by positivity
    have h2 : t / (2 * n) = t * u / 2 := by rw [hu]; field_simp
    rw [h2] at hz hl
    replace hz : (x - t * u / 2) * u = f := by rw [hx, ← hz]; ring
    replace hl : t * u / 2 ≤ x - t * u / 2 := by rw [hx]; linarith
    -- `(tu − x)² = R²` with `tu ≤ x`
    have hsq : (x - t * u) ^ 2 = R ^ 2 := by rw [hR2, ← hz]; ring
    have hle : 0 ≤ x - t * u := by linarith
    have hxtu : x - t * u = R := by
      have := (sq_eq_sq₀ hle hR0).1 hsq; exact this
    have hn' : n = 1 / u := by rw [hu, one_div_one_div]
    rw [hn', hnc, one_div, inv_eq_iff_eq_inv, inv_div]
    have hxR : 0 < x + R := by linarith
    rw [eq_div_iff hxR.ne']
    have : u * (x + R) * (x - R) = u * (2 * t * f) := by rw [mul_assoc, hprod]
    rw [← hxtu] at this ⊢
    nlinarith

/-- **Exercise 7.4** (Tirole, p. 285), the "counterintuitive" comparative statics. In the
kinked free-entry equilibrium (`0 < f`, `2tf ≤ (s̄ − c)²`) the price `pᶜ` strictly DECREASES
with the fixed cost `f` and with the transport cost `t`, and the number of firms `nᶜ` strictly
decreases with `t` — the opposite of the competitive Salop equilibrium (`claim_7_1_m`). (The
explanation is verbal: the price is pinned down by the halfway consumer's reservation, so
fewer firms, further apart, must charge less.) -/
theorem exercise_7_4_e (c sbar : ℝ) :
    (∀ t : ℝ, 0 < t → StrictAntiOn (fun f => kinkPc sbar c t f)
        {f | 0 < f ∧ 2 * t * f ≤ (sbar - c) ^ 2}) ∧
      (∀ f : ℝ, 0 < f → StrictAntiOn (fun t => kinkPc sbar c t f)
        {t | 0 < t ∧ 2 * t * f ≤ (sbar - c) ^ 2}) ∧
      (∀ f : ℝ, 0 < f → StrictAntiOn (fun t => kinkNc sbar c t f)
        {t | 0 < t ∧ 2 * t * f ≤ (sbar - c) ^ 2}) := by
  refine ⟨fun t ht a _ b hb hab => ?_, fun f hf a _ b hb hab => ?_,
    fun f hf a _ b hb hab => ?_⟩
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * t * b < (sbar - c) ^ 2 - 2 * t * a by nlinarith)
    simp only [kinkPc]; linarith
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * b * f < (sbar - c) ^ 2 - 2 * a * f by nlinarith)
    simp only [kinkPc]; linarith
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * b * f < (sbar - c) ^ 2 - 2 * a * f by nlinarith)
    simp only [kinkNc]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

end TIO.ProductDifferentiation
