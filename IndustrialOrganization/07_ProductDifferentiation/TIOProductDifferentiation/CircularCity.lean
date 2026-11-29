/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductDifferentiation.LinearCity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The circular city (Salop)

Tirole, *The Theory of Industrial Organization*, §7.1.2, pp. 282-285, with Exercise 7.3 and
its Answer (p. 301).

Consumers are uniform with density `1` on a circle of perimeter `1`, have unit demands and gross
surplus `s̄`; `n ≥ 2` firms with unit cost `c` and fixed cost `f` are equally spaced. Firm `i`'s
problem is modelled from its own viewpoint: it sits at `0`, its rivals at `k/n`
(`k = 1, …, n − 1`) all charge `p`, a consumer at `θ ∈ [0, 1]` pays `q + T(d(θ, 0))` at firm `i`
and `p + T(d(θ, k/n))` at rival `k`, where `d` is arc distance (`arcDist`) and `T` the transport
cost of a distance. Firm `i`'s demand (`salopDemand`) is the length of the set of consumers for
whom firm `i` is weakly cheapest and affordable (`≤ s̄`); this is the global demand, valid for
every deviation, including undercutting a neighbour's whole turf. By rotation symmetry every
firm faces the same problem, so `p` is a symmetric price equilibrium iff `p` is a best response
(`IsBestResp`, Tirole Ch 5) to rivals at `p`.

* `salop_demand_le`, `salop_demand_ge`, `salop_demand_eq`: generic bounds on the demand.
* `figure_7_1`, `figure_7_2`: the configuration (neighbours at arc distance `1/n`).
* `claim_7_1_k_demand`: local demand `(p + t/n − pᵢ)/t`; `claim_7_1_k`: `p = c + t/n` is a
  GLOBAL best reply (covered market `c + 3t/(2n) ≤ s̄`); `claim_7_1_k_unique`: no other
  symmetric equilibrium price with `p + t/n ≤ s̄`.
* `claim_7_1_l`: zero profit, `nᶜ = √(t/f)`, `pᶜ = c + √(tf)`; `claim_7_1_m`: comparative
  statics, average transport cost `√(tf)/4`, limits as `f → 0`.
* `claim_7_1_n`: the planner's `min_n (nf + t/4n)` (with the integral), `n* = nᶜ/2`.
* `exercise_7_3`: quadratic transport costs; `footnote_7_7`: transport costs `t x^α`;
  `footnote_7_7_eqm`: the first-order-condition price is a GLOBAL symmetric equilibrium for
  `1 ≤ α ≤ 5` (covered market); `footnote_7_7_fails`: it is not one at `α = 7`.
* `claim_7_1_p`: the covered-market condition `f < f̄ = 4(s̄ − c)²/(9t)`.

Exercise 7.4 (the kinked equilibrium) is in `TIOProductDifferentiation.CircularCityExercises`.

Departures (see `docs/corrections.md`): ties count for firm `i`; the free-entry stage treats `n`
as real (as Tirole does); for `t x^α` the symmetric price is the first-order-condition price,
an equilibrium for `α ∈ [1, 5]` but not for every `α` (it fails at `α = 7`); `α ∈ (0, 1)` and
`α ∈ (5, 7)` are not settled here.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The model (pp. 282-283) -/

/-- Arc distance on the circle of perimeter `1` between points `a, b ∈ [0, 1]`. -/
def arcDist (a b : ℝ) : ℝ := min |a - b| (1 - |a - b|)

/-- **Model** (Tirole, §7.1.2.1, p. 282, Salop 1979). Firm `i`'s demand on the circular city:
firm `i` at `0` charges `q`, rivals at `k/n` (`1 ≤ k ≤ n − 1`) charge `p`, transport cost `T`
of the distance, gross surplus `s̄`. -/
noncomputable def salopDemand (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (q p : ℝ) : ℝ :=
  volume.real {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
    ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))}

/-- Firm `i`'s profit `(pᵢ − c)Dᵢ − f` after entry (Tirole, p. 282). -/
noncomputable def salopProfit (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (c f q p : ℝ) : ℝ :=
  (q - c) * salopDemand T sbar n q p - f

/-- Linear transport cost `t d`. -/
def linT (t : ℝ) : ℝ → ℝ := fun d => t * d

/-- Quadratic transport cost `t d²` (Exercise 7.3). -/
def quadT (t : ℝ) : ℝ → ℝ := fun d => t * d ^ 2

theorem arcDist_zero {θ : ℝ} (h0 : 0 ≤ θ) : arcDist θ 0 = min θ (1 - θ) := by
  unfold arcDist; rw [sub_zero, abs_of_nonneg h0]

theorem arcDist_nonneg {a b : ℝ} (h : |a - b| ≤ 1) : 0 ≤ arcDist a b :=
  le_min (abs_nonneg _) (by linarith)

theorem salopDemand_nonneg (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (q p : ℝ) :
    0 ≤ salopDemand T sbar n q p := measureReal_nonneg

theorem linT_mono {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (linT t) (Set.Ici 0) :=
  fun _ _ _ _ h => mul_le_mul_of_nonneg_left h ht

theorem quadT_mono {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (quadT t) (Set.Ici 0) :=
  fun _ ha _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) ht

theorem salop_inv_le_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / n ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le two_pos this

theorem salop_k_bounds {n k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    (1 : ℝ) / n ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 - 1 / n := by
  rw [Finset.mem_Ico] at hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.2
  constructor
  · exact div_le_div_of_nonneg_right h1 hn.le
  · rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; linarith

/-- Upper bound on firm `i`'s demand: if every affordable consumer at distance `s ≤ 1/2` who
prefers firm `i` to the rival at distance `|s − 1/n|` from him is within `r` of firm `i`, the
demand is at most `2 max(r, 0)`. -/
theorem salop_demand_le {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ}
    (hup : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + T s ≤ sbar → q + T s ≤ p + T |s - 1 / n| →
      s ≤ r) :
    salopDemand T sbar n q p ≤ 2 * max r 0 := by
  have hh := salop_inv_le_half hn
  have hnpos : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsub : {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} ⊆
      Set.Icc 0 r ∪ Set.Icc (1 - r) 1 := by
    rintro θ ⟨⟨h0, h1⟩, hs, hk⟩
    rcases le_total θ (1 / 2) with h | h
    · left
      have hd : arcDist θ 0 = θ := by rw [arcDist_zero h0, min_eq_left (by linarith)]
      have h1k := hk 1 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      rw [hd, Nat.cast_one] at h1k
      rw [hd] at hs
      refine ⟨h0, hup θ ⟨h0, h⟩ hs (h1k.trans ?_)⟩
      have hab : |θ - 1 / n| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact add_le_add le_rfl
        (hT (arcDist_nonneg hab) (Set.mem_Ici.2 (abs_nonneg _)) (min_le_left _ _))
    · right
      have hd : arcDist θ 0 = 1 - θ := by rw [arcDist_zero h0, min_eq_right (by linarith)]
      have hmem : n - 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hkk := hk (n - 1) hmem
      have hcast : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by
        have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
      rw [hd, hcast] at hkk
      rw [hd] at hs
      have hab : |θ - (1 - 1 / n)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hmono : T (arcDist θ (1 - 1 / n)) ≤ T |(1 - θ) - 1 / n| := by
        refine hT (arcDist_nonneg hab) (Set.mem_Ici.2 (abs_nonneg _)) ((min_le_left _ _).trans ?_)
        rw [show (1 - θ) - 1 / n = -(θ - (1 - 1 / n)) by ring, abs_neg]
      have := hup (1 - θ) ⟨by linarith, by linarith⟩ hs (hkk.trans (add_le_add le_rfl hmono))
      exact ⟨by linarith, h1⟩
  have hfin : volume (Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1) ≠ ⊤ :=
    (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
  calc salopDemand T sbar n q p ≤ volume.real (Set.Icc 0 r ∪ Set.Icc (1 - r) 1) :=
        measureReal_mono hsub hfin
    _ ≤ volume.real (Set.Icc (0 : ℝ) r) + volume.real (Set.Icc (1 - r) 1) :=
        measureReal_union_le _ _
    _ = 2 * max r 0 := by
        rw [Real.volume_real_Icc, Real.volume_real_Icc, sub_zero, sub_sub_cancel]; ring

/-- Lower bound on firm `i`'s demand: if every consumer within `r ≤ 1/n` of firm `i` can afford
it and prefers it to a rival at distance `1/n − s`, the demand is at least `2r`. -/
theorem salop_demand_ge {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / n)
    (hlow : ∀ s ∈ Set.Icc (0 : ℝ) r, q + T s ≤ sbar ∧ q + T s ≤ p + T (1 / n - s)) :
    2 * r ≤ salopDemand T sbar n q p := by
  have hh := salop_inv_le_half hn
  have hsub : Set.Icc 0 r ∪ Set.Ioc (1 - r) 1 ⊆ {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧
      q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} := by
    rintro θ (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hd : arcDist θ 0 = θ := by rw [arcDist_zero h0, min_eq_left (by linarith)]
      obtain ⟨hs, hc⟩ := hlow θ ⟨h0, h1⟩
      refine ⟨⟨h0, by linarith⟩, by rw [hd]; exact hs, fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := salop_k_bounds hk
      rw [hd]
      refine hc.trans (add_le_add le_rfl (hT (by simp only [Set.mem_Ici]; linarith)
        (arcDist_nonneg (abs_le.2 ⟨by linarith, by linarith⟩)) ?_))
      unfold arcDist
      rw [abs_of_nonpos (by linarith)]
      exact le_min (by linarith) (by linarith)
    · have hd : arcDist θ 0 = 1 - θ := by
        rw [arcDist_zero (by linarith), min_eq_right (by linarith)]
      obtain ⟨hs, hc⟩ := hlow (1 - θ) ⟨by linarith, by linarith⟩
      refine ⟨⟨by linarith, h1⟩, by rw [hd]; exact hs, fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := salop_k_bounds hk
      rw [hd]
      refine hc.trans (add_le_add le_rfl (hT (by simp only [Set.mem_Ici]; linarith)
        (arcDist_nonneg (abs_le.2 ⟨by linarith, by linarith⟩)) ?_))
      unfold arcDist
      rw [abs_of_nonneg (by linarith)]
      exact le_min (by linarith) (by linarith)
  have hfin : volume {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} ≠ ⊤ :=
    (measure_mono (fun _ hx => hx.1)).trans_lt measure_Icc_lt_top |>.ne
  have hdisj : Disjoint (Set.Icc (0 : ℝ) r) (Set.Ioc (1 - r) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith
  calc 2 * r = volume.real (Set.Icc (0 : ℝ) r ∪ Set.Ioc (1 - r) 1) := by
        rw [measureReal_union hdisj measurableSet_Ioc measure_Icc_lt_top.ne
          measure_Ioc_lt_top.ne, Real.volume_real_Icc, Real.volume_real_Ioc, sub_zero,
          sub_sub_cancel, max_eq_left hr0]; ring
    _ ≤ salopDemand T sbar n q p := measureReal_mono hsub hfin

/-- Exact demand `2r` when both bounds hold. -/
theorem salop_demand_eq {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / n)
    (hlow : ∀ s ∈ Set.Icc (0 : ℝ) r, q + T s ≤ sbar ∧ q + T s ≤ p + T (1 / n - s))
    (hup : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + T s ≤ sbar → q + T s ≤ p + T |s - 1 / n| →
      s ≤ r) :
    salopDemand T sbar n q p = 2 * r := by
  have h1 := salop_demand_le hT hn hup
  rw [max_eq_left hr0] at h1
  exact le_antisymm h1 (salop_demand_ge hT hn hr0 hr hlow)

/-! ### The configuration (p. 283, Figures 7.1 and 7.2) -/

/-- **Figure 7.1** (Tirole, p. 283). The `n` firms are equally spaced: firms `k` and `k + 1`
(for every `k`; with `k + 1 = n` firm `n` is firm `0`) are at arc distance `1/n`. -/
theorem figure_7_1 {n k : ℕ} (hn : 2 ≤ n) :
    arcDist ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) = 1 / n := by
  have hh := salop_inv_le_half hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -(1 / n) := by
    rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
  unfold arcDist
  rw [he, abs_neg, abs_of_pos (by positivity), min_eq_left (by linarith)]

/-- **Figure 7.2** (Tirole, p. 283). Firm `i` (at `0`) has its two neighbours `i − 1` (at
`(n − 1)/n`) and `i + 1` (at `1/n`) at arc distance `1/n`. -/
theorem figure_7_2 {n : ℕ} (hn : 2 ≤ n) :
    arcDist 0 (1 / n) = 1 / n ∧ arcDist 0 (((n - 1 : ℕ) : ℝ) / n) = 1 / n := by
  have hh := salop_inv_le_half hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  unfold arcDist
  rw [hcast, zero_sub, abs_neg, abs_of_pos hpos, min_eq_left (by linarith), zero_sub, abs_neg,
    abs_of_pos (by linarith), min_eq_right (by linarith)]
  exact ⟨rfl, by ring⟩

/-! ### The price equilibrium given `n` (p. 283) -/

/-- With linear transport costs, a consumer at distance `s` who prefers firm `i` (price `q`)
to the neighbour at distance `|s − 1/n|` (price `p < q + t/n`) is within
`(p + t/n − q)/(2t)` of firm `i`. -/
theorem salop_lin_hup {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hq : p - t / n < q) :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + linT t s ≤ sbar →
      q + linT t s ≤ p + linT t |s - 1 / n| → s ≤ (p + t / n - q) / (2 * t) := by
  intro s _ _ hc
  simp only [linT] at hc
  rw [le_div_iff₀ (by positivity)]
  rcases le_total s (1 / n) with h | h
  · rw [abs_of_nonpos (by linarith)] at hc
    have : t * -(s - 1 / n) = t / n - t * s := by ring
    linarith
  · rw [abs_of_nonneg (by linarith)] at hc
    have : t * (s - 1 / n) = t * s - t / n := by ring
    linarith

/-- **Claim** (Tirole, §7.1.2.1, p. 283). A consumer at distance `x ∈ (0, 1/n)` from firm `i`
is indifferent iff `pᵢ + tx = p + t(1/n − x)`, so firm `i` faces the demand
`Dᵢ(pᵢ, p) = 2x = (p + t/n − pᵢ)/t`. Precisely: this is firm `i`'s global demand on the circle
whenever `p − t/n < pᵢ ≤ p + t/n` (no undercutting of a neighbour's whole turf) and the
indifferent consumers buy (`(pᵢ + p + t/n)/2 ≤ s̄`). -/
theorem claim_7_1_k_demand {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hq1 : p - t / n < q) (hq2 : q ≤ p + t / n) (hs : q + p + t / n ≤ 2 * sbar) :
    salopDemand (linT t) sbar n q p = (p + t / n - q) / t := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htr : t * ((p + t / n - q) / (2 * t)) = (p + t / n - q) / 2 := by field_simp
  have hr0 : 0 ≤ (p + t / n - q) / (2 * t) := div_nonneg (by linarith) (by positivity)
  have hr1 : (p + t / n - q) / (2 * t) ≤ 1 / n := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / (n : ℝ) * (2 * t) = 2 * (t / n) := by ring
    linarith
  rw [salop_demand_eq (linT_mono ht.le) hn hr0 hr1 ?_ (salop_lin_hup ht hq1)]
  · field_simp
  · rintro s ⟨_, hs1⟩
    have : t * s ≤ t * ((p + t / n - q) / (2 * t)) := mul_le_mul_of_nonneg_left hs1 ht.le
    simp only [linT]
    have : t * (1 / n - s) = t / n - t * s := by ring
    constructor <;> linarith

/-- Firm `i`'s demand when all firms charge `p` and the furthest consumer buys. -/
theorem salop_lin_demand_self {t sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : p + t / (2 * n) ≤ sbar) : salopDemand (linT t) sbar n p p = 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have h2 : t / (2 * n) = t / n / 2 := by field_simp
  rw [claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith)]
  field_simp; ring

/-- **Claim** (Tirole, §7.1.2.1, p. 283). Differentiating `(pᵢ − c)(p + t/n − pᵢ)/t − f` and
setting `pᵢ = p` gives the symmetric equilibrium price `p = c + t/n`. Proved: when the market
is covered (`c + 3t/(2n) ≤ s̄`), `c + t/n` is a GLOBAL best response of firm `i` to all rivals
charging `c + t/n`, with demand `1/n` and profit `t/n² − f`; every deviation, including
undercutting a neighbour's whole turf, is allowed. -/
theorem claim_7_1_k {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + 3 * t / (2 * n) ≤ sbar) :
    IsBestResp (salopProfit (linT t) sbar n c f) (c + t / n) (c + t / n) ∧
      salopDemand (linT t) sbar n (c + t / n) (c + t / n) = 1 / n ∧
      salopProfit (linT t) sbar n c f (c + t / n) (c + t / n) = t / n ^ 2 - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have h3 : 3 * t / (2 * n) = t / n + t / (2 * n) := by field_simp; ring
  have hD := salop_lin_demand_self (p := c + t / n) (sbar := sbar) ht hn
    (by rw [h3] at hs; linarith)
  clear h3
  have hP : salopProfit (linT t) sbar n c f (c + t / n) (c + t / n) = t / n ^ 2 - f := by
    unfold salopProfit; rw [hD]; field_simp; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (linT t) sbar n q (c + t / n) ≤ t / n ^ 2 by linarith
  have hD0 := salopDemand_nonneg (linT t) sbar n q (c + t / n)
  have htn2 : 0 ≤ t / n ^ 2 := by positivity
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    linarith
  have hup := salop_demand_le (linT_mono ht.le) hn
    (salop_lin_hup (sbar := sbar) (n := n) (p := c + t / n) ht
      (by rw [add_sub_cancel_right]; exact hq))
  rcases le_total ((c + t / n + t / n - q) / (2 * t)) 0 with hr | hr
  · rw [max_eq_right hr, mul_zero] at hup
    have := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    linarith
  rw [max_eq_left hr] at hup
  calc (q - c) * salopDemand (linT t) sbar n q (c + t / n)
      ≤ (q - c) * (2 * ((c + t / n + t / n - q) / (2 * t))) :=
        mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    _ ≤ t / n ^ 2 := by
        have e1 : (q - c) * (2 * ((c + t / n + t / n - q) / (2 * t))) =
            (q - c) * (2 * (t / n) - (q - c)) / t := by field_simp; ring
        have e2 : t / n ^ 2 = (t / n) ^ 2 / t := by field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (q - c - t / n)]) ht.le

/-- **Claim** (Tirole, §7.1.2.1, p. 283), uniqueness. `c + t/n` is the only symmetric
equilibrium price at which all consumers within `1/n` of a firm could afford it
(`p + t/n ≤ s̄`). -/
theorem claim_7_1_k_unique {t c f sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : p + t / n ≤ sbar) (h : IsBestResp (salopProfit (linT t) sbar n c f) p p) :
    p = c + t / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / n := by positivity
  have h1n : (1 : ℝ) / n = t / n / t := by field_simp
  have hDp := salop_lin_demand_self (p := p) (sbar := sbar) ht hn
    (by have : t / (2 * n) = t / n / 2 := by field_simp
        linarith)
  have key : ∀ q, p - t / n < q → q ≤ p + t / n → q + p + t / n ≤ 2 * sbar →
      (q - c) * (p + t / n - q) ≤ (p - c) * (t / n) := by
    intro q h1 h2 h3
    have hq := h q
    unfold salopProfit at hq
    rw [hDp, claim_7_1_k_demand ht hn h1 h2 h3, h1n] at hq
    have hq' : (q - c) * (p + t / n - q) / t ≤ (p - c) * (t / n) / t := by
      rw [mul_div_assoc, mul_div_assoc]; linarith
    exact (div_le_div_iff_of_pos_right ht).1 hq'
  rcases lt_or_ge p c with hpc | hpc
  · have := key (p + t / n) (by linarith) le_rfl (by linarith)
    nlinarith
  rcases le_or_gt (c + 3 * (t / n)) p with hp3 | hp3
  · have := key (p - t / n / 2) (by linarith) (by linarith) (by linarith)
    nlinarith
  · have := key ((p + t / n + c) / 2) (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (p - c - t / n)]

/-! ### Free entry (pp. 283-284) -/

/-- The free-entry number of firms `nᶜ = √(t/f)` (Tirole, p. 283). -/
noncomputable def salopNc (t f : ℝ) : ℝ := √(t / f)

/-- The free-entry price `pᶜ = c + √(tf)` (Tirole, p. 283). -/
noncomputable def salopPc (c t f : ℝ) : ℝ := c + √(t * f)

theorem salopNc_pos {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : 0 < salopNc t f :=
  Real.sqrt_pos.2 (div_pos ht hf)

theorem salopNc_sq {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : salopNc t f ^ 2 = t / f :=
  Real.sq_sqrt (div_pos ht hf).le

theorem salop_t_div_nc {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : t / salopNc t f = √(t * f) := by
  rw [div_eq_iff (salopNc_pos ht hf).ne', salopNc, ← Real.sqrt_mul (by positivity)]
  rw [show t * f * (t / f) = t ^ 2 by field_simp, Real.sqrt_sq ht.le]

/-- **Claim** (Tirole, §7.1.2.1, p. 283). The zero-profit condition
`(p − c)(1/n) − f = t/n² − f = 0` gives `nᶜ = √(t/f)` and `pᶜ = c + √(tf)` (`n` treated as a
real number, as in the text). -/
theorem claim_7_1_l {c t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → ((c + t / n) - c) * (1 / n) - f = t / n ^ 2 - f) ∧
      (∀ n : ℝ, 0 < n → (t / n ^ 2 - f = 0 ↔ n = salopNc t f)) ∧
      c + t / salopNc t f = salopPc c t f := by
  refine ⟨fun n hn => by field_simp; ring, fun n hn => ?_, by rw [salop_t_div_nc ht hf]; rfl⟩
  rw [sub_eq_zero, salopNc, eq_comm (a := n), Real.sqrt_eq_iff_eq_sq (by positivity) hn.le]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [← h]; field_simp

/-- **Claim** (Tirole, §7.1.2.1, p. 284). Comparative statics of the free-entry equilibrium:
`nᶜ` falls and the margin `pᶜ − c = √(tf)` rises with `f`; both rise with `t`; the average
transport cost `t/(4nᶜ) = √(tf)/4` grows less than proportionally with `t` (it equals
`t · √(f/t)/4`, with `√(f/t)` decreasing); as `f → 0`, `nᶜ → ∞` and `pᶜ → c`. -/
theorem claim_7_1_m {c t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun f => salopNc t f) (Set.Ioi 0) ∧
      StrictMonoOn (fun f => salopPc c t f - c) (Set.Ioi 0) ∧
      (∀ f : ℝ, 0 < f → StrictMonoOn (fun t' => salopNc t' f) (Set.Ioi 0) ∧
        StrictMonoOn (fun t' => salopPc c t' f - c) (Set.Ioi 0) ∧
        t / (4 * salopNc t f) = √(t * f) / 4 ∧ √(t * f) / 4 = t * (√(f / t) / 4) ∧
        StrictAntiOn (fun t' => √(f / t') / 4) (Set.Ioi 0)) ∧
      Filter.Tendsto (fun f => salopNc t f) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun f => salopPc c t f) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  refine ⟨fun a ha b hb hab => ?_, fun a ha b _ hab => ?_, fun f hf => ⟨fun a ha b _ hab => ?_,
    fun a ha b _ hab => ?_, ?_, ?_, fun a ha b _ hab => ?_⟩, ?_, ?_⟩
  · exact Real.sqrt_lt_sqrt (div_pos ht (Set.mem_Ioi.1 hb)).le
      (div_lt_div_of_pos_left ht (Set.mem_Ioi.1 ha) hab)
  · simp only [salopPc, add_sub_cancel_left]
    exact Real.sqrt_lt_sqrt (mul_pos ht (Set.mem_Ioi.1 ha)).le
      (mul_lt_mul_of_pos_left hab ht)
  · exact Real.sqrt_lt_sqrt (div_pos (Set.mem_Ioi.1 ha) hf).le
      (div_lt_div_of_pos_right hab hf)
  · simp only [salopPc, add_sub_cancel_left]
    exact Real.sqrt_lt_sqrt (mul_pos (Set.mem_Ioi.1 ha) hf).le
      (mul_lt_mul_of_pos_right hab hf)
  · rw [div_mul_eq_div_div_swap, salop_t_div_nc ht hf]
  · rw [show t * f = t ^ 2 * (f / t) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ht.le]; ring
  · have ha' := Set.mem_Ioi.1 ha
    have := Real.sqrt_lt_sqrt (div_pos hf (ha'.trans hab)).le (div_lt_div_of_pos_left hf ha' hab)
    linarith
  · have h1 : Filter.Tendsto (fun f : ℝ => t * f⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    simp only [salopNc, div_eq_mul_inv]
    exact Real.tendsto_sqrt_atTop.comp h1
  · have hc : Continuous (fun f : ℝ => salopPc c t f) :=
      continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have := hc.tendsto 0
    simp only [salopPc, mul_zero, Real.sqrt_zero, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this

/-! ### The social optimum (p. 284) -/

/-- The consumers' total transport cost `t(2n ∫₀^{1/2n} x dx)` with `n` equally spaced firms. -/
theorem salop_transport_integral {t n : ℝ} (hn : 0 < n) :
    t * (2 * n * ∫ x in (0 : ℝ)..1 / (2 * n), x) = t / (4 * n) := by
  rw [integral_id]; field_simp; ring

/-- The planner's cost `nf + t/(4n)` (Tirole, p. 284). -/
noncomputable def salopW (t f n : ℝ) : ℝ := n * f + t / (4 * n)

/-- **Claim** (Tirole, §7.1.2.1, p. 284). The planner minimises
`nf + t(2n ∫₀^{1/2n} x dx) = nf + t/(4n)`; the unique minimiser over `n > 0` is
`n* = (1/2)√(t/f) = nᶜ/2`, so the market generates too many firms (`n* < nᶜ`). -/
theorem claim_7_1_n {t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → n * f + t * (2 * n * ∫ x in (0 : ℝ)..1 / (2 * n), x) = salopW t f n) ∧
      (∀ n : ℝ, 0 < n → salopW t f (salopNc t f / 2) ≤ salopW t f n) ∧
      (∀ n : ℝ, 0 < n → salopW t f n = salopW t f (salopNc t f / 2) → n = salopNc t f / 2) ∧
      salopNc t f / 2 < salopNc t f := by
  have hnc := salopNc_pos ht hf
  have hsq := salopNc_sq ht hf
  set ns := salopNc t f / 2 with hns
  have hns0 : 0 < ns := by positivity
  have htns : t = 4 * f * ns ^ 2 := by rw [hns, div_pow, hsq]; field_simp; norm_num
  have hdiff : ∀ n : ℝ, 0 < n → salopW t f n - salopW t f ns = f * (n - ns) ^ 2 / n := by
    intro n hn; unfold salopW; rw [htns]; field_simp; ring
  refine ⟨fun n hn => by rw [salop_transport_integral hn]; rfl, fun n hn => ?_,
    fun n hn heq => ?_, by linarith⟩
  · have := hdiff n hn; have : 0 ≤ f * (n - ns) ^ 2 / n := by positivity
    linarith
  · have h0 := hdiff n hn
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · nlinarith [pow_eq_zero_iff (n := 2) (a := n - ns) two_ne_zero |>.1 h]
    · linarith

/-! ### The covered-market condition (p. 285) -/

/-- **Claim (Remark)** (Tirole, §7.1.2.1, p. 285). The analysis assumed
`pᶜ + t/(2nᶜ) < s̄`, i.e. `(3/2)√(tf) < s̄ − c`, i.e. `f < f̄ = 4(s̄ − c)²/(9t)`: the consumer
furthest from a store (distance `1/(2nᶜ)`) gets a strictly positive net surplus. -/
theorem claim_7_1_p {c t f sbar : ℝ} (ht : 0 < t) (hf : 0 < f) (hc : c < sbar) :
    salopPc c t f + t / (2 * salopNc t f) = c + 3 / 2 * √(t * f) ∧
      (salopPc c t f + t / (2 * salopNc t f) < sbar ↔ 3 / 2 * √(t * f) < sbar - c) ∧
      (3 / 2 * √(t * f) < sbar - c ↔ f < 4 / (9 * t) * (sbar - c) ^ 2) := by
  have h1 : salopPc c t f + t / (2 * salopNc t f) = c + 3 / 2 * √(t * f) := by
    rw [mul_comm 2, ← div_div, salop_t_div_nc ht hf, salopPc]; ring
  refine ⟨h1, by rw [h1]; constructor <;> intro h <;> linarith, ?_⟩
  rw [show 3 / 2 * √(t * f) < sbar - c ↔ √(t * f) < 2 / 3 * (sbar - c) by
    constructor <;> intro h <;> linarith, Real.sqrt_lt' (by linarith)]
  rw [show 4 / (9 * t) * (sbar - c) ^ 2 = (2 / 3 * (sbar - c)) ^ 2 / t by field_simp; ring,
    lt_div_iff₀ ht, mul_comm f t]

/-- **Claim** (Tirole, §7.1.2.1, p. 285). When the furthest consumer cannot afford the
symmetric price (`s̄ < p + t/(2n)`), consumers halfway between two firms do not buy: firm `i`'s
demand at the symmetric profile is below `1/n`. -/
theorem claim_7_1_p_uncovered {t sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : sbar < p + t / (2 * n)) : salopDemand (linT t) sbar n p p < 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hup := salop_demand_le (linT_mono ht.le) hn (q := p) (p := p) (sbar := sbar)
    (r := (sbar - p) / t) (fun s _ hs' _ => by
      simp only [linT] at hs'; rw [le_div_iff₀ ht]; linarith)
  have hpos : (0 : ℝ) < 1 / n := by positivity
  rcases le_total ((sbar - p) / t) 0 with hr | hr
  · rw [max_eq_right hr] at hup; linarith
  · rw [max_eq_left hr] at hup
    have : 2 * ((sbar - p) / t) < 1 / n := by
      rw [mul_div_assoc', div_lt_div_iff₀ ht hnr]
      have : t / (2 * n) * (2 * n) = t := by field_simp
      nlinarith
    linarith

/-! ### Exercise 7.3: quadratic transport costs (p. 284; Answer p. 301) -/

/-- With quadratic transport costs, a consumer at distance `s` who prefers firm `i` (price `q`)
to the neighbour at distance `|s − 1/n|` (price `p`) is within `1/(2n) + n(p − q)/(2t)`. -/
theorem salop_quad_hup {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + quadT t s ≤ sbar →
      q + quadT t s ≤ p + quadT t |s - 1 / n| → s ≤ 1 / (2 * n) + n * (p - q) / (2 * t) := by
  intro s _ _ hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [quadT, sq_abs] at hc
  rw [← sub_nonneg]
  have key : 1 / (2 * n) + n * (p - q) / (2 * t) - s =
      n / (2 * t) * (p + t * (s - 1 / n) ^ 2 - (q + t * s ^ 2)) := by field_simp; ring
  rw [key]
  exact mul_nonneg (by positivity) (by linarith)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301). With transport cost `td²`, Salop's
model yields `p = c + t/n²`: when the market is covered (`c + t/n² + t/(4n²) ≤ s̄`),
`c + t/n²` is a GLOBAL best response to all rivals charging it, with demand `1/n` and profit
`t/n³ − f`. (Free entry and the planner: `exercise_7_3_free_entry`, `exercise_7_3_planner`.) -/
theorem exercise_7_3 {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + t / n ^ 2 + t / (4 * n ^ 2) ≤ sbar) :
    IsBestResp (salopProfit (quadT t) sbar n c f) (c + t / n ^ 2) (c + t / n ^ 2) ∧
      salopDemand (quadT t) sbar n (c + t / n ^ 2) (c + t / n ^ 2) = 1 / n ∧
      salopProfit (quadT t) sbar n c f (c + t / n ^ 2) (c + t / n ^ 2) = t / n ^ 3 - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := salop_inv_le_half hn
  set p := c + t / n ^ 2 with hp
  have hD : salopDemand (quadT t) sbar n p p = 1 / n := by
    have hr0 : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
    have hr1 : 1 / (2 * (n : ℝ)) ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hnr]; linarith
    rw [salop_demand_eq (quadT_mono ht.le) hn hr0 hr1 ?_ ?_]
    · field_simp
    · rintro s ⟨hs0, hs1⟩
      simp only [quadT]
      have hs2 : s ^ 2 ≤ (1 / (2 * n)) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      have hs3 : s ^ 2 ≤ (1 / n - s) ^ 2 := by
        have : s ≤ 1 / n - s := by
          have : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
          linarith
        exact pow_le_pow_left₀ hs0 this 2
      have e : t * (1 / (2 * n)) ^ 2 = t / (4 * n ^ 2) := by field_simp; ring
      constructor
      · have := mul_le_mul_of_nonneg_left hs2 ht.le; linarith
      · have := mul_le_mul_of_nonneg_left hs3 ht.le; linarith
    · intro s hs' h1 h2
      have := salop_quad_hup (sbar := sbar) (p := p) (q := p) ht hn s hs' h1 h2
      simpa only [sub_self, mul_zero, zero_div, add_zero] using this
  have hP : salopProfit (quadT t) sbar n c f p p = t / n ^ 3 - f := by
    unfold salopProfit; rw [hD, hp]; field_simp; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (quadT t) sbar n q p ≤ t / n ^ 3 by linarith
  have hD0 := salopDemand_nonneg (quadT t) sbar n q p
  have htn3 : 0 ≤ t / n ^ 3 := by positivity
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    linarith
  have hup := salop_demand_le (quadT_mono ht.le) hn (salop_quad_hup (sbar := sbar) (p := p)
    (q := q) ht hn)
  rcases le_total (1 / (2 * n) + n * (p - q) / (2 * t)) 0 with hr | hr
  · rw [max_eq_right hr, mul_zero] at hup
    have := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    linarith
  rw [max_eq_left hr] at hup
  have h1 := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
  have key : t / n ^ 3 - (q - c) * (2 * (1 / (2 * n) + n * (p - q) / (2 * t))) =
      n / t * (t / n ^ 2 - (q - c)) ^ 2 := by rw [hp]; field_simp; ring
  have : 0 ≤ n / t * (t / n ^ 2 - (q - c)) ^ 2 := by positivity
  linarith

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
theorem salop_cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow hx (by norm_num)

/-- `(x³)^{1/3} = x` for `x ≥ 0`. -/
theorem salop_cube_cbrt {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hx (by norm_num)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301), free entry. With quadratic costs the
per-firm profit is `t/n³ − f`; the zero-profit number of firms is `nᶜ = (t/f)^{1/3}` (the
unique positive root) and `pᶜ = c + t/(nᶜ)² = c + f^{2/3} t^{1/3}`. -/
theorem exercise_7_3_free_entry {c t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → ((c + t / n ^ 2) - c) * (1 / n) - f = t / n ^ 3 - f) ∧
      (∀ n : ℝ, 0 < n → (t / n ^ 3 - f = 0 ↔ n = (t / f) ^ (1 / 3 : ℝ))) ∧
      c + t / ((t / f) ^ (1 / 3 : ℝ)) ^ 2 = c + f ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) := by
  refine ⟨fun n hn => by field_simp; ring, fun n hn => ?_, ?_⟩
  · rw [sub_eq_zero]
    constructor
    · intro h
      have : n ^ 3 = t / f := by rw [← h]; field_simp
      rw [← this, salop_cube_cbrt hn.le]
    · intro h
      rw [h, salop_cbrt_cube (by positivity)]; field_simp
  · have hA : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
    have hB : 0 < f ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hf _
    have hA3 := salop_cbrt_cube ht.le
    have hB2 : f ^ (2 / 3 : ℝ) = (f ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le]; norm_num
    rw [Real.div_rpow ht.le hf.le, hB2]
    congr 1
    set A := t ^ (1 / 3 : ℝ)
    set B := f ^ (1 / 3 : ℝ)
    rw [← hA3]; field_simp

/-- `∫₀^{1/2n} x² dx = 1/(24n³)`. -/
theorem salop_quad_integral {n : ℝ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1 / (2 * n), x ^ 2) = 1 / (24 * n ^ 3) := by
  rw [integral_pow]
  have := hn.ne'
  simp only [one_div, inv_pow, mul_pow]
  field_simp
  ring

/-- The planner's cost with quadratic transport, `nf + t/(12n²)` (Answer 7.3, p. 301). -/
noncomputable def salopWq (t f n : ℝ) : ℝ := n * f + t / (12 * n ^ 2)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301), the social optimum. The planner
minimises `nf + 2nt ∫₀^{1/2n} x² dx = nf + t/(12n²)`; the unique minimiser over `n > 0` is
`n* = (t/(6f))^{1/3}`, and `nᶜ = (t/f)^{1/3} > n*`. -/
theorem exercise_7_3_planner {t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → n * f + 2 * n * t * (∫ x in (0 : ℝ)..1 / (2 * n), x ^ 2) =
        salopWq t f n) ∧
      (∀ n : ℝ, 0 < n → salopWq t f ((t / (6 * f)) ^ (1 / 3 : ℝ)) ≤ salopWq t f n) ∧
      (∀ n : ℝ, 0 < n → salopWq t f n = salopWq t f ((t / (6 * f)) ^ (1 / 3 : ℝ)) →
        n = (t / (6 * f)) ^ (1 / 3 : ℝ)) ∧
      (t / (6 * f)) ^ (1 / 3 : ℝ) < (t / f) ^ (1 / 3 : ℝ) := by
  set ns := (t / (6 * f)) ^ (1 / 3 : ℝ) with hns
  have hns0 : 0 < ns := Real.rpow_pos_of_pos (by positivity) _
  have hns3 : ns ^ 3 = t / (6 * f) := salop_cbrt_cube (by positivity)
  have htns : t = 6 * f * ns ^ 3 := by rw [hns3]; field_simp
  have hdiff : ∀ n : ℝ, 0 < n → salopWq t f n - salopWq t f ns =
      f * (n - ns) ^ 2 * (2 * n + ns) / (2 * n ^ 2) := by
    intro n hn; unfold salopWq; rw [htns]; field_simp; ring
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn heq => ?_, ?_⟩
  · rw [salop_quad_integral hn]; unfold salopWq; field_simp; ring
  · have := hdiff n hn
    have : 0 ≤ f * (n - ns) ^ 2 * (2 * n + ns) / (2 * n ^ 2) := by positivity
    linarith
  · have h0 := hdiff n hn
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · nlinarith [pow_eq_zero_iff (n := 2) (a := n - ns) two_ne_zero |>.1 h]
      · linarith
    · have : 0 < 2 * n ^ 2 := by positivity
      linarith
  · exact Real.rpow_lt_rpow (by positivity)
      (div_lt_div_of_pos_left ht hf (by linarith)) (by norm_num)

/-! ### Footnote 7: transport costs `t x^α` (p. 284) -/

/-- The symmetric first-order-condition markup `p − c = 2αt/(2n)^α` with costs `t d^α`: with
local demand `2x`, `pᵢ + t x^α = p + t(1/n − x)^α`, `∂Dᵢ/∂pᵢ = −(2n)^{α−1}/(αt)` at `pᵢ = p`,
and `Dᵢ + (p − c) ∂Dᵢ/∂pᵢ = 0` with `Dᵢ = 1/n`. -/
noncomputable def alphaMarkup (t α n : ℝ) : ℝ := 2 * α * t / (2 * n) ^ α

/-- The planner's cost `nf + t/((α + 1)(2n)^α)` with costs `t d^α`. -/
noncomputable def alphaW (t f α n : ℝ) : ℝ := n * f + t / ((α + 1) * (2 * n) ^ α)

/-- The free-entry number of firms with the markup `alphaMarkup`. -/
noncomputable def alphaNc (t f α : ℝ) : ℝ := (2 * α * t / (2 ^ α * f)) ^ (α + 1)⁻¹

/-- The planner's number of firms with costs `t d^α`. -/
noncomputable def alphaNstar (t f α : ℝ) : ℝ := (α * t / ((α + 1) * 2 ^ α * f)) ^ (α + 1)⁻¹

/-- With `α = 1` the markup is Salop's `t/n`. -/
theorem alpha_markup_one (t n : ℝ) : alphaMarkup t 1 n = t / n := by
  rw [alphaMarkup, Real.rpow_one, mul_one, mul_div_mul_left _ _ two_ne_zero]

/-- With `α = 2` the markup is Exercise 7.3's `t/n²`. -/
theorem alpha_markup_two (t n : ℝ) : alphaMarkup t 2 n = t / n ^ 2 := by
  rw [alphaMarkup, Real.rpow_two, mul_pow]; ring

/-- Weighted AM-GM in the form `α + 1 ≤ αz + (1/z)^α` (`α, z > 0`). -/
theorem salop_amgm {α z : ℝ} (hα : 0 < α) (hz : 0 < z) : α + 1 ≤ α * z + (1 / z) ^ α := by
  have hz' : 0 ≤ (1 / z) ^ α := Real.rpow_nonneg (by positivity) _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := α / (α + 1)) (w₂ := 1 / (α + 1))
    (p₁ := z) (p₂ := (1 / z) ^ α) (by positivity) (by positivity) hz.le hz' (by field_simp)
  have h1 : z ^ (α / (α + 1)) * ((1 / z) ^ α) ^ (1 / (α + 1)) = 1 := by
    rw [← Real.rpow_mul (by positivity), show α * (1 / (α + 1)) = α / (α + 1) by ring,
      ← Real.mul_rpow hz.le (by positivity), mul_one_div_cancel hz.ne', Real.one_rpow]
  rw [h1] at h
  have h2 : α / (α + 1) * z + 1 / (α + 1) * (1 / z) ^ α = (α * z + (1 / z) ^ α) / (α + 1) := by
    field_simp
  rw [h2, le_div_iff₀ (by positivity), one_mul] at h
  exact h

/-- The reduced-form gross profit `m(n)/n = 2αt/(2^α n^{α+1})`. -/
theorem alpha_gross {t α n : ℝ} (hn : 0 < n) :
    alphaMarkup t α n * (1 / n) = 2 * α * t / (2 ^ α * n ^ (α + 1)) := by
  have h2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) α
  have hnα := Real.rpow_pos_of_pos hn α
  rw [alphaMarkup, Real.mul_rpow (by norm_num) hn.le, Real.rpow_add_one hn.ne']
  field_simp

/-- **Footnote 7** (Tirole, p. 284; R. Costrell, private communication). With transport costs
`t x^α`, `α > 0`, the market offers too many products. Precisely, with the symmetric
first-order-condition markup `2αt/(2n)^α` (`alphaMarkup`; `t/n` at `α = 1`, `t/n²` at `α = 2`):
the planner's cost is `nf + 2nt ∫₀^{1/2n} x^α dx = nf + t/((α + 1)(2n)^α)`, minimised over
`n > 0` at `n*` (`alphaNstar`); the zero-profit number of firms is `nᶜ` (`alphaNc`, the unique
positive root); `(nᶜ)^{α+1} = 2(α + 1)(n*)^{α+1}`, hence `n* < nᶜ`. The first-order price is
a GLOBAL symmetric equilibrium for `1 ≤ α ≤ 5` (`footnote_7_7_eqm`), not for `α = 7`
(`footnote_7_7_fails`). -/
theorem footnote_7_7 {t f α : ℝ} (ht : 0 < t) (hf : 0 < f) (hα : 0 < α) :
    (∀ n : ℝ, 0 < n → n * f + 2 * n * t * (∫ x in (0 : ℝ)..1 / (2 * n), x ^ α) =
        alphaW t f α n) ∧
      (∀ n : ℝ, 0 < n → (alphaMarkup t α n * (1 / n) - f = 0 ↔ n = alphaNc t f α)) ∧
      (∀ n : ℝ, 0 < n → alphaW t f α (alphaNstar t f α) ≤ alphaW t f α n) ∧
      alphaNc t f α ^ (α + 1) = 2 * (α + 1) * alphaNstar t f α ^ (α + 1) ∧
      alphaNstar t f α < alphaNc t f α := by
  have h2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) α
  have hα1 : α + 1 ≠ 0 := by linarith
  have hbc : 0 < 2 * α * t / (2 ^ α * f) := by positivity
  have hbs : 0 < α * t / ((α + 1) * 2 ^ α * f) := by positivity
  have hnc : alphaNc t f α ^ (α + 1) = 2 * α * t / (2 ^ α * f) :=
    Real.rpow_inv_rpow hbc.le hα1
  have hns : alphaNstar t f α ^ (α + 1) = α * t / ((α + 1) * 2 ^ α * f) :=
    Real.rpow_inv_rpow hbs.le hα1
  have hns0 : 0 < alphaNstar t f α := Real.rpow_pos_of_pos hbs _
  have hratio : 2 * α * t / (2 ^ α * f) = 2 * (α + 1) * (α * t / ((α + 1) * 2 ^ α * f)) := by
    field_simp
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, by rw [hnc, hns, hratio], ?_⟩
  · have h2n := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * n) α
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow hα1,
      Real.rpow_add_one (by positivity), Real.div_rpow zero_le_one (by positivity),
      Real.one_rpow, alphaW]
    field_simp
    ring
  · rw [alpha_gross hn, sub_eq_zero]
    have hnα := Real.rpow_pos_of_pos hn (α + 1)
    constructor
    · intro h
      have : n ^ (α + 1) = 2 * α * t / (2 ^ α * f) := by rw [← h]; field_simp
      rw [alphaNc, ← this, Real.rpow_rpow_inv hn.le hα1]
    · intro h
      rw [h, hnc]; field_simp
  · set ns := alphaNstar t f α
    have hpow : ns ^ α * ns = α * t / ((α + 1) * 2 ^ α * f) := by
      rw [← Real.rpow_add_one hns0.ne', hns]
    have hnsα := Real.rpow_pos_of_pos hns0 α
    have ht' : t = ns ^ α * ns * ((α + 1) * 2 ^ α * f) / α := by
      rw [hpow]; field_simp
    have hW : ∀ m : ℝ, 0 < m →
        alphaW t f α m = f * ns / α * (α * (m / ns) + (1 / (m / ns)) ^ α) := by
      intro m hm
      have hmα := Real.rpow_pos_of_pos hm α
      rw [one_div_div, Real.div_rpow hns0.le hm.le, alphaW, Real.mul_rpow (by norm_num) hm.le,
        ht']
      field_simp
    rw [hW n hn, hW ns hns0, div_self hns0.ne', div_one, Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_left (salop_amgm hα (div_pos hn hns0)) (by positivity)
  · refine Real.rpow_lt_rpow hbs.le ?_ (by positivity)
    rw [hratio]
    have : (1 : ℝ) < 2 * (α + 1) := by linarith
    nlinarith

/-- Transport cost `t d^α` (footnote 7). -/
noncomputable def powT (t α : ℝ) : ℝ → ℝ := fun d => t * d ^ α

theorem powT_mono {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) : MonotoneOn (powT t α) (Set.Ici 0) :=
  fun _ ha _ _ hab => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) ht

/-- The polynomial inequality behind raising the price, `α = k + r ∈ [1, 2]`. -/
theorem alpha_poly_up_one {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) :
    (1 - z) * ((1 + z) ^ 1 * (1 + r * z) - (1 - (1 + r) * z)) ≤ 2 * (1 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [2, 3]`. -/
theorem alpha_poly_up_two {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) :
    (1 - z) * ((1 + z) ^ 2 * (1 + r * z) - (1 - (2 + r) * z)) ≤ 2 * (2 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [3, 4]`. -/
theorem alpha_poly_up_three {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - z) * ((1 + z) ^ 3 * (1 + r * z) - (1 - (3 + r) * z)) ≤ 2 * (3 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [4, 5]`. -/
theorem alpha_poly_up_four {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - z) * ((1 + z) ^ 4 * (1 + r * z) - (1 - (4 + r) * z)) ≤ 2 * (4 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind lowering the price, `α = k + r ∈ [1, 2]`. -/
theorem alpha_poly_lo_one {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (1 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (1 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 1 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 2 + r + r ^ 2 + (2 - 2 * r) * z + (r ^ 2 - r) * z ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hz0, mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hz0)
      (sub_nonneg.2 hz1), mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hz0) hr0]
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [2, 3]`. -/
theorem alpha_poly_lo_two {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (2 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (2 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 2 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 4 + r + r ^ 2 + (4 - 3 * r + r ^ 2) * z + (r + r ^ 2) * z ^ 2 +
      (r - r ^ 2) * z ^ 3 := by
    have h1 : 0 ≤ (r - r ^ 2) * z ^ 3 := mul_nonneg (by nlinarith) (by positivity)
    have h2 : 0 ≤ (4 - 3 * r + r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (r + r ^ 2) * z ^ 2 := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [3, 4]`. -/
theorem alpha_poly_lo_three {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (3 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (3 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 3 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 6 + r + r ^ 2 + (8 - 2 * r + 2 * r ^ 2) * z + (4 + 4 * r) * z ^ 2 +
      (2 - 2 * r ^ 2) * z ^ 3 + (r ^ 2 - r) * z ^ 4 := by
    have h1 : 0 ≤ (1 - r) * (2 + 2 * r - r * z) * z ^ 3 :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    have h2 : 0 ≤ (8 - 2 * r + 2 * r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (4 + 4 * r) * z ^ 2 := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [4, 5]`. -/
theorem alpha_poly_lo_four {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (4 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (4 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 4 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 8 + r + r ^ 2 + (16 + r + 3 * r ^ 2) * z + (16 + 6 * r - 2 * r ^ 2) * z ^ 2 +
      (8 - 4 * r - 2 * r ^ 2) * z ^ 3 + (3 * r ^ 2 - r) * z ^ 4 + (r - r ^ 2) * z ^ 5 := by
    have h1 : 0 ≤ (r - r ^ 2) * z ^ 5 := mul_nonneg (by nlinarith) (by positivity)
    have h2 : 0 ≤ (16 + r + 3 * r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (16 + 6 * r - 2 * r ^ 2) * z ^ 2 := mul_nonneg (by nlinarith) (by positivity)
    have h4 : 0 ≤ (8 - 4 * r - 2 * r ^ 2 - 1) * z ^ 3 := mul_nonneg (by nlinarith) (by positivity)
    have h5 : 0 ≤ (1 + 3 * r ^ 2 - r) * z ^ 4 := mul_nonneg (by nlinarith) (by positivity)
    have h6 : z ^ 4 ≤ z ^ 3 := pow_le_pow_of_le_one hz0 hz1 (by norm_num)
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The normalised deviation inequality `v(2α − v^α + |v − 2|^α) ≤ 2α` (`v ≥ 0` is a demand
radius in units of `1/(2n)`) for `α ∈ [k, k + 1]`, `k ≥ 1`, given the two polynomial
inequalities for that `k` (obtained from Bernoulli's inequality on both sides of `α`). -/
theorem alpha_key_of {α v : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) ≤ α) (hαk : α ≤ k + 1)
    (hup : ∀ z r : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ r → r ≤ 1 →
      (1 - z) * ((1 + z) ^ k * (1 + r * z) - (1 - (k + r) * z)) ≤ 2 * (k + r) * z)
    (hlo : ∀ z r : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ r → r ≤ 1 →
      2 * (k + r) * z * (1 + (1 - r) * z) ≤
        (1 + z) * ((1 + z) ^ (k + 1) - (1 + (1 - r) * z) * (1 - z) ^ k * (1 - r * z)))
    (hv : 0 ≤ v) : v * (2 * α - v ^ α + |v - 2| ^ α) ≤ 2 * α := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ α := hk1.trans hkα
  have hαr : α = k + (α - k) := by ring
  have hr0 : 0 ≤ α - k := by linarith
  have hr1 : α - k ≤ 1 := by linarith
  rcases le_total 2 v with hv2 | hv2
  · have hvpos : 0 < v := by linarith
    rw [abs_of_nonneg (by linarith)]
    have hx0 : 0 ≤ 1 - 2 / v := by rw [sub_nonneg, div_le_one hvpos]; linarith
    have hx1 : 1 - 2 / v ≤ 1 := by
      have : 0 ≤ 2 / v := by positivity
      linarith
    have hsplit : v - 2 = v * (1 - 2 / v) := by field_simp
    have hle : (v - 2) ^ α ≤ v ^ α * (1 - 2 / v) := by
      rw [hsplit, Real.mul_rpow hvpos.le hx0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hx0 hx1 h1) (by positivity)
    have hb := one_add_mul_self_le_rpow_one_add (s := v - 1) (by linarith) h1
    rw [add_sub_cancel] at hb
    have h3 : v * (v - 2) ^ α ≤ v ^ α * (v - 2) := by
      have := mul_le_mul_of_nonneg_left hle hvpos.le
      have e : v * (v ^ α * (1 - 2 / v)) = v ^ α * (v - 2) := by field_simp
      linarith
    nlinarith
  rw [abs_of_nonpos (by linarith), neg_sub]
  rcases le_total 1 v with hv1 | hv1
  · obtain ⟨z, rfl⟩ : ∃ z, v = 1 + z := ⟨v - 1, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    rw [show 2 - (1 + z) = 1 - z by ring]
    have hzp : 0 < 1 + z := by linarith
    have hsz : 0 < 1 + (1 - (α - k)) * z := by nlinarith
    have hB3 : (1 + z) ^ (k + 1) ≤ (1 + z) ^ α * (1 + (1 - (α - k)) * z) := by
      have e : (((k + 1 : ℕ) : ℝ)) = α + (1 - (α - k)) := by push_cast; ring
      rw [← Real.rpow_natCast, e, Real.rpow_add hzp]
      exact mul_le_mul_of_nonneg_left
        (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith))
        (Real.rpow_nonneg hzp.le _)
    have hB4 : (1 - z) ^ α ≤ (1 - z) ^ k * (1 - (α - k) * z) := by
      have hb := rpow_one_add_le_one_add_mul_self (s := -z) (by linarith) hr0 hr1
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
      rw [hαr, Real.rpow_add_of_nonneg (by linarith) (by positivity) hr0, Real.rpow_natCast,
        show (k : ℝ) + (α - k) - k = α - k by ring]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)
    have hl := hlo z (α - k) hz0 hz1 hr0 hr1
    rw [← hαr] at hl
    have i1 := mul_le_mul_of_nonneg_left hB3 hzp.le
    have i2 := mul_le_mul_of_nonneg_left hB4 (by positivity : 0 ≤ (1 + z) * (1 + (1 - (α - k)) * z))
    have hmain : 2 * α * z * (1 + (1 - (α - k)) * z) ≤
        (1 + z) * ((1 + z) ^ α - (1 - z) ^ α) * (1 + (1 - (α - k)) * z) := by nlinarith
    have := le_of_mul_le_mul_right hmain hsz
    nlinarith
  · obtain ⟨z, rfl⟩ : ∃ z, v = 1 - z := ⟨1 - v, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    rw [show 2 - (1 - z) = 1 + z by ring]
    have hzp : 0 < 1 + z := by linarith
    have hB1 : (1 + z) ^ α ≤ (1 + z) ^ k * (1 + (α - k) * z) := by
      rw [hαr, Real.rpow_add hzp, Real.rpow_natCast, show (k : ℝ) + (α - k) - k = α - k by ring]
      exact mul_le_mul_of_nonneg_left
        (rpow_one_add_le_one_add_mul_self (by linarith) hr0 hr1) (pow_nonneg hzp.le _)
    have hB2 := one_add_mul_self_le_rpow_one_add (s := -z) (by linarith) h1
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hB2
    have hu := hup z (α - k) hz0 hz1 hr0 hr1
    rw [← hαr] at hu
    have i1 := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ 1 - z)
    have i2 := mul_le_mul_of_nonneg_left hB2 (by linarith : (0 : ℝ) ≤ 1 - z)
    nlinarith

/-- The normalised deviation inequality for `α ∈ [1, 5]`. -/
theorem alpha_key {α v : ℝ} (h1 : 1 ≤ α) (h5 : α ≤ 5) (hv : 0 ≤ v) :
    v * (2 * α - v ^ α + |v - 2| ^ α) ≤ 2 * α := by
  rcases le_total α 2 with h2 | h2
  · exact alpha_key_of (k := 1) le_rfl (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 _ => by push_cast; exact alpha_poly_up_one hz0 hr0)
      (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_one hz0 hz1 hr0 hr1) hv
  rcases le_total α 3 with h3 | h3
  · exact alpha_key_of (k := 2) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 _ => by push_cast; exact alpha_poly_up_two hz0 hr0)
      (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_lo_two hz0 hr0 hr1) hv
  rcases le_total α 4 with h4 | h4
  · exact alpha_key_of (k := 3) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_up_three hz0 hr0 hr1)
      (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_three hz0 hz1 hr0 hr1) hv
  exact alpha_key_of (k := 4) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_up_four hz0 hr0 hr1)
    (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_four hz0 hz1 hr0 hr1) hv

/-- `alphaMarkup` in terms of the half-spacing `h = 1/(2n)`: `2αt/(2n)^α = 2αt h^α`. -/
theorem alpha_markup_half {t α n : ℝ} (hn : 0 < n) :
    alphaMarkup t α n = 2 * α * t * (1 / (2 * n)) ^ α := by
  rw [alphaMarkup, one_div, Real.inv_rpow (by positivity)]
  have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * n) α
  field_simp

/-- **Footnote 7** (Tirole, p. 284), the price equilibrium. With transport costs `t d^α`,
`1 ≤ α ≤ 5`, and `n ≥ 2` equally spaced firms, the first-order-condition price
`c + 2αt/(2n)^α` (`alphaMarkup`) is a GLOBAL best response of firm `i` to all rivals charging
it whenever the market is covered (`c + 2αt/(2n)^α + t(1/(2n))^α ≤ s̄`); demand is `1/n` and
profit `2αt/(2n)^α · (1/n) − f`. Every deviation (raising the price, undercutting a
neighbour's whole turf) is allowed. For large `α` this fails: `footnote_7_7_fails`. -/
theorem footnote_7_7_eqm {t c f sbar α : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (h1 : 1 ≤ α)
    (h5 : α ≤ 5) (hs : c + alphaMarkup t α n + t * (1 / (2 * n)) ^ α ≤ sbar) :
    IsBestResp (salopProfit (powT t α) sbar n c f) (c + alphaMarkup t α n)
        (c + alphaMarkup t α n) ∧
      salopDemand (powT t α) sbar n (c + alphaMarkup t α n) (c + alphaMarkup t α n) = 1 / n ∧
      salopProfit (powT t α) sbar n c f (c + alphaMarkup t α n) (c + alphaMarkup t α n) =
        alphaMarkup t α n * (1 / n) - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hα0 : 0 < α := by linarith
  set h : ℝ := 1 / (2 * n) with hh
  have hpos : 0 < h := by positivity
  have hL : (1 : ℝ) / n = 2 * h := by rw [hh]; field_simp
  set m := alphaMarkup t α n with hmdef
  have hm : m = 2 * α * t * h ^ α := alpha_markup_half hnr
  have hhα := Real.rpow_pos_of_pos hpos α
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmono := powT_mono ht.le hα0.le
  -- the key inequality in distance form
  have hkey : ∀ s : ℝ, 0 ≤ s →
      2 * s * (m - t * s ^ α + t * |s - 1 / n| ^ α) ≤ m * (1 / n) := by
    intro s hs0
    have hv : 0 ≤ s / h := div_nonneg hs0 hpos.le
    have hk := alpha_key h1 h5 hv
    have es : s ^ α = h ^ α * (s / h) ^ α := by
      rw [← Real.mul_rpow hpos.le hv, mul_div_cancel₀ _ hpos.ne']
    have ea : |s - 1 / n| ^ α = h ^ α * |s / h - 2| ^ α := by
      rw [← Real.mul_rpow hpos.le (abs_nonneg _), ← abs_of_pos hpos, ← abs_mul,
        abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne', hL]
      ring_nf
    have hc : 0 ≤ 2 * t * h ^ α * h := by positivity
    have := mul_le_mul_of_nonneg_left hk hc
    rw [es, ea, hm, hL]
    have e1 : 2 * t * h ^ α * h * (s / h * (2 * α - (s / h) ^ α + |s / h - 2| ^ α)) =
        2 * s * (2 * α * t * h ^ α - t * (h ^ α * (s / h) ^ α) +
          t * (h ^ α * |s / h - 2| ^ α)) := by field_simp
    rw [← e1]
    linarith
  -- the equilibrium demand
  have hD : salopDemand (powT t α) sbar n (c + m) (c + m) = 1 / n := by
    rw [hL]
    refine salop_demand_eq hmono hn hpos.le (by rw [hL]; linarith) ?_ ?_
    · rintro s ⟨hs0, hs1⟩
      simp only [powT]
      constructor
      · have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hs1 hα0.le) ht.le
        linarith
      · have := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs0 (show s ≤ 1 / n - s by rw [hL]; linarith) hα0.le) ht.le
        linarith
    · intro s ⟨hs0, _⟩ _ hpref
      by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have habs : |s - 1 / n| < s := abs_lt.2 ⟨by rw [hL]; linarith, by rw [hL]; linarith⟩
      have := Real.rpow_lt_rpow (abs_nonneg _) habs hα0
      simp only [powT] at hpref
      nlinarith
  have hP : salopProfit (powT t α) sbar n c f (c + m) (c + m) = m * (1 / n) - f := by
    unfold salopProfit; rw [hD]; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (powT t α) sbar n q (c + m) ≤ m * (1 / n) by linarith
  have hD0 := salopDemand_nonneg (powT t α) sbar n q (c + m)
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    have : 0 ≤ m * (1 / n) := by positivity
    linarith
  have hqc : 0 < q - c := sub_pos.2 hq
  have hup := salop_demand_le hmono hn (q := q) (p := c + m) (sbar := sbar)
    (r := m * (1 / n) / (2 * (q - c))) (by
      intro s ⟨hs0, _⟩ _ hpref
      simp only [powT] at hpref
      rw [le_div_iff₀ (by positivity)]
      have := hkey s hs0
      have : 2 * s * (q - c) ≤ 2 * s * (m - t * s ^ α + t * |s - 1 / n| ^ α) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
  rw [max_eq_left (by positivity)] at hup
  calc (q - c) * salopDemand (powT t α) sbar n q (c + m)
      ≤ (q - c) * (2 * (m * (1 / n) / (2 * (q - c)))) :=
        mul_le_mul_of_nonneg_left hup hqc.le
    _ = m * (1 / n) := by field_simp

/-- **Footnote 7** (Tirole, p. 284), counterexample. The first-order-condition price is NOT an
equilibrium for every `α ≥ 1`: with `α = 7`, `n = 2`, `t = 1`, `c = f = 0`, `s̄ = 1` (the market
is covered), firm `i` gains by raising its price by `1/500` and keeping the consumers within
`1/12` of it (profit at least `(m + 1/500)/6` against at most `m/2`, `m = 14/4⁷`). -/
theorem footnote_7_7_fails :
    0 + alphaMarkup 1 7 2 + 1 * (1 / (2 * 2)) ^ (7 : ℝ) ≤ 1 ∧
      ¬ IsBestResp (salopProfit (powT 1 7) 1 2 0 0) (0 + alphaMarkup 1 7 2)
        (0 + alphaMarkup 1 7 2) := by
  have e7 : ∀ x : ℝ, x ^ (7 : ℝ) = x ^ 7 := fun x => by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hm : alphaMarkup 1 7 2 = 14 / 4 ^ 7 := by rw [alphaMarkup, e7]; norm_num
  refine ⟨by rw [hm, e7]; norm_num, fun hbr => ?_⟩
  have hmono := powT_mono (t := 1) (α := 7) zero_le_one (by norm_num)
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  set p := 0 + alphaMarkup 1 7 2 with hp
  have hp' : p = 14 / 4 ^ 7 := by rw [hp, hm, zero_add]
  -- the equilibrium demand is at most `1/2`
  have hDp : salopDemand (powT 1 7) 1 2 p p ≤ 1 / 2 := by
    have := salop_demand_le hmono h2 (q := p) (p := p) (sbar := 1) (r := 1 / 4) (by
      intro s ⟨hs0, _⟩ _ hpref
      by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have habs : |s - 1 / ((2 : ℕ) : ℝ)| < s := abs_lt.2 ⟨by norm_num; linarith, by
        norm_num⟩
      have := pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : (7 : ℕ) ≠ 0)
      simp only [powT, e7, one_mul] at hpref
      linarith)
    rw [max_eq_left (by norm_num)] at this
    linarith
  -- the deviation `q = p + 1/500` keeps demand at least `1/6`
  have hDq : 2 * (1 / 12) ≤ salopDemand (powT 1 7) 1 2 (p + 1 / 500) p := by
    refine salop_demand_ge hmono h2 (by norm_num) (by norm_num) ?_
    rintro s ⟨hs0, hs1⟩
    simp only [powT, e7, one_mul]
    have hs7 : s ^ 7 ≤ (1 / 12) ^ 7 := pow_le_pow_left₀ hs0 hs1 7
    have hr7 : (5 / 12 : ℝ) ^ 7 ≤ (1 / ((2 : ℕ) : ℝ) - s) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 7
    rw [hp']
    constructor <;> norm_num at hs7 hr7 ⊢ <;> linarith
  have := hbr (p + 1 / 500)
  unfold salopProfit at this
  have hp0 : 0 ≤ p := by rw [hp']; norm_num
  have h3 : (p - 0) * salopDemand (powT 1 7) 1 2 p p ≤ p / 2 := by
    have := mul_le_mul_of_nonneg_left hDp hp0
    linarith
  have h4 : (p + 1 / 500 - 0) * (2 * (1 / 12)) ≤
      (p + 1 / 500 - 0) * salopDemand (powT 1 7) 1 2 (p + 1 / 500) p :=
    mul_le_mul_of_nonneg_left hDq (by linarith)
  rw [hp'] at h3 h4 this
  norm_num at h3 h4 this
  linarith

end TIO.ProductDifferentiation
