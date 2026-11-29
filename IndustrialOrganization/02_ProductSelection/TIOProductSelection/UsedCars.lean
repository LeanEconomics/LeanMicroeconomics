/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Exercise 2.5: Wilson's used-car market

Tirole, Exercise 2.5, p. 110 (Answers, p. 127).

Sellers keep a car of quality `s` for `θ₀s` or sell it at `p`; buyers of taste `θ` get `θs − p`.

* (i) The efficient volume and mix, in a finite economy of `n` sellers and `n` buyers
  (`exercise_2_5_i_exists`, `exercise_2_5_i_volume`, `exercise_2_5_i_count`, `exercise_2_5_i_mix`):
  every efficient assignment trades exactly with the buyers with `θ > θ₀` (`N[1 − G(θ₀)]`), and
  higher-`θ` buyers get higher-quality cars.
* (ii) Supply `O(p) = NF(p/θ₀)`, average quality `sᵃ(p) = (∫_{s_min}^{p/θ₀} x f(x) dx)/F(p/θ₀)`,
  demand `D(p) = N(1 − G(p/sᵃ(p)))`; `dsᵃ/dp > 0` (`exercise_2_5_ii_deriv`) and the demand curve
  can slope upward (`exercise_2_5_ii_upward`).
* (iii) Uniform `f` and `g` on `[0, 1]`: no trade if `θ₀ ≥ 1/2`; otherwise the unique competitive
  equilibrium is `p = θ₀ − 2θ₀²` with volume `N(1 − 2θ₀) < N(1 − θ₀)` (`exercise_2_5_iii`).
* (iv) Multiple equilibria exist (`exercise_2_5_iv_multiple`); a higher-price equilibrium makes
  every buyer who trades at the lower price strictly better off (`exercise_2_5_iv`). The Answers'
  "for all `θ`" fails for non-buyers (`exercise_2_5_iv_counterexample`, docs/corrections.md).
* (v) A minimum quality standard `s₀ > 0` restores trade at `p = √(s₀ + s₀²)/2` when `θ₀ = 1/2`,
  with positive gains from trade (`exercise_2_5_v`).
-/

namespace TIO.ProductSelection

open MeasureTheory

/-! ### (i) The efficient volume and mix of trade -/

/-- A (partial) assignment of cars to buyers: buyer `j` gets car `m j`, no car twice. -/
def IsAssignment {n : ℕ} (m : Fin n → Option (Fin n)) : Prop :=
  ∀ j k i, m j = some i → m k = some i → j = k

/-- The gain `(θⱼ − θ₀)sᵢ` when buyer `j` gets car `i` (and `0` if she gets none). -/
def pairGain {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (j : Fin n) : Option (Fin n) → ℝ
  | none => 0
  | some i => (θ j - θ₀) * s i

/-- Total surplus of an assignment, net of the sellers' value `Σᵢ θ₀sᵢ` of keeping all cars. -/
def tradeSurplus {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n)) : ℝ :=
  ∑ j, pairGain θ₀ θ s j (m j)

/-- An efficient assignment (trade under symmetric information): it maximises total surplus. -/
def IsEfficientAssignment {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n)) :
    Prop :=
  IsAssignment m ∧ ∀ m', IsAssignment m' → tradeSurplus θ₀ θ s m' ≤ tradeSurplus θ₀ θ s m

/-- **Exercise 2.5 (i)**, existence (Tirole, p. 110): an efficient assignment exists. -/
theorem exercise_2_5_i_exists {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) :
    ∃ m, IsEfficientAssignment θ₀ θ s m := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m : Fin n → Option (Fin n) => IsAssignment m))
    (tradeSurplus θ₀ θ s) ⟨fun _ => none, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun j k i h _ => by simp at h⟩⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun m' hm' => hmax m' (by simp [hm'])⟩

theorem tradeSurplus_update {n : ℕ} (θ₀ : ℝ) (θ s : Fin n → ℝ) (m : Fin n → Option (Fin n))
    (j : Fin n) (x : Option (Fin n)) :
    tradeSurplus θ₀ θ s (Function.update m j x) =
      tradeSurplus θ₀ θ s m + (pairGain θ₀ θ s j x - pairGain θ₀ θ s j (m j)) := by
  unfold tradeSurplus
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Function.update_of_ne hb]
  · simp

/-- If buyer `j` has no car, some car is unassigned (`n` cars, `n` buyers). -/
theorem exists_free_car {n : ℕ} {m : Fin n → Option (Fin n)} {j : Fin n}
    (hj : m j = none) : ∃ i, ∀ k, m k ≠ some i := by
  by_contra h
  push Not at h
  choose g hg using h
  have hinj : Function.Injective g := by
    intro a b hab
    have h1 := hg a
    have h2 := hg b
    rw [hab, h2] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj j
  have := hg i
  rw [hi, hj] at this
  simp at this

/-- **Exercise 2.5 (i)**, the efficient volume (Tirole, p. 110; Answers, p. 127): when all cars
have positive quality, an efficient assignment gives a car to every buyer with `θ > θ₀` and to no
buyer with `θ < θ₀`. -/
theorem exercise_2_5_i_volume {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) :
    (∀ j, θ₀ < θ j → m j ≠ none) ∧ ∀ j, θ j < θ₀ → m j = none := by
  obtain ⟨hm, hmax⟩ := he
  refine ⟨fun j hj hnone => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi⟩ := exists_free_car hnone
    have hm' : IsAssignment (Function.update m j (some i)) := by
      intro a b c ha hb
      by_cases haj : a = j <;> by_cases hbj : b = j
      · rw [haj, hbj]
      · rw [haj, Function.update_self] at ha
        rw [Function.update_of_ne hbj] at hb
        cases ha; exact absurd hb (hi b)
      · rw [hbj, Function.update_self] at hb
        rw [Function.update_of_ne haj] at ha
        cases hb; exact absurd ha (hi a)
      · rw [Function.update_of_ne haj] at ha
        rw [Function.update_of_ne hbj] at hb
        exact hm a b c ha hb
    have := hmax _ hm'
    rw [tradeSurplus_update, hnone] at this
    simp only [pairGain, sub_zero] at this
    nlinarith [hs i]
  · by_contra hsome
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hsome
    have hm' : IsAssignment (Function.update m j none) := by
      intro a b c ha hb
      by_cases haj : a = j
      · rw [haj, Function.update_self] at ha; simp at ha
      by_cases hbj : b = j
      · rw [hbj, Function.update_self] at hb; simp at hb
      rw [Function.update_of_ne haj] at ha
      rw [Function.update_of_ne hbj] at hb
      exact hm a b c ha hb
    have := hmax _ hm'
    rw [tradeSurplus_update, hi] at this
    simp only [pairGain, zero_sub] at this
    nlinarith [hs i]

/-- **Exercise 2.5 (i)**: the efficient volume of trade is the number of buyers with `θ > θ₀`
(the book's `N[1 − G(θ₀)]`), when no buyer has exactly `θ = θ₀`. -/
theorem exercise_2_5_i_count {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hθ : ∀ j, θ j ≠ θ₀) {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) :
    (Finset.univ.filter (fun j => m j ≠ none)).card =
      (Finset.univ.filter (fun j => θ₀ < θ j)).card := by
  obtain ⟨h1, h2⟩ := exercise_2_5_i_volume hs he
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro hj
    rcases lt_or_gt_of_ne (hθ j) with h | h
    · exact absurd (h2 j h) hj
    · exact h
  · exact h1 j

/-- **Exercise 2.5 (i)**, the efficient mix (Tirole, p. 110; Answers, p. 127): "high `θ`'s should
get
high `s`'s". In an efficient assignment, if buyer `j` has a higher taste than buyer `k`, she gets a
car of at least the same quality. -/
theorem exercise_2_5_i_mix {n : ℕ} {θ₀ : ℝ} {θ s : Fin n → ℝ}
    {m : Fin n → Option (Fin n)} (he : IsEfficientAssignment θ₀ θ s m) {j k i i' : Fin n}
    (hj : m j = some i) (hk : m k = some i') (hθ : θ k < θ j) : s i' ≤ s i := by
  obtain ⟨hm, hmax⟩ := he
  have hjk : j ≠ k := fun h => by rw [h] at hθ; exact lt_irrefl _ hθ
  have hii : i ≠ i' := fun h => hjk (hm j k i hj (h ▸ hk))
  by_contra hlt
  push Not at hlt
  set m₁ := Function.update m j (some i') with hm₁
  set m₂ := Function.update m₁ k (some i) with hm₂
  have hm₂a : IsAssignment m₂ := by
    have e : ∀ l, m₂ l = if l = k then some i else if l = j then some i' else m l := by
      intro l
      simp only [hm₂, hm₁, Function.update_apply]
    intro a b c ha hb
    rw [e] at ha hb
    split_ifs at ha hb with h1 h2 h3 h4 h5 h6 <;> subst_vars <;> first
      | rfl
      | (exact absurd (Option.some_injective _ (ha.trans hb.symm)) hii)
      | (exact absurd (Option.some_injective _ (hb.trans ha.symm)) hii)
      | (exact absurd (hm _ _ _ hb hj) (by assumption))
      | (exact absurd (hm _ _ _ hb hk) (by assumption))
      | (exact absurd (hm _ _ _ ha hj) (by assumption))
      | (exact absurd (hm _ _ _ ha hk) (by assumption))
      | (cases ha; exact absurd (hm _ _ _ hb hj) (by assumption))
      | (cases ha; exact absurd (hm _ _ _ hb hk) (by assumption))
      | (cases hb; exact absurd (hm _ _ _ ha hj) (by assumption))
      | (cases hb; exact absurd (hm _ _ _ ha hk) (by assumption))
      | exact hm a b c ha hb
  have := hmax _ hm₂a
  rw [hm₂, tradeSurplus_update, hm₁, tradeSurplus_update, Function.update_of_ne hjk.symm, hk,
    hj] at this
  simp only [pairGain] at this
  nlinarith

/-! ### (ii) Supply, average quality and demand -/

/-- The distribution `F(x) = ∫_{s_min}^x f` of qualities among potential sellers. -/
noncomputable def carCDF (f : ℝ → ℝ) (smin x : ℝ) : ℝ := ∫ s in smin..x, f s

/-- The average quality of the cars with `s ≤ x`: `(∫_{s_min}^x s f(s) ds)/F(x)`. -/
noncomputable def carAvg (f : ℝ → ℝ) (smin x : ℝ) : ℝ := (∫ s in smin..x, s * f s) / carCDF f smin x

/-- The marginal seller's quality at price `p`: `min(p/θ₀, s_max)` (a seller sells iff `θ₀s ≤ p`).
-/
noncomputable def carCut (θ₀ smax p : ℝ) : ℝ := min (p / θ₀) smax

/-- Supply `O(p) = NF(p/θ₀)` (Tirole, Answers, p. 127). -/
noncomputable def carSupply (N θ₀ smin smax : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  N * carCDF f smin (carCut θ₀ smax p)

/-- Average quality on the market `sᵃ(p)` (Tirole, Answers, p. 127). -/
noncomputable def carAvgQ (θ₀ smin smax : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  carAvg f smin (carCut θ₀ smax p)

/-- Demand `D(p) = N(1 − G(p/sᵃ(p)))`: a buyer buys iff `θsᵃ(p) ≥ p` (Tirole, Answers, p. 127). -/
noncomputable def carDemand (N θ₀ smin smax : ℝ) (f G : ℝ → ℝ) (p : ℝ) : ℝ :=
  N * (1 - G (p / carAvgQ θ₀ smin smax f p))

/-- A competitive equilibrium price: `O(p) = D(p)` at `p > 0` (Tirole, Answers, p. 127). -/
def IsCarEq (N θ₀ smin smax : ℝ) (f G : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ carSupply N θ₀ smin smax f p = carDemand N θ₀ smin smax f G p

/-- **Exercise 2.5 (ii)** (Tirole, p. 110; Answers, p. 127): "a crucial check is that
`dsᵃ(p)/dp > 0`". With `f` continuous and positive on `(s_min, s_max)` and `p/θ₀` in that interval,
`sᵃ` is differentiable at `p` with positive derivative `f(x)(x − sᵃ(p))/(θ₀F(x))`, `x = p/θ₀`. -/
theorem exercise_2_5_ii_deriv {f : ℝ → ℝ} {θ₀ smin smax p : ℝ} (hθ₀ : 0 < θ₀)
    (hf : Continuous f) (hpos : ∀ s ∈ Set.Ioo smin smax, 0 < f s)
    (hx : p / θ₀ ∈ Set.Ioo smin smax) :
    ∃ d, 0 < d ∧ HasDerivAt (fun p' => carAvg f smin (p' / θ₀)) d p := by
  set x := p / θ₀ with hxdef
  set A := ∫ s in smin..x, s * f s with hA
  set B := carCDF f smin x with hB
  have hgc : Continuous fun s => s * f s := continuous_id.mul hf
  have hdA : HasDerivAt (fun y => ∫ s in smin..y, s * f s) (x * f x) x :=
    (hgc.integral_hasStrictDerivAt smin x).hasDerivAt
  have hdB : HasDerivAt (fun y => carCDF f smin y) (f x) x :=
    (hf.integral_hasStrictDerivAt smin x).hasDerivAt
  have hBpos : 0 < B := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) _ hx.1
    intro s hs; exact hpos s ⟨hs.1, hs.2.trans hx.2⟩
  have hgap : 0 < x * B - A := by
    have : x * B - A = ∫ s in smin..x, (x - s) * f s := by
      rw [hB, carCDF, hA, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hf.const_mul x).intervalIntegrable _ _)
          (hgc.intervalIntegrable _ _)]
      congr 1; funext s; ring
    rw [this]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun s => (x - s) * f s)
      ((by fun_prop : Continuous fun s => (x - s) * f s).intervalIntegrable _ _) _ hx.1
    intro s hs
    exact mul_pos (by linarith [hs.2]) (hpos s ⟨hs.1, hs.2.trans hx.2⟩)
  have hfx : 0 < f x := hpos x hx
  have hq : HasDerivAt (fun y => (∫ s in smin..y, s * f s) / carCDF f smin y)
      ((x * f x * B - A * f x) / B ^ 2) x := hdA.div hdB hBpos.ne'
  have hlin : HasDerivAt (fun p' : ℝ => p' / θ₀) (1 / θ₀) p := by
    simpa using (hasDerivAt_id p).div_const θ₀
  refine ⟨(x * f x * B - A * f x) / B ^ 2 * (1 / θ₀), ?_, ?_⟩
  · have : x * f x * B - A * f x = f x * (x * B - A) := by ring
    rw [this]
    positivity
  · exact hq.comp p hlin

/-- The uniform distribution function on `[0, 1]`, `G(y) = max(0, min(y, 1))`. -/
noncomputable def unifCDF (y : ℝ) : ℝ := max 0 (min y 1)

/-- The density `f(s) = (1 + 2s)/2` on `[0, 1]` used in the examples. -/
noncomputable def rampDensity (s : ℝ) : ℝ := (1 + 2 * s) / 2

theorem carCDF_ramp (x : ℝ) : carCDF rampDensity 0 x = (x + x ^ 2) / 2 := by
  unfold carCDF rampDensity
  have : (fun s : ℝ => (1 + 2 * s) / 2) = fun s => 1 / 2 + s := by funext s; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

theorem carMoment_ramp (x : ℝ) :
    ∫ s in (0 : ℝ)..x, s * rampDensity s = x ^ 2 / 4 + x ^ 3 / 3 := by
  unfold rampDensity
  have : (fun s : ℝ => s * ((1 + 2 * s) / 2)) = fun s => (1 / 2) * s + s ^ 2 := by
    funext s; ring
  rw [this, intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul _)
    (intervalIntegral.intervalIntegrable_pow 2), intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- **Exercise 2.5 (ii)** (Tirole, p. 110): "explain why the demand curve is not necessarily
downward sloping (in spite of the absence of income effects)". With `f(s) = (1 + 2s)/2` on `[0, 1]`,
`θ₀ = 1/2` and `G` uniform on `[0, 1]`, a price increase from `1/4` to `1/2` raises the average
quality from `5/18` to `7/12` so much that demand rises from `N/10` to `N/7`. -/
theorem exercise_2_5_ii_upward {N : ℝ} (hN : 0 < N) :
    carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 ∧
      carAvgQ (1 / 2) 0 1 rampDensity (1 / 2) = 7 / 12 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) = N / 10 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) = N / 7 ∧
      carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) <
        carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) := by
  have h1 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 := by
    unfold carAvgQ carAvg carCut
    rw [carCDF_ramp, carMoment_ramp]; norm_num
  have h2 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 2) = 7 / 12 := by
    unfold carAvgQ carAvg carCut
    rw [carCDF_ramp, carMoment_ramp]; norm_num
  have d1 : carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 4) = N / 10 := by
    unfold carDemand unifCDF; rw [h1]; norm_num; ring
  have d2 : carDemand N (1 / 2) 0 1 rampDensity unifCDF (1 / 2) = N / 7 := by
    unfold carDemand unifCDF; rw [h2]; norm_num; ring
  refine ⟨h1, h2, d1, d2, ?_⟩
  rw [d1, d2]; linarith

/-! ### (iii) Uniform distributions -/

theorem carCDF_one (x : ℝ) : carCDF (fun _ => 1) 0 x = x := by
  simp [carCDF]

theorem carAvg_one {x : ℝ} (hx : 0 < x) : carAvg (fun _ => 1) 0 x = x / 2 := by
  unfold carAvg
  rw [carCDF_one]
  simp only [mul_one, integral_id]
  field_simp
  ring

/-- **Exercise 2.5 (iii)** (Tirole, p. 110; Answers, p. 127). With `f` and `g` uniform on `[0, 1]`,
`O(p) = Np/θ₀`, `sᵃ(p) = p/2θ₀` and `D(p) = N(1 − 2θ₀)` for `p ≤ θ₀`. If `θ₀ ≥ 1/2` there is no
trade (no competitive equilibrium at a positive price); if `θ₀ < 1/2` the unique competitive
equilibrium is `p = θ₀ − 2θ₀²`, with volume `N(1 − 2θ₀) < N(1 − θ₀)`, the efficient volume: trade is
suboptimal. -/
theorem exercise_2_5_iii {N θ₀ : ℝ} (hN : 0 < N) (hθ₀ : 0 < θ₀) :
    (1 / 2 ≤ θ₀ → ∀ p, ¬ IsCarEq N θ₀ 0 1 (fun _ => 1) unifCDF p) ∧
      (θ₀ < 1 / 2 → ∀ p, IsCarEq N θ₀ 0 1 (fun _ => 1) unifCDF p ↔ p = θ₀ - 2 * θ₀ ^ 2) ∧
      (θ₀ < 1 / 2 → carSupply N θ₀ 0 1 (fun _ => 1) (θ₀ - 2 * θ₀ ^ 2) = N * (1 - 2 * θ₀) ∧
        N * (1 - 2 * θ₀) < N * (1 - θ₀)) := by
  -- supply and demand in closed form
  have hS : ∀ p, 0 < p → carSupply N θ₀ 0 1 (fun _ => 1) p = N * min (p / θ₀) 1 := by
    intro p _; rw [carSupply, carCut, carCDF_one]
  have hA : ∀ p, 0 < p → carAvgQ θ₀ 0 1 (fun _ => 1) p = min (p / θ₀) 1 / 2 := by
    intro p hp
    rw [carAvgQ, carCut, carAvg_one (lt_min (div_pos hp hθ₀) one_pos)]
  have hDlow : ∀ p, 0 < p → p ≤ θ₀ →
      carDemand N θ₀ 0 1 (fun _ => 1) unifCDF p = N * (1 - unifCDF (2 * θ₀)) := by
    intro p hp hpθ
    rw [carDemand, hA p hp, min_eq_left ((div_le_one hθ₀).2 hpθ)]
    congr 3
    field_simp
  have hDhigh : ∀ p, θ₀ < p →
      carDemand N θ₀ 0 1 (fun _ => 1) unifCDF p = N * (1 - unifCDF (2 * p)) := by
    intro p hp
    rw [carDemand, hA p (hθ₀.trans hp), min_eq_right ((one_le_div hθ₀).2 hp.le)]
    congr 3
    field_simp
  refine ⟨fun hθ p ⟨hp, heq⟩ => ?_, fun hθ p => ⟨fun ⟨hp, heq⟩ => ?_, fun hpeq => ?_⟩,
    fun hθ => ⟨?_, by nlinarith⟩⟩
  · have hG : ∀ y, 1 ≤ y → unifCDF y = 1 := fun y hy => by
      unfold unifCDF; rw [min_eq_right hy, max_eq_right zero_le_one]
    have hm : 0 < min (p / θ₀) 1 := lt_min (div_pos hp hθ₀) one_pos
    rcases le_or_gt p θ₀ with hpθ | hpθ
    · rw [hS p hp, hDlow p hp hpθ, hG _ (by linarith), sub_self, mul_zero] at heq
      nlinarith
    · rw [hS p hp, hDhigh p hpθ, hG _ (by linarith), sub_self, mul_zero] at heq
      nlinarith
  · rcases le_or_gt p θ₀ with hpθ | hpθ
    · have hmin : min (p / θ₀) 1 = p / θ₀ := min_eq_left ((div_le_one hθ₀).2 hpθ)
      have hG : unifCDF (2 * θ₀) = 2 * θ₀ := by
        unfold unifCDF; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [hS p hp, hDlow p hp hpθ, hG, hmin] at heq
      have := mul_left_cancel₀ hN.ne' heq
      field_simp at this
      linarith
    · exfalso
      rw [hS p hp, hDhigh p hpθ, min_eq_right ((one_le_div hθ₀).2 hpθ.le)] at heq
      have hG : 2 * θ₀ < unifCDF (2 * p) ∨ unifCDF (2 * p) = 1 := by
        unfold unifCDF
        rcases le_or_gt (2 * p) 1 with h | h
        · left; rw [min_eq_left h, max_eq_right (by linarith)]; linarith
        · right; rw [min_eq_right h.le, max_eq_right zero_le_one]
      have : 0 ≤ unifCDF (2 * p) := le_max_left _ _
      rcases hG with hG | hG <;> nlinarith
  · have hp : 0 < θ₀ - 2 * θ₀ ^ 2 := by nlinarith
    have hpθ : θ₀ - 2 * θ₀ ^ 2 ≤ θ₀ := by nlinarith
    refine ⟨hpeq ▸ hp, ?_⟩
    have hmin : min ((θ₀ - 2 * θ₀ ^ 2) / θ₀) 1 = (θ₀ - 2 * θ₀ ^ 2) / θ₀ :=
      min_eq_left ((div_le_one hθ₀).2 hpθ)
    have hG : unifCDF (2 * θ₀) = 2 * θ₀ := by
      unfold unifCDF; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [hpeq, hS _ hp, hDlow _ hp hpθ, hG, hmin]
    field_simp
  · have hp : 0 < θ₀ - 2 * θ₀ ^ 2 := by nlinarith
    have hpθ : θ₀ - 2 * θ₀ ^ 2 ≤ θ₀ := by nlinarith
    rw [hS _ hp, min_eq_left ((div_le_one hθ₀).2 hpθ)]
    field_simp

/-! ### (iv) Multiple equilibria and their Pareto ranking -/

/-- **Exercise 2.5 (iv)** (Tirole, p. 110; Answers, p. 127). Let `p₁ < p₂` be two competitive
equilibrium prices with strictly increasing supply, `G` monotone and `0 < sᵃ(p₁) ≤ sᵃ(p₂)`. Then
`p₂/sᵃ(p₂) < p₁/sᵃ(p₁)` and every buyer who trades at `p₁` is strictly better off at `p₂`
(suppliers are too: their payoff `max(p, θ₀s)` rises). The higher-price equilibrium Pareto
dominates. -/
theorem exercise_2_5_iv {N θ₀ smin smax : ℝ} {f G : ℝ → ℝ} {p₁ p₂ : ℝ} (hN : 0 < N)
    (hG : Monotone G) (h₁ : IsCarEq N θ₀ smin smax f G p₁) (h₂ : IsCarEq N θ₀ smin smax f G p₂)
    (hO : carSupply N θ₀ smin smax f p₁ < carSupply N θ₀ smin smax f p₂)
    (ha₁ : 0 < carAvgQ θ₀ smin smax f p₁)
    (ha : carAvgQ θ₀ smin smax f p₁ ≤ carAvgQ θ₀ smin smax f p₂) (hp : p₁ < p₂) :
    p₂ / carAvgQ θ₀ smin smax f p₂ < p₁ / carAvgQ θ₀ smin smax f p₁ ∧
      (∀ θ, p₁ ≤ θ * carAvgQ θ₀ smin smax f p₁ →
        θ * carAvgQ θ₀ smin smax f p₁ - p₁ < θ * carAvgQ θ₀ smin smax f p₂ - p₂) ∧
      ∀ s, max p₁ (θ₀ * s) ≤ max p₂ (θ₀ * s) := by
  set a₁ := carAvgQ θ₀ smin smax f p₁
  set a₂ := carAvgQ θ₀ smin smax f p₂
  have hD : carDemand N θ₀ smin smax f G p₁ < carDemand N θ₀ smin smax f G p₂ := by
    rw [← h₁.2, ← h₂.2]; exact hO
  have hr : p₂ / a₂ < p₁ / a₁ := by
    by_contra hc
    push Not at hc
    have := hG hc
    unfold carDemand at hD
    nlinarith
  refine ⟨hr, fun θ hθ => ?_, fun s => max_le_max hp.le le_rfl⟩
  have ha₂ : 0 < a₂ := ha₁.trans_le ha
  have hθr : p₁ / a₁ ≤ θ := by rw [div_le_iff₀ ha₁]; linarith
  have e₁ : θ * a₁ - p₁ = a₁ * (θ - p₁ / a₁) := by field_simp
  have e₂ : θ * a₂ - p₂ = a₂ * (θ - p₂ / a₂) := by field_simp
  rw [e₁, e₂]
  have : 0 < θ - p₂ / a₂ := by linarith
  calc a₁ * (θ - p₁ / a₁) < a₁ * (θ - p₂ / a₂) := by
        exact mul_lt_mul_of_pos_left (by linarith) ha₁
    _ ≤ a₂ * (θ - p₂ / a₂) := mul_le_mul_of_nonneg_right ha this.le

/-- The buyers' distribution of the multiple-equilibrium example: piecewise linear through
`(0, 0)`, `(7/8, 11/32)`, `(9/10, 5/8)`, `(1, 1)`. -/
noncomputable def twoEqCDF (θ : ℝ) : ℝ :=
  if θ ≤ 7 / 8 then 11 / 28 * θ else if θ ≤ 9 / 10 then 11 / 32 + 45 / 4 * (θ - 7 / 8)
  else 5 / 8 + 15 / 4 * (θ - 9 / 10)

theorem twoEqCDF_mono : Monotone twoEqCDF := by
  intro a b hab
  unfold twoEqCDF
  split_ifs <;> linarith

/-- **Exercise 2.5 (iv)** (Tirole, p. 110; Answers, p. 127): "by varying `F` and `G`, one can easily
obtain multiple intersections". With `f(s) = (1 + 2s)/2` on `[0, 1]`, `θ₀ = 1/2` and the
distribution `twoEqCDF` on `[0, 1]` (so `θ_min = 0 < θ₀ < θ_max = 1`), both `p₁ = 1/4` and
`p₂ = 3/8` are competitive equilibrium prices, with average qualities `5/18 < 3/7`; supply rises
from `3N/8` to `21N/32`. -/
theorem exercise_2_5_iv_multiple {N : ℝ} (hN : 0 < N) :
    IsCarEq N (1 / 2) 0 1 rampDensity twoEqCDF (1 / 4) ∧
      IsCarEq N (1 / 2) 0 1 rampDensity twoEqCDF (3 / 8) ∧
      carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 ∧
      carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) = 3 / 7 ∧
      carSupply N (1 / 2) 0 1 rampDensity (1 / 4) < carSupply N (1 / 2) 0 1 rampDensity (3 / 8) ∧
      twoEqCDF 0 = 0 ∧ twoEqCDF 1 = 1 := by
  have a1 : carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) = 5 / 18 := by
    unfold carAvgQ carAvg carCut; rw [carCDF_ramp, carMoment_ramp]; norm_num
  have a2 : carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) = 3 / 7 := by
    unfold carAvgQ carAvg carCut; rw [carCDF_ramp, carMoment_ramp]; norm_num
  have s1 : carSupply N (1 / 2) 0 1 rampDensity (1 / 4) = 3 * N / 8 := by
    unfold carSupply carCut; rw [carCDF_ramp]; norm_num; ring
  have s2 : carSupply N (1 / 2) 0 1 rampDensity (3 / 8) = 21 * N / 32 := by
    unfold carSupply carCut; rw [carCDF_ramp]; norm_num; ring
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, a1, a2, by rw [s1, s2]; linarith,
    by norm_num [twoEqCDF], by norm_num [twoEqCDF]⟩
  · rw [s1, carDemand, a1]; norm_num [twoEqCDF]; ring
  · rw [s2, carDemand, a2]; norm_num [twoEqCDF]; ring

/-- **Correction to the Answers to Exercise 2.5 (iv)** (Tirole, p. 127). The Answers conclude
`θsᵃ(p₂) − p₂ > θsᵃ(p₁) − p₁` "for all `θ`"; this fails for buyers who do not trade, e.g. `θ = 0`
(in the support `[0, 1]`) in the two-equilibrium example. -/
theorem exercise_2_5_iv_counterexample :
    ¬ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      θ * carAvgQ (1 / 2) 0 1 rampDensity (1 / 4) - 1 / 4 <
        θ * carAvgQ (1 / 2) 0 1 rampDensity (3 / 8) - 3 / 8 := by
  intro h
  have := h 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-! ### (v) A minimum quality standard -/

/-- Gains from trade when the volume `vol` of cars of average quality `sᵃ` is randomly matched with
the buyers `θ ≥ r` of a uniform population on `[0, 1]`: `vol·sᵃ·(E[θ | θ ≥ r] − θ₀)`. -/
noncomputable def tradeGains (vol sa r θ₀ : ℝ) : ℝ := vol * sa * ((1 + r) / 2 - θ₀)

/-- **Exercise 2.5 (v)** (Tirole, p. 110; Answers, p. 127). With `f`, `g` uniform on `[0, 1]` and
`θ₀ = 1/2`, there is no trade without a standard (part iii). Under an enforceable minimum quality
standard `s₀ > 0` (with `s₀ + s₀² ≤ 1`) the average quality at price `p` is `(p/θ₀ + s₀)/2`, and
trade
occurs at `p = √(s₀ + s₀²)/2`: supply `N(2p − s₀)` equals demand `N(1 − p/sᵃ(p))`, both positive,
and the
gains from trade are positive. The standard improves welfare. -/
theorem exercise_2_5_v {N s₀ : ℝ} (hN : 0 < N) (hs₀ : 0 < s₀) (hs₁ : s₀ + s₀ ^ 2 ≤ 1) :
    (∀ p, ¬ IsCarEq N (1 / 2) 0 1 (fun _ => 1) unifCDF p) ∧
      let p := Real.sqrt (s₀ + s₀ ^ 2) / 2
      carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p = (p / (1 / 2) + s₀) / 2 ∧
      IsCarEq N (1 / 2) s₀ 1 (fun _ => 1) unifCDF p ∧
      0 < carSupply N (1 / 2) s₀ 1 (fun _ => 1) p ∧
      0 < tradeGains (carSupply N (1 / 2) s₀ 1 (fun _ => 1) p)
        (carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p) (p / carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p)
        (1 / 2) := by
  refine ⟨(exercise_2_5_iii hN (by norm_num)).1 le_rfl, ?_⟩
  intro p
  have hq : 0 < s₀ + s₀ ^ 2 := by positivity
  have hsq : Real.sqrt (s₀ + s₀ ^ 2) ^ 2 = s₀ + s₀ ^ 2 := Real.sq_sqrt hq.le
  have hsqpos : 0 < Real.sqrt (s₀ + s₀ ^ 2) := Real.sqrt_pos.2 hq
  have hp : p = Real.sqrt (s₀ + s₀ ^ 2) / 2 := rfl
  have hp0 : 0 < p := by rw [hp]; positivity
  -- the marginal seller `x = 2p` lies in `(s₀, 1]`
  have hx1 : 2 * p ≤ 1 := by
    rw [hp]
    have : Real.sqrt (s₀ + s₀ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hs₁
    linarith
  have hxs : s₀ < 2 * p := by
    rw [hp]
    have : s₀ < Real.sqrt (s₀ + s₀ ^ 2) := by
      rw [Real.lt_sqrt hs₀.le]; linarith
    linarith
  have hcut : carCut (1 / 2) 1 p = 2 * p := by
    rw [carCut, min_eq_left (by rw [div_le_one (by norm_num)]; linarith)]; ring
  have hcdf : carCDF (fun _ => 1) s₀ (2 * p) = 2 * p - s₀ := by simp [carCDF]
  have havg : carAvgQ (1 / 2) s₀ 1 (fun _ => 1) p = (2 * p + s₀) / 2 := by
    rw [carAvgQ, hcut, carAvg, hcdf]
    simp only [mul_one, integral_id]
    have : 2 * p - s₀ ≠ 0 := by linarith
    field_simp
    ring
  have hsup : carSupply N (1 / 2) s₀ 1 (fun _ => 1) p = N * (2 * p - s₀) := by
    rw [carSupply, hcut, hcdf]
  have hr0 : 0 < p / ((2 * p + s₀) / 2) := div_pos hp0 (by linarith)
  have hr1 : p / ((2 * p + s₀) / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr2 : 1 / 2 < p / ((2 * p + s₀) / 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨by rw [havg]; ring, ⟨hp0, ?_⟩, by rw [hsup]; nlinarith, ?_⟩
  · rw [hsup, carDemand, havg, unifCDF, min_eq_left hr1.le, max_eq_right hr0.le]
    congr 1
    have hp2 : p ^ 2 = (s₀ + s₀ ^ 2) / 4 := by rw [hp, div_pow, hsq]; ring
    field_simp
    nlinarith
  · rw [tradeGains, hsup, havg]
    have : 0 < (1 + p / ((2 * p + s₀) / 2)) / 2 - 1 / 2 := by linarith
    have : 0 < N * (2 * p - s₀) := by nlinarith
    positivity

end TIO.ProductSelection
