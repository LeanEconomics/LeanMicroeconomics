/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.CapitalAccumulation

/-!
# Finite-horizon capacity games and optimality of the linear Markov equilibrium

Tirole, §8.6.1.1, p. 342 and footnote 79, for the quadratic profit `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` of the
alternating-move capacity game (capacities in `ℝ`, as in `IsCapMPE`).

* `IsCapFHEqm`: the backward-induction (subgame-perfect) conditions of the finite-horizon game,
  indexed by the number `n` of periods left: `Vᵢ(n)`, `Wᵢ(n)`, `Rᵢ(n)` as in (8.7)–(8.9), with
  `Vᵢ(0) = Wᵢ(0) = 0`.
* `capFH d δ n`: the explicit backward induction, a linear reaction `Rₙ(K) = aₙ − bₙK` and
  quadratic value functions. `footnote_8_79`: it satisfies `IsCapFHEqm`, each `Rₙ(K₂)` is the
  unique maximiser, and for `n ≥ 1` the slope `−bₙ` lies in `[−1/2, 0)` and the intercept `aₙ`
  in `[0, d]`. `footnote_8_79_unique`: every finite-horizon solution is this one.
  `footnote_8_79_contraction`: the slope recursion `bₙ₊₂ = g(bₙ, bₙ₊₁)` is a contraction on
  `[0, 1/2]²` (Lipschitz constants `1/16` and `5/8`).
* `claim_8_6_h_limit`: as the horizon tends to infinity, `aₙ` and `bₙ` converge to the
  coefficients of the linear Markov perfect equilibrium of `claim_8_6_h`, so every finite-horizon
  reaction function converges pointwise to `R(K) = a − bK`, which satisfies (8.7)–(8.9).
* `capMPE_optimal_of_bddBelow`: unimprovability implies optimality when `V¹` is only bounded
  below (and bounded along the equilibrium path); `claim_8_6_h_optimal` applies it to the
  quadratic linear equilibrium, whose `V` is unbounded above on `ℝ`: no capacity sequence of
  firm 1 against `R` does better than `V(K₂)`, and following `R` attains it.

Departure (corrections file): footnote 79's "contraction mapping in the space of such functions"
is proved on the coefficients: the slope map is a contraction, and the intercept recursion is an
asymptotically contracting linear recursion; convergence is pointwise in `K`.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## The finite-horizon game -/

/-- **Finite-horizon equilibrium conditions** (Tirole, §8.6.1.1, p. 342, footnote 79). With `n`
periods left, `Vᵢ(n)(Kⱼ)` is the value of firm `i` when it moves facing the rival's locked
capacity `Kⱼ`, `Wᵢ(n)(Kᵢ)` its value when it is locked into `Kᵢ` and the rival moves, and
`Rᵢ(n)` the reaction of firm `i` when it moves with `n` periods left. Backward induction:
`Vᵢ(0) = Wᵢ(0) = 0`; `Rᵢ(n + 1)(Kⱼ)` maximises `Πⁱ(K, Kⱼ) + δWᵢ(n)(K)` with value
`Vᵢ(n + 1)(Kⱼ)`; and `Wᵢ(n + 1)(Kᵢ) = Πⁱ(Kᵢ, Rⱼ(n + 1)(Kᵢ)) + δVᵢ(n)(Rⱼ(n + 1)(Kᵢ))`. -/
def IsCapFHEqm (P₁ P₂ : ℝ → ℝ → ℝ) (δ : ℝ) (R₁ R₂ V₁ W₁ V₂ W₂ : ℕ → ℝ → ℝ) : Prop :=
  V₁ 0 = 0 ∧ W₁ 0 = 0 ∧ V₂ 0 = 0 ∧ W₂ 0 = 0 ∧ ∀ n : ℕ,
    (∀ K₂, V₁ (n + 1) K₂ = P₁ (R₁ (n + 1) K₂) K₂ + δ * W₁ n (R₁ (n + 1) K₂)) ∧
    (∀ K₂ K, P₁ K K₂ + δ * W₁ n K ≤ V₁ (n + 1) K₂) ∧
    (∀ K₁, W₁ (n + 1) K₁ = P₁ K₁ (R₂ (n + 1) K₁) + δ * V₁ n (R₂ (n + 1) K₁)) ∧
    (∀ K₁, V₂ (n + 1) K₁ = P₂ (R₂ (n + 1) K₁) K₁ + δ * W₂ n (R₂ (n + 1) K₁)) ∧
    (∀ K₁ K, P₂ K K₁ + δ * W₂ n K ≤ V₂ (n + 1) K₁) ∧
    (∀ K₂, W₂ (n + 1) K₂ = P₂ K₂ (R₁ (n + 1) K₂) + δ * V₂ n (R₁ (n + 1) K₂))

/-- The coefficients of the backward induction with `n` periods left: reaction
`R(K) = a − bK`, `V(K) = v − aK + (b/2)K²`, `W(K) = u + w₁K + w₂K²`. -/
structure CapFHState where
  /-- Intercept of the reaction function. -/
  a : ℝ
  /-- Minus the slope of the reaction function. -/
  b : ℝ
  /-- Constant term of `V`. -/
  v : ℝ
  /-- Constant term of `W`. -/
  u : ℝ
  /-- Linear coefficient of `W`. -/
  w1 : ℝ
  /-- Quadratic coefficient of `W`. -/
  w2 : ℝ

/-- The reaction function `R(K) = a − bK` of a state. -/
def capFHR (s : CapFHState) (K : ℝ) : ℝ := s.a - s.b * K

/-- The mover's value `V(K) = v − aK + (b/2)K²` of a state. -/
noncomputable def capFHV (s : CapFHState) (K : ℝ) : ℝ := s.v - s.a * K + s.b / 2 * K ^ 2

/-- The locked firm's value `W(K) = u + w₁K + w₂K²` of a state. -/
def capFHW (s : CapFHState) (K : ℝ) : ℝ := s.u + s.w1 * K + s.w2 * K ^ 2

/-- The next state given the new reaction coefficients `a'`, `b'`. -/
noncomputable def capFHNext (d δ : ℝ) (s : CapFHState) (a' b' : ℝ) : CapFHState where
  a := a'
  b := b'
  v := (1 - δ * s.w2) * a' ^ 2 + δ * s.u
  u := δ * (s.v - s.a * a' + s.b / 2 * a' ^ 2)
  w1 := d - a' + δ * (s.a * b' - s.b * a' * b')
  w2 := -(1 - b') + δ * s.b * b' ^ 2 / 2

/-- One step of backward induction: from the coefficients with `n` periods left to those with
`n + 1` left. The mover maximises `K(d − K − Kⱼ) + δW(K)`, a concave quadratic when
`1 − δw₂ > 0`, with maximiser `(d + δw₁ − Kⱼ)/(2(1 − δw₂))`. -/
noncomputable def capFHStep (d δ : ℝ) (s : CapFHState) : CapFHState :=
  capFHNext d δ s ((d + δ * s.w1) / (2 * (1 - δ * s.w2))) (1 / (2 * (1 - δ * s.w2)))

/-- The backward induction with `n` periods left, starting from `V = W = 0`. -/
noncomputable def capFH (d δ : ℝ) : ℕ → CapFHState
  | 0 => ⟨0, 0, 0, 0, 0, 0⟩
  | n + 1 => capFHStep d δ (capFH d δ n)

theorem capFH_succ (d δ : ℝ) (n : ℕ) : capFH d δ (n + 1) = capFHStep d δ (capFH d δ n) := rfl

/-- The maximisation step: `V'(Kⱼ) − (Π(K, Kⱼ) + δW(K)) = (1 − δw₂)(K − R'(Kⱼ))²`. -/
theorem capFH_bellman_V {d δ : ℝ} (s : CapFHState) (hβ : 1 - δ * s.w2 ≠ 0) (Kj K : ℝ) :
    capFHV (capFHStep d δ s) Kj - (cqProfit d K Kj + δ * capFHW s K) =
      (1 - δ * s.w2) * (K - capFHR (capFHStep d δ s) Kj) ^ 2 := by
  simp only [capFHV, capFHW, capFHR, cqProfit, capFHStep, capFHNext]
  field_simp
  ring

/-- The locked firm's value: `W'(K) = Π(K, R'(K)) + δV(R'(K))`. -/
theorem capFH_bellman_W {d δ : ℝ} (s : CapFHState) (K : ℝ) :
    capFHW (capFHStep d δ s) K =
      cqProfit d K (capFHR (capFHStep d δ s) K) + δ * capFHV s (capFHR (capFHStep d δ s) K) := by
  simp only [capFHV, capFHW, capFHR, cqProfit, capFHStep, capFHNext]
  ring

/-- The bounds carried by the backward induction: `0 ≤ a ≤ d`, `0 ≤ b ≤ 1/2`, `−1 ≤ w₂ ≤ 0`. -/
def CapFHBounds (d : ℝ) (s : CapFHState) : Prop :=
  0 ≤ s.a ∧ s.a ≤ d ∧ 0 ≤ s.b ∧ s.b ≤ 1 / 2 ∧ -1 ≤ s.w2 ∧ s.w2 ≤ 0

/-- The arithmetic of one backward-induction step on the bounds (with `s`, `t` the coefficients
two and one steps back). -/
theorem capFH_bounds_real {d δ sa sb ta tb : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (sa0 : 0 ≤ sa) (sa1 : sa ≤ d) (sb0 : 0 ≤ sb) (sb1 : sb ≤ 1 / 2) (ta0 : 0 ≤ ta)
    (ta1 : ta ≤ d) (tb0 : 0 ≤ tb) (tb1 : tb ≤ 1 / 2) :
    1 ≤ 1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2) ∧
    1 / 4 ≤ 1 / (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ∧
    1 / (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ≤ 1 / 2 ∧
    0 ≤ (d + δ * (d - ta + δ * (sa * tb - sb * ta * tb))) /
      (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ∧
    (d + δ * (d - ta + δ * (sa * tb - sb * ta * tb))) /
      (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ≤ d := by
  have hδ2 : δ * δ ≤ 1 := by nlinarith
  have hstb : sb * tb ≤ 1 / 4 := by nlinarith
  have hw2 : -(1 - tb) + δ * sb * tb ^ 2 / 2 ≤ 0 := by
    have : δ * sb * tb ^ 2 / 2 ≤ 1 / 16 := by
      have hq : tb ^ 2 ≤ 1 / 4 := by nlinarith
      have : δ * sb ≤ 1 / 2 := by nlinarith
      have := mul_le_mul this hq (by positivity) (by norm_num)
      linarith
    linarith
  have hw2' : -1 ≤ -(1 - tb) + δ * sb * tb ^ 2 / 2 := by
    have : 0 ≤ δ * sb * tb ^ 2 / 2 := by positivity
    linarith
  set w2 := -(1 - tb) + δ * sb * tb ^ 2 / 2 with hw2def
  have hβ1 : 1 ≤ 1 - δ * w2 := by nlinarith
  have hβ2 : 1 - δ * w2 ≤ 2 := by nlinarith
  have hβ0 : 0 < 2 * (1 - δ * w2) := by linarith
  have hnum0 : 0 ≤ d + δ * (d - ta + δ * (sa * tb - sb * ta * tb)) := by
    have h1 : sb * ta * tb ≤ d / 4 := by
      have := mul_le_mul hstb ta1 ta0 (by norm_num)
      nlinarith
    have h2 : 0 ≤ sa * tb := mul_nonneg sa0 tb0
    have h3 : δ * δ * (sb * ta * tb) ≤ d / 4 := by
      have := mul_le_mul hδ2 h1 (by positivity) zero_le_one
      linarith
    have h4 : δ * ta ≤ d := by nlinarith
    nlinarith
  have hnum1 : d + δ * (d - ta + δ * (sa * tb - sb * ta * tb)) ≤ 2 * (1 - δ * w2) * d := by
    rw [hw2def]
    have h1 : sa * tb ≤ d * tb := mul_le_mul_of_nonneg_right sa1 tb0
    have h4 : 0 ≤ δ * ta := mul_nonneg hδ0 ta0
    have h6 : δ * δ * (d * (sb * tb ^ 2)) ≤ d / 8 := by
      have hs8 : sb * tb ^ 2 ≤ 1 / 8 := by nlinarith
      have := mul_le_mul hδ2 (show d * (sb * tb ^ 2) ≤ d / 8 by nlinarith) (by positivity)
        zero_le_one
      linarith
    have h7 : 0 ≤ δ * δ * (sb * ta * tb) := by positivity
    have h8 : δ * δ * (sa * tb) ≤ δ * δ * (d * tb) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : δ * δ * (d * tb) ≤ d / 2 := by
      have := mul_le_mul hδ2 (show d * tb ≤ d / 2 by nlinarith) (by positivity) zero_le_one
      linarith
    have h10 : δ * (d * tb) ≤ δ * (d / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ0
    linarith
  refine ⟨hβ1, ?_, ?_, div_nonneg hnum0 hβ0.le, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hβ0]; linarith
  · rw [div_le_div_iff₀ hβ0 (by norm_num)]; linarith
  · rw [div_le_iff₀ hβ0]; linarith

theorem capFH_bounds_step {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {s : CapFHState}
    (hs : CapFHBounds d s) (ht : CapFHBounds d (capFHStep d δ s)) :
    CapFHBounds d (capFHStep d δ (capFHStep d δ s)) ∧
      1 / 4 ≤ (capFHStep d δ (capFHStep d δ s)).b := by
  obtain ⟨sa0, sa1, sb0, sb1, -, -⟩ := hs
  obtain ⟨ta0, ta1, tb0, tb1, -, -⟩ := ht
  have hw2 : (capFHStep d δ s).w2 = -(1 - (capFHStep d δ s).b) +
      δ * s.b * (capFHStep d δ s).b ^ 2 / 2 := rfl
  have hw1 : (capFHStep d δ s).w1 = d - (capFHStep d δ s).a + δ * (s.a * (capFHStep d δ s).b -
      s.b * (capFHStep d δ s).a * (capFHStep d δ s).b) := rfl
  have hb' : (capFHStep d δ (capFHStep d δ s)).b =
      1 / (2 * (1 - δ * (capFHStep d δ s).w2)) := rfl
  have ha' : (capFHStep d δ (capFHStep d δ s)).a =
      (d + δ * (capFHStep d δ s).w1) / (2 * (1 - δ * (capFHStep d δ s).w2)) := rfl
  have hw2' : (capFHStep d δ (capFHStep d δ s)).w2 =
      -(1 - (capFHStep d δ (capFHStep d δ s)).b) +
        δ * (capFHStep d δ s).b * (capFHStep d δ (capFHStep d δ s)).b ^ 2 / 2 := rfl
  rw [hw2] at hb' ha'
  rw [hw1] at ha'
  unfold CapFHBounds
  generalize (capFHStep d δ (capFHStep d δ s)).b = B at hb' hw2' ⊢
  generalize (capFHStep d δ (capFHStep d δ s)).a = A at ha' ⊢
  generalize (capFHStep d δ (capFHStep d δ s)).w2 = W at hw2' ⊢
  generalize (capFHStep d δ s).a = ta at ta0 ta1 hb' ha'
  generalize (capFHStep d δ s).b = tb at tb0 tb1 hb' ha' hw2'
  obtain ⟨-, h1, h2, h3, h4⟩ := capFH_bounds_real hd hδ0 hδ1 sa0 sa1 sb0 sb1 ta0 ta1 tb0 tb1
  rw [← hb'] at h1 h2
  rw [← ha'] at h3 h4
  refine ⟨⟨h3, h4, by linarith, h2, ?_, ?_⟩, h1⟩
  · rw [hw2']
    have : 0 ≤ δ * tb * B ^ 2 / 2 := by positivity
    linarith
  · rw [hw2']
    have : δ * tb * B ^ 2 / 2 ≤ 1 / 16 := by
      have hq : B ^ 2 ≤ 1 / 4 := by nlinarith
      have : δ * tb ≤ 1 / 2 := by nlinarith
      have := mul_le_mul this hq (by positivity) (by norm_num)
      linarith
    linarith

/-- The backward induction stays in the class of footnote 79: for every number of periods left,
`0 ≤ aₙ ≤ d`, `0 ≤ bₙ ≤ 1/2`, `−1 ≤ w₂ ≤ 0`, and `bₙ ≥ 1/4` once `n ≥ 1`. -/
theorem capFH_bounds {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    CapFHBounds d (capFH d δ n) ∧ CapFHBounds d (capFH d δ (n + 1)) ∧
      1 / 4 ≤ (capFH d δ (n + 1)).b := by
  induction n with
  | zero =>
    have h1 : capFH d δ 1 = capFHStep d δ ⟨0, 0, 0, 0, 0, 0⟩ := rfl
    have h0 : capFH d δ 0 = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
    rw [h0]
    refine ⟨⟨le_rfl, hd, le_rfl, by norm_num, by norm_num, le_rfl⟩, ?_, ?_⟩
    · rw [h1]
      simp only [CapFHBounds, capFHStep, capFHNext]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · rw [h1]; simp only [capFHStep, capFHNext]; norm_num
  | succ n ih =>
    obtain ⟨h0, h1, -⟩ := ih
    have := capFH_bounds_step hd hδ0 hδ1 (s := capFH d δ n) h0 h1
    exact ⟨h1, this⟩

/-! ## Footnote 79: the finite-horizon solution -/

/-- **Footnote 79** (Tirole, p. 342). For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `d ≥ 0`, `0 ≤ δ < 1`, the
backward induction `capFH` gives a solution of the finite-horizon game in which both firms use
the linear reaction `Rₙ(K) = aₙ − bₙK` with `n` periods left; `Rₙ(Kⱼ)` is the unique maximiser of
`Π(K, Kⱼ) + δWₙ₋₁(K)`; and for `n ≥ 1` the slope `−bₙ` lies in `[−1/2, 0)` and the intercept
`aₙ` in `[0, d]` ("linear reaction functions with slopes between −1/2 and 0 and intercepts
between 0 and d"). -/
theorem footnote_8_79 {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsCapFHEqm (cqProfit d) (cqProfit d) δ (fun n => capFHR (capFH d δ n))
      (fun n => capFHR (capFH d δ n)) (fun n => capFHV (capFH d δ n))
      (fun n => capFHW (capFH d δ n)) (fun n => capFHV (capFH d δ n))
      (fun n => capFHW (capFH d δ n)) ∧
    (∀ n Kj K, cqProfit d K Kj + δ * capFHW (capFH d δ n) K = capFHV (capFH d δ (n + 1)) Kj →
      K = capFHR (capFH d δ (n + 1)) Kj) ∧
    ∀ n, 1 ≤ n → -(1 / 2) ≤ -(capFH d δ n).b ∧ -(capFH d δ n).b < 0 ∧
      0 ≤ (capFH d δ n).a ∧ (capFH d δ n).a ≤ d := by
  have hβ : ∀ n, 1 ≤ 1 - δ * (capFH d δ n).w2 := fun n => by
    obtain ⟨⟨-, -, -, -, h5, h6⟩, -⟩ := capFH_bounds hd hδ0 hδ1 n
    nlinarith
  have hV0 : capFHV (capFH d δ 0) = 0 := by funext K; simp [capFHV, capFH]
  have hW0 : capFHW (capFH d δ 0) = 0 := by funext K; simp [capFHW, capFH]
  have hE : ∀ n Kj, capFHV (capFH d δ (n + 1)) Kj = cqProfit d (capFHR (capFH d δ (n + 1)) Kj)
      Kj + δ * capFHW (capFH d δ n) (capFHR (capFH d δ (n + 1)) Kj) := by
    intro n Kj
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj
      (capFHR (capFH d δ (n + 1)) Kj)
    rw [capFH_succ] at this ⊢
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    linarith
  have hM : ∀ n Kj K, cqProfit d K Kj + δ * capFHW (capFH d δ n) K ≤
      capFHV (capFH d δ (n + 1)) Kj := by
    intro n Kj K
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj K
    rw [capFH_succ]
    nlinarith [hβ n, sq_nonneg (K - capFHR (capFHStep d δ (capFH d δ n)) Kj)]
  have hW : ∀ n K, capFHW (capFH d δ (n + 1)) K = cqProfit d K (capFHR (capFH d δ (n + 1)) K) +
      δ * capFHV (capFH d δ n) (capFHR (capFH d δ (n + 1)) K) := fun n K => by
    rw [capFH_succ]; exact capFH_bellman_W _ K
  refine ⟨⟨hV0, hW0, hV0, hW0, fun n => ⟨hE n, hM n, hW n, hE n, hM n, hW n⟩⟩, ?_, ?_⟩
  · intro n Kj K hK
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj K
    rw [← capFH_succ, hK, sub_self] at this
    have h0 : (K - capFHR (capFH d δ (n + 1)) Kj) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith [hβ n]
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, ⟨a0, a1, -, b1, -, -⟩, b0⟩ := capFH_bounds hd hδ0 hδ1 m
    exact ⟨by linarith, by linarith, a0, a1⟩

/-- One firm's step of the uniqueness argument: if `W' = Wₙ`, a reaction `R'` attaining the
maximum value `V'` equals `Rₙ₊₁`, and `V' = Vₙ₊₁`. -/
theorem capFH_step_unique {d δ : ℝ} {s : CapFHState} (hβ : 0 < 1 - δ * s.w2)
    {R' V' W' : ℝ → ℝ} (hW : W' = capFHW s)
    (hV : ∀ K₂, V' K₂ = cqProfit d (R' K₂) K₂ + δ * W' (R' K₂))
    (hmax : ∀ K₂ K, cqProfit d K K₂ + δ * W' K ≤ V' K₂) :
    R' = capFHR (capFHStep d δ s) ∧ V' = capFHV (capFHStep d δ s) := by
  subst hW
  have key : ∀ K₂, R' K₂ = capFHR (capFHStep d δ s) K₂ ∧ V' K₂ = capFHV (capFHStep d δ s) K₂ := by
    intro K₂
    have h1 := capFH_bellman_V (d := d) (δ := δ) s hβ.ne' K₂ (R' K₂)
    have h2 := capFH_bellman_V (d := d) (δ := δ) s hβ.ne' K₂ (capFHR (capFHStep d δ s) K₂)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h2
    have h3 := hmax K₂ (capFHR (capFHStep d δ s) K₂)
    have h4 := hV K₂
    have hsq : (R' K₂ - capFHR (capFHStep d δ s) K₂) ^ 2 = 0 := by
      have : 0 ≤ (R' K₂ - capFHR (capFHStep d δ s) K₂) ^ 2 := sq_nonneg _
      nlinarith
    have hR := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    refine ⟨by linarith, ?_⟩
    rw [hR] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
    linarith
  exact ⟨funext fun K₂ => (key K₂).1, funext fun K₂ => (key K₂).2⟩

/-- **Footnote 79** (Tirole, p. 342), uniqueness: every solution of the finite-horizon game
(`IsCapFHEqm`) for `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` is the backward induction `capFH`: both firms' value
functions with `n` periods left are `capFHV`, `capFHW`, and both reactions are `capFHR`. -/
theorem footnote_8_79_unique {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {R₁ R₂ V₁ W₁ V₂ W₂ : ℕ → ℝ → ℝ}
    (h : IsCapFHEqm (cqProfit d) (cqProfit d) δ R₁ R₂ V₁ W₁ V₂ W₂) (n : ℕ) :
    V₁ n = capFHV (capFH d δ n) ∧ W₁ n = capFHW (capFH d δ n) ∧ V₂ n = capFHV (capFH d δ n) ∧
      W₂ n = capFHW (capFH d δ n) ∧ R₁ (n + 1) = capFHR (capFH d δ (n + 1)) ∧
      R₂ (n + 1) = capFHR (capFH d δ (n + 1)) := by
  obtain ⟨hV1, hW1, hV2, hW2, hs⟩ := h
  have hβ : ∀ n, 0 < 1 - δ * (capFH d δ n).w2 := fun n => by
    obtain ⟨⟨-, -, -, -, h5, h6⟩, -⟩ := capFH_bounds hd hδ0 hδ1 n
    nlinarith
  have stepR : ∀ m, W₁ m = capFHW (capFH d δ m) → W₂ m = capFHW (capFH d δ m) →
      R₁ (m + 1) = capFHR (capFH d δ (m + 1)) ∧ V₁ (m + 1) = capFHV (capFH d δ (m + 1)) ∧
      R₂ (m + 1) = capFHR (capFH d δ (m + 1)) ∧ V₂ (m + 1) = capFHV (capFH d δ (m + 1)) := by
    intro m h1 h2
    obtain ⟨e1, m1, -, e2, m2, -⟩ := hs m
    have u1 := capFH_step_unique (hβ m) h1 e1 m1
    have u2 := capFH_step_unique (hβ m) h2 e2 m2
    rw [capFH_succ]
    exact ⟨u1.1, u1.2, u2.1, u2.2⟩
  have main : ∀ m, V₁ m = capFHV (capFH d δ m) ∧ W₁ m = capFHW (capFH d δ m) ∧
      V₂ m = capFHV (capFH d δ m) ∧ W₂ m = capFHW (capFH d δ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · funext K
          simp [hV1, hW1, hV2, hW2, capFHV, capFHW, capFH]
    | succ m ih =>
      obtain ⟨ihV1, ihW1, ihV2, ihW2⟩ := ih
      obtain ⟨r1, v1, r2, v2⟩ := stepR m ihW1 ihW2
      obtain ⟨-, -, w1, -, -, w2⟩ := hs m
      refine ⟨v1, funext fun K => ?_, v2, funext fun K => ?_⟩
      · rw [w1, r2, ihV1, capFH_succ, capFH_bellman_W]
      · rw [w2, r1, ihV2, capFH_succ, capFH_bellman_W]
  obtain ⟨a1, b1, a2, b2⟩ := main n
  obtain ⟨r1, -, r2, -⟩ := stepR n b1 b2
  exact ⟨a1, b1, a2, b2, r1, r2⟩

/-- The slope map of the backward induction: `bₙ₊₂ = g(bₙ, bₙ₊₁)` with
`g(x, y) = 1/(2(1 − δ(−(1 − y) + δxy²/2)))`. -/
noncomputable def capFHg (δ x y : ℝ) : ℝ := 1 / (2 * (1 - δ * (-(1 - y) + δ * x * y ^ 2 / 2)))

theorem capFH_b_rec (d δ : ℝ) (n : ℕ) :
    (capFH d δ (n + 2)).b = capFHg δ (capFH d δ n).b (capFH d δ (n + 1)).b := rfl

/-- **Footnote 79** (Tirole, p. 342), the contraction: on `[0, 1/2]²` the slope map satisfies
`|g(x, y) − g(x', y')| ≤ (5/8)|y − y'| + (1/16)|x − x'|`, so backward induction contracts the
slopes (factor `11/16`). -/
theorem footnote_8_79_contraction {δ x y x' y' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hx0' : 0 ≤ x') (hx1' : x' ≤ 1 / 2)
    (hy0' : 0 ≤ y') (hy1' : y' ≤ 1 / 2) :
    |capFHg δ x y - capFHg δ x' y'| ≤ 5 / 8 * |y - y'| + 1 / 16 * |x - x'| := by
  have hD := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl hx0
    hx1 le_rfl le_rfl hy0 hy1).1
  have hD' := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl hx0'
    hx1' le_rfl le_rfl hy0' hy1').1
  set D := 1 - δ * (-(1 - y) + δ * x * y ^ 2 / 2) with hDdef
  set D' := 1 - δ * (-(1 - y') + δ * x' * y' ^ 2 / 2) with hD'def
  have e1 : capFHg δ x y - capFHg δ x' y' = (D' - D) / (2 * (D * D')) := by
    simp only [capFHg, ← hDdef, ← hD'def]
    field_simp
  have e2 : D' - D = δ * (y - y') + δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y')) := by
    rw [hDdef, hD'def]; ring
  have hDD : 2 ≤ 2 * (D * D') := by nlinarith
  have p1 : |δ * (y - y')| ≤ |y - y'| := by
    rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1.le
  have p2 : |(x - x') * y ^ 2| ≤ |x - x'| / 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    have : y ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [abs_nonneg (x - x')]
  have p3 : |x' * (y + y') * (y - y')| ≤ |y - y'| / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x' * (y + y'))]
    have : x' * (y + y') ≤ 1 / 2 := by nlinarith
    nlinarith [abs_nonneg (y - y')]
  have p4 : |δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y'))| ≤
      |(x - x') * y ^ 2 + x' * (y + y') * (y - y')| / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2)]
    have : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg ((x - x') * y ^ 2 + x' * (y + y') * (y - y'))]
  have p5 := abs_add_le ((x - x') * y ^ 2) (x' * (y + y') * (y - y'))
  have p6 := abs_add_le (δ * (y - y')) (δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y')))
  have hnum : |D' - D| ≤ 5 / 4 * |y - y'| + 1 / 8 * |x - x'| := by rw [e2]; linarith
  rw [e1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (D * D'))]
  calc |D' - D| / (2 * (D * D')) ≤ |D' - D| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hDD
    _ ≤ _ := by linarith

/-- A nonnegative sequence with `eₙ₊₂ ≤ (5/8)eₙ₊₁ + (1/4)eₙ + εₙ` and `εₙ → 0` tends to `0`
(the weighted sum `eₙ₊₁ + (3/10)eₙ` contracts by `37/40` up to `εₙ`). -/
theorem capFH_tendsto_zero {e ε : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (hrec : ∀ n, e (n + 2) ≤ 5 / 8 * e (n + 1) + 1 / 4 * e n + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  set E : ℕ → ℝ := fun n => e (n + 1) + 3 / 10 * e n with hE
  have hE0 : ∀ n, 0 ≤ E n := fun n => by simp only [hE]; linarith [he n, he (n + 1)]
  have hErec : ∀ n, E (n + 1) ≤ 37 / 40 * E n + ε n := fun n => by
    simp only [hE]; linarith [hrec n, he n, he (n + 1)]
  have hEt : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hε) (η / 80) (by positivity)
    have hbound : ∀ k, E (N + k) ≤ η / 3 + (37 / 40) ^ k * E N := by
      intro k
      induction k with
      | zero => simp only [add_zero, pow_zero, one_mul]; linarith
      | succ k ih =>
        have h1 := hErec (N + k)
        have h2 : ε (N + k) < η / 80 := by
          have := hN (N + k) (by omega)
          rw [Real.dist_eq, sub_zero] at this
          exact (abs_lt.1 this).2
        rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 37 / 40 by norm_num) k, hE0 N]
    have hgeo : Tendsto (fun k => (37 / 40 : ℝ) ^ k * E N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 37 / 40)
        (by norm_num)).mul_const (E N)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hgeo) (η / 3) (by positivity)
    refine ⟨N + K, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
    have h1 := hbound k
    have h2 := hK k (by omega)
    rw [Real.dist_eq, sub_zero] at h2 ⊢
    rw [abs_of_nonneg (hE0 _)]
    have := (abs_lt.1 h2).2
    linarith
  have : Tendsto (fun n => e (n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n => he (n + 1)) (fun n => by simp only [hE]; linarith [he n]) hEt
  exact (tendsto_add_atTop_iff_nat 1).1 this

/-- **Claim** (Tirole, §8.6.1.1, p. 342, with footnote 79), the linear solution is the limit of
finite-horizon reaction functions. For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `d ≥ 0`, `0 ≤ δ < 1`: with `b` the
root of `claim_8_6_h` and `a = cqA d δ b`, the finite-horizon slopes `bₙ` and intercepts `aₙ`
converge to `b` and `a`, so `Rₙ(K) → a − bK` for every `K`; the limit `R(K) = a − bK` is the Markov
perfect equilibrium reaction function ((8.7)–(8.9)). -/
theorem claim_8_6_h_limit {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ b : ℝ, (0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0) ∧
      Tendsto (fun n => (capFH d δ n).b) atTop (𝓝 b) ∧
      Tendsto (fun n => (capFH d δ n).a) atTop (𝓝 (cqA d δ b)) ∧
      (∀ K, Tendsto (fun n => capFHR (capFH d δ n) K) atTop (𝓝 (cqA d δ b - b * K))) ∧
      IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => cqA d δ b - b * K)
        (fun K => cqA d δ b - b * K) (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b)
        (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b) := by
  obtain ⟨b, ⟨hb0, hb1, hq⟩, hmpe, -⟩ := claim_8_6_h (d := d) hδ0 hδ1
  have hB : ∀ n, CapFHBounds d (capFH d δ n) := fun n => (capFH_bounds hd hδ0 hδ1 n).1
  have hfix : capFHg δ b b = b := by
    have hD := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl
      hb0.le hb1 le_rfl le_rfl hb0.le hb1).1
    rw [capFHg, div_eq_iff (by linarith)]
    rw [cqQuartic] at hq
    linear_combination hq
  -- slopes
  have hbt : Tendsto (fun n => (capFH d δ n).b) atTop (𝓝 b) := by
    have h := capFH_tendsto_zero (e := fun n => |(capFH d δ n).b - b|) (ε := fun _ => 0)
      (fun n => abs_nonneg _) (fun n => ?_) tendsto_const_nhds
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using h
    obtain ⟨-, -, x0, x1, -, -⟩ := hB n
    obtain ⟨-, -, y0, y1, -, -⟩ := hB (n + 1)
    have := footnote_8_79_contraction hδ0 hδ1 x0 x1 y0 y1 hb0.le hb1 hb0.le hb1
    rw [← capFH_b_rec, hfix] at this
    linarith [abs_nonneg ((capFH d δ n).b - b)]
  -- intercepts
  set A := cqA d δ b with hAdef
  have hden := cq_den_pos hδ0 hδ1 hb0 hb1
  have hA : A * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [hAdef, cqA, div_mul_cancel₀ _ hden.ne']
  have hAfix : b * (d + δ * (d - A + δ * (A * b - b * A * b))) = A := by
    linear_combination (-1) * hA
  have ha_rec : ∀ n, (capFH d δ (n + 2)).a = (capFH d δ (n + 2)).b * (d + δ * (d -
      (capFH d δ (n + 1)).a + δ * ((capFH d δ n).a * (capFH d δ (n + 1)).b -
        (capFH d δ n).b * (capFH d δ (n + 1)).a * (capFH d δ (n + 1)).b))) := by
    intro n
    have e1 : (capFH d δ (n + 2)).a =
        (d + δ * (capFH d δ (n + 1)).w1) / (2 * (1 - δ * (capFH d δ (n + 1)).w2)) := rfl
    have e2 : (capFH d δ (n + 2)).b = 1 / (2 * (1 - δ * (capFH d δ (n + 1)).w2)) := rfl
    have e3 : (capFH d δ (n + 1)).w1 = d - (capFH d δ (n + 1)).a + δ * ((capFH d δ n).a *
        (capFH d δ (n + 1)).b - (capFH d δ n).b * (capFH d δ (n + 1)).a *
          (capFH d δ (n + 1)).b) := rfl
    rw [e1, e2, e3]
    ring
  set G : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 * (d + δ * (d - A + δ * (A * p.2.1 - p.1 * A * p.2.1)))
    with hGdef
  have hGc : Continuous G := by rw [hGdef]; fun_prop
  have hb1t : Tendsto (fun n => (capFH d δ (n + 1)).b) atTop (𝓝 b) :=
    hbt.comp (tendsto_add_atTop_nat 1)
  have hb2t : Tendsto (fun n => (capFH d δ (n + 2)).b) atTop (𝓝 b) :=
    hbt.comp (tendsto_add_atTop_nat 2)
  have hGt := (hGc.tendsto (b, b, b)).comp (hbt.prodMk_nhds (hb1t.prodMk_nhds hb2t))
  have hGb : G (b, b, b) = A := by rw [hGdef]; simp only; linear_combination hAfix
  rw [hGb] at hGt
  have hεt : Tendsto (fun n => |G ((capFH d δ n).b, (capFH d δ (n + 1)).b,
      (capFH d δ (n + 2)).b) - A|) atTop (𝓝 0) := by
    have := (hGt.sub_const A).abs
    simpa using this
  have hat : Tendsto (fun n => (capFH d δ n).a) atTop (𝓝 A) := by
    have h := capFH_tendsto_zero (e := fun n => |(capFH d δ n).a - A|)
      (ε := fun n => |G ((capFH d δ n).b, (capFH d δ (n + 1)).b, (capFH d δ (n + 2)).b) - A|)
      (fun n => abs_nonneg _) (fun n => ?_) hεt
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using h
    obtain ⟨-, -, x0, x1, -, -⟩ := hB n
    obtain ⟨-, -, y0, y1, -, -⟩ := hB (n + 1)
    obtain ⟨-, -, z0, z1, -, -⟩ := hB (n + 2)
    rw [ha_rec]
    generalize (capFH d δ n).b = x at x0 x1 ⊢
    generalize (capFH d δ (n + 1)).b = y at y0 y1 ⊢
    generalize (capFH d δ (n + 2)).b = z at z0 z1 ⊢
    generalize (capFH d δ n).a = p
    generalize (capFH d δ (n + 1)).a = q
    have e : z * (d + δ * (d - q + δ * (p * y - x * q * y))) - A =
        (-(z * δ * (1 + δ * x * y)) * (q - A) + z * δ ^ 2 * y * (p - A)) +
          (G (x, y, z) - A) := by
      rw [hGdef]; ring
    have c1 : 0 ≤ z * δ * (1 + δ * x * y) := by positivity
    have c2 : z * δ * (1 + δ * x * y) ≤ 5 / 8 := by
      have h1 : δ * x * y ≤ 1 / 4 := by
        have : x * y ≤ 1 / 4 := by nlinarith
        nlinarith
      have h2 : z * δ ≤ 1 / 2 := by nlinarith
      have := mul_le_mul h2 (show 1 + δ * x * y ≤ 5 / 4 by linarith) (by positivity)
        (by norm_num)
      linarith
    have c3 : 0 ≤ z * δ ^ 2 * y := by positivity
    have c4 : z * δ ^ 2 * y ≤ 1 / 4 := by
      have h1 : δ ^ 2 ≤ 1 := by nlinarith
      have h2 : z * δ ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    rw [e]
    have t1 := abs_add_le (-(z * δ * (1 + δ * x * y)) * (q - A) + z * δ ^ 2 * y * (p - A))
      (G (x, y, z) - A)
    have t2 := abs_add_le (-(z * δ * (1 + δ * x * y)) * (q - A)) (z * δ ^ 2 * y * (p - A))
    have t3 : |-(z * δ * (1 + δ * x * y)) * (q - A)| ≤ 5 / 8 * |q - A| := by
      rw [abs_mul, abs_neg, abs_of_nonneg c1]
      exact mul_le_mul_of_nonneg_right c2 (abs_nonneg _)
    have t4 : |z * δ ^ 2 * y * (p - A)| ≤ 1 / 4 * |p - A| := by
      rw [abs_mul, abs_of_nonneg c3]
      exact mul_le_mul_of_nonneg_right c4 (abs_nonneg _)
    linarith
  refine ⟨b, ⟨hb0, hb1, hq⟩, hbt, hat, fun K => ?_, hmpe⟩
  exact hat.sub (hbt.mul_const K)

/-! ## Optimality of the quadratic linear Markov perfect equilibrium -/

/-- Unimprovability implies optimality with `V¹` only bounded below (Tirole, §8.6.1.1, p. 342):
in a Markov perfect equilibrium with `0 ≤ δ < 1` and `V¹ ≥ m`, no capacity sequence of firm 1
against `R₂` whose discounted payoff converges does better than `V¹(K₂)`; following `R₁` attains
`V¹(K₂)` when `V¹` is bounded along the resulting path. -/
theorem capMPE_optimal_of_bddBelow {P₁ P₂ : ℝ → ℝ → ℝ} {δ m : ℝ}
    {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ} (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hm : ∀ K, m ≤ V₁ K) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
      atTop (𝓝 S) → S ≤ V₁ K₂) ∧
    ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) → (∃ M, ∀ N, |V₁ (capRival R₂ K₂ x N)| ≤ M) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
        atTop (𝓝 (V₁ K₂))) := by
  have hpow : Tendsto (fun N : ℕ => δ ^ (2 * N)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hδ 2)
      (pow_lt_one₀ hδ hδ1 (by norm_num))
    simpa [pow_mul] using this
  refine ⟨fun S hS => ?_, fun hx ⟨M, hM⟩ => ?_⟩
  · have hS' := hS.add (hpow.mul_const m)
    rw [zero_mul, add_zero] at hS'
    refine le_of_tendsto' hS' fun N => ?_
    have h1 := (capMPE_telescope h hδ K₂ x N).1
    have h2 : δ ^ (2 * N) * m ≤ δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) :=
      mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hδ _)
    linarith
  · have hrem : Tendsto (fun N : ℕ => δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => δ ^ (2 * N) * M) (fun N => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _)]
        exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hδ _)
      · simpa using hpow.mul_const M
    have := (tendsto_const_nhds (x := V₁ K₂)).sub hrem
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    have := (capMPE_telescope h hδ K₂ x N).2 hx
    linarith

/-- **Claim** (Tirole, §8.6.1.1, p. 342), optimality of the quadratic linear Markov perfect
equilibrium (`claim_8_6_h`) against every capacity sequence, a nontrivial instance of
`capMPE_optimal_of_bddBelow` (its `V` is unbounded above on `ℝ`, so `capMPE_optimal` does not
apply). For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `0 ≤ δ < 1`, `b ∈ (0, 1/2]` a root of the quartic and
`a = cqA d δ b`: against `R(K) = a − bK`, no capacity sequence of firm 1 with convergent
discounted payoff earns more than `V(K₂)`, and following `R` earns exactly `V(K₂)`. -/
theorem claim_8_6_h_optimal {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hb1 : b ≤ 1 / 2) (hq : cqQuartic δ b = 0) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) *
      capStage (cqProfit d) δ (fun K => cqA d δ b - b * K) K₂ x n) atTop (𝓝 S) →
        S ≤ cqV δ (cqA d δ b) b K₂) ∧
    ((∀ n, x n = cqA d δ b - b * capRival (fun K => cqA d δ b - b * K) K₂ x n) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) *
        capStage (cqProfit d) δ (fun K => cqA d δ b - b * K) K₂ x n) atTop
          (𝓝 (cqV δ (cqA d δ b) b K₂))) := by
  set A := cqA d δ b with hAdef
  have hden := cq_den_pos hδ0 hδ1 hb hb1
  have hA : A * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [hAdef, cqA, div_mul_cancel₀ _ hden.ne']
  have h := cq_isCapMPE hδ0 hδ1 hb hq hA
  have hlow : ∀ K, cqV0 δ A b - A ^ 2 / (2 * b) ≤ cqV δ A b K := by
    intro K
    have h0 : 0 ≤ (b * K - A) ^ 2 / (2 * b) := by positivity
    have e : (b * K - A) ^ 2 / (2 * b) = b / 2 * K ^ 2 - A * K + A ^ 2 / (2 * b) := by
      field_simp
      ring
    rw [cqV]
    linarith
  have hopt := capMPE_optimal_of_bddBelow h hδ0 hδ1 hlow K₂ x
  refine ⟨hopt.1, fun hx => hopt.2 hx ?_⟩
  set c := A / (1 + b) with hc
  have hRc : ∀ K, A - b * K - c = -b * (K - c) := by
    intro K
    rw [hc]
    field_simp
    ring
  have hpath : ∀ N, |capRival (fun K => A - b * K) K₂ x N - c| ≤ |K₂ - c| := by
    intro N
    induction N with
    | zero => simp [capRival]
    | succ N ih =>
      have e : capRival (fun K => A - b * K) K₂ x (N + 1) - c =
          b ^ 2 * (capRival (fun K => A - b * K) K₂ x N - c) := by
        change A - b * x N - c = _
        rw [hx N, hRc, hRc]
        ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg b)]
      have : b ^ 2 ≤ 1 := by nlinarith
      calc b ^ 2 * |capRival (fun K => A - b * K) K₂ x N - c|
          ≤ 1 * |capRival (fun K => A - b * K) K₂ x N - c| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ |K₂ - c| := by rw [one_mul]; exact ih
  set M₀ := |c| + |K₂ - c|
  refine ⟨|cqV0 δ A b| + |A| * M₀ + b / 2 * M₀ ^ 2, fun N => ?_⟩
  set y := capRival (fun K => A - b * K) K₂ x N
  have hy : |y| ≤ M₀ := by
    have := abs_sub_abs_le_abs_sub y c
    linarith [hpath N]
  have hy2 : y ^ 2 ≤ M₀ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [cqV]
  have t1 := abs_add_le (cqV0 δ A b - A * y) (b / 2 * y ^ 2)
  have t2 := abs_sub (cqV0 δ A b) (A * y)
  have t3 : |A * y| ≤ |A| * M₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have t4 : |b / 2 * y ^ 2| ≤ b / 2 * M₀ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hy2 (by positivity)
  linarith

end TIO.EntryAccommodationExit
