/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductSelection.MoralHazard
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quality premia and bootstrap equilibria

Tirole, §2.6.2.1, pp. 122-123 (Klein–Leffler–Shapiro), with footnotes 48-50.

Identical consumers value quality `s ∈ {0, 1}` at `θs`; the monopolist chooses a price and a quality
every period, at unit cost `c₁` (high) or `c₀ < c₁` (low), and discounts with `δ = 1/(1 + r)`.
Consumers learn the quality chosen at `t` at the beginning of `t + 1`; the reputation `R_t` is the
last observed quality, `R₁ = 1`, and consumers expect `s_t = R_t` (they buy iff `p_t ≤ θR_t`).

* `kpPayoff`: the discounted profit of any plan over `T` periods. `claim_2_6_2_1_a`: if the
  no-milking condition `p₁ − c₁ ≥ r(c₁ − c₀)` and the no-rebuilding condition `p₁ − c₁ ≤ rc₁` hold
at
  `p₁ = θ`, no plan earns more than `V(R) = R(θ − c₁)(1 + r)/r` from reputation `R`, and the
  prescribed plan (high quality at `θ`, after a cut no sales) attains it; `claim_2_6_2_1_b` gives
the
  book's displays (`(p₁ − c₁)/(1 − δ) = ((1 + r)/r)(p₁ − c₁)`, the reputation rent `(p₁ − c₁)/r`).
* Necessity: milking (`claim_2_6_2_1_c`) and rebuilding (`claim_2_6_2_1_d`) are profitable when
  the respective conditions fail; and with consumers' expectations independent of the price, any
  prescribed price `p₁ < θ` is beaten by charging `θ` (`claim_2_6_2_1_e`): the premium price must be
  `θ` (docs/corrections.md).
* `claim_2_6_2_1_f`: the minimum premium `r(c₁ − c₀)` increases with the interest rate.
* `claim_2_6_2_1_g`: the bootstrap equilibrium in which consumers always expect low quality and
  nothing is sold.
* `claim_2_6_2_1_h`: with a finite horizon, in every Markov equilibrium with rational expectations
  consumers expect (and the monopolist produces) the lowest quality in every period: the lemons
  problem folds back.
* `claim_2_6_2_1_i`: with a probability `y` that the market disappears each period, the relevant
  discount factor is `(1 − y)/(1 + r)`.
-/

namespace TIO.ProductSelection

/-- Consumers buy at price `p` in reputation state `R` iff `p ≤ θR` (Tirole, p. 122). -/
def kpBuys (θ : ℝ) (R : Bool) (p : ℝ) : Prop := p ≤ qualValue θ R

open Classical in
/-- One-period profit of the action `a = (p, s)` in state `R`. -/
noncomputable def kpReward (θ c₀ c₁ : ℝ) (R : Bool) (a : ℝ × Bool) : ℝ :=
  if kpBuys θ R a.1 then a.1 - qualCost c₀ c₁ a.2 else 0

open Classical in
/-- Next reputation: the quality just observed if consumers bought, unchanged otherwise. -/
noncomputable def kpNext (θ : ℝ) (R : Bool) (a : ℝ × Bool) : Bool :=
  if kpBuys θ R a.1 then a.2 else R

/-- The reputation path of a plan `a : ℕ → ℝ × Bool` from `R₀`. -/
noncomputable def kpState (θ : ℝ) (R₀ : Bool) (a : ℕ → ℝ × Bool) : ℕ → Bool
  | 0 => R₀
  | n + 1 => kpNext θ (kpState θ R₀ a n) (a n)

/-- Discounted profit of a plan over the first `T` periods. -/
noncomputable def kpPayoff (θ c₀ c₁ δ : ℝ) (R₀ : Bool) (a : ℕ → ℝ × Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, δ ^ t * kpReward θ c₀ c₁ (kpState θ R₀ a t) (a t)

/-- The equilibrium value `V(1) = (θ − c₁)/(1 − δ)`, `V(0) = 0`. -/
noncomputable def kpValue (θ c₁ δ : ℝ) (R : Bool) : ℝ := if R then (θ - c₁) / (1 - δ) else 0

/-- The Bellman inequality behind `claim_2_6_2_1_a`. -/
theorem kp_bellman {θ c₀ c₁ δ : ℝ} (hδ1 : δ < 1) (hc₀ : 0 ≤ c₀) (hθ : c₁ ≤ θ)
    (hmilk : (1 - δ) * (θ - c₀) ≤ θ - c₁) (hreb : δ * (θ - c₁) ≤ (1 - δ) * c₁)
    (R : Bool) (a : ℝ × Bool) :
    kpReward θ c₀ c₁ R a + δ * kpValue θ c₁ δ (kpNext θ R a) ≤ kpValue θ c₁ δ R := by
  have h1δ : 0 < 1 - δ := by linarith
  have hV : 0 ≤ (θ - c₁) / (1 - δ) := div_nonneg (by linarith) h1δ.le
  have hVeq : (θ - c₁) + δ * ((θ - c₁) / (1 - δ)) = (θ - c₁) / (1 - δ) := by
    field_simp; ring
  have hreb' : δ * ((θ - c₁) / (1 - δ)) ≤ c₁ := by
    rw [mul_div_assoc', div_le_iff₀ h1δ]; linarith
  have hmilk' : θ - c₀ ≤ (θ - c₁) / (1 - δ) := by
    rw [le_div_iff₀ h1δ]; nlinarith
  obtain ⟨p, s⟩ := a
  cases R
  · by_cases hb : p ≤ 0
    · cases s
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
    · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, hb]
  · by_cases hb : p ≤ θ
    · cases s
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
      · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, qualCost, hb]; linarith
    · simp [kpReward, kpNext, kpValue, kpBuys, qualValue, hb]; nlinarith

/-- **Claim** (Tirole, §2.6.2.1, pp. 122-123). With `0 < δ < 1`, `0 ≤ c₀`, `c₁ ≤ θ`, if neither
milking
(`(1 − δ)(θ − c₀) ≤ θ − c₁`) nor rebuilding (`δ(θ − c₁) ≤ (1 − δ)c₁`) pays at the premium price
`p₁ = θ`, then no plan earns more than `V(R₀)` over any horizon: the prescribed strategy is optimal
from every reputation, and the consumers' expectations `s_t = R_t` are fulfilled on the path. -/
theorem claim_2_6_2_1_a {θ c₀ c₁ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc₀ : 0 ≤ c₀) (hθ : c₁ ≤ θ)
    (hmilk : (1 - δ) * (θ - c₀) ≤ θ - c₁) (hreb : δ * (θ - c₁) ≤ (1 - δ) * c₁)
    (R₀ : Bool) (a : ℕ → ℝ × Bool) (T : ℕ) :
    kpPayoff θ c₀ c₁ δ R₀ a T ≤ kpValue θ c₁ δ R₀ := by
  have hV : ∀ R, 0 ≤ kpValue θ c₁ δ R := by
    intro R; unfold kpValue; split_ifs
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have key : ∀ T, kpPayoff θ c₀ c₁ δ R₀ a T + δ ^ T * kpValue θ c₁ δ (kpState θ R₀ a T) ≤
      kpValue θ c₁ δ R₀ := by
    intro T
    induction T with
    | zero => simp [kpPayoff, kpState]
    | succ n ih =>
      have hb := kp_bellman hδ1 hc₀ hθ hmilk hreb (kpState θ R₀ a n) (a n)
      have hpow : 0 ≤ δ ^ n := pow_nonneg hδ.le n
      rw [kpPayoff, Finset.sum_range_succ, ← kpPayoff, kpState, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hb hpow]
  have := key T
  have : 0 ≤ δ ^ T * kpValue θ c₁ δ (kpState θ R₀ a T) := mul_nonneg (pow_nonneg hδ.le T) (hV _)
  linarith

/-- The prescribed plan: high quality at `θ` every period. -/
def kpPrescribed (θ : ℝ) : ℕ → ℝ × Bool := fun _ => (θ, true)

/-- **Claim** (Tirole, §2.6.2.1, p. 122). From a good reputation the prescribed plan earns
`(θ − c₁)(1 + δ + δ² + ⋯) = (θ − c₁)/(1 − δ)`: its `T`-period payoff is `(θ − c₁)(1 − δᵀ)/(1 − δ)`,
which tends to `V(1)`; with `δ = 1/(1 + r)` this is `((1 + r)/r)(p₁ − c₁)`, and the reputation rent
lost by cutting quality is `(p₁ − c₁)(δ + δ² + ⋯) = (p₁ − c₁)/r`. -/
theorem claim_2_6_2_1_b {θ c₀ c₁ r p₁ : ℝ} (hr : 0 < r) :
    (∀ T, kpPayoff θ c₀ c₁ (1 / (1 + r)) true (kpPrescribed θ) T =
      (θ - c₁) * (1 - (1 / (1 + r)) ^ T) / (1 - 1 / (1 + r))) ∧
      Filter.Tendsto (fun T => kpPayoff θ c₀ c₁ (1 / (1 + r)) true (kpPrescribed θ) T)
        Filter.atTop (nhds (kpValue θ c₁ (1 / (1 + r)) true)) ∧
      (p₁ - c₁) / (1 - 1 / (1 + r)) = (1 + r) / r * (p₁ - c₁) ∧
      ∑' t : ℕ, (p₁ - c₁) * (1 / (1 + r)) ^ (t + 1) = (p₁ - c₁) / r := by
  set δ := 1 / (1 + r) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδdef, div_lt_one (by linarith)]; linarith
  have h1δ : 1 - δ ≠ 0 := by linarith
  have hδ1' : δ - 1 ≠ 0 := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have h1r : 1 + r ≠ 0 := by linarith
  have hstate : ∀ t, kpState θ true (kpPrescribed θ) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [kpState, ih, kpNext, kpPrescribed, kpBuys, qualValue, ↓reduceIte, le_refl]
  have hpay : ∀ T, kpPayoff θ c₀ c₁ δ true (kpPrescribed θ) T =
      (θ - c₁) * (1 - δ ^ T) / (1 - δ) := by
    intro T
    have : ∀ t, δ ^ t * kpReward θ c₀ c₁ (kpState θ true (kpPrescribed θ) t) (kpPrescribed θ t) =
        (θ - c₁) * δ ^ t := by
      intro t
      simp only [hstate, kpReward, kpPrescribed, kpBuys, qualValue, qualCost, ↓reduceIte, le_refl]
      ring
    rw [kpPayoff, Finset.sum_congr rfl (fun t _ => this t), ← Finset.mul_sum,
      geom_sum_eq hδ1.ne]
    field_simp
    ring
  refine ⟨hpay, ?_, ?_, ?_⟩
  · simp only [hpay, kpValue, ↓reduceIte]
    have hlim : Filter.Tendsto (fun T : ℕ => (θ - c₁) * (1 - δ ^ T) / (1 - δ)) Filter.atTop
        (nhds ((θ - c₁) * (1 - 0) / (1 - δ))) :=
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1)).const_mul
        _).div_const _
    simpa using hlim
  · have e : (1 : ℝ) - 1 / (1 + r) = r / (1 + r) := by
      rw [eq_div_iff h1r, sub_mul, one_div_mul_cancel h1r]; ring
    rw [e, div_div_eq_mul_div]; ring
  · have hs : ∑' t : ℕ, δ ^ t = (1 - δ)⁻¹ := tsum_geometric_of_lt_one hδ0.le hδ1
    have : ∀ t : ℕ, (p₁ - c₁) * δ ^ (t + 1) = (p₁ - c₁) * δ * δ ^ t := by
      intro t; ring
    simp_rw [this]
    have e : (1 : ℝ) - 1 / (1 + r) = r / (1 + r) := by
      rw [eq_div_iff h1r, sub_mul, one_div_mul_cancel h1r]; ring
    rw [tsum_mul_left, hs, hδdef, e, inv_div]
    field_simp

/-- **Claim** (Tirole, §2.6.2.1, p. 122). A necessary condition: the "fly by night" strategy must be
unprofitable. If `((1 + r)/r)(θ − c₁) < θ − c₀`, i.e. `θ − c₁ < r(c₁ − c₀)`, cutting quality once
at the
premium price `θ` (and then selling nothing) beats the prescribed plan over long horizons. -/
theorem claim_2_6_2_1_c {θ c₀ c₁ r : ℝ} (hr : 0 < r) :
    ((1 + r) / r * (θ - c₁) < θ - c₀ ↔ θ - c₁ < r * (c₁ - c₀)) ∧
      kpPayoff θ c₀ c₁ (1 / (1 + r)) true (fun t => if t = 0 then (θ, false) else (1, false)) 1 =
        θ - c₀ := by
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
    constructor <;> intro h <;> nlinarith
  · simp [kpPayoff, kpState, kpReward, kpBuys, qualValue, qualCost]

/-- **Claim** (Tirole, §2.6.2.1, p. 123). The monopolist must not want to rebuild a lost reputation:
selling one period at a zero price with high quality costs `c₁` and brings back the reputation rent
`(p₁ − c₁)/r`; this is unprofitable iff `p₁ − c₁ ≤ rc₁` (and the book adds `p₁ ≤ θ`). In terms of
the
discount factor: `δ(θ − c₁) ≤ (1 − δ)c₁` iff `θ − c₁ ≤ rc₁`. -/
theorem claim_2_6_2_1_d {θ c₁ r p₁ : ℝ} (hr : 0 < r) :
    (-c₁ + (p₁ - c₁) / r ≤ 0 ↔ p₁ - c₁ ≤ r * c₁) ∧
      (1 / (1 + r) * (θ - c₁) ≤ (1 - 1 / (1 + r)) * c₁ ↔ θ - c₁ ≤ r * c₁) := by
  have h1r : 0 < 1 + r := by linarith
  refine ⟨?_, ?_⟩
  · rw [neg_add_le_iff_le_add, add_zero, div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  · have e : (1 - 1 / (1 + r)) * c₁ = r * c₁ / (1 + r) := by field_simp; ring
    rw [e, one_div_mul_eq_div, div_le_div_iff_of_pos_right h1r]

/-- **Claim** (Tirole, §2.6.2.1, p. 122). With consumers' expectations `s_t = R_t` independent of
the
price, a prescribed premium price `p₁ < θ` cannot be part of an equilibrium: charging `θ` with high
quality in the first period, and following the prescribed plan afterwards, earns strictly more
(`θ − p₁` more) over every horizon. -/
theorem claim_2_6_2_1_e {θ c₀ c₁ δ p₁ : ℝ} (hp : p₁ < θ) (hp' : p₁ ≤ θ) (T : ℕ) :
    kpPayoff θ c₀ c₁ δ true (fun t => if t = 0 then (θ, true) else (p₁, true)) (T + 1) =
      kpPayoff θ c₀ c₁ δ true (fun _ => (p₁, true)) (T + 1) + (θ - p₁) ∧ 0 < θ - p₁ := by
  refine ⟨?_, by linarith⟩
  have hs1 : ∀ t, kpState θ true (fun t => if t = 0 then (θ, true) else (p₁, true)) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [kpState, ih, kpNext, kpBuys, qualValue, ↓reduceIte]
      split_ifs <;> simp_all
  have hs2 : ∀ t, kpState θ true (fun _ => (p₁, true)) t = true := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => simp only [kpState, ih, kpNext, kpBuys, qualValue, ↓reduceIte, hp']
  unfold kpPayoff
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun t => δ ^ t * kpReward θ c₀ c₁ _ _)]
  simp only [hs1, hs2, kpReward, kpBuys, qualValue, qualCost, ↓reduceIte, hp', le_refl,
    Nat.add_one_ne_zero, pow_zero, one_mul]
  ring

/-- **Claim** (Tirole, §2.6.2.1, p. 123). The minimum quality premium `r(c₁ − c₀)` increases with
the
rate of interest per period. -/
theorem claim_2_6_2_1_f {c₀ c₁ : ℝ} (hc : c₀ < c₁) : StrictMono (fun r : ℝ => r * (c₁ - c₀)) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (by linarith)

/-- **Claim** (Tirole, §2.6.2.1, p. 123): the bootstrap equilibrium. If consumers believe the
monopolist will supply the low quality whatever the past (they buy only at `p ≤ 0`), no plan earns
more than `0` (with `c₀ ≥ 0`), which is earned by never selling: the monopolist has no incentive to
sustain quality and the expectations are fulfilled. -/
theorem claim_2_6_2_1_g {θ c₀ c₁ δ : ℝ} (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (a : ℕ → ℝ × Bool) (T : ℕ) :
    ∑ t ∈ Finset.range T, δ ^ t * kpReward θ c₀ c₁ false (a t) ≤ 0 := by
  apply Finset.sum_nonpos
  intro t _
  apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ t)
  unfold kpReward kpBuys qualValue
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1
  · unfold qualCost; split_ifs <;> linarith
  · exact le_rfl

/-- The monopolist's value with `n` periods to go in a finite-horizon economy where consumers
expect quality `e n R` in state `R` (they pay up to `θ` if `e n R`, else `0`): the best of not
selling and selling at the highest acceptable price with either quality. -/
noncomputable def fhValue (θ c₀ c₁ δ : ℝ) (e : ℕ → Bool → Bool) : ℕ → Bool → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun R =>
      max (δ * fhValue θ c₀ c₁ δ e n R)
        (max (qualValue θ (e (n + 1) R) - c₁ + δ * fhValue θ c₀ c₁ δ e n true)
          (qualValue θ (e (n + 1) R) - c₀ + δ * fhValue θ c₀ c₁ δ e n false))

/-- Rational expectations in the finite-horizon game: consumers expect high quality with `n` periods
to go in state `R` only if selling the high quality there is optimal for the monopolist. -/
def FHRational (θ c₀ c₁ δ : ℝ) (e : ℕ → Bool → Bool) (T : ℕ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ T → ∀ R, e n R = true →
    qualValue θ true - c₁ + δ * fhValue θ c₀ c₁ δ e (n - 1) true = fhValue θ c₀ c₁ δ e n R

/-- **Claim** (Tirole, §2.6.2.1, p. 123). With a finite horizon `T` the monopolist has a dominant
strategy in the last period, the lowest quality, so consumers expect it whatever the past; quality
at `T` does not depend on what happens at `T − 1`, so the decision at `T − 1` is again the
one-period one, and so on: by backward induction, in every (Markov) equilibrium with rational
expectations consumers expect the lowest quality in every period, and the value does not depend on
reputation. -/
theorem claim_2_6_2_1_h {θ c₀ c₁ δ : ℝ} (hc : c₀ < c₁) {e : ℕ → Bool → Bool} {T : ℕ}
    (he : FHRational θ c₀ c₁ δ e T) :
    ∀ n, n ≤ T → (∀ R, 1 ≤ n → e n R = false) ∧
      fhValue θ c₀ c₁ δ e n true = fhValue θ c₀ c₁ δ e n false := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ h => absurd h (by norm_num), rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨-, hv⟩ := ih (by omega)
    have hfalse : ∀ R, e (m + 1) R = false := by
      intro R
      by_contra hR
      have hR' : e (m + 1) R = true := by simpa using hR
      have h := he (m + 1) (by omega) hm R hR'
      simp only [Nat.add_sub_cancel] at h
      have hle : qualValue θ (e (m + 1) R) - c₀ + δ * fhValue θ c₀ c₁ δ e m false ≤
          fhValue θ c₀ c₁ δ e (m + 1) R := by
        simp only [fhValue]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      rw [← h, hR', hv] at hle
      linarith
    refine ⟨fun R _ => hfalse R, ?_⟩
    simp only [fhValue, hfalse, hv]

/-- **Claim** (Tirole, §2.6.2.1, p. 123). If the market disappears with probability `y ∈ (0, 1)`
each
period, the expected discounted value of a flow `π` is `π/(1 − δ)` with the modified discount factor
`δ = (1/(1 + r))(1 − y)`. -/
theorem claim_2_6_2_1_i {r y π' : ℝ} (hr : 0 < r) (hy : 0 < y) (hy1 : y < 1) :
    ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - y) ^ t * π' = π' / (1 - 1 / (1 + r) * (1 - y)) := by
  have hδ0 : 0 ≤ 1 / (1 + r) * (1 - y) := by
    apply mul_nonneg (by positivity) (by linarith)
  have hδ1 : 1 / (1 + r) * (1 - y) < 1 := by
    have : 1 / (1 + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have : ∀ t : ℕ, (1 / (1 + r)) ^ t * (1 - y) ^ t * π' = π' * (1 / (1 + r) * (1 - y)) ^ t := by
    intro t; rw [mul_pow]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1]
  ring

end TIO.ProductSelection
