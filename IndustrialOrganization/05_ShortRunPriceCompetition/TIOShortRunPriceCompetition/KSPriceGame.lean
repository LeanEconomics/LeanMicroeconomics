/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CapacityExample
import TIOShortRunPriceCompetition.CournotOligopoly
import Mathlib.Probability.CDF

/-!
# The capacity-constrained price game (Kreps–Scheinkman), pure strategies

Tirole, *The Theory of Industrial Organization*, §5.7.2.1, pp. 228-230 (pure strategies and
footnote 30).

Two firms with rigid capacities `q̄₁, q̄₂`, production cost `c = 0`, efficient rationing and
simultaneous prices. The price game is MWG's capacity game (`capSales`, `capProfit`, `IsCapNE`,
MWG Ch 12, with `c = 0`), whose high-price firm faces the efficient residual demand
`max{D(p) − q̄ⱼ, 0}`. Demand (`KSDemand`): `D` continuous, nonnegative, strictly decreasing where
positive, with inverse `P` (`D(P(Q)) = Q` for `Q > 0`, `D = 0` above the choke price `P(0)`),
and `P` concave on `[0, ∞)` (Tirole's `P'' ≤ 0`). `R(q̄ⱼ)` is the Cournot best response without
capacity cost (MWG's `IsCournotBRc P 0`).

* `ks_demand_concave`: `P` concave implies `D` concave where positive (MWG's hypothesis).
* `claim_5_7_s` (Lemma 1): in a pure equilibrium, `p₁ = p₂ = P(q̄₁ + q̄₂)` and both firms sell
  their capacities; `claim_5_7_s_needs_positive_price`: this needs `P(q̄₁ + q̄₂) > 0`.
* `claim_5_7_t`, `claim_5_7_t_anti`: `R` is single-valued and nonincreasing.
* `claim_5_7_u` (Lemma 2): in a pure equilibrium `pᵢ ≥ P(q̄ⱼ + R(q̄ⱼ))`.
* `claim_5_7_v`: a pure equilibrium exists only if `q̄ᵢ ≤ R(q̄ⱼ)` for both `i`;
  `claim_5_7_v_printed_false`: false as printed for very large capacities.
* `claim_5_7_w`: conversely, below both reaction curves `(P(q̄₁ + q̄₂), P(q̄₁ + q̄₂))` is an
  equilibrium (weak inequalities); `figure_5_12`: the pure-strategy region.
* `claim_5_7_x`, `claim_5_7_x_general`: at the Cournot capacities the equilibrium price is
  `P(q₁* + q₂*)`; in the pure region the reduced-form profits are exactly Cournot.
* `claim_5_7_y`, `claim_5_7_y_not_eqm`, `claim_5_7_y_instance`: under proportional rationing
  firm 1's profit above `p*` is `[pD(p)]q₁*/(q₁* + q₂*)`, so it deviates to the monopoly price.
* `footnote_5_30`: the cdf of a mixed strategy is nondecreasing and right-continuous, with an
  atom at `p` iff it jumps at `p`.

Departures: Lemma 1, Lemma 2 and the "only if" need positive capacities and
`P(q̄₁ + q̄₂) > 0` (with capacities each covering demand at price `0`, `(0, 0)` is an
equilibrium); the tie rule is MWG's `min{q̄ᵢ, max{D/2, D − q̄ⱼ}}` (Tirole leaves it open).
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower

/-! ### The model (p. 228) -/

/-- Tirole's demand assumptions for the capacity-constrained price game (§5.7.2.1, p. 228):
demand `D` is continuous, nonnegative and strictly decreasing where positive; `P` is its inverse
on positive quantities, `D` vanishes above the choke price `P(0)`, and `P` is concave
(`P'' ≤ 0`). -/
structure KSDemand (D P : ℝ → ℝ) : Prop where
  cont : Continuous D
  nonneg : ∀ p, 0 ≤ D p
  anti : ∀ p p', p < p' → 0 < D p' → D p' < D p
  inv : ∀ Q, 0 < Q → D (P Q) = Q
  choke : ∀ p, P 0 ≤ p → D p = 0
  concP : ConcaveOn ℝ (Set.Ici 0) P

/-- The linear demand `D(p) = max{0, 1 − p}`, `P(Q) = 1 − Q` satisfies `KSDemand`. -/
theorem ks_linear : KSDemand capDemandEx (fun Q => 1 - Q) where
  cont := capDemandEx_cont
  nonneg := capDemandEx_nonneg
  anti := capDemandEx_anti
  inv := capDemandEx_inv
  choke := fun p hp => ce_D_of_ge (by change 1 - 0 ≤ p at hp; linarith)
  concP := ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination hab)⟩

variable {D P : ℝ → ℝ}

theorem ks_D_antitone (H : KSDemand D P) : Antitone D := by
  intro p p' h
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · rcases eq_or_lt_of_le (H.nonneg p') with h0 | h0
    · rw [← h0]; exact H.nonneg p
    · exact (H.anti _ _ h h0).le

theorem ks_P_x (H : KSDemand D P) {p : ℝ} (hp : 0 < D p) : P (D p) = p :=
  cap_P_x H.anti H.inv hp

/-- `P` is strictly decreasing on `[0, ∞)`. -/
theorem ks_P_anti (H : KSDemand D P) {Q1 Q2 : ℝ} (h1 : 0 ≤ Q1) (h12 : Q1 < Q2) :
    P Q2 < P Q1 := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    by_contra hc
    push Not at hc
    have := H.choke _ hc
    rw [H.inv Q2 h12] at this
    linarith
  · exact cap_P_anti H.anti H.inv h h12

theorem ks_P_le (H : KSDemand D P) {Q1 Q2 : ℝ} (h1 : 0 ≤ Q1) (h12 : Q1 ≤ Q2) :
    P Q2 ≤ P Q1 := by
  rcases eq_or_lt_of_le h12 with h | h
  · rw [h]
  · exact (ks_P_anti H h1 h).le

/-- Bridge: concavity of the inverse demand `P` (Tirole) implies concavity of `D` where it is
positive (MWG's hypothesis in Exercise 12.C.11). -/
theorem ks_demand_concave (H : KSDemand D P) : ConcaveOn ℝ {p | 0 < D p} D := by
  have hconv : Convex ℝ {p | 0 < D p} := by
    intro p1 h1 p2 h2 a b ha hb hab
    change 0 < D p1 at h1
    change 0 < D p2 at h2
    change 0 < D (a • p1 + b • p2)
    simp only [smul_eq_mul]
    rcases le_total p1 p2 with h | h
    · exact lt_of_lt_of_le h2 (ks_D_antitone H (by
        rw [show a = 1 - b by linarith]; nlinarith [mul_nonneg hb (sub_nonneg.2 h)]))
    · exact lt_of_lt_of_le h1 (ks_D_antitone H (by
        rw [show b = 1 - a by linarith]; nlinarith [mul_nonneg ha (sub_nonneg.2 h)]))
  refine ⟨hconv, fun p1 h1 p2 h2 a b ha hb hab => ?_⟩
  have hpD : 0 < D (a • p1 + b • p2) := hconv h1 h2 ha hb hab
  change 0 < D p1 at h1
  change 0 < D p2 at h2
  have hc := H.concP.2 (Set.mem_Ici.2 (H.nonneg p1)) (Set.mem_Ici.2 (H.nonneg p2)) ha hb hab
  rw [smul_eq_mul, smul_eq_mul, ks_P_x H h1, ks_P_x H h2] at hc
  by_contra hlt
  push Not at hlt
  have := ks_P_anti H (H.nonneg _) hlt
  rw [ks_P_x H hpD] at this
  simp only [smul_eq_mul] at this hc
  linarith

/-- Concavity of `P` in increments: for `0 ≤ a ≤ a'` and `h ≥ 0`,
`P(a' + h) − P(a') ≤ P(a + h) − P(a)`. -/
theorem ks_P_incr (H : KSDemand D P) {a a' h : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hh : 0 ≤ h) :
    P (a' + h) + P a ≤ P (a + h) + P a' := by
  rcases eq_or_lt_of_le (show 0 ≤ a' - a + h by linarith) with e | e
  · obtain rfl : a' = a := by linarith
    obtain rfl : h = 0 := by linarith
    exact le_rfl
  · have hd : a' - a + h ≠ 0 := e.ne'
    have hl0 : 0 ≤ h / (a' - a + h) := div_nonneg hh e.le
    have hl1 : 0 ≤ (a' - a) / (a' - a + h) := div_nonneg (by linarith) e.le
    have hsum : h / (a' - a + h) + (a' - a) / (a' - a + h) = 1 := by field_simp; ring
    have hsum' : (a' - a) / (a' - a + h) + h / (a' - a + h) = 1 := by linarith
    have m1 : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 ha
    have m2 : a' + h ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
    have c1 := H.concP.2 m1 m2 hl0 hl1 hsum
    have c2 := H.concP.2 m1 m2 hl1 hl0 hsum'
    simp only [smul_eq_mul] at c1 c2
    have e1 : h / (a' - a + h) * a + (a' - a) / (a' - a + h) * (a' + h) = a' := by
      field_simp; ring
    have e2 : (a' - a) / (a' - a + h) * a + h / (a' - a + h) * (a' + h) = a + h := by
      field_simp; ring
    rw [e1] at c1
    rw [e2] at c2
    have e3 : h / (a' - a + h) * P a + (a' - a) / (a' - a + h) * P (a' + h) +
        ((a' - a) / (a' - a + h) * P a + h / (a' - a + h) * P (a' + h)) = P a + P (a' + h) := by
      field_simp; ring
    linarith

/-! ### The reaction function `R` (p. 229) -/

theorem ks_br {r b : ℝ} (hb : IsCournotBRc P 0 r b) {y : ℝ} (hy : 0 ≤ y) :
    y * P (y + r) ≤ b * P (b + r) := by
  have := hb.2 y hy
  rw [sub_zero, sub_zero] at this
  linarith [mul_comm (P (y + r)) y, mul_comm (P (b + r)) b]

theorem ks_br_nonneg {r b : ℝ} (hb : IsCournotBRc P 0 r b) : 0 ≤ b * P (b + r) := by
  have := ks_br hb le_rfl
  rw [zero_mul] at this
  exact this

/-- A positive best response is made at a strictly positive price. -/
theorem ks_br_pos_price (H : KSDemand D P) {r b : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb0 : 0 < b) : 0 < P (b + r) := by
  have h0 := ks_br_nonneg hb
  have hP : 0 ≤ P (b + r) := by
    by_contra h
    push Not at h
    nlinarith
  rcases eq_or_lt_of_le hP with e | e
  · have hm : P (b + r) < P (b / 2 + r) := ks_P_anti H (by positivity) (by linarith)
    have := ks_br hb (show 0 ≤ b / 2 by positivity)
    rw [← e, mul_zero] at this
    have : 0 < b / 2 * P (b / 2 + r) := mul_pos (by positivity) (by linarith)
    linarith
  · exact e

/-- The Cournot profit `y ↦ yP(y + r)` is nondecreasing up to a best response `b`. -/
theorem ks_below_peak (H : KSDemand D P) {r b : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    {y w : ℝ} (hy : 0 ≤ y) (hyw : y ≤ w) (hwb : w ≤ b) : y * P (y + r) ≤ w * P (w + r) := by
  rcases eq_or_lt_of_le hyw with h | h
  · rw [h]
  rcases eq_or_lt_of_le hy with h0 | h0
  · rw [← h0, zero_mul]
    have hb0 : 0 < b := by linarith
    have hPb := (ks_br_pos_price H hr hb hb0).le
    have hPw : P (b + r) ≤ P (w + r) := ks_P_le H (by linarith) (by linarith)
    nlinarith
  · rcases eq_or_lt_of_le hwb with e | e
    · rw [e]; exact ks_br hb hy
    · have h3 := cap_pi_three H.anti (ks_demand_concave H) H.inv (c := 0) hr h0 h e
      have hbr := ks_br hb hy
      simp only [sub_zero] at h3
      have key : (b - y) * (y * P (y + r)) < (b - y) * (w * P (w + r)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hbr)]
      exact (lt_of_mul_lt_mul_left key (by linarith)).le

/-- The efficient-rationing profit of a firm with capacity `K ≤ w ≤ b` (`b` a best response to
the rival's capacity `r`) is at most `wP(w + r)`, at every price. -/
theorem ks_res_le (H : KSDemand D P) {r b K w : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hK : 0 ≤ K) (hKw : K ≤ w) (hwb : w ≤ b) (p : ℝ) :
    p * min K (max (D p - r) 0) ≤ w * P (w + r) := by
  have hw0 : 0 ≤ w * P (w + r) := by
    have := ks_below_peak H hr hb le_rfl (hK.trans hKw) hwb
    rw [zero_mul] at this
    exact this
  by_cases hD : D p ≤ r
  · rw [max_eq_right (by linarith), min_eq_right hK, mul_zero]
    exact hw0
  · push Not at hD
    rw [max_eq_left (by linarith)]
    have hy0 : 0 ≤ min K (D p - r) := le_min hK (by linarith)
    have hyK : min K (D p - r) ≤ K := min_le_left _ _
    have hyD : min K (D p - r) + r ≤ D p := by
      have := min_le_right K (D p - r); linarith
    have hpP : p ≤ P (min K (D p - r) + r) := by
      have := ks_P_le H (by linarith) hyD
      rw [ks_P_x H (by linarith)] at this
      exact this
    calc p * min K (D p - r) ≤ P (min K (D p - r) + r) * min K (D p - r) :=
          mul_le_mul_of_nonneg_right hpP hy0
      _ = min K (D p - r) * P (min K (D p - r) + r) := mul_comm _ _
      _ ≤ w * P (w + r) := ks_below_peak H hr hb hy0 (hyK.trans hKw) hwb

/-- The efficient-rationing profit of a firm with any capacity `K ≥ 0` is at most the follower
profit `bP(b + r)` against the rival capacity `r`, at every price. -/
theorem ks_res_le_br (H : KSDemand D P) {r b K : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hK : 0 ≤ K) (p : ℝ) : p * min K (max (D p - r) 0) ≤ b * P (b + r) := by
  by_cases hD : D p ≤ r
  · rw [max_eq_right (by linarith), min_eq_right hK, mul_zero]
    exact ks_br_nonneg hb
  · push Not at hD
    rw [max_eq_left (by linarith)]
    have hy0 : 0 ≤ min K (D p - r) := le_min hK (by linarith)
    have hyD : min K (D p - r) + r ≤ D p := by
      have := min_le_right K (D p - r); linarith
    have hpP : p ≤ P (min K (D p - r) + r) := by
      have := ks_P_le H (by linarith) hyD
      rw [ks_P_x H (by linarith)] at this
      exact this
    calc p * min K (D p - r) ≤ P (min K (D p - r) + r) * min K (D p - r) :=
          mul_le_mul_of_nonneg_right hpP hy0
      _ = min K (D p - r) * P (min K (D p - r) + r) := mul_comm _ _
      _ ≤ b * P (b + r) := ks_br hb hy0

theorem ks_br_not_lt (H : KSDemand D P) {r b b' : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb' : IsCournotBRc P 0 r b') : ¬ b < b' := by
  intro hlt
  have e1 := ks_br hb hb'.1
  have e2 := ks_br hb' hb.1
  rcases eq_or_lt_of_le hb.1 with h0 | h0
  · rw [← h0, zero_mul] at e1 e2
    have hb'0 : 0 < b' := by linarith
    have hP0 : P (b' + r) = 0 := by
      have : b' * P (b' + r) = 0 := le_antisymm e1 e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hm : P (b' + r) < P (b' / 2 + r) := ks_P_anti H (by positivity) (by linarith)
    have h3 := ks_br hb' (show 0 ≤ b' / 2 by positivity)
    rw [hP0, mul_zero] at h3
    have : 0 < b' / 2 * P (b' / 2 + r) := mul_pos (by positivity) (by linarith)
    linarith
  · have h3 := cap_pi_three H.anti (ks_demand_concave H) H.inv (c := 0) hr h0
      (show b < (b + b') / 2 by linarith) (show (b + b') / 2 < b' by linarith)
    have e3 := ks_br hb (show 0 ≤ (b + b') / 2 by linarith)
    simp only [sub_zero] at h3
    have hM : P (b' + r) * b' = P (b + r) * b := by
      linarith [mul_comm (P (b' + r)) b', mul_comm (P (b + r)) b]
    rw [hM] at h3
    have e3' : P ((b + b') / 2 + r) * ((b + b') / 2) ≤ P (b + r) * b := by
      have := mul_comm (P ((b + b') / 2 + r)) ((b + b') / 2)
      have := mul_comm (P (b + r)) b
      linarith
    nlinarith [mul_le_mul_of_nonneg_left e3' (show 0 ≤ b' - b by linarith)]

/-- **Claim** (Tirole, §5.7.2.1, p. 229): "because the demand is concave, `Rᵢ` is single-valued".
With `P` concave and strictly decreasing, the Cournot best response (without capacity cost) to
any `r ≥ 0` is unique. -/
theorem claim_5_7_t (H : KSDemand D P) {r b b' : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb' : IsCournotBRc P 0 r b') : b = b' :=
  le_antisymm (not_lt.1 (ks_br_not_lt H hr hb' hb)) (not_lt.1 (ks_br_not_lt H hr hb hb'))

/-- **Claim** (Tirole, §5.7.2.1, p. 229): `Rᵢ` is decreasing (nonincreasing): if `r ≤ r'` then
the best response to `r'` is at most the best response to `r` (decreasing differences of
`yP(y + r)`, from the concavity of `P`). -/
theorem claim_5_7_t_anti (H : KSDemand D P) {r r' b b' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r')
    (hb : IsCournotBRc P 0 r b) (hb' : IsCournotBRc P 0 r' b') : b' ≤ b := by
  by_contra hlt
  push Not at hlt
  have hb0 := hb.1
  have hX := ks_P_incr H (a := b + r) (a' := b' + r) (h := r' - r) (by linarith) (by linarith)
    (by linarith)
  have hY : P (b + r') ≤ P (b + r) := ks_P_le H (by linarith) (by linarith)
  have e1 := ks_br hb' hb0
  have e2 := ks_br hb hb'.1
  rw [show b' + r + (r' - r) = b' + r' by ring, show b + r + (r' - r) = b + r' by ring] at hX
  have k1 : (b' - b) * (P (b' + r') - P (b' + r)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have k2 : b * (P (b' + r') - P (b' + r)) ≤ b * (P (b + r') - P (b + r)) :=
    mul_le_mul_of_nonneg_left (by linarith) hb0
  have heq : b' * P (b' + r) = b * P (b + r) := by nlinarith
  have hbr : IsCournotBRc P 0 r b' := by
    refine ⟨hb'.1, fun y hy => ?_⟩
    have := ks_br hb hy
    rw [sub_zero, sub_zero]
    linarith [mul_comm (P (y + r)) y, mul_comm (P (b' + r)) b']
  have := claim_5_7_t H hr hb hbr
  linarith

/-! ### Lemmas 1 and 2 (p. 229) -/

/-- At `P(q̄₁ + q̄₂)` firm 1 sells its capacity whatever its rival charges. -/
theorem ks_guarantee (H : KSDemand D P) {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (p2 : ℝ) : capSales D q1 q2 (P (q1 + q2)) p2 = q1 := by
  have hxs : D (P (q1 + q2)) = q1 + q2 := H.inv _ hs
  rcases lt_trichotomy (P (q1 + q2)) p2 with h | h | h
  · rw [capSales_lt h, hxs, min_eq_left (by linarith)]
  · rw [← h, capSales_eq, hxs, min_eq_left (le_max_of_le_right (by linarith))]
  · rw [capSales_gt h, hxs, max_eq_left (by linarith), min_eq_left (by linarith)]

/-- **Lemma 1** (Tirole, §5.7.2.1, p. 229). In a pure-strategy equilibrium of the
capacity-constrained price game, `p₁ = p₂ = P(q̄₁ + q̄₂)` and both firms sell up to capacity.
(Positive capacities and `P(q̄₁ + q̄₂) > 0` are needed: `claim_5_7_s_needs_positive_price`.) -/
theorem claim_5_7_s (H : KSDemand D P) {q1 q2 p1 p2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hne : IsCapNE D 0 q1 q2 p1 p2) :
    p1 = P (q1 + q2) ∧ p2 = P (q1 + q2) ∧ capSales D q1 q2 p1 p2 = q1 ∧
      capSales D q2 q1 p2 p1 = q2 := by
  have hguar : capProfit D 0 q1 q2 (P (q1 + q2)) p2 = P (q1 + q2) * q1 := by
    unfold capProfit
    rw [ks_guarantee H hq1.le hq2.le (by linarith), sub_zero]
  have hprof : 0 < capProfit D 0 q1 q2 p1 p2 :=
    lt_of_lt_of_le (by rw [hguar]; exact mul_pos hpos hq1) (hne.1 _)
  obtain ⟨h12, hx⟩ := capNE_eq H.cont H.nonneg H.anti hq1 hq2 hne hprof
  have hp1 : p1 = P (q1 + q2) := by
    rw [← hx]; exact (ks_P_x H (by rw [hx]; linarith)).symm
  refine ⟨hp1, by rw [← h12]; exact hp1, ?_, ?_⟩
  · rw [← h12, capSales_eq, hx, min_eq_left (le_max_of_le_right (by linarith))]
  · rw [← h12, capSales_eq, hx, min_eq_left (le_max_of_le_right (by linarith))]

/-- With capacities `q̄₁ = q̄₂ = 1` and demand `max{0, 1 − p}`, `p₁ = p₂ = 0` is a pure
equilibrium of the price game. -/
theorem ks_big_capacity_eqm : IsCapNE capDemandEx 0 1 1 0 0 := by
  have side : ∀ p, capProfit capDemandEx 0 1 1 p 0 ≤ capProfit capDemandEx 0 1 1 0 0 := by
    intro p
    have h0 : capProfit capDemandEx 0 1 1 0 0 = 0 := by unfold capProfit; ring
    rw [h0]
    unfold capProfit
    rcases le_or_gt p 0 with hp | hp
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (capSales_nonneg capDemandEx_nonneg zero_le_one)
    · rw [capSales_gt hp]
      have hD : capDemandEx p ≤ 1 := max_le (by norm_num) (by linarith)
      rw [max_eq_right (by linarith), min_eq_right (by norm_num), mul_zero]
  exact ⟨side, side⟩

/-- Lemma 1 needs `P(q̄₁ + q̄₂) > 0` (Tirole's tacit assumption): with `D(p) = max{0, 1 − p}` and
`q̄₁ = q̄₂ = 1`, `p₁ = p₂ = 0` is an equilibrium although `P(q̄₁ + q̄₂) = −1 ≠ 0`. -/
theorem claim_5_7_s_needs_positive_price :
    IsCapNE capDemandEx 0 1 1 0 0 ∧ (fun Q : ℝ => 1 - Q) (1 + 1) ≠ 0 :=
  ⟨ks_big_capacity_eqm, by norm_num⟩

/-- **Lemma 2** (Tirole, §5.7.2.1, p. 229). In a pure-strategy equilibrium, firm 1 never charges
less than `P(q̄₂ + R₁(q̄₂))`, where `b = R₁(q̄₂)` is its Cournot best response (positive
capacities, `P(q̄₁ + q̄₂) > 0`). -/
theorem claim_5_7_u (H : KSDemand D P) {q1 q2 p1 p2 b : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hb : IsCournotBRc P 0 q2 b) (hne : IsCapNE D 0 q1 q2 p1 p2) :
    P (q2 + b) ≤ p1 := by
  obtain ⟨hp1, hp2, hs1, _⟩ := claim_5_7_s H hq1 hq2 hpos hne
  by_contra hlt
  push Not at hlt
  have hbq : b < q1 := by
    by_contra h
    push Not at h
    have : P (q2 + b) ≤ P (q1 + q2) := ks_P_le H (by linarith) (by linarith)
    linarith
  have hdev := hne.1 (P (q2 + b))
  have hxb : D (P (q2 + b)) = q2 + b := H.inv _ (by linarith [hb.1])
  unfold capProfit at hdev
  rw [capSales_gt (show p2 < P (q2 + b) by linarith), hxb, hs1, show q2 + b - q2 = b by ring,
    max_eq_left hb.1, min_eq_right hbq.le, sub_zero, sub_zero] at hdev
  have hnot : q1 * P (q1 + q2) < b * P (b + q2) := by
    by_contra h'
    push Not at h'
    have hq1br : IsCournotBRc P 0 q2 q1 := by
      refine ⟨hq1.le, fun y hy => ?_⟩
      have := ks_br hb hy
      rw [sub_zero, sub_zero]
      linarith [mul_comm (P (y + q2)) y, mul_comm (P (q1 + q2)) q1]
    have := claim_5_7_t H hq2.le hb hq1br
    linarith
  rw [hp1] at hdev
  rw [add_comm b q2] at hnot
  linarith [mul_comm (P (q2 + b)) b, mul_comm (P (q1 + q2)) q1]

/-- **Claim** (Tirole, §5.7.2.1, p. 229): Lemmas 1 and 2 imply that a pure-strategy equilibrium
exists only if `q̄ᵢ ≤ Rᵢ(q̄ⱼ)` for both `i` (positive capacities, `P(q̄₁ + q̄₂) > 0`). -/
theorem claim_5_7_v (H : KSDemand D P) {q1 q2 p1 p2 b1 b2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hb1 : IsCournotBRc P 0 q2 b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hne : IsCapNE D 0 q1 q2 p1 p2) : q1 ≤ b1 ∧ q2 ≤ b2 := by
  have hp1 := (claim_5_7_s H hq1 hq2 hpos hne).1
  have hl1 := claim_5_7_u H hq1 hq2 hpos hb1 hne
  have hne' : IsCapNE D 0 q2 q1 p2 p1 := ⟨hne.2, hne.1⟩
  have hpos' : 0 < P (q2 + q1) := by rw [add_comm]; exact hpos
  have hp2 := (claim_5_7_s H hq2 hq1 hpos' hne').1
  have hl2 := claim_5_7_u H hq2 hq1 hpos' hb2 hne'
  constructor
  · by_contra h
    push Not at h
    have := ks_P_anti H (by linarith [hb1.1]) (show b1 + q2 < q1 + q2 by linarith)
    rw [add_comm b1 q2] at this
    linarith
  · by_contra h
    push Not at h
    have := ks_P_anti H (by linarith [hb2.1]) (show b2 + q1 < q2 + q1 by linarith)
    rw [add_comm b2 q1] at this
    linarith

/-- The "only if" of `claim_5_7_v` is false as printed when capacities are very large: with
`D(p) = max{0, 1 − p}` and `q̄₁ = q̄₂ = 1`, `(0, 0)` is a pure equilibrium although
`q̄₁ = 1 > R(q̄₂) = 0`. -/
theorem claim_5_7_v_printed_false :
    IsCapNE capDemandEx 0 1 1 0 0 ∧ IsCournotBRc (fun Q => 1 - Q) 0 1 0 ∧ (0 : ℝ) < 1 := by
  refine ⟨ks_big_capacity_eqm, ⟨le_rfl, fun y hy => ?_⟩, one_pos⟩
  change (1 - (y + 1) - 0) * y ≤ (1 - (0 + 1) - 0) * 0
  nlinarith

/-! ### The converse and Figure 5.12 (pp. 229-230) -/

/-- One firm's half of the converse: if `q̄₁ ≤ b` for a best response `b` to `q̄₂`, firm 1 cannot
gain by deviating from `P(q̄₁ + q̄₂)` when firm 2 charges `P(q̄₁ + q̄₂)`. -/
theorem ks_eqm_side (H : KSDemand D P) {q1 q2 b : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (hb : IsCournotBRc P 0 q2 b) (hqb : q1 ≤ b) (p : ℝ) :
    capProfit D 0 q1 q2 p (P (q1 + q2)) ≤ capProfit D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) := by
  have hxs : D (P (q1 + q2)) = q1 + q2 := H.inv _ hs
  have hcur : capProfit D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) = q1 * P (q1 + q2) := by
    unfold capProfit
    rw [ks_guarantee H hq1 hq2 hs, sub_zero, mul_comm]
  rw [hcur]
  unfold capProfit
  rw [sub_zero]
  rcases lt_trichotomy p (P (q1 + q2)) with h | h | h
  · rw [capSales_lt h]
    have := H.anti _ _ h (by rw [hxs]; exact hs)
    rw [hxs] at this
    rw [min_eq_left (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left h.le hq1
  · rw [h, ks_guarantee H hq1 hq2 hs, mul_comm]
  · rw [capSales_gt h]
    exact ks_res_le H hq2 hb hq1 le_rfl hqb p

/-- **Claim** (Tirole, §5.7.2.1, p. 229): conversely, if the capacities lie under both reaction
curves (`q̄₁ ≤ R₁(q̄₂)`, `q̄₂ ≤ R₂(q̄₁)`, weak inequalities), then `p₁ = p₂ = P(q̄₁ + q̄₂)` is an
equilibrium of the price game. -/
theorem claim_5_7_w (H : KSDemand D P) {q1 q2 b1 b2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1)
    (hb2 : IsCournotBRc P 0 q1 b2) (hqb2 : q2 ≤ b2) :
    IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) := by
  refine ⟨ks_eqm_side H hq1 hq2 hs hb1 hqb1, fun p => ?_⟩
  have := ks_eqm_side H hq2 hq1 (by linarith) hb2 hqb2 p
  rwa [add_comm q2 q1] at this

/-- **Figure 5.12** (Tirole, p. 230): the pure-strategy region `{q̄ ≥ 0 : q̄₁ ≤ R(q̄₂),
q̄₂ ≤ R(q̄₁)}` lies under both reaction curves and has its corner at the Cournot capacities
`(q₁*, q₂*)` (mutual best responses); on it `(P(q̄₁ + q̄₂), P(q̄₁ + q̄₂))` is an equilibrium, and
(positive capacities, `P(q̄₁ + q̄₂) > 0`) a pure equilibrium exists only on it. -/
theorem figure_5_12 (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {q1s q2s : ℝ}
    (hc1 : q1s = R q2s) (hc2 : q2s = R q1s) :
    (q1s ≤ R q2s ∧ q2s ≤ R q1s) ∧
      (∀ q1 q2, 0 ≤ q1 → 0 ≤ q2 → 0 < q1 + q2 → q1 ≤ R q2 → q2 ≤ R q1 →
        IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2))) ∧
      ∀ q1 q2 p1 p2, 0 < q1 → 0 < q2 → 0 < P (q1 + q2) → IsCapNE D 0 q1 q2 p1 p2 →
        q1 ≤ R q2 ∧ q2 ≤ R q1 := by
  refine ⟨⟨hc1.le, hc2.le⟩, fun q1 q2 h1 h2 hs hr1 hr2 =>
    claim_5_7_w H h1 h2 hs (hR q2 h2) hr1 (hR q1 h1) hr2, fun q1 q2 p1 p2 h1 h2 hpos hne =>
    claim_5_7_v H h1 h2 hpos (hR q2 h2.le) (hR q1 h1.le) hne⟩

/-- **Claim** (Tirole, §5.7.2.1, p. 230), general form: in the pure-strategy region (positive
capacities under both reaction curves) the price game has a pure equilibrium, every pure
equilibrium has `p₁ = p₂ = P(q̄₁ + q̄₂)`, and the reduced-form profits have the exact Cournot
form `Πⁱ = q̄ᵢP(q̄₁ + q̄₂)` (`courProfit` with zero cost). Mixed equilibria: `claim_5_7_x_mixed`. -/
theorem claim_5_7_x_general (H : KSDemand D P) {q1 q2 b1 b2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) :
    IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) ∧
      ∀ p1 p2, IsCapNE D 0 q1 q2 p1 p2 → p1 = P (q1 + q2) ∧ p2 = P (q1 + q2) ∧
        capProfit D 0 q1 q2 p1 p2 = courProfit P (fun _ => 0) q1 q2 ∧
        capProfit D 0 q2 q1 p2 p1 = courProfit P (fun _ => 0) q2 q1 := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  refine ⟨claim_5_7_w H hq1.le hq2.le (by linarith) hb1 hqb1 hb2 hqb2, fun p1 p2 hne => ?_⟩
  obtain ⟨hp1, hp2, hs1, hs2⟩ := claim_5_7_s H hq1 hq2 hpos hne
  refine ⟨hp1, hp2, ?_, ?_⟩
  · unfold capProfit courProfit
    rw [hs1, hp1]; ring
  · unfold capProfit courProfit
    rw [hs2, hp2, add_comm q2 q1]; ring

/-- **Claim** (Tirole, §5.7.2.1, p. 230): if the capacities are the Cournot capacities
`(q₁*, q₂*)` (mutual best responses, cost `c = 0`), the equilibrium price is `P(q₁* + q₂*)`:
it is an equilibrium, and the only pure one. -/
theorem claim_5_7_x (H : KSDemand D P) {q1s q2s : ℝ} (h1 : 0 < q1s) (h2 : 0 < q2s)
    (hb1 : IsCournotBRc P 0 q2s q1s) (hb2 : IsCournotBRc P 0 q1s q2s) :
    IsCapNE D 0 q1s q2s (P (q1s + q2s)) (P (q1s + q2s)) ∧
      ∀ p1 p2, IsCapNE D 0 q1s q2s p1 p2 → p1 = P (q1s + q2s) ∧ p2 = P (q1s + q2s) := by
  obtain ⟨h, hu⟩ := claim_5_7_x_general H h1 h2 hb1 le_rfl hb2 le_rfl
  exact ⟨h, fun p1 p2 hne => ⟨(hu p1 p2 hne).1, (hu p1 p2 hne).2.1⟩⟩

/-! ### Proportional rationing (p. 230) -/

/-- **Claim** (Tirole, §5.7.2.1, p. 230): under proportional rationing, with capacities
`q̄₁, q̄₂ > 0` that the market clears at `p*` (`D(p*) = q̄₁ + q̄₂`), firm 1's profit at
`p > p*` (firm 2 charging `p*`) is `p[D(p)(D(p*) − q̄₂)/D(p*)] = [pD(p)](q̄₁/(q̄₁ + q̄₂))`. -/
theorem claim_5_7_y {q1 q2 ps p : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hps : D ps = q1 + q2)
    (hp : ps < p) (hDp : D p ≤ D ps) :
    propCapProfit D 0 q1 q2 p ps = p * D p * (q1 / (q1 + q2)) := by
  unfold propCapProfit
  rw [propCapSales_gt hp, min_eq_left (show q2 ≤ D ps by linarith)]
  unfold propResid
  rw [hps, show q1 + q2 - q2 = q1 by ring]
  have hle : D p * (q1 / (q1 + q2)) ≤ q1 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [min_eq_right hle, sub_zero]
  ring

/-- **Claim** (Tirole, §5.7.2.1, p. 230): proportional rationing breaks the Cournot reduced form.
At capacities clearing the market at `p*`, if some `pᵐ > p*` earns more revenue,
`pᵐD(pᵐ) > p*D(p*)` (as the monopoly price does, §5.4), firm 1 strictly gains by deviating
from `(p*, p*)` to `pᵐ`: `(p*, p*)` is not an equilibrium. -/
theorem claim_5_7_y_not_eqm {q1 q2 ps pm : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hps : D ps = q1 + q2) (hpm : ps < pm) (hDpm : D pm ≤ D ps)
    (hrev : ps * D ps < pm * D pm) :
    propCapProfit D 0 q1 q2 ps ps < propCapProfit D 0 q1 q2 pm ps := by
  rw [claim_5_7_y hq1 hq2 hps hpm hDpm]
  unfold propCapProfit
  rw [propCapSales_eq, hps, min_eq_left (le_max_of_le_right (by linarith)), sub_zero]
  rw [hps] at hrev
  have hQ : 0 < q1 + q2 := by linarith
  rw [show pm * D pm * (q1 / (q1 + q2)) = pm * D pm * q1 / (q1 + q2) by ring,
    lt_div_iff₀ hQ]
  nlinarith

/-- The proportional-rationing failure in the linear example: `D(p) = max{0, 1 − p}`, Cournot
capacities `q₁* = q₂* = 1/3` (cost `0`), `p* = 1/3`; the monopoly price `1/2` earns firm 1
`(1/2)(1/2)(1/2) = 1/8 > 1/9 = p*q₁*`. -/
theorem claim_5_7_y_instance :
    IsCournotBRc (fun Q => 1 - Q) 0 (1 / 3) (1 / 3) ∧
      propCapProfit capDemandEx 0 (1 / 3) (1 / 3) (1 / 3) (1 / 3) = 1 / 9 ∧
      propCapProfit capDemandEx 0 (1 / 3) (1 / 3) (1 / 2) (1 / 3) = 1 / 8 := by
  have h3 : capDemandEx (1 / 3) = 1 / 3 + 1 / 3 := by rw [ce_D_of_le (by norm_num)]; norm_num
  have h2 : capDemandEx (1 / 2) = 1 / 2 := by rw [ce_D_of_le (by norm_num)]; norm_num
  refine ⟨⟨by norm_num, fun y _ => ?_⟩, ?_, ?_⟩
  · change (1 - (y + 1 / 3) - 0) * y ≤ (1 - (1 / 3 + 1 / 3) - 0) * (1 / 3)
    nlinarith [sq_nonneg (y - 1 / 3)]
  · unfold propCapProfit
    rw [propCapSales_eq, h3, min_eq_left (le_max_of_le_right (by norm_num))]
    norm_num
  · rw [claim_5_7_y (by norm_num) (by norm_num) h3 (by norm_num) (by rw [h2, h3]; norm_num), h2]
    norm_num

/-! ### Footnote 30: mixed strategies as distribution functions (p. 230) -/

open MeasureTheory ProbabilityTheory in
/-- **Footnote 30** (Tirole, p. 230). A mixed strategy is a distribution of prices with
cumulative distribution function `F`; `F` is nondecreasing and right-continuous,
`F(p) = lim_{p' ↓ p} F(p')`, and there is an atom at `p` iff `F(p) > lim_{p' ↑ p} F(p')`. -/
theorem footnote_5_30 (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    Monotone (cdf μ) ∧ ContinuousWithinAt (cdf μ) (Set.Ici p) p ∧
      (μ {p} ≠ 0 ↔ Function.leftLim (cdf μ) p < cdf μ p) := by
  refine ⟨(cdf μ).mono, (cdf μ).right_continuous' p, ?_⟩
  have h := (cdf μ).measure_singleton p
  rw [measure_cdf] at h
  rw [h, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]

end TIO.ShortRunPriceCompetition
