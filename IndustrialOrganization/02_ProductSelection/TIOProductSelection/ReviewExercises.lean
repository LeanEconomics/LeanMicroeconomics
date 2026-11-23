/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOProductSelection.ProductDiversity

/-!
# Review Exercises 7, 8 and 9

Tirole, Review Exercises, pp. 462-463: the three exercises whose first tag is `[2]`.

* Review Exercise 7 (`[2, 3, 7]`), the railroad. (i) With a fixed building cost, the private
  company builds only if the planner would, and the planner may build when the company does not
  (`review_exercise_7_i`, the nonappropriability of §2.2.2.1). (ii) If the company also runs an
  alternative, differentiated mode, its incremental profit can exceed the incremental social
  surplus (`review_exercise_7_ii`, Exercise 2.3's linear city). The case of an alternative mode
  run by another company is chapter 7's business stealing and is listed as verbal here.
* Review Exercise 8 (`[2, 5]`), Kahn's example. (i) Monopoly: the path `p₁ = v + 1` with high
  quality, then `p₂ = v + x` with high quality only for the honest type, is optimal for both
  types given the consumers' beliefs (`review_exercise_8_i`), and the expected welfare is
  `(v − c)(1 + δ) + x(1 + δ) + (1 − x)(1 − c')` (`review_exercise_8_i_welfare`).
  (ii) Duopoly: with equal reputations, every pure Nash equilibrium of the period-2 Bertrand game
  gives zero profits (`review_exercise_8_ii_bertrand`), so both firms cannot supply the high
  quality for sure in period 1 (`review_exercise_8_ii`); if `c'/2 > δ(1 − x)` the dishonest type
  produces the low quality in period 1 (`review_exercise_8_ii_low`), and welfare is lower than
  under monopoly iff `xδ < 1 − c'` (`review_exercise_8_ii_welfare`, with an instance where all
  three conditions hold, `review_exercise_8_instance`).
* Review Exercise 9 (`[2, 5, 7]`), linear demands `qᵢ = a − bpᵢ + dpⱼ`, `|d| < b`, zero cost:
  (i) the goods are differentiated (`review_exercise_9_i`); (ii) the multiproduct monopoly price
  is `a/(2(b − d))`, with Lerner index `1` against inverse elasticity `(b − d)/b`
  (`review_exercise_9_ii`); (iii) strategic complements iff `d > 0` (`review_exercise_9_iii`);
  (iv) the unique Nash equilibrium price is `a/(2b − d)`, below the monopoly price iff `d > 0`
  (`review_exercise_9_iv`).

Departures (docs/corrections.md): in Exercise 8 consumers' expected period-2 quality of a firm
is its posterior (period-2 prices are not used as signals), ties in quality-adjusted price go to
the firm with the better reputation (split when reputations are equal), and the period-1 price
in the duopoly is left open (the welfare does not depend on it).
-/

namespace TIO.ProductSelection

/-! ### Review Exercise 7: the railroad -/

/-- **Review Exercise 7 (i)** (Tirole, p. 462). The railroad is a single product with a fixed
building cost `f` (alternative modes are competitive, so the railroad's residual demand is all
that matters). The private company builds only if `Πᵐ > f`, which implies `W > f`: it never
builds when the planner would not. Conversely the planner may build when the company does not
(`P(q) = 1 − q`, `f = 1/3`): the company's incentive is too small, because it cannot appropriate
the consumer surplus. -/
theorem review_exercise_7_i :
    (∀ {P C : ℝ → ℝ} {qm qw f : ℝ}, 0 ≤ qm → AntitoneOn P (Set.Icc 0 qm) →
      TIO.Monopoly.totalSurplus P C qm ≤ TIO.Monopoly.totalSurplus P C qw →
      f < MWG.MarketPower.monopolyProfit P C qm → f < TIO.Monopoly.totalSurplus P C qw) ∧
    ((∀ q, MWG.MarketPower.monopolyProfit (fun q => 1 - q) (fun _ => 0) q < 1 / 3) ∧
      (1 / 3 : ℝ) < TIO.Monopoly.totalSurplus (fun q => 1 - q) (fun _ => 0) 1) := by
  refine ⟨fun hqm hP hW hf => claim_2_2_2_1_b hqm hP hW hf, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := claim_2_2_2_1_c
  exact ⟨fun q => (h1 q).trans_lt h2, h3⟩

/-- **Review Exercise 7 (ii)** (Tirole, p. 462). If the railway company already runs a
differentiated alternative mode (the shop at `0` of Exercise 2.3's linear city) and the railroad
is a second site at `1`, then with `t/2 > f > t/4` and `s̄ ≥ 2t` the incremental profit from the
railroad, `t/2 − f`, is positive while the incremental social surplus, `t/4 − f`, is negative:
the conclusion of (i) is reversed (multiproduct overprovision, §2.2.2.2). -/
theorem review_exercise_7_ii {sbar t f : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ sbar) (hf : f < t / 2)
    (hf' : t / 4 < f) :
    ((sbar - t / 2) * twoSiteDemand sbar t (sbar - t / 2) - 2 * f) -
        ((sbar - t) * oneSiteDemand sbar t (sbar - t) - f) = t / 2 - f ∧ 0 < t / 2 - f ∧
      twoSiteWelfare sbar t f - oneSiteWelfare sbar t f = t / 4 - f ∧ t / 4 - f < 0 := by
  obtain ⟨h1, -, h3, -, -⟩ := exercise_2_3_monopoly ht h2t hf
  obtain ⟨-, -, h4, -⟩ := exercise_2_3_planner (sbar := sbar) hf'
  refine ⟨by rw [h1, h3]; ring, by linarith, h4, by linarith⟩

/-! ### Review Exercise 8: price competition and reputation (Kahn) -/

/-- The consumers' expected first-period quality after the price `p` in the monopoly path of
Review Exercise 8 (i): `1` on the path `p = v + 1`, `0` after any other price. -/
noncomputable def re8Expect (v p : ℝ) : ℝ := if p = v + 1 then 1 else 0

/-- The consumers' period-2 belief that the firm is honest after a period-1 price `p` and
quality `s` (`true` = high): the prior `x` after the path `(v + 1, high)`, `0` otherwise. -/
noncomputable def re8Posterior (v x p : ℝ) (s : Bool) : ℝ :=
  if p = v + 1 ∧ s = true then x else 0

/-- A firm's period-2 profit when consumers believe it honest with probability `μ` (so they pay
up to `v + μ`), at price `p₂` and quality `s₂`, with extra cost `k` of high quality. -/
noncomputable def re8Period2 (v c k μ p₂ : ℝ) (s₂ : Bool) : ℝ :=
  if p₂ ≤ v + μ then p₂ - c - (if s₂ then k else 0) else 0

/-- The monopolist's two-period payoff (Review Exercise 8 (i)) for a type with extra cost `k`
of high quality (`k = c'` dishonest, `k = 0` honest), period-1 price `p` and quality `s`,
followed by the optimal period-2 play (profit `v + μ − c`, see `review_exercise_8_period2`). -/
noncomputable def re8Pay (v c k x δ p : ℝ) (s : Bool) : ℝ :=
  (if p ≤ v + re8Expect v p then p - c - (if s then k else 0) else 0) +
    δ * (v + re8Posterior v x p s - c)

/-- **Review Exercise 8**, period 2 (Tirole, p. 462). In the last period a firm believed honest
with probability `μ` (with `c ≤ v + μ`) earns at most `v + μ − c`, attained by charging `v + μ`
with the low quality; a type for which the high quality is dearer (`k > 0`) strictly prefers the
low quality at that price, and for the honest type (`k = 0`) the high quality is also optimal. -/
theorem review_exercise_8_period2 {v c k μ : ℝ} (hk : 0 ≤ k) (hc : c ≤ v + μ) :
    (∀ p₂ s₂, re8Period2 v c k μ p₂ s₂ ≤ v + μ - c) ∧
      re8Period2 v c k μ (v + μ) false = v + μ - c ∧
      (0 < k → re8Period2 v c k μ (v + μ) true < v + μ - c) ∧
      re8Period2 v c 0 μ (v + μ) true = v + μ - c := by
  refine ⟨fun p₂ s₂ => ?_, ?_, fun hk' => ?_, ?_⟩
  · unfold re8Period2
    split_ifs <;> linarith
  · simp [re8Period2]
  · simp only [re8Period2, le_refl, ↓reduceIte]; linarith
  · simp [re8Period2]

/-- **Review Exercise 8 (i)** (Tirole, p. 462). Monopoly, with `δx > c' > 0`, `c ≤ v`,
`0 < δ`, `0 < x < 1`: given the consumers' beliefs (pay `v + 1` on the path, expect the low
quality after any other price or after a low quality), both the dishonest type (`k = c'`) and
the honest type (`k = 0`) maximise their two-period payoff by charging `p₁ = v + 1` with the
high quality; they then charge `p₂ = v + x` (`review_exercise_8_period2`). -/
theorem review_exercise_8_i {v c c' x δ : ℝ} (hc' : 0 < c') (hδx : c' < δ * x) (hcv : c ≤ v)
    (hδ : 0 < δ) (hx : 0 < x) :
    (∀ p s, re8Pay v c c' x δ p s ≤ re8Pay v c c' x δ (v + 1) true) ∧
      (∀ p s, re8Pay v c 0 x δ p s ≤ re8Pay v c 0 x δ (v + 1) true) ∧
      re8Pay v c c' x δ (v + 1) false < re8Pay v c c' x δ (v + 1) true := by
  have key : ∀ k, 0 ≤ k → k < δ * x → ∀ p s,
      re8Pay v c k x δ p s ≤ re8Pay v c k x δ (v + 1) true := by
    intro k hk hkx p s
    have hon : re8Pay v c k x δ (v + 1) true = v + 1 - c - k + δ * (v + x - c) := by
      simp only [re8Pay, re8Expect, re8Posterior, and_self, ↓reduceIte, le_refl]
    rw [hon]
    by_cases hp : p = v + 1
    · subst hp
      cases s
      · simp only [re8Pay, re8Expect, re8Posterior, ↓reduceIte, le_refl, Bool.false_eq_true,
          and_false]
        nlinarith
      · simp only [re8Pay, re8Expect, re8Posterior, and_self, ↓reduceIte, le_refl]
    · simp only [re8Pay, re8Expect, re8Posterior, hp, false_and, ↓reduceIte, add_zero]
      split_ifs <;> nlinarith
  refine ⟨key c' hc'.le hδx, key 0 le_rfl (by positivity), ?_⟩
  simp only [re8Pay, re8Expect, re8Posterior, ↓reduceIte, le_refl, Bool.false_eq_true,
    and_false, and_self]
  nlinarith

/-- The expected welfare on the monopoly path of Review Exercise 8 (i): in period 1 every type
supplies the high quality (the dishonest type at extra cost `c'`); in period 2 the honest type
(probability `x`) supplies high quality and the dishonest type low quality. -/
def re8MonoWelfare (v c c' x δ : ℝ) : ℝ :=
  (v + 1 - c - (1 - x) * c') + δ * (x * (v + 1 - c) + (1 - x) * (v - c))

/-- **Review Exercise 8 (i)**, welfare (Tirole, p. 462): the expected welfare on the monopoly
path is `(v − c)(1 + δ) + x(1 + δ) + (1 − x)(1 − c')`. -/
theorem review_exercise_8_i_welfare (v c c' x δ : ℝ) :
    re8MonoWelfare v c c' x δ = (v - c) * (1 + δ) + x * (1 + δ) + (1 - x) * (1 - c') := by
  unfold re8MonoWelfare; ring

/-- Period-2 duopoly market share of firm `i` (Review Exercise 8 (ii)): consumers (mass one,
unit demands, valuation `v + μ` for a firm with reputation `μ`) buy from the firm offering the
higher net surplus `v + μ − p`, provided it is nonnegative; ties go to the firm with the better
reputation and are split when reputations are equal. -/
noncomputable def re8Share (v μi μj pi pj : ℝ) : ℝ :=
  if v + μi < pi then 0
  else if μj - pj < μi - pi then 1
  else if μi - pi < μj - pj then (if v + μj < pj then 1 else 0)
  else if μj < μi then 1 else if μi < μj then 0 else 1 / 2

/-- Firm `i`'s period-2 duopoly profit at unit cost `c` (both types produce at cost `c` in the
last period: the dishonest type chooses the low quality, the honest type's high quality costs
`c`). -/
noncomputable def re8Profit2 (v c μi μj pi pj : ℝ) : ℝ := (pi - c) * re8Share v μi μj pi pj

/-- A pure-strategy Nash equilibrium `(p₁, p₂)` of the period-2 Bertrand game between firms with
reputations `μ₁`, `μ₂`. -/
def IsRe8NE (v c μ₁ μ₂ p₁ p₂ : ℝ) : Prop :=
  (∀ q, re8Profit2 v c μ₁ μ₂ q p₂ ≤ re8Profit2 v c μ₁ μ₂ p₁ p₂) ∧
    ∀ q, re8Profit2 v c μ₂ μ₁ q p₁ ≤ re8Profit2 v c μ₂ μ₁ p₂ p₁

theorem re8_profit_nonneg {v c μi μj pi pj : ℝ}
    (h : ∀ q, re8Profit2 v c μi μj q pj ≤ re8Profit2 v c μi μj pi pj) :
    0 ≤ re8Profit2 v c μi μj pi pj := by
  have h1 := h (v + μi + 1)
  have : re8Share v μi μj (v + μi + 1) pj = 0 := by
    simp only [re8Share, show v + μi < v + μi + 1 by linarith, ↓reduceIte]
  rw [re8Profit2, this, mul_zero] at h1
  exact h1

theorem re8_profit_le_zero {v c μ p₁ p₂ : ℝ} (hNE : IsRe8NE v c μ μ p₁ p₂) :
    re8Profit2 v c μ μ p₁ p₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  rcases lt_or_ge (v + μ) p₁ with hv | hv
  · simp only [re8Profit2, re8Share, hv, ↓reduceIte, mul_zero, lt_self_iff_false] at hpos
  rcases lt_trichotomy p₁ p₂ with h12 | h12 | h12
  · -- firm 1 serves the market; firm 2 undercuts
    have hs : re8Share v μ μ p₁ p₂ = 1 := by
      simp only [re8Share, not_lt.2 hv, show μ - p₂ < μ - p₁ by linarith, ↓reduceIte]
    rw [re8Profit2, hs, mul_one] at hpos
    have h2 : re8Profit2 v c μ μ p₂ p₁ = 0 := by
      unfold re8Profit2 re8Share
      split_ifs <;> linarith
    have hdev := hNE.2 ((c + p₁) / 2)
    have hs' : re8Share v μ μ ((c + p₁) / 2) p₁ = 1 := by
      simp only [re8Share, show ¬ v + μ < (c + p₁) / 2 by linarith,
        show μ - p₁ < μ - (c + p₁) / 2 by linarith, ↓reduceIte]
    rw [h2, re8Profit2, hs'] at hdev
    linarith
  · subst h12
    have hs : re8Share v μ μ p₁ p₁ = 1 / 2 := by
      simp only [re8Share, not_lt.2 hv, lt_self_iff_false, ↓reduceIte]
    rw [re8Profit2, hs] at hpos
    have hdev := hNE.1 ((3 * p₁ + c) / 4)
    have hs' : re8Share v μ μ ((3 * p₁ + c) / 4) p₁ = 1 := by
      simp only [re8Share, show ¬ v + μ < (3 * p₁ + c) / 4 by linarith,
        show μ - p₁ < μ - (3 * p₁ + c) / 4 by linarith, ↓reduceIte]
    rw [re8Profit2, re8Profit2, hs', hs] at hdev
    linarith
  · have hs : re8Share v μ μ p₁ p₂ = 0 := by
      simp only [re8Share, not_lt.2 hv, show ¬ μ - p₂ < μ - p₁ by linarith,
        show μ - p₁ < μ - p₂ by linarith, show ¬ v + μ < p₂ by linarith, ↓reduceIte]
    rw [re8Profit2, hs, mul_zero] at hpos
    exact lt_irrefl _ hpos

/-- **Review Exercise 8 (ii)**, the hint (Tirole, p. 462): with equal reputations, Bertrand
competition in period 2 leaves both firms with zero profit in every pure Nash equilibrium, and
such an equilibrium exists (`p₁ = p₂ = c`). -/
theorem review_exercise_8_ii_bertrand {v c μ : ℝ} :
    (∀ p₁ p₂, IsRe8NE v c μ μ p₁ p₂ →
      re8Profit2 v c μ μ p₁ p₂ = 0 ∧ re8Profit2 v c μ μ p₂ p₁ = 0) ∧ IsRe8NE v c μ μ c c := by
  refine ⟨fun p₁ p₂ h => ⟨le_antisymm (re8_profit_le_zero h) (re8_profit_nonneg h.1),
    le_antisymm (re8_profit_le_zero ⟨h.2, h.1⟩) (re8_profit_nonneg h.2)⟩, ?_⟩
  have hc0 : re8Profit2 v c μ μ c c = 0 := by simp [re8Profit2]
  have hbr : ∀ q, re8Profit2 v c μ μ q c ≤ 0 := by
    intro q
    unfold re8Profit2 re8Share
    split_ifs <;> nlinarith
  exact ⟨fun q => hc0 ▸ hbr q, fun q => hc0 ▸ hbr q⟩

/-- **Review Exercise 8 (ii)** (Tirole, p. 462). In the duopoly, at any period-1 prices, both
firms cannot supply the high quality with probability one. If they did, quality in period 1
would reveal nothing, both reputations would stay at `x`, and every period-2 equilibrium gives
zero profit (`review_exercise_8_ii_bertrand`). A dishonest firm selling `q > 0` units in period
1 at price `p` that deviates to the low quality saves `qc'` and, best-responding to any rival
price in period 2, earns at least zero then: the deviation gains at least `qc' > 0`. -/
theorem review_exercise_8_ii {v c c' x δ q p pA pB pA' pB' : ℝ} (hc' : 0 < c') (hq : 0 < q)
    (hδ : 0 ≤ δ) (hNE : IsRe8NE v c x x pA pB)
    (hBR : ∀ r, re8Profit2 v c 0 x r pB' ≤ re8Profit2 v c 0 x pA' pB') :
    q * (p - c - c') + δ * re8Profit2 v c x x pA pB <
      q * (p - c) + δ * re8Profit2 v c 0 x pA' pB' := by
  have h0 : re8Profit2 v c x x pA pB = 0 :=
    le_antisymm (re8_profit_le_zero hNE) (re8_profit_nonneg hNE.1)
  have h1 := re8_profit_nonneg hBR
  rw [h0]
  nlinarith

/-- The hypotheses of `review_exercise_8_ii` have an instance: `p = c` for both firms is a
period-2 equilibrium with equal reputations, and after the deviation the price `c` is a best
response to a rival charging `c + x` (ties go to the rival's better reputation). -/
theorem review_exercise_8_ii_instance {v c x : ℝ} (hx : 0 ≤ x) :
    IsRe8NE v c x x c c ∧ ∀ r, re8Profit2 v c 0 x r (c + x) ≤ re8Profit2 v c 0 x c (c + x) := by
  refine ⟨review_exercise_8_ii_bertrand.2, fun r => ?_⟩
  have hc0 : re8Profit2 v c 0 x c (c + x) = 0 := by simp [re8Profit2]
  rw [hc0]
  unfold re8Profit2 re8Share
  split_ifs <;> nlinarith

/-- **Review Exercise 8 (ii)**, the period-2 equilibrium after separation: if firm `i` has
reputation `1` and firm `j` reputation `0` (and `c ≤ v`), then `(c + 1, c)` is a Nash
equilibrium with profits `1` and `0`. -/
theorem review_exercise_8_ii_separated {v c : ℝ} (hcv : c ≤ v) :
    IsRe8NE v c 1 0 (c + 1) c ∧ re8Profit2 v c 1 0 (c + 1) c = 1 ∧
      re8Profit2 v c 0 1 c (c + 1) = 0 := by
  have hi : re8Profit2 v c 1 0 (c + 1) c = 1 := by
    simp only [re8Profit2, re8Share, show ¬ v + 1 < c + 1 by linarith,
      show ¬ (0 : ℝ) - c < 1 - (c + 1) by linarith, show ¬ (1 : ℝ) - (c + 1) < 0 - c by linarith,
      zero_lt_one, ↓reduceIte]
    ring
  have hj : re8Profit2 v c 0 1 c (c + 1) = 0 := by simp [re8Profit2]
  refine ⟨⟨fun r => ?_, fun r => ?_⟩, hi, hj⟩
  · rw [hi]; unfold re8Profit2 re8Share
    split_ifs <;> nlinarith
  · rw [hj]; unfold re8Profit2 re8Share
    split_ifs <;> nlinarith

/-- The period-2 profit of a firm with reputation `μ` facing a rival with reputation `μ'`, both
in `{0, 1}`, in the equilibria of `review_exercise_8_ii_bertrand` and
`review_exercise_8_ii_separated`: `1` for the better reputation, `0` otherwise. -/
def re8Cont (μ μ' : ℝ) : ℝ := max (μ - μ') 0

/-- A firm's two-period payoff in the symmetric duopoly candidate of Review Exercise 8 (ii):
both firms charge the same period-1 price `p` (so each sells `1/2`), the type with extra cost
`k` chooses period-1 quality `s`; the rival is honest (reputation `1`) with probability `x` and
dishonest (reputation `0`, low quality) otherwise; the firm's own reputation becomes `1` after
the high quality and `0` after the low quality. -/
noncomputable def re8DuoPay (c k x δ p : ℝ) (s : Bool) : ℝ :=
  (1 / 2) * (p - c - (if s then k else 0)) +
    δ * (x * re8Cont (if s then 1 else 0) 1 + (1 - x) * re8Cont (if s then 1 else 0) 0)

/-- **Review Exercise 8 (ii)**, the symmetric equilibrium (Tirole, p. 462): if `c'/2 > δ(1 − x)`,
the dishonest type produces the low quality in period 1 (mimicking the honest type would cost
`c'/2` and gain the reputation rent `1` only against a dishonest rival, probability `1 − x`),
while the honest type strictly prefers the high quality when `x < 1`. -/
theorem review_exercise_8_ii_low {c c' x δ p : ℝ} (hlow : δ * (1 - x) < c' / 2) (hδ : 0 < δ)
    (hx1 : x < 1) :
    re8DuoPay c c' x δ p true < re8DuoPay c c' x δ p false ∧
      re8DuoPay c 0 x δ p false < re8DuoPay c 0 x δ p true := by
  have h11 : re8Cont 1 1 = 0 := by simp [re8Cont]
  have h10 : re8Cont 1 0 = 1 := by simp [re8Cont]
  have h01 : re8Cont 0 1 = 0 := by norm_num [re8Cont]
  have h00 : re8Cont 0 0 = 0 := by simp [re8Cont]
  simp only [re8DuoPay, ↓reduceIte, Bool.false_eq_true, h11, h10, h01, h00]
  constructor <;> nlinarith

/-- The expected welfare in the symmetric duopoly equilibrium of Review Exercise 8 (ii): in
period 1 consumers get the expected quality `x` and no extra cost is incurred (the dishonest type
supplies the low quality); in period 2 they buy from the better reputation, so the quality is
high unless both firms are dishonest (probability `(1 − x)²`). -/
def re8DuoWelfare (v c x δ : ℝ) : ℝ := (v - c + x) + δ * (v - c + (1 - (1 - x) ^ 2))

/-- **Review Exercise 8 (ii)**, welfare (Tirole, pp. 462-463): monopoly welfare minus duopoly
welfare is `(1 − x)(1 − c' − δx)`; hence, for `x < 1`, welfare is lower in duopoly than in
monopoly iff `xδ < 1 − c'`. -/
theorem review_exercise_8_ii_welfare (v c c' x δ : ℝ) (hx1 : x < 1) :
    re8MonoWelfare v c c' x δ - re8DuoWelfare v c x δ = (1 - x) * (1 - c' - δ * x) ∧
      (re8DuoWelfare v c x δ < re8MonoWelfare v c c' x δ ↔ x * δ < 1 - c') := by
  have hd : re8MonoWelfare v c c' x δ - re8DuoWelfare v c x δ = (1 - x) * (1 - c' - δ * x) := by
    unfold re8MonoWelfare re8DuoWelfare; ring
  refine ⟨hd, ?_⟩
  rw [← sub_pos, hd]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (by linarith)
    linarith
  · intro h
    exact mul_pos (by linarith) (by linarith)

/-- **Review Exercise 8**, instance (Tirole, pp. 462-463): `δ = 1/2`, `x = 9/10`, `c' = 1/5`
satisfy `δx > c'`, `c'/2 > δ(1 − x)` and `xδ < 1 − c'`, so the duopoly lowers welfare. -/
theorem review_exercise_8_instance (v c : ℝ) :
    (1 / 5 : ℝ) < 1 / 2 * (9 / 10) ∧ (1 / 2 : ℝ) * (1 - 9 / 10) < (1 / 5) / 2 ∧
      re8DuoWelfare v c (9 / 10) (1 / 2) < re8MonoWelfare v c (1 / 5) (9 / 10) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [(review_exercise_8_ii_welfare v c (1 / 5) (9 / 10) (1 / 2) (by norm_num)).2]
  norm_num

/-! ### Review Exercise 9: linear demands for two goods -/

/-- Demand for good `i` in Review Exercise 9: `qᵢ = a − bpᵢ + dpⱼ`. -/
def re9Demand (a b d pi pj : ℝ) : ℝ := a - b * pi + d * pj

/-- Profit of the producer of good `i` (zero cost). -/
def re9Profit (a b d pi pj : ℝ) : ℝ := pi * re9Demand a b d pi pj

/-- Joint (multiproduct monopoly) profit. -/
def re9Joint (a b d p₁ p₂ : ℝ) : ℝ := re9Profit a b d p₁ p₂ + re9Profit a b d p₂ p₁

/-- **Review Exercise 9 (i)** (Tirole, p. 463). The goods are differentiated: at equal prices
with positive demand `q`, a firm that raises its price by `ε < q/b` keeps a positive demand (no
Bertrand-like loss of the whole market); they are substitutes when `d > 0` (a rise in the rival's
price raises demand), complements when `d < 0`. -/
theorem review_exercise_9_i {a b d p ε : ℝ}
    (hq : b * ε < re9Demand a b d p p) :
    0 < re9Demand a b d (p + ε) p ∧
      ∀ p₁ p₂ h, re9Demand a b d p₁ (p₂ + h) - re9Demand a b d p₁ p₂ = d * h := by
  refine ⟨?_, fun p₁ p₂ h => by unfold re9Demand; ring⟩
  unfold re9Demand at *
  nlinarith

/-- **Review Exercise 9 (ii)** (Tirole, p. 463). With `a, b > 0` and `|d| < b`, the
multiproduct monopoly price `pᵐ = a/(2(b − d))` for both goods is the unique maximiser of the
joint profit; each good's demand there is `a/2`; the Lerner index is `1` while the inverse
own-price elasticity `qᵢ/(bpᵢ)` is `(b − d)/b`, smaller than the Lerner index iff `d > 0`
(substitutes: the monopolist internalises that a higher price of one good raises the demand for
the other) and larger iff `d < 0`. -/
theorem review_exercise_9_ii {a b d : ℝ} (ha : 0 < a) (hd : |d| < b) :
    (∀ p₁ p₂, re9Joint a b d p₁ p₂ ≤ re9Joint a b d (a / (2 * (b - d))) (a / (2 * (b - d)))) ∧
      (∀ p₁ p₂, re9Joint a b d p₁ p₂ =
          re9Joint a b d (a / (2 * (b - d))) (a / (2 * (b - d))) →
        p₁ = a / (2 * (b - d)) ∧ p₂ = a / (2 * (b - d))) ∧
      re9Demand a b d (a / (2 * (b - d))) (a / (2 * (b - d))) = a / 2 ∧
      re9Demand a b d (a / (2 * (b - d))) (a / (2 * (b - d))) /
          (b * (a / (2 * (b - d)))) = (b - d) / b ∧
      ((b - d) / b < 1 ↔ 0 < d) ∧ (1 < (b - d) / b ↔ d < 0) := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have hb : 0 < b := by linarith
  have hbd : 0 < b - d := by linarith
  set P := a / (2 * (b - d)) with hP
  have hPa : a = 2 * (b - d) * P := by rw [hP]; field_simp
  have hPpos : 0 < P := by positivity
  have hgap : ∀ p₁ p₂, re9Joint a b d p₁ p₂ - re9Joint a b d P P =
      -((b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 + (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2) := by
    intro p₁ p₂
    unfold re9Joint re9Profit re9Demand
    rw [hPa]; ring
  have hdem : re9Demand a b d P P = a / 2 := by unfold re9Demand; rw [hPa]; ring
  refine ⟨fun p₁ p₂ => ?_, fun p₁ p₂ h => ?_, hdem, ?_, ?_, ?_⟩
  · have := hgap p₁ p₂
    have h1 : 0 ≤ (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 := by positivity
    have h2 : 0 ≤ (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have := hgap p₁ p₂
    rw [h, sub_self] at this
    have h1 : 0 ≤ (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 := by positivity
    have h2 : 0 ≤ (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have e1 : (b - d) / 2 * ((p₁ - P) + (p₂ - P)) ^ 2 = 0 := by linarith
    have e2 : (b + d) / 2 * ((p₁ - P) - (p₂ - P)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 e1 with h3 | h3
    · linarith
    rcases mul_eq_zero.1 e2 with h4 | h4
    · linarith
    have h3' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    have h4' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    constructor <;> linarith
  · rw [hdem, hPa]; field_simp
  · rw [div_lt_one hb]; constructor <;> intro h <;> linarith
  · rw [one_lt_div hb]; constructor <;> intro h <;> linarith

/-- The best response of firm `i` to the rival's price `pⱼ`: `(a + dpⱼ)/(2b)`. -/
noncomputable def re9BR (a b d pj : ℝ) : ℝ := (a + d * pj) / (2 * b)

/-- **Review Exercise 9 (iii)** (Tirole, p. 463). Firm `i`'s profit is uniquely maximised at
`(a + dpⱼ)/(2b)`; the profit has increasing differences `d(pᵢ' − pᵢ)(pⱼ' − pⱼ)`, so the prices
are strategic complements (increasing best response) iff `d > 0` and strategic substitutes
(decreasing best response) iff `d < 0`. -/
theorem review_exercise_9_iii {a b d : ℝ} (hb : 0 < b) :
    (∀ pi pj, re9Profit a b d pi pj ≤ re9Profit a b d (re9BR a b d pj) pj) ∧
      (∀ pi pj, re9Profit a b d pi pj = re9Profit a b d (re9BR a b d pj) pj →
        pi = re9BR a b d pj) ∧
      (∀ pi pi' pj pj', re9Profit a b d pi' pj' - re9Profit a b d pi pj' -
          (re9Profit a b d pi' pj - re9Profit a b d pi pj) = d * (pi' - pi) * (pj' - pj)) ∧
      (0 < d → StrictMono (re9BR a b d)) ∧ (d < 0 → StrictAnti (re9BR a b d)) := by
  have hgap : ∀ pi pj, re9Profit a b d (re9BR a b d pj) pj - re9Profit a b d pi pj =
      b * (pi - re9BR a b d pj) ^ 2 := by
    intro pi pj
    unfold re9Profit re9Demand re9BR
    field_simp; ring
  refine ⟨fun pi pj => ?_, fun pi pj h => ?_, fun pi pi' pj pj' => ?_, fun hd x y hxy => ?_,
    fun hd x y hxy => ?_⟩
  · have := hgap pi pj; nlinarith [sq_nonneg (pi - re9BR a b d pj)]
  · have := hgap pi pj
    rw [h, sub_self] at this
    have h2 : (pi - re9BR a b d pj) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    linarith
  · unfold re9Profit re9Demand; ring
  · unfold re9BR
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  · unfold re9BR
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith

/-- **Review Exercise 9 (iv)** (Tirole, p. 463). With `a, b > 0` and `|d| < b`, the price
`pᴺ = a/(2b − d)` for both firms is a Nash equilibrium, and it is the unique one; it is below the
monopoly price `a/(2(b − d))` iff `d > 0` (substitutes: the monopolist internalises the positive
externality of a price rise on the other good), equal iff `d = 0`, above iff `d < 0`. -/
theorem review_exercise_9_iv {a b d : ℝ} (ha : 0 < a) (hd : |d| < b) :
    (∀ q, re9Profit a b d q (a / (2 * b - d)) ≤
        re9Profit a b d (a / (2 * b - d)) (a / (2 * b - d))) ∧
      (∀ p₁ p₂, (∀ q, re9Profit a b d q p₂ ≤ re9Profit a b d p₁ p₂) →
        (∀ q, re9Profit a b d q p₁ ≤ re9Profit a b d p₂ p₁) →
        p₁ = a / (2 * b - d) ∧ p₂ = a / (2 * b - d)) ∧
      (a / (2 * b - d) < a / (2 * (b - d)) ↔ 0 < d) ∧
      (a / (2 * b - d) = a / (2 * (b - d)) ↔ d = 0) := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have hb : 0 < b := by linarith
  have h2bd : 0 < 2 * b - d := by linarith
  have hbd : 0 < 2 * (b - d) := by linarith
  have hBR : re9BR a b d (a / (2 * b - d)) = a / (2 * b - d) := by
    unfold re9BR; field_simp; ring
  have hiii := review_exercise_9_iii (a := a) (d := d) hb
  refine ⟨fun q => ?_, fun p₁ p₂ h1 h2 => ?_, ?_, ?_⟩
  · have := hiii.1 q (a / (2 * b - d))
    rwa [hBR] at this
  · have e1 : p₁ = re9BR a b d p₂ :=
      hiii.2.1 p₁ p₂ (le_antisymm (hiii.1 p₁ p₂) (h1 _))
    have e2 : p₂ = re9BR a b d p₁ :=
      hiii.2.1 p₂ p₁ (le_antisymm (hiii.1 p₂ p₁) (h2 _))
    unfold re9BR at e1 e2
    rw [eq_div_iff (by positivity)] at e1 e2
    have hsum : p₁ = p₂ := by nlinarith
    subst hsum
    refine ⟨?_, ?_⟩ <;> rw [eq_div_iff h2bd.ne'] <;> linarith
  · rw [div_lt_div_iff_of_pos_left ha h2bd hbd]
    constructor <;> intro h <;> linarith
  · rw [div_eq_div_iff h2bd.ne' hbd.ne']
    constructor
    · intro h
      have : a * d = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact h'
    · intro h; subst h; ring

end TIO.ProductSelection
