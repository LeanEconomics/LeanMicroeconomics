/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.Taxonomy
import TIOProductDifferentiation.LocationChoice
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Applications of the taxonomy

Tirole, §8.4 (pp. 328–336), Examples 1–7, and the Answers to Exercises 8.8 and 8.9 (p. 355).
Examples 8 (tying) and 9 (compatibility) are in `TIOEntryAccommodationExit.TyingAndCompatibility`.

* The linear differentiated price duopoly `appProfit` (demand `a − pᵢ + d pⱼ`, unit cost `c`),
  bridged to §8.3's `tsdP₁`, `tsdP₂`: reaction function `appR`, Nash price `appNash`, global
  Nash equilibrium (`app_nash_isNash`).
* The leader's first-order gain (`app_leader_gain`): if firm 2's reaction slopes up and firm 1's
  profit rises with `p₂`, raising `p₁` above `p₁*` with firm 2 reacting raises firm 1's profit,
  for all small increases. Stackelberg price leadership (`claim_8_4_d`, `figure_8_11`),
  footnote 53 (`claim_8_4_e`, `claim_8_4_e_instance`).
* Most-favoured-customer clause (Example 4): the modified profit `mfcProfit`, the jump of
  marginal profit (`claim_8_4_f`), the algebra and the kinked reaction (`claim_8_4_g`,
  `claim_8_4_g_reaction`, `figure_8_12`), footnote 54 (`footnote_8_54`), the second-period
  equilibrium and footnote 55 (`claim_8_4_h`, `footnote_8_55`), the profitable unilateral
  deviation (`claim_8_4_f_deviation`) and the rival's larger gain.
* Example 1 and footnote 47 (Gelman–Salop judo economics, linear demand): `footnote_8_47`.
* Example 2 (principle of differentiation, via Ch 7's location game): `claim_8_4_b`,
  `footnote_8_48`. Example 3 (learning by doing, via §8.3's Spence–Dixit instances):
  `lbd_quantity`, `lbd_price`. Example 5 (multimarket oligopoly): `claim_8_4_i`. Example 6
  (export subsidy): `claim_8_4_j`.
* Exercise 8.8 (quota, false: the foreign firm gains): `exercise_8_8`. Exercise 8.9 (price
  floor): `exercise_8_9`, `exercise_8_9_general`, `figure_8_23`.

Departures (see the corrections file): footnote 47's game is solved for linear demand; the
"discontinuous" second-period reaction curve of p. 331 is continuous (kinked) when profit is
concave in own price; Exercise 8.8 assumes that consumers rationed by the quota do not switch.
-/

namespace TIO.EntryAccommodationExit

/-! ## The linear differentiated price duopoly -/

/-- Firm `i`'s profit in the symmetric linear differentiated price duopoly (Tirole, §8.4,
pp. 330–331): demand `Dᵢ(pᵢ, pⱼ) = a − pᵢ + d pⱼ` (substitutes for `d > 0`), unit cost `c`;
own price first. -/
def appProfit (a d c p q : ℝ) : ℝ := (p - c) * (a - p + d * q)

/-- The reaction function `R(q) = (a + c + d q)/2` (prices are strategic complements, `d > 0`). -/
noncomputable def appR (a d c q : ℝ) : ℝ := (a + c + d * q) / 2

/-- The Nash price `p* = (a + c)/(2 − d)`. -/
noncomputable def appNash (a d c : ℝ) : ℝ := (a + c) / (2 - d)

/-- Bridge to §8.3's price game: `appProfit` is `tsdP₁` with `K = 0`, `g = 0`, and firm 2's
`tsdP₂` with `f = 0`. -/
theorem app_bridge (a d c p q K : ℝ) :
    appProfit a d c p q = tsdP₁ a d c 0 0 p q ∧ appProfit a d c q p = tsdP₂ a d c 0 K p q := by
  simp only [appProfit, tsdP₁, tsdP₂]; constructor <;> ring

theorem app_br (a d c q x : ℝ) : appProfit a d c x q ≤ appProfit a d c (appR a d c q) q := by
  have := tax_linear_br (A := a + d * q) (c₀ := c) (p := appR a d c q)
    (by simp only [appR]; ring) x
  simp only [appProfit]; linarith

theorem app_R_nash {a d c : ℝ} (hd : d < 2) : appR a d c (appNash a d c) = appNash a d c := by
  have h : 2 - d ≠ 0 := by linarith
  simp only [appR, appNash]; field_simp; ring

/-- The Nash quantity equals the mark-up: `a − p* + d p* = p* − c`. -/
theorem app_nash_q {a d c : ℝ} (hd : d < 2) :
    a - appNash a d c + d * appNash a d c = appNash a d c - c := by
  have h : 2 - d ≠ 0 := by linarith
  simp only [appNash]; field_simp; ring

/-- `p*` agrees with §8.3's Bertrand price `tsdp₁ a d c 0` (for `d² < 4`). -/
theorem app_nash_eq_tsdp {a d c : ℝ} (hd0 : 0 < d) (hd : d < 2) :
    appNash a d c = tsdp₁ a d c 0 ∧ appNash a d c = tsdp₂ a d c 0 := by
  have h1 : 2 - d ≠ 0 := by linarith
  have h2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  simp only [appNash, tsdp₁, tsdp₂]
  constructor <;> (field_simp; ring)

/-- The simultaneous-move equilibrium: `(p*, p*)` is a Nash equilibrium (Ch 5's `IsNashPair`,
global best responses) with profit `(p* − c)²` each. -/
theorem app_nash_isNash {a d c : ℝ} (hd : d < 2) :
    ShortRunPriceCompetition.IsNashPair (appProfit a d c) (appProfit a d c) (appNash a d c)
      (appNash a d c) ∧ appProfit a d c (appNash a d c) (appNash a d c) =
        (appNash a d c - c) ^ 2 := by
  have hR := app_R_nash (a := a) (c := c) hd
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_⟩
  · have := app_br a d c (appNash a d c) b; rwa [hR] at this
  · have := app_br a d c (appNash a d c) b; rwa [hR] at this
  · simp only [appProfit]; rw [app_nash_q hd]; ring

/-- The partial derivatives of `appProfit`: `∂/∂p = a − 2p + dq + c`, `∂/∂q = d(p − c)`. -/
theorem app_hasFDerivAt (a d c p q : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => appProfit a d c z.1 z.2)
      ((a - 2 * p + d * q + c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p - c) * d) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, q) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_snd
  have h := (h1.sub_const c).mul ((h1.const_sub a).add (h2.const_mul d))
  unfold appProfit
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- Firm 1's profit along firm 2's reaction, `p*` plus `ε`: with `q* = p* − c`,
`Π¹(p* + ε, R(p* + ε)) = (q* + ε)(q* − ε + d²ε/2)`. -/
theorem app_leader_eq {a d c : ℝ} (hd : d < 2) (ε : ℝ) :
    appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) =
      (appNash a d c - c + ε) * (appNash a d c - c - ε + d ^ 2 * ε / 2) := by
  have hq := app_nash_q (a := a) (c := c) hd
  have hR := app_R_nash (a := a) (c := c) hd
  have e : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  rw [e]; simp only [appProfit]
  have : a - (appNash a d c + ε) + d * (appNash a d c + d * ε / 2) =
      appNash a d c - c - ε + d ^ 2 * ε / 2 := by linarith
  rw [this]; ring

/-! ## The leader's first-order gain (pp. 330–331, p. 355) -/

open Filter Topology in
/-- **The envelope argument** (Tirole, §8.4, pp. 330–331; Answer 8.9, p. 355). Let firm 1's
profit `Π¹` be differentiable at the Nash point `(p₁*, p₂*)` with partials `g₁, g₂`, let `p₁*` be
a best response to `p₂*`, and let firm 2's reaction `R₂` (with `R₂(p₁*) = p₂*`) have slope `r`.
Then `g₁ = 0` (envelope theorem: the direct effect of moving `p₁` is second order), the profit
along firm 2's reaction has derivative `g₂ r` at `p₁*`, and if `g₂ r > 0` (firm 1 gains from a
higher `p₂`, reactions slope up) then for every small `ε > 0`,
`Π¹(p₁* + ε, R₂(p₁* + ε)) > Π¹(p₁*, p₂*)`: the indirect effect is first order. -/
theorem app_leader_gain {P : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P x p₂ ≤ P p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) :
    g₁ = 0 ∧ HasDerivAt (fun x => P x (R₂ x)) (g₂ * r) p₁ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P p₁ p₂ < P (p₁ + ε) (R₂ (p₁ + ε)) := by
  have hx : HasDerivAt (fun x => P x p₂) g₁ p₁ := by
    have h := hP.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk (hasDerivAt_const p₁ p₂))
    have e : (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), (0 : ℝ)) = g₁ := by simp
    rw [e] at h
    exact h
  have hg : g₁ = 0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hx
  have hL : HasDerivAt (fun x => P x (R₂ x)) (g₂ * r) p₁ := by
    rw [← hR] at hP
    have h := hP.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk hr)
    have e : (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), r) = g₂ * r := by simp [hg]
    rw [e] at h
    exact h
  refine ⟨hg, hL, ?_⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ • ((fun x => P x (R₂ x)) (p₁ + t) - (fun x => P x (R₂ x)) p₁) :=
    hL.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun ε hε hεu => ?_⟩
  have h := hsub ⟨hε, hεu⟩
  simp only [Set.mem_ofPred_eq, smul_eq_mul, hR] at h
  have := (mul_pos_iff_of_pos_left (inv_pos.2 hε)).1 h
  linarith

/-- The hypotheses of `app_leader_gain` hold in the linear duopoly (`0 < d < 2`, `p* > c`):
`∂Π¹/∂p₂ = d(p* − c) > 0`, `R' = d/2 > 0`. -/
theorem app_leader_gain_instance {a d c : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c) :
    0 = a - 2 * appNash a d c + d * appNash a d c + c ∧
      HasDerivAt (appR a d c) (d / 2) (appNash a d c) ∧
      0 < (appNash a d c - c) * d * (d / 2) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hr : HasDerivAt (appR a d c) (d / 2) (appNash a d c) := by
    have h := ((hasDerivAt_id (appNash a d c)).const_mul d).const_add (a + c) |>.div_const 2
    convert h using 1
    · funext x; simp [appR]
    · simp
  have hpos : 0 < (appNash a d c - c) * d * (d / 2) := by
    have := mul_pos (sub_pos.2 hq) hd0; positivity
  obtain ⟨hg, -, hε⟩ := app_leader_gain (P := appProfit a d c) (R₂ := appR a d c)
    (app_hasFDerivAt a d c (appNash a d c) (appNash a d c))
    (fun x => (app_nash_isNash (a := a) (c := c) hd).1.1 x) (app_R_nash hd) hr hpos
  exact ⟨hg.symm, hr, hpos, hε⟩

/-- **Claim** (Tirole, §8.4, Example 4, pp. 330–331), Stackelberg price leadership. Under the
hypotheses of `app_leader_gain` (firm 1 differentiable at the Nash point, `p₁*` a best response
to `p₂*`, `R₂(p₁*) = p₂*`, `(∂Π¹/∂p₂)R₂' > 0`): raising `p₁` slightly above `p₁*` costs only
a second-order direct loss (`∂Π¹/∂p₁ = 0`) and yields a first-order gain through firm 2's
price rise, so `p₁*` is not an optimal leader price. -/
theorem claim_8_4_d {P : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P x p₂ ≤ P p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) :
    g₁ = 0 ∧ ¬ ∀ x, P x (R₂ x) ≤ P p₁ (R₂ p₁) := by
  obtain ⟨hg, -, ε₀, hε₀, hε⟩ := app_leader_gain hP hmax hR hr hpos
  refine ⟨hg, fun h => ?_⟩
  have h1 := hε (ε₀ / 2) (by positivity) (by linarith)
  have h2 := h (p₁ + ε₀ / 2)
  rw [hR] at h2
  linarith

/-- **Figure 8.11** (Tirole, p. 330), the linear instance of Stackelberg price leadership
(`0 < d`, `d² < 2`, `p* > c`): both reaction curves slope up (`R' = d/2`), the leader's profit
`L(p) = Π¹(p, R(p))` is maximised at `pᴸ = p* + (p* − c)d²/(4 − 2d²) > p*`, `L` is weakly below
`L(p*)` to the left of `p*`, and every maximiser of `L` exceeds `p*`. -/
theorem figure_8_11 {a d c : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2) (hq : c < appNash a d c) :
    0 < d / 2 ∧
      (∀ x, appProfit a d c x (appR a d c x) ≤ appProfit a d c
        (appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2))
        (appR a d c (appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2)))) ∧
      appNash a d c < appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2) ∧
      (∀ x ≤ appNash a d c, appProfit a d c x (appR a d c x) ≤
        appProfit a d c (appNash a d c) (appR a d c (appNash a d c))) ∧
      ∀ p, (∀ x, appProfit a d c x (appR a d c x) ≤ appProfit a d c p (appR a d c p)) →
        appNash a d c < p := by
  have hd : d < 2 := by nlinarith
  set q := appNash a d c - c with hqdef
  have hq0 : 0 < q := by linarith
  have h42 : 0 < 4 - 2 * d ^ 2 := by linarith
  have h42' : 4 - 2 * d ^ 2 ≠ 0 := h42.ne'
  have hL : ∀ x, appProfit a d c x (appR a d c x) =
      (q + (x - appNash a d c)) * (q - (x - appNash a d c) + d ^ 2 * (x - appNash a d c) / 2) := by
    intro x
    have := app_leader_eq (a := a) (c := c) hd (x - appNash a d c)
    rw [show appNash a d c + (x - appNash a d c) = x by ring] at this
    rw [this]
  set e := q * d ^ 2 / (4 - 2 * d ^ 2) with he
  have he0 : 0 < e := by have := mul_pos hq0 (pow_pos hd0 2); positivity
  have he' : e * (4 - 2 * d ^ 2) = q * d ^ 2 := by rw [he, div_mul_cancel₀ _ h42']
  have hmax : ∀ x, appProfit a d c x (appR a d c x) ≤
      appProfit a d c (appNash a d c + e) (appR a d c (appNash a d c + e)) := by
    intro x
    rw [hL, hL, show appNash a d c + e - appNash a d c = e by ring]
    set y := x - appNash a d c
    have key : (q + e) * (q - e + d ^ 2 * e / 2) - (q + y) * (q - y + d ^ 2 * y / 2) =
        (1 - d ^ 2 / 2) * (y - e) ^ 2 := by
      linear_combination (-(1 / 2) * (e - y)) * he'
    nlinarith [sq_nonneg (y - e)]
  have hleft : ∀ x ≤ appNash a d c, appProfit a d c x (appR a d c x) ≤
      appProfit a d c (appNash a d c) (appR a d c (appNash a d c)) := by
    intro x hx
    rw [hL, hL, sub_self]
    have hy : x - appNash a d c ≤ 0 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hq0.le (sq_nonneg d)) (neg_nonneg.2 hy),
      mul_nonneg (sq_nonneg (x - appNash a d c)) (show 0 ≤ 1 - d ^ 2 / 2 by linarith)]
  refine ⟨by positivity, hmax, by linarith, hleft, fun p hp => ?_⟩
  by_contra hcon
  have h1 := hleft p (not_lt.1 hcon)
  have h2 := hp (appNash a d c + e)
  have h3 : appProfit a d c (appNash a d c) (appR a d c (appNash a d c)) <
      appProfit a d c (appNash a d c + e) (appR a d c (appNash a d c + e)) := by
    rw [hL, hL, sub_self, show appNash a d c + e - appNash a d c = e by ring]
    have : (q + e) * (q - e + d ^ 2 * e / 2) - (q + 0) * (q - 0 + d ^ 2 * 0 / 2) =
        (1 - d ^ 2 / 2) * e ^ 2 := by
      linear_combination (-(1 / 2) * e) * he'
    nlinarith [mul_pos (show 0 < 1 - d ^ 2 / 2 by linarith) (pow_pos he0 2)]
  linarith

/-- **Footnote 53** (Tirole, p. 331). With symmetric profit functions `Π(own, rival)`, if `R(p̊)`
is the unique best response to `p̊`, `R(p̊) ≠ p̊`, and profit strictly increases with the rival's
price, then `R(p̊) < p̊` gives `Π(R(p̊), p̊) > Π(p̊, p̊) > Π(p̊, R(p̊))`: the follower earns more
than the leader. -/
theorem claim_8_4_e {P : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {p : ℝ} (hbr : ∀ x, P x p ≤ P (R p) p)
    (huniq : ∀ x, P x p = P (R p) p → x = R p) (hlt : R p < p)
    (hinc : ∀ y y', y < y' → P p y < P p y') :
    P p p < P (R p) p ∧ P p (R p) < P p p := by
  exact ⟨lt_of_le_of_ne (hbr p) fun h => hlt.ne' (huniq p h), hinc _ _ hlt⟩

/-- **Footnote 53** (Tirole, p. 331), the linear instance (`0 < d < 2`): `R(p) < p` exactly for
`p > p*`, `R(p)` is the unique best response, profit strictly increases with the rival's price
when `p > c`; hence at any leader price `p̊ > p*` the follower earns more than the leader. -/
theorem claim_8_4_e_instance {a d c p : ℝ} (hd0 : 0 < d) (hd : d < 2) (hc : c < p) :
    (appR a d c p < p ↔ appNash a d c < p) ∧
      (appNash a d c < p → appProfit a d c p p < appProfit a d c (appR a d c p) p ∧
        appProfit a d c p (appR a d c p) < appProfit a d c p p) := by
  have h2 : 0 < 2 - d := by linarith
  have hiff : appR a d c p < p ↔ appNash a d c < p := by
    simp only [appR, appNash]
    rw [div_lt_iff₀ h2]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, fun hp => claim_8_4_e (P := appProfit a d c) (R := appR a d c)
    (fun x => app_br a d c p x) (fun x hx => ?_) (hiff.2 hp) fun y y' hy => ?_⟩
  · have := tax_linear_br (A := a + d * p) (c₀ := c) (p := appR a d c p)
      (by simp only [appR]; ring) x
    simp only [appProfit, appR] at hx ⊢
    have e : (x - (a + c + d * p) / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e
    linarith
  · simp only [appProfit]
    have := mul_pos (sub_pos.2 hc) (mul_pos hd0 (sub_pos.2 hy))
    nlinarith

/-! ## Example 4: the most-favoured-customer clause (pp. 330–332) -/

/-- Firm 1's second-period profit with price protection at `p̊₁` (Tirole, §8.4, p. 331): with
first-period sales `q̊₁`, `Π̊¹(p₁, p₂) = Π¹(p₁, p₂)` if `p₁ ≥ p̊₁` and
`Π¹(p₁, p₂) − (p̊₁ − p₁)q̊₁` if `p₁ < p̊₁`. -/
noncomputable def mfcProfit (P : ℝ → ℝ → ℝ) (pr q p₁ p₂ : ℝ) : ℝ :=
  if pr ≤ p₁ then P p₁ p₂ else P p₁ p₂ - (pr - p₁) * q

/-- **Claim** (Tirole, §8.4, Example 4, p. 331). Firm 1's marginal profit is discontinuous at
`p₁ = p̊₁`: if `Π¹(·, p₂)` has derivative `g` at `p̊₁`, then `Π̊¹(·, p₂)` has right derivative
`g` and left derivative `g + q̊₁`. If `p̊₁ = R₁(p̊₂)` (a best response to `p̊₂`), then
`Π¹₁(p̊₁, p̊₂) = 0` and the left derivative `Π¹₁(p̊₁, p̊₂) + q̊₁` is positive for `q̊₁ > 0`. -/
theorem claim_8_4_f {P : ℝ → ℝ → ℝ} {pr q p₂ g : ℝ} (hP : HasDerivAt (fun x => P x p₂) g pr) :
    HasDerivWithinAt (fun x => mfcProfit P pr q x p₂) g (Set.Ici pr) pr ∧
      HasDerivWithinAt (fun x => mfcProfit P pr q x p₂) (g + q) (Set.Iic pr) pr ∧
      ((∀ x, P x p₂ ≤ P pr p₂) → 0 < q → g = 0 ∧ 0 < g + q) := by
  refine ⟨hP.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) Set.self_mem_Ici, ?_, fun hmax hq => ?_⟩
  · simp only [mfcProfit, Set.mem_Ici.1 hx, ↓reduceIte]
  · have h : HasDerivAt (fun x => P x p₂ - (pr - x) * q) (g + q) pr := by
      have := hP.sub (((hasDerivAt_const pr pr).sub (hasDerivAt_id' pr)).mul_const q)
      convert this using 1; ring
    refine h.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) Set.self_mem_Iic
    rcases (Set.mem_Iic.1 hx).lt_or_eq with h' | h'
    · simp only [mfcProfit, not_le.2 h', ↓reduceIte]
    · subst h'; simp [mfcProfit]
  · have hg : g = 0 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hP
    exact ⟨hg, by linarith⟩

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), the algebra. With `Π¹ = (p₁ − c)D₁`, for
`p₁ < p̊₁`, `Π̊¹ = (p₁ − c)[D₁(p₁, p₂) + q̊₁] − (p̊₁ − c)q̊₁`: below `p̊₁` firm 1 acts as if it
faced demand `D₁ + q̊₁` (the last term is a constant). -/
theorem claim_8_4_g {D : ℝ → ℝ → ℝ} {c pr q p₁ p₂ : ℝ} (h : p₁ < pr) :
    mfcProfit (fun x y => (x - c) * D x y) pr q p₁ p₂ =
      (p₁ - c) * (D p₁ p₂ + q) - (pr - c) * q := by
  simp only [mfcProfit, not_le.2 h, ↓reduceIte]; ring

/-- Firm 1's second-period reaction with price protection in the linear duopoly:
`R̊₁(p₂) = max(R₁(p₂), min(p̊₁, R₁(p₂) + q̊₁/2))`, where `R₁` is the reaction for demand `D₁`
and `R₁ + q̊₁/2` the reaction for demand `D₁ + q̊₁`. -/
noncomputable def mfcR (a d c pr q p₂ : ℝ) : ℝ :=
  max (appR a d c p₂) (min pr (appR a d c p₂ + q / 2))

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), the kinked reaction, linear instance with global
optimality. For `q̊₁ ≥ 0`, `R̊₁(p₂)` maximises `Π̊¹(·, p₂)` over all prices: it is the reaction for
demand `D₁` when that is at least `p̊₁`, the reaction for demand `D₁ + q̊₁` when that is strictly
below `p̊₁`, and `p̊₁` otherwise. -/
theorem claim_8_4_g_reaction {a d c pr q p₂ : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    mfcProfit (appProfit a d c) pr q x p₂ ≤
      mfcProfit (appProfit a d c) pr q (mfcR a d c pr q p₂) p₂ := by
  set m := appR a d c p₂ with hm
  have hf : ∀ y, appProfit a d c y p₂ = (y - c) * (2 * m - c - y) := by
    intro y; simp only [appProfit, hm, appR]; ring
  have hlo : ∀ y, y < pr → mfcProfit (appProfit a d c) pr q y p₂ =
      (y - c) * (2 * m - c - y) - (pr - y) * q := by
    intro y hy; simp only [mfcProfit, not_le.2 hy, ↓reduceIte, hf]
  have hhi : ∀ y, pr ≤ y → mfcProfit (appProfit a d c) pr q y p₂ = (y - c) * (2 * m - c - y) := by
    intro y hy; simp only [mfcProfit, hy, ↓reduceIte, hf]
  have hle : ∀ y, mfcProfit (appProfit a d c) pr q y p₂ ≤ (y - c) * (2 * m - c - y) := by
    intro y
    rcases lt_or_ge y pr with h | h
    · rw [hlo y h]; nlinarith
    · rw [hhi y h]
  rcases le_or_gt pr m with h1 | h1
  · have hR : mfcR a d c pr q p₂ = m := by
      simp only [mfcR, ← hm]; exact max_eq_left (le_trans (min_le_left _ _) h1)
    rw [hR, hhi m h1]
    nlinarith [hle x, sq_nonneg (x - m)]
  · rcases lt_or_ge (m + q / 2) pr with h2 | h2
    · have hR : mfcR a d c pr q p₂ = m + q / 2 := by
        simp only [mfcR, ← hm, min_eq_right h2.le]; exact max_eq_right (by linarith)
      rw [hR, hlo _ h2]
      rcases lt_or_ge x pr with h | h
      · rw [hlo x h]; nlinarith [sq_nonneg (x - (m + q / 2))]
      · rw [hhi x h]; nlinarith [sq_nonneg (x - (m + q / 2))]
    · have hR : mfcR a d c pr q p₂ = pr := by
        simp only [mfcR, ← hm, min_eq_left h2]; exact max_eq_right h1.le
      rw [hR, hhi pr le_rfl]
      rcases lt_or_ge x pr with h | h
      · rw [hlo x h]
        have : 0 ≤ (pr - x) * (2 * (m + q / 2) - pr - x) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      · rw [hhi x h]
        have : 0 ≤ (x - pr) * (x + pr - 2 * m) := mul_nonneg (by linarith) (by linarith)
        nlinarith

/-- **Figure 8.12** (Tirole, p. 331), linear instance. The reaction `R̊₁` coincides with `R₁`
where `R₁(p₂) ≥ p̊₁`, with the reaction `R₁ + q̊₁/2` for demand `D₁ + q̊₁` where that is below
`p̊₁`, and equals `p̊₁` in between (e.g. at `p̊₂ − ε` just below the `p̊₂` with `R₁(p̊₂) = p̊₁`);
it is continuous in `p₂` (a kinked curve with a vertical segment at `p̊₁`). -/
theorem figure_8_12 {a d c pr q : ℝ} (hq : 0 ≤ q) :
    (∀ p₂, pr ≤ appR a d c p₂ → mfcR a d c pr q p₂ = appR a d c p₂) ∧
      (∀ p₂, appR a d c p₂ + q / 2 < pr → mfcR a d c pr q p₂ = appR a d c p₂ + q / 2) ∧
      (∀ p₂, appR a d c p₂ < pr → pr ≤ appR a d c p₂ + q / 2 → mfcR a d c pr q p₂ = pr) ∧
      Continuous (mfcR a d c pr q) := by
  refine ⟨fun p₂ h => ?_, fun p₂ h => ?_, fun p₂ h h' => ?_, ?_⟩
  · simp only [mfcR]; exact max_eq_left (le_trans (min_le_left _ _) h)
  · simp only [mfcR, min_eq_right h.le]; exact max_eq_right (by linarith)
  · simp only [mfcR, min_eq_left h']; exact max_eq_right h.le
  · have hR : Continuous (appR a d c) := by unfold appR; fun_prop
    exact hR.max (continuous_const.min (hR.add continuous_const))

/-- **Footnote 54** (Tirole, p. 331), linear instance. `Π¹(p̊₁, p₂) = max_{p₁ ≤ p̊₁}[Π¹(p₁, p₂)
− (p̊₁ − p₁)q̊₁]` holds exactly when the reaction for demand `D₁ + q̊₁` is at least `p̊₁`; the
"very low price" `p̊₂'` of the footnote is the boundary `R₁(p̊₂') + q̊₁/2 = p̊₁`, below which firm 1
cuts its price below `p̊₁`. -/
theorem footnote_8_54 {a d c pr q p₂ : ℝ} :
    (∀ x ≤ pr, appProfit a d c x p₂ - (pr - x) * q ≤ appProfit a d c pr p₂) ↔
      pr ≤ appR a d c p₂ + q / 2 := by
  set m := appR a d c p₂ with hm
  have hf : ∀ y, appProfit a d c y p₂ = (y - c) * (2 * m - c - y) := by
    intro y; simp only [appProfit, hm, appR]; ring
  constructor
  · intro h
    by_contra hcon
    have h1 := h (m + q / 2) (by linarith)
    rw [hf, hf] at h1
    nlinarith [sq_nonneg (pr - (m + q / 2))]
  · intro h x hx
    rw [hf, hf]
    have : 0 ≤ (pr - x) * (2 * (m + q / 2) - pr - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- First-period demand at `(p*+ε, p*)` and the period payoffs used in the deviation argument:
`Π¹(p* + ε, p*) = (q* + ε)(q* − ε)`, `Π²(p*, p* + ε) = q*(q* + dε)`,
`Π²(R(p* + ε), p* + ε) = (q* + dε/2)²`, with `q* = p* − c`. -/
theorem app_period_payoffs {a d c : ℝ} (hd : d < 2) (ε : ℝ) :
    a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε ∧
      appProfit a d c (appNash a d c + ε) (appNash a d c) =
        (appNash a d c - c + ε) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c + ε) =
        (appNash a d c - c) * (appNash a d c - c + d * ε) ∧
      appProfit a d c (appR a d c (appNash a d c + ε)) (appNash a d c + ε) =
        (appNash a d c - c + d * ε / 2) ^ 2 := by
  have hq := app_nash_q (a := a) (c := c) hd
  have hR := app_R_nash (a := a) (c := c) hd
  have e : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · simp only [appProfit]
    rw [show a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε by linarith]
    ring
  · simp only [appProfit]
    rw [show a - appNash a d c + d * (appNash a d c + ε) = appNash a d c - c + d * ε by linarith]
  · rw [e]; simp only [appProfit]
    rw [show a - (appNash a d c + d * ε / 2) + d * (appNash a d c + ε) =
      appNash a d c - c + d * ε / 2 by linarith]
    ring

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), with footnote 55. In the linear duopoly
(`0 < d < 2`, `p* > c`), let firm 1 protect at `p̊₁ = p* + ε` with `0 < ε ≤ (p* − c)/3`, so
`q̊₁ = D₁(p̊₁, p*) = q* − ε ≥ 0`. Then `(p₁, p₂) = (p̊₁, R₂(p̊₁))` is a second-period Nash
equilibrium of the game with profits `Π̊¹`, `Π²` (global best responses): firm 1 becomes a
Stackelberg leader and pays no rebate on the equilibrium path. -/
theorem claim_8_4_h {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hε : 0 < ε)
    (hε3 : ε ≤ (appNash a d c - c) / 3) :
    ShortRunPriceCompetition.IsNashPair
      (mfcProfit (appProfit a d c) (appNash a d c + ε)
        (a - (appNash a d c + ε) + d * appNash a d c))
      (appProfit a d c) (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hR := app_R_nash (a := a) (c := c) hd
  have hRR : appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  have hq0 : a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε :=
    (app_period_payoffs (a := a) (c := c) hd ε).1
  have hqnn : 0 ≤ a - (appNash a d c + ε) + d * appNash a d c := by rw [hq0]; linarith
  refine ⟨fun b => ?_, fun b => app_br a d c _ b⟩
  have hmfc : mfcR a d c (appNash a d c + ε) (a - (appNash a d c + ε) + d * appNash a d c)
      (appR a d c (appNash a d c + ε)) = appNash a d c + ε := by
    refine (figure_8_12 hqnn).2.2.1 _ ?_ ?_
    · rw [hRR]; nlinarith [mul_pos hε hd2]
    · rw [hRR, hq0]; nlinarith [mul_nonneg hε.le (sq_nonneg d)]
  have := claim_8_4_g_reaction (a := a) (d := d) (c := c) (pr := appNash a d c + ε)
    (p₂ := appR a d c (appNash a d c + ε)) hqnn b
  rwa [hmfc] at this

open Filter Topology in
/-- **Footnote 55** (Tirole, p. 332). The horizontal gap between firm 1's reaction curves for
demands `D₁` and `D₁ + q̊₁` is `q̊₁/2 = D₁(p̊₁, p*)/2`, which tends to `(p* − c)/2 > 0` as
`p̊₁ → p*`: the curves stay apart. -/
theorem footnote_8_55 {a d c : ℝ} (hd : d < 2) (hq : c < appNash a d c) :
    (∀ pr p₂, appR a d c p₂ + (a - pr + d * appNash a d c) / 2 - appR a d c p₂ =
      (a - pr + d * appNash a d c) / 2) ∧
      Tendsto (fun pr => (a - pr + d * appNash a d c) / 2) (𝓝 (appNash a d c))
        (𝓝 ((appNash a d c - c) / 2)) ∧ 0 < (appNash a d c - c) / 2 := by
  refine ⟨fun _ _ => by ring, ?_, by linarith⟩
  have h : Continuous (fun pr : ℝ => (a - pr + d * appNash a d c) / 2) := by fun_prop
  have := h.tendsto (appNash a d c)
  rwa [show (a - appNash a d c + d * appNash a d c) / 2 = (appNash a d c - c) / 2 by
    rw [app_nash_q hd]] at this

/-- **Claim** (Tirole, §8.4, Example 4, pp. 331–332). With price protection the previous Nash
equilibrium is no longer an equilibrium: in the linear duopoly (`0 < d < 2`, `p* > c`), firm 1's
unilateral deviation to `p̊₁ = p* + ε` with protection (`0 < ε ≤ q*/3`, `ε < q*d²/4`,
`q* = p* − c`), firm 2 keeping `p*` in period 1 and both playing the second-period equilibrium
`(p̊₁, R₂(p̊₁))` of `claim_8_4_h`, strictly raises firm 1's two-period profit above `2q*²`; the
first-order second-period gain `q*d²ε/2` outweighs the second-order losses. Firm 2 gains more
than firm 1 (as in the Stackelberg price game). -/
theorem claim_8_4_f_deviation {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 4) :
    2 * appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appNash a d c) +
          appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) ∧
      appProfit a d c (appNash a d c + ε) (appNash a d c) +
          appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) -
          2 * appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c) (appNash a d c + ε) +
          appProfit a d c (appR a d c (appNash a d c + ε)) (appNash a d c + ε) -
          2 * appProfit a d c (appNash a d c) (appNash a d c) := by
  obtain ⟨-, h1, h2, h3⟩ := app_period_payoffs (a := a) (c := c) hd ε
  rw [h1, h3, h2, app_leader_eq hd, (app_nash_isNash (a := a) (c := c) hd).2]
  set q := appNash a d c - c
  have hq0 : 0 < q := by linarith
  have hd2 : d ^ 2 < 4 := by nlinarith
  constructor
  · nlinarith [mul_pos hε hε, mul_pos hε (mul_pos hq0 (pow_pos hd0 2))]
  · nlinarith [mul_pos hε hε, mul_pos hε (mul_pos hq0 hd0), mul_pos (mul_pos hε hq0) hd0]

/-! ## Exercises 8.8 and 8.9 (p. 333; Answers p. 355) -/

/-- The foreign firm's profit under a quota `q̄` in the price game (Tirole, Exercise 8.8): it
sells `min(D_F(p_F, p_D), q̄)`. Consumers it cannot serve are assumed not to switch, so the
domestic firm's demand is `D_D(p_D, p_F)` (`appProfit`). -/
noncomputable def quotaProfit (a d c qbar p₁ p₂ : ℝ) : ℝ := (p₁ - c) * min (a - p₁ + d * p₂) qbar

/-- **Exercise 8.8** (Tirole, p. 333; Answer p. 355): "A foreign firm that competes in prices with
a domestic firm in the domestic market suffers from facing a quota" is **false**. In the linear
duopoly (`0 < d`, `d² < 2`, `p* > c`, `q* = p* − c`), a quota `q̄ = q* − ε` just below the
foreign firm's Nash output (`0 < ε < q*d²/2`) has the Nash equilibrium
`p_F = p* + ε/(1 − d²/2)`, `p_D = R(p_F)` (global best responses; the foreign firm prices so that
its demand equals the quota), in which the foreign firm's profit `(p_F − c)q̄` strictly exceeds
its no-quota profit `q*²`: the quota commits it to a high price (puppy dog). -/
theorem exercise_8_8 {a d c ε : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    appNash a d c - c - ε < appNash a d c - c ∧
      ShortRunPriceCompetition.IsNashPair (quotaProfit a d c (appNash a d c - c - ε))
        (appProfit a d c) (appNash a d c + ε / (1 - d ^ 2 / 2))
        (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) ∧
      quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) =
        (appNash a d c + ε / (1 - d ^ 2 / 2) - c) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) := by
  have hd : d < 2 := by nlinarith
  have hβ : 0 < 1 - d ^ 2 / 2 := by linarith
  set β := 1 - d ^ 2 / 2 with hβdef
  set p := appNash a d c with hp
  set q := p - c with hqd
  have hq0 : 0 < q := by linarith
  set t := ε / β with ht
  have htβ : t * β = ε := by rw [ht]; field_simp
  have ht0 : 0 < t := by positivity
  have hR := app_R_nash (a := a) (c := c) hd
  have hQ := app_nash_q (a := a) (c := c) hd
  set qbar := q - ε with hqbar
  have hqbar0 : 0 ≤ qbar := by nlinarith
  -- the foreign firm's demand at `p + t` equals the quota
  have hdem : a - (p + t) + d * appR a d c (p + t) = qbar := by
    have e : appR a d c (p + t) = p + d * t / 2 := by
      have := hR; simp only [appR] at this ⊢; linarith
    rw [e, hqbar, ← htβ, hβdef]
    linear_combination hQ
  have hval : quotaProfit a d c qbar (p + t) (appR a d c (p + t)) = (p + t - c) * qbar := by
    simp only [quotaProfit, hdem, min_self]
  have hnash : appProfit a d c p p = q ^ 2 := (app_nash_isNash (a := a) (c := c) hd).2
  refine ⟨by linarith, ⟨fun x => ?_, fun y => app_br a d c _ y⟩, hval, ?_⟩
  · rw [hval]
    rcases le_or_gt x (p + t) with h | h
    · have hmin : min (a - x + d * appR a d c (p + t)) qbar = qbar := min_eq_right (by linarith)
      simp only [quotaProfit, hmin]
      exact mul_le_mul_of_nonneg_right (by linarith) hqbar0
    · have hmin : min (a - x + d * appR a d c (p + t)) qbar ≤ a - x + d * appR a d c (p + t) :=
        min_le_left _ _
      simp only [quotaProfit]
      have hxc : 0 ≤ x - c := by linarith
      have h1 := mul_le_mul_of_nonneg_left hmin hxc
      have hA : a - x + d * appR a d c (p + t) = qbar - (x - (p + t)) := by linarith
      rw [hA] at h1
      have h2 : 0 ≤ (x - (p + t)) * (x + (p + t) - c - (p + t) - qbar) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
  · rw [hval, hnash]
    have key : β * ((p + t - c) * qbar - q ^ 2) = ε * (q * d ^ 2 / 2 - ε) := by
      rw [hqbar]
      linear_combination (-β * (q - ε)) * hqd + (q - ε) * htβ + (-ε * q) * hβdef
    have : 0 < ε * (q * d ^ 2 / 2 - ε) := mul_pos hε (by linarith)
    rw [← key] at this
    exact sub_pos.1 (pos_of_mul_pos_right this hβ.le)

/-- **Exercise 8.9** (Tirole, p. 333; Answer p. 355), the linear instance. In the linear duopoly
(`0 < d < 2`, so the equilibrium is unique and stable and profits are concave, `p* > c`), a
government floor `p̲₁ = p* + ε` on firm 1's price with `0 < ε < q*d²/2` (`q* = p* − c`) gives
the Nash equilibrium `(p* + ε, R₂(p* + ε))` of the game in which firm 1 is restricted to
`p₁ ≥ p̲₁` (global best responses; the floor binds since `R₁(R₂(p* + ε)) = p* + d²ε/4 < p* + ε`,
stability), and firm 1's profit is strictly higher than at the unregulated equilibrium: for
every small `ε > 0` its profit rises although its choice set has shrunk (puppy dog). -/
theorem exercise_8_9 {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    ShortRunPriceCompetition.IsNashPair
      (fun (x : {x : ℝ // appNash a d c + ε ≤ x}) y => appProfit a d c x.1 y)
      (fun y (x : {x : ℝ // appNash a d c + ε ≤ x}) => appProfit a d c y x.1)
      ⟨appNash a d c + ε, le_rfl⟩ (appR a d c (appNash a d c + ε)) ∧
      appR a d c (appR a d c (appNash a d c + ε)) < appNash a d c + ε ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hR := app_R_nash (a := a) (c := c) hd
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  set p := appNash a d c with hp
  have hRR : appR a d c (appR a d c (p + ε)) = p + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hbind : appR a d c (appR a d c (p + ε)) < p + ε := by rw [hRR]; nlinarith [mul_pos hε hd2]
  refine ⟨⟨fun x => ?_, fun y => app_br a d c _ y⟩, hbind, ?_⟩
  · set m := appR a d c (appR a d c (p + ε)) with hm
    have hf : ∀ y, appProfit a d c y (appR a d c (p + ε)) = (y - c) * (2 * m - c - y) := by
      intro y; simp only [appProfit, hm, appR]; ring
    change appProfit a d c x.1 _ ≤ appProfit a d c (p + ε) _
    rw [hf, hf]
    have := x.2
    have : 0 ≤ (x.1 - (p + ε)) * (x.1 + (p + ε) - 2 * m) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [app_leader_eq hd, (app_nash_isNash (a := a) (c := c) hd).2]
    set q := p - c
    have hq0 : 0 < q := by linarith
    nlinarith [mul_pos hε (show 0 < q * d ^ 2 / 2 - ε by linarith),
      mul_nonneg (mul_nonneg hε.le hε.le) (sq_nonneg d)]

/-- **Exercise 8.9** (Tirole, p. 355), the general statement behind "`Π¹(p₁* + ε, p₂*)` equals
`Π¹(p₁*, p₂*)` to the second order". Under the hypotheses of `app_leader_gain` (instance:
`app_leader_gain_instance`), for every small `ε > 0` firm 1 strictly prefers
`(p₁* + ε, R₂(p₁* + ε))` to the Nash point; if moreover the floor `p₁* + ε` binds (firm 1's best
price above the floor is the floor) and `R₂` is firm 2's best-reply function, this pair is the
Nash equilibrium of the game with the floor. -/
theorem exercise_8_9_general {P₁ P₂ : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P₁ z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P₁ x p₂ ≤ P₁ p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) (hbr₂ : ∀ p y, P₂ y p ≤ P₂ (R₂ p) p) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P₁ p₁ p₂ < P₁ (p₁ + ε) (R₂ (p₁ + ε)) ∧
      ((∀ x, p₁ + ε ≤ x → P₁ x (R₂ (p₁ + ε)) ≤ P₁ (p₁ + ε) (R₂ (p₁ + ε))) →
        ShortRunPriceCompetition.IsNashPair
          (fun (x : {x : ℝ // p₁ + ε ≤ x}) y => P₁ x.1 y) (fun y (x : {x : ℝ // p₁ + ε ≤ x}) =>
            P₂ y x.1) ⟨p₁ + ε, le_rfl⟩ (R₂ (p₁ + ε))) := by
  obtain ⟨-, -, ε₀, hε₀, hε⟩ := app_leader_gain hP hmax hR hr hpos
  exact ⟨ε₀, hε₀, fun ε h1 h2 => ⟨hε ε h1 h2, fun hfl =>
    ⟨fun x => hfl x.1 x.2, fun y => hbr₂ _ y⟩⟩⟩

/-- **Figure 8.23** (Tirole, p. 355), linear instance (`0 < d < 2`, `ε > 0`): under the floor
`p* + ε`, firm 2's price `p₂** = R₂(p* + ε) = p* + dε/2` rises above `p₂* = p*`, and firm 1's
unconstrained reaction to it, `p* + d²ε/4`, lies strictly between `p₁*` and the floor. -/
theorem figure_8_23 {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hε : 0 < ε) :
    appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 ∧
      appNash a d c < appR a d c (appNash a d c + ε) ∧
      appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 ∧
      appNash a d c < appR a d c (appR a d c (appNash a d c + ε)) ∧
      appR a d c (appR a d c (appNash a d c + ε)) < appNash a d c + ε := by
  have hR := app_R_nash (a := a) (c := c) hd
  have e1 : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  have e2 : appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  refine ⟨e1, by rw [e1]; nlinarith [mul_pos hd0 hε], e2,
    by rw [e2]; nlinarith [mul_pos (pow_pos hd0 2) hε],
    by rw [e2]; nlinarith [mul_pos hε hd2]⟩

/-! ## Example 1: voluntary limitation of capacity; footnote 47 (p. 328) -/

/-- The incumbent's profit in the Gelman–Salop game (Tirole, footnote 47, p. 328), linear demand
`D(p) = 1 − p`, zero cost: the entrant has chosen capacity `K₂` and price `p₂`; the incumbent
(no capacity constraint) undercuts (`p₁ < p₂`, serving the whole market) or serves the efficient
residual demand `max(D(p₁) − K₂, 0)` (ties go to the entrant). -/
noncomputable def gsInc (K p₂ p₁ : ℝ) : ℝ :=
  if p₁ < p₂ then p₁ * (1 - p₁) else p₁ * max (1 - p₁ - K) 0

/-- The entrant's profit: nothing if undercut, otherwise `p₂ min(K₂, D(p₂))`. -/
noncomputable def gsEnt (K p₂ p₁ : ℝ) : ℝ := if p₁ < p₂ then 0 else p₂ * min K (1 - p₂)

theorem gs_residual_le (K x : ℝ) : x * max (1 - x - K) 0 ≤ (1 - K) ^ 2 / 4 := by
  rcases le_total 0 (1 - x - K) with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x - (1 - K) / 2)]
  · rw [max_eq_right h, mul_zero]; positivity

/-- **Footnote 47** (Tirole, p. 328), Gelman and Salop's judo economics, linear demand, zero
cost, `0 ≤ K₂ ≤ 1`.
(i) Firm 2 never prices above the monopoly price `pᵐ = 1/2`: for `p₂ > 1/2`, `pᵐ` is a best
response of the incumbent and every best response undercuts `p₂`, leaving firm 2 nothing.
(ii) For `0 < p₂ ≤ 1/2` the incumbent has a best response that does not undercut iff the
no-undercutting constraint `max_{p₁}(p₁ − c)[D(p₁) − K₂] = (1 − K₂)²/4 ≥ (p₂ − c)D(p₂)` holds.
(iii) A small entrant earns a positive profit (`K₂ = 1/2`, `p₂ = 1/20`: profit `1/40`), while a
competitive capacity `K₂ = 1` leaves no price `p₂ ∈ (0, 1/2]` immune to undercutting. -/
theorem footnote_8_47 {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    (∀ p₂, 1 / 2 < p₂ → (∀ x, gsInc K p₂ x ≤ gsInc K p₂ (1 / 2)) ∧
      ∀ p₁, (∀ x, gsInc K p₂ x ≤ gsInc K p₂ p₁) → p₁ < p₂ ∧ gsEnt K p₂ p₁ = 0) ∧
    (∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 →
      ((∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc K p₂ x ≤ gsInc K p₂ p₁) ↔ p₂ * (1 - p₂) ≤ (1 - K) ^ 2 / 4)) ∧
    ((∀ x, gsInc (1 / 2) (1 / 20) x ≤ gsInc (1 / 2) (1 / 20) (1 / 4)) ∧
      gsEnt (1 / 2) (1 / 20) (1 / 4) = 1 / 40) ∧
    ∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 → ¬ ∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc 1 p₂ x ≤ gsInc 1 p₂ p₁ := by
  -- the incumbent's profit never exceeds the monopoly profit `1/4`
  have hmono : ∀ K' p₂ x, 0 ≤ K' → gsInc K' p₂ x ≤ 1 / 4 := by
    intro K' p₂ x hK'
    simp only [gsInc]
    split_ifs
    · nlinarith [sq_nonneg (x - 1 / 2)]
    · rcases le_total 0 (1 - x - K') with h | h
      · rw [max_eq_left h]
        rcases le_total 0 x with hx | hx
        · nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg hx hK']
        · nlinarith [mul_nonneg (neg_nonneg.2 hx) h]
      · rw [max_eq_right h]; norm_num
  -- the constraint characterisation, for general capacity `K' ∈ [0, 1]`
  have hchar : ∀ K', 0 ≤ K' → K' ≤ 1 → ∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 →
      ((∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc K' p₂ x ≤ gsInc K' p₂ p₁) ↔
        p₂ * (1 - p₂) ≤ (1 - K') ^ 2 / 4) := by
    intro K' hK0' hK1' p₂ hp0 hp1
    constructor
    · rintro ⟨p₁, hp₁, hbest⟩
      have hB : gsInc K' p₂ p₁ ≤ (1 - K') ^ 2 / 4 := by
        simp only [gsInc, not_lt.2 hp₁, ↓reduceIte]; exact gs_residual_le _ _
      by_contra hcon
      push Not at hcon
      set g := p₂ * (1 - p₂) - (1 - K') ^ 2 / 4 with hg
      have hg0 : 0 < g := by linarith
      set δ := min p₂ g / 2 with hδ
      have hδ0 : 0 < δ := by have := lt_min hp0 hg0; positivity
      have hδ1 : δ ≤ p₂ / 2 := by have := min_le_left p₂ g; linarith
      have hδ2 : δ ≤ g / 2 := by have := min_le_right p₂ g; linarith
      have h1 := hbest (p₂ - δ)
      have he : gsInc K' p₂ (p₂ - δ) = (p₂ - δ) * (1 - (p₂ - δ)) := by
        simp only [gsInc, show p₂ - δ < p₂ by linarith, ↓reduceIte]
      rw [he] at h1
      nlinarith [mul_nonneg hδ0.le (show 0 ≤ 2 * p₂ by linarith),
        mul_le_mul_of_nonneg_left hδ1 hδ0.le]
    · intro h
      have hge : p₂ ≤ (1 - K') / 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine ⟨(1 - K') / 2, hge, fun x => ?_⟩
      have hval : gsInc K' p₂ ((1 - K') / 2) = (1 - K') ^ 2 / 4 := by
        simp only [gsInc, not_lt.2 hge, ↓reduceIte]
        rw [max_eq_left (by linarith)]; ring
      rw [hval]
      simp only [gsInc]
      split_ifs with hx
      · nlinarith
      · exact gs_residual_le _ _
  refine ⟨fun p₂ hp₂ => ?_, hchar K hK0 hK1, ⟨fun x => ?_, ?_⟩, fun p₂ hp0 hp1 h => ?_⟩
  · have hval : gsInc K p₂ (1 / 2) = 1 / 4 := by
      simp only [gsInc, show (1 : ℝ) / 2 < p₂ from hp₂, ↓reduceIte]; norm_num
    refine ⟨fun x => hval ▸ hmono K p₂ x hK0, fun p₁ hbest => ?_⟩
    have hlt : p₁ < p₂ := by
      by_contra hcon
      push Not at hcon
      have h1 := hbest (1 / 2)
      rw [hval] at h1
      simp only [gsInc, not_lt.2 hcon, ↓reduceIte] at h1
      rcases le_total 0 (1 - p₁ - K) with h | h
      · rw [max_eq_left h] at h1; nlinarith [sq_nonneg (p₁ - 1 / 2)]
      · rw [max_eq_right h] at h1; norm_num at h1
    exact ⟨hlt, by simp only [gsEnt, hlt, ↓reduceIte]⟩
  · have hc := (hchar (1 / 2) (by norm_num) (by norm_num) (1 / 20) (by norm_num) (by norm_num)).2
      (by norm_num)
    obtain ⟨p₁, -, hbest⟩ := hc
    have hval : gsInc (1 / 2) (1 / 20) (1 / 4) = 1 / 16 := by
      simp only [gsInc]; norm_num
    rw [hval]
    have := hbest x
    have hle : gsInc (1 / 2) (1 / 20) p₁ ≤ 1 / 16 := by
      simp only [gsInc]
      split_ifs with hp
      · nlinarith
      · have := gs_residual_le (1 / 2) p₁; norm_num at this ⊢; linarith
    linarith
  · simp only [gsEnt]; norm_num
  · have := (hchar 1 (by norm_num) le_rfl p₂ hp0 hp1).1 h
    nlinarith

/-! ## Example 2: the principle of differentiation (p. 329) -/

/-- **Claim** (Tirole, §8.4, Example 2, p. 329), via Ch 7's location game (quadratic transport
costs, firm 1 at `a`, firm 2 at `1 − b`, `a, b ≥ 0`, `a + b < 1`, `a ≤ 1/2`). Holding prices
(in particular the rival's price) fixed at the stage-2 equilibrium, moving toward the centre
raises firm 1's profit (direct effect `(p₁ᶜ − c)∂D₁/∂a > 0`), yet its equilibrium profit falls
(`dΠ¹/da < 0`, the strategic effect dominates), and the unique location equilibrium is maximal
differentiation `a = b = 0`: firms locate farther from the centre than they would if the rival's
price were fixed (puppy dog). -/
theorem claim_8_4_b {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b))
      ((TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) a ∧
      0 < (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locProfit₁ t c x b)
        (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 ∧
      (TIO.ProductDifferentiation.IsLocationEqm t c a b ↔ a = 0 ∧ b = 0) := by
  obtain ⟨hm, -, -, -, hP, hneg⟩ := TIO.ProductDifferentiation.claim_7_1_h_deriv (c := c) ht ha hb
    hab
  obtain ⟨hD, hDe⟩ := TIO.ProductDifferentiation.eq_7_10 (c := c) ht hab
  have hpos := (TIO.ProductDifferentiation.claim_7_1_i hab).1 ha2
  refine ⟨?_, mul_pos hm hpos, hP, hneg, TIO.ProductDifferentiation.claim_7_1_h ht ha hb hab⟩
  have := (hD (TIO.ProductDifferentiation.locPrice₁ t c a b)
    (TIO.ProductDifferentiation.locPrice₂ t c a b)).const_mul
    (TIO.ProductDifferentiation.locPrice₁ t c a b - c)
  rwa [hDe] at this

/-- **Footnote 48** (Tirole, p. 329), in Ch 7's location game (`a, b ≥ 0`, `a + b < 1`,
`a ≤ 1/2`), with `K₁ = a`. The direct effect on the rival, `∂Π²/∂a = −(p₂ᶜ − c)∂D₁/∂a` at fixed
prices, is negative; the strategic effect `(∂Π²/∂p₁)(∂p₁ᶜ/∂a)` is also negative
(`∂Π²/∂p₁ = (p₂ᶜ − c)/2t(1 − a − b) > 0`, `∂p₁ᶜ/∂a = −2t(1 + a)/3 < 0`), so "toughness" and the
strategic effect can be identified. -/
theorem footnote_8_48 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        (1 - TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b)))
      (-((TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))))) a ∧
      -((TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) < 0 ∧
      HasDerivAt (fun p => (TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        (1 - TIO.ProductDifferentiation.xq t a b p (TIO.ProductDifferentiation.locPrice₂ t c a b)))
        ((TIO.ProductDifferentiation.locPrice₂ t c a b - c) * (1 / (2 * t * (1 - a - b))))
        (TIO.ProductDifferentiation.locPrice₁ t c a b) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a ∧
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c) * (1 / (2 * t * (1 - a - b))) *
        (-2 * t * (1 + a) / 3) < 0 := by
  have hL : 0 < 1 - a - b := by linarith
  have hm2 : 0 < TIO.ProductDifferentiation.locPrice₂ t c a b - c := by
    unfold TIO.ProductDifferentiation.locPrice₂
    have : 0 < 1 + (b - a) / 3 := by linarith
    have := mul_pos (mul_pos ht hL) this
    linarith
  obtain ⟨hD, hDe⟩ := TIO.ProductDifferentiation.eq_7_10 (c := c) ht hab
  have hpos := (TIO.ProductDifferentiation.claim_7_1_i hab).1 ha2
  refine ⟨?_, by nlinarith [mul_pos hm2 hpos], ?_,
    TIO.ProductDifferentiation.loc_hasDerivAt_price₁ t c a b, ?_⟩
  · have := ((hD (TIO.ProductDifferentiation.locPrice₁ t c a b)
      (TIO.ProductDifferentiation.locPrice₂ t c a b)).const_sub 1).const_mul
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c)
    rw [hDe] at this
    convert this using 1; ring
  · have := ((TIO.ProductDifferentiation.loc_hasDerivAt_xq_p₁ (t := t) (a := a) (b := b)
      (p₁ := TIO.ProductDifferentiation.locPrice₁ t c a b)
      (p₂ := TIO.ProductDifferentiation.locPrice₂ t c a b)).const_sub 1).const_mul
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c)
    convert this using 1; ring
  · have h1 : 0 < 1 / (2 * t * (1 - a - b)) := by positivity
    have h2 : -2 * t * (1 + a) / 3 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos hm2 h1) h2

/-! ## Example 3: learning by doing (pp. 329–330) -/

/-- **Claim** (Tirole, §8.4, Example 3, p. 329), quantity competition. Specific learning:
firm 1's second-period marginal cost is `c − λx` after first-period output `x` (`λ > 0`), so
the second period is §8.3's Spence–Dixit quantity game with `K = λx`. A higher first-period
output lowers the rival's second-period output (`dq₂*/dx = −λ/3 < 0`) and raises firm 1's;
firm 1's accommodation strategic effect `(∂Π¹/∂q₂)(dq₂*/dx) = λq₁*/3` is positive; so the top
dog strategy is optimal under accommodation and deterrence. -/
theorem lbd_quantity {a c lam x : ℝ} (hlam : 0 < lam) (h₁ : 0 < tsdq₁ a c (lam * x)) :
    HasDerivAt (fun y => tsdq₂ a c (lam * y)) (-lam / 3) x ∧ -lam / 3 < 0 ∧
      HasDerivAt (fun y => tsdq₁ a c (lam * y)) (2 * lam / 3) x ∧
      0 < -tsdq₁ a c (lam * x) * (-lam / 3) ∧
      taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog := by
  have hd2 : HasDerivAt (fun y => tsdq₂ a c (lam * y)) (-lam / 3) x := by
    have := (((hasDerivAt_id x).const_mul lam).const_sub (a - c)).div_const 3
    convert this using 1
    · funext y; simp [tsdq₂]
    · simp
  have hd1 : HasDerivAt (fun y => tsdq₁ a c (lam * y)) (2 * lam / 3) x := by
    have := ((((hasDerivAt_id x).const_mul lam).const_mul 2).const_add (a - c)).div_const 3
    convert this using 1
    · funext y; simp [tsdq₁]
    · simp
  exact ⟨hd2, by linarith, hd1, by nlinarith, by decide, by decide⟩

/-- **Claim** (Tirole, §8.4, Example 3, pp. 329–330), price competition with firm 1 alone at
date 1. First-period price `p⁰` gives output `A − p⁰` and second-period cost reduction
`K = λ(A − p⁰)` in §8.3's Spence–Dixit price game (`0 < d < 2`). A higher first-period price
strictly raises the rival's second-period price (`dp₂*/dp⁰ = λd/(4 − d²) > 0`): for
accommodation the puppy dog (high first-period price) is called for, for deterrence the top
dog (`exercise_8_7_instance`: lower cost lowers the entrant's profit). -/
theorem lbd_price {a d c A lam : ℝ} (hd0 : 0 < d) (hd : d < 2) (hlam : 0 < lam) :
    StrictMono (fun p0 => tsdp₂ a d c (lam * (A - p0))) ∧
      StrictMono (fun p0 => tsdp₁ a d c (lam * (A - p0))) ∧
      taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog := by
  have h4 : 0 < 4 - d ^ 2 := by nlinarith
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, by decide, by decide⟩
  · simp only [tsdp₂]
    rw [div_lt_div_iff_of_pos_right h4]
    nlinarith [mul_pos (mul_pos hd0 hlam) (sub_pos.2 hxy)]
  · simp only [tsdp₁]
    rw [div_lt_div_iff_of_pos_right h4]
    nlinarith [mul_pos hlam (sub_pos.2 hxy)]

/-! ## Example 5: multimarket oligopoly (pp. 332–333) -/

/-- Firm 1's profit in the multimarket example (Tirole, §8.4, Example 5, p. 333), a concrete
model: market 1 has inverse demand `1 − q₁ − q₂` (Cournot with firm 2), market 2 (firm 1's
monopoly) has inverse demand `K − x` (`K` the demand parameter), and firm 1's cost `(q₁ + x)²/2`
depends on its total output (decreasing returns to scale). -/
noncomputable def mmProfit₁ (K q₁ x q₂ : ℝ) : ℝ :=
  q₁ * (1 - q₁ - q₂) + x * (K - x) - (q₁ + x) ^ 2 / 2

/-- Firm 2's profit in market 1 (zero cost), own output first. -/
def mmProfit₂ (q₂ q₁ : ℝ) : ℝ := q₂ * (1 - q₁ - q₂)

/-- Equilibrium market-1 output of firm 1, `(3 − 2K)/13`. -/
noncomputable def mmq₁ (K : ℝ) : ℝ := (3 - 2 * K) / 13

/-- Equilibrium market-2 output of firm 1, `(5K − 1)/13`. -/
noncomputable def mmx (K : ℝ) : ℝ := (5 * K - 1) / 13

/-- Equilibrium output of firm 2, `(5 + K)/13`. -/
noncomputable def mmq₂ (K : ℝ) : ℝ := (5 + K) / 13

/-- **Claim** (Tirole, §8.4, Example 5, p. 333; Bulow, Geanakoplos and Klemperer 1985b), the
concrete instance. For every `K`, `((q₁*, x*), q₂*)` is a Nash equilibrium (global best
responses, firm 1 choosing both outputs); outputs are nonnegative for `1/5 ≤ K ≤ 3/2`. A higher
market-2 demand `K` raises firm 1's total output (its marginal cost), lowers its market-1 output
and raises firm 2's (a strategic disadvantage), and firm 1's equilibrium profit
`(24 − 32K + 67K²)/338` strictly *decreases* in `K` on `[1/5, 16/67]`: higher profitability in
market 2 reduces firm 1's total profit. -/
theorem claim_8_4_i :
    (∀ K, ShortRunPriceCompetition.IsNashPair (fun (s : ℝ × ℝ) q₂ => mmProfit₁ K s.1 s.2 q₂)
      (fun q₂ (s : ℝ × ℝ) => mmProfit₂ q₂ s.1) (mmq₁ K, mmx K) (mmq₂ K)) ∧
    (∀ K, 1 / 5 ≤ K → K ≤ 3 / 2 → 0 ≤ mmq₁ K ∧ 0 ≤ mmx K ∧ 0 < mmq₂ K) ∧
    StrictMono (fun K => mmq₁ K + mmx K) ∧ StrictAnti mmq₁ ∧ StrictMono mmq₂ ∧
    (∀ K, mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K) = (24 - 32 * K + 67 * K ^ 2) / 338) ∧
    StrictAntiOn (fun K => mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K)) (Set.Icc (1 / 5) (16 / 67)) := by
  have hval : ∀ K, mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K) = (24 - 32 * K + 67 * K ^ 2) / 338 := by
    intro K; simp only [mmProfit₁, mmq₁, mmx, mmq₂]; ring
  refine ⟨fun K => ⟨fun s => ?_, fun y => ?_⟩, fun K h1 h2 => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_, hval, fun x hx y hy h => ?_⟩
  · simp only [mmProfit₁, mmq₁, mmx, mmq₂]
    nlinarith [sq_nonneg (s.1 - (3 - 2 * K) / 13), sq_nonneg (s.2 - (5 * K - 1) / 13),
      sq_nonneg (s.1 - (3 - 2 * K) / 13 + (s.2 - (5 * K - 1) / 13))]
  · simp only [mmProfit₂, mmq₁, mmq₂]
    nlinarith [sq_nonneg (y - (5 + K) / 13)]
  · simp only [mmq₁, mmx, mmq₂]
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [mmq₁, mmx]; linarith
  · simp only [mmq₁]; linarith
  · simp only [mmq₂]; linarith
  · simp only [hval]
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have : 0 < (y - x) * (32 - 67 * (x + y)) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- **Claim** (Tirole, §8.4, Example 5, p. 333), the unambiguous case ("either with quantity
competition and economies of scale or with price competition and decreasing returns"): when
the direct effect `∂Π¹/∂K ≥ 0` and the strategic effect `(∂Π¹/∂x₂)(dx₂*/dK) > 0`, the envelope
decomposition (`claim_8_3_f`) gives `dΠ¹/dK > 0`. Instance: §8.3's quantity game with `g = 0`
(`claim_8_4_i_general_instance`). -/
theorem claim_8_4_i_general {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K hK h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ hK h₁ h₂ K (x₁ K) (x₂ K))
    (hd₁ : HasDerivAt x₁ d₁ K) (hd₂ : HasDerivAt x₂ d₂ K) (hdir : 0 ≤ hK) (hstr : 0 < h₂ * d₂) :
    HasDerivAt (taxIncumbent P₁ x₁ x₂) (hK + h₂ * d₂) K ∧ 0 < hK + h₂ * d₂ :=
  ⟨(claim_8_3_f hN hF hd₁ hd₂).2, by linarith⟩

/-- The hypotheses of `claim_8_4_i_general` hold in §8.3's quantity game with `g = 0` where both
firms are active. -/
theorem claim_8_4_i_general_instance {a c f K : ℝ} (h₁ : 0 < tsdq₁ a c K) :
    HasDerivAt (taxIncumbent (tsdQ₁ a c 0) (tsdq₁ a c) (tsdq₂ a c))
      (tsdq₁ a c K - 0 * K + -tsdq₁ a c K * (-1 / 3)) K ∧
      0 < tsdq₁ a c K - 0 * K + -tsdq₁ a c K * (-1 / 3) :=
  claim_8_4_i_general (tsd_quantity_nash a c 0 f).1.1 (tsd_quantity_partials₁ a c 0 K _ _)
    (tsdq₁_hasDerivAt a c K) (tsdq₂_hasDerivAt a c K) (by linarith) (by nlinarith)

/-! ## Example 6: quotas and tariffs (p. 333) -/

/-- **Claim** (Tirole, §8.4, Example 6, p. 333). An export subsidy `s` to the domestic firm
competing in quantities in the foreign market (§8.3's quantity game with `K = s`, `g = 0`:
marginal cost net of subsidy `c − s`, inverse demand `a − Q`) makes it a top dog to its
advantage: for `a > c` and `0 ≤ s < s'`, the foreign firm's output falls, the domestic firm's
rises, and the domestic firm's equilibrium profit (subsidy included) `q₁*(s)²` strictly rises. -/
theorem claim_8_4_j {a c s s' : ℝ} (hac : c < a) (hs : 0 ≤ s) (hss : s < s') :
    tsdq₂ a c s' < tsdq₂ a c s ∧ tsdq₁ a c s < tsdq₁ a c s' ∧
      (∀ k, tsdQ₁ a c 0 k (tsdq₁ a c k) (tsdq₂ a c k) = tsdq₁ a c k ^ 2) ∧
      tsdQ₁ a c 0 s (tsdq₁ a c s) (tsdq₂ a c s) < tsdQ₁ a c 0 s' (tsdq₁ a c s') (tsdq₂ a c s') ∧
      taxTable true true false = taxTopDog := by
  have hv : ∀ k, tsdQ₁ a c 0 k (tsdq₁ a c k) (tsdq₂ a c k) = tsdq₁ a c k ^ 2 := by
    intro k; simp only [tsdQ₁, tsdq₁, tsdq₂]; ring
  refine ⟨by simp only [tsdq₂]; linarith, by simp only [tsdq₁]; linarith, hv, ?_, by decide⟩
  rw [hv, hv]
  have h0 : 0 < tsdq₁ a c s := by simp only [tsdq₁]; linarith
  have h1 : tsdq₁ a c s < tsdq₁ a c s' := by simp only [tsdq₁]; linarith
  nlinarith

end TIO.EntryAccommodationExit
