/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.Applications
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tying and compatibility

Tirole, §8.4, Example 8 (tying, Whinston 1987, pp. 333–335) and Example 9 (systems and product
compatibility, Matutes and Regibeau 1986, pp. 335–336).

* Tying: firm 1's bundle and separate-sale profits (`tieBundle`, `tieSeparate`); no gain from
  tying for given `p₂` (`claim_8_4_k`, with the printed inequality needing `v ≥ c`:
  `claim_8_4_k_counterexample`); the fictitious price and the cost-reduction analogy, and the
  westward shift of firm 1's reaction curve (`claim_8_4_l`, `claim_8_4_l_monotone`,
  `claim_8_4_l_instance`); the bundle-then-price game in §8.3's linear price game: bundling hurts
  both firms under accommodation and no bundling is subgame perfect (`claim_8_4_m`,
  `claim_8_4_m_instance`), while bundling deters entry for a range of entry costs
  (`claim_8_4_m_deter`).
* Compatibility on the unit square: generalised prices (`mrSysPrice`, `figure_8_13`),
  separability and the demand regions (`figure_8_14`), compatibility lowers every consumer's best
  generalised price at given prices, strictly in the north-west and south-east (`claim_8_4_n`),
  and a cut in `p₁ˣ` raises firm 2's revenue from `X₁Y₂` buyers under compatibility but never
  under incompatibility (`claim_8_4_n_spillover`). The unit-demand instance: the incompatible
  game (aggregate demand `mrF`, the Lebesgue measure of firm 1's region, `mrF_volume`,
  `mr_incompat_demand_volume`) has the equilibrium `2c + t` with profit `t/2`, the compatible
  game is two of Ch 7's Hotelling lines with equilibrium component prices `c + t` and profit
  `t` (`claim_8_4_n_unitDemand`): firms have a common interest in compatibility; footnote 66's
  welfare comparisons (`footnote_8_66`).

Departures (see the corrections file): `claim_8_4_k`'s displayed inequality needs `v ≥ c`;
Example 9's incompatible demand `mrF` is derived from product Lebesgue measure on the unit
square (`mrF_volume`, `mr_incompat_demand_volume`); the compatible demand is Ch 7's
measure-theoretic Hotelling demand per component, with the reduction of the square to its
marginals stated (`mr_component_cost`), not derived from product measure.
-/

namespace TIO.EntryAccommodationExit

/-! ## Example 8: tying (pp. 333–335) -/

/-- Firm 1's profit from the bundle sold at `P` (Tirole, §8.4, Example 8, p. 334): consumers
value good `A` at `v` (unit mass), so the fictitious price of good `B` is `P − v` and firm 1
sells `D₁(P − v, p₂) ≤ 1` bundles at unit cost `c + c₁`. -/
def tieBundle (D₁ : ℝ → ℝ → ℝ) (c c₁ v P p₂ : ℝ) : ℝ := (P - c₁ - c) * D₁ (P - v) p₂

/-- Firm 1's profit from separate sales at prices `p_A`, `p_B`: all consumers buy `A` iff
`p_A ≤ v`, and `D₁(p_B, p₂)` buy `B`. -/
noncomputable def tieSeparate (D₁ : ℝ → ℝ → ℝ) (c c₁ v pA pB p₂ : ℝ) : ℝ :=
  (if pA ≤ v then pA - c else 0) + (pB - c₁) * D₁ pB p₂

/-- **Claim** (Tirole, §8.4, Example 8, p. 334). For given `p₂`, firm 1 does not gain from tying.
(i) The printed inequality: for `v ≥ c` and `D₁ ≤ 1`, selling separately at `v` and `P − v`
yields `(v − c) + [(P − v) − c₁]D₁ ≥ (P − c − c₁)D₁`, with difference `(v − c)(1 − D₁)`;
strictly when `v > c` and `D₁ < 1`. (ii) Without `v ≥ c`: for every bundle price some separate
prices do at least as well (if `v < c`, firm 1 does not sell `A`); `0 ≤ D₁ ≤ 1` throughout. -/
theorem claim_8_4_k {D₁ : ℝ → ℝ → ℝ} {c c₁ v P p₂ : ℝ} (hD0 : 0 ≤ D₁ (P - v) p₂)
    (hD : D₁ (P - v) p₂ ≤ 1) :
    (c ≤ v → tieSeparate D₁ c c₁ v v (P - v) p₂ - tieBundle D₁ c c₁ v P p₂ =
        (v - c) * (1 - D₁ (P - v) p₂) ∧
      tieBundle D₁ c c₁ v P p₂ ≤ tieSeparate D₁ c c₁ v v (P - v) p₂) ∧
    (c < v → D₁ (P - v) p₂ < 1 →
      tieBundle D₁ c c₁ v P p₂ < tieSeparate D₁ c c₁ v v (P - v) p₂) ∧
    ∃ pA pB, tieBundle D₁ c c₁ v P p₂ ≤ tieSeparate D₁ c c₁ v pA pB p₂ := by
  have hd : tieSeparate D₁ c c₁ v v (P - v) p₂ - tieBundle D₁ c c₁ v P p₂ =
      (v - c) * (1 - D₁ (P - v) p₂) := by
    simp only [tieSeparate, tieBundle, le_rfl, ↓reduceIte]; ring
  refine ⟨fun hv => ⟨hd, by nlinarith⟩, fun hv hD' => by nlinarith, ?_⟩
  rcases le_or_gt c v with hv | hv
  · exact ⟨v, P - v, by nlinarith⟩
  · refine ⟨v + 1, P - v, ?_⟩
    simp only [tieSeparate, tieBundle, show ¬ v + 1 ≤ v by linarith, ↓reduceIte, zero_add]
    nlinarith

/-- **Claim 8.4(k), correction** (Tirole, p. 334). The displayed inequality fails without
`v ≥ c`: with `c = 1`, `v = 0`, `c₁ = 0`, `D₁ ≡ 1/2`, `P = 1`, selling separately at `v` and
`P − v` earns `−1/2` while the bundle earns `0`. -/
theorem claim_8_4_k_counterexample (p₂ : ℝ) :
    tieSeparate (fun _ _ => 1 / 2) 1 0 0 0 1 p₂ < tieBundle (fun _ _ => 1 / 2) 1 0 0 1 p₂ := by
  simp only [tieSeparate, tieBundle, le_rfl, ↓reduceIte]; norm_num

/-- **Claim** (Tirole, §8.4, Example 8, p. 334). Under bundling, with fictitious price
`p̃₁ = P₁ − v`, firm 1's profit is `{p̃₁ − [c₁ − (v − c)]}D₁(p̃₁, p₂)`: bundling acts as a
reduction of firm 1's marginal cost in market `B` by `v − c`; equivalently it is a fixed
investment `v − c` (the revenue forgone in market `A`) in a technology with marginal cost
`c₁ − (v − c)`, which cannot pay absent strategic effects when `D₁ < 1`. -/
theorem claim_8_4_l {D₁ : ℝ → ℝ → ℝ} {c c₁ v P p₂ : ℝ} :
    tieBundle D₁ c c₁ v P p₂ = ((P - v) - (c₁ - (v - c))) * D₁ (P - v) p₂ ∧
      tieBundle D₁ c c₁ v P p₂ =
        ((v - c) + ((P - v) - (c₁ - (v - c))) * D₁ (P - v) p₂) - (v - c) ∧
      (v - c) * D₁ (P - v) p₂ - (v - c) = -((v - c) * (1 - D₁ (P - v) p₂)) := by
  refine ⟨?_, ?_, by ring⟩ <;> (simp only [tieBundle]; ring)

/-- **Claim** (Tirole, §8.4, Example 8, p. 334; Ch 1: the monopoly price increases with
marginal cost), monotone comparative statics. If demand `D` is strictly decreasing, `p`
maximises `(x − m)D(x)` and `p'` maximises `(x − m')D(x)` with `m' < m`, then `p' ≤ p`: the
lower (fictitious) marginal cost under bundling never raises firm 1's reaction. -/
theorem claim_8_4_l_monotone {D : ℝ → ℝ} (hD : StrictAnti D) {m m' p p' : ℝ} (hm : m' < m)
    (hp : ∀ x, (x - m) * D x ≤ (p - m) * D p) (hp' : ∀ x, (x - m') * D x ≤ (p' - m') * D p') :
    p' ≤ p := by
  by_contra h
  push Not at h
  have h1 := hp p'
  have h2 := hp' p
  have h3 := hD h
  nlinarith

/-- **Claim** (Tirole, §8.4, Example 8, p. 334), the linear instance `D₁ = α − p₁ + d p₂`:
without bundling firm 1's reaction is `p₁ = (α + d p₂ + c₁)/2`; under bundling the optimal bundle
price is `P₁* = p̃₁ + v` with `p̃₁ = (α + d p₂ + c₁ − (v − c))/2` (global optima). For every `p₂`,
`p̃₁ < p₁` iff `v > c`: bundling shifts firm 1's reaction curve westward in market `B`. -/
theorem claim_8_4_l_instance {α d c c₁ v p₂ : ℝ} :
    (∀ x, (x - c₁) * (α - x + d * p₂) ≤
      ((α + d * p₂ + c₁) / 2 - c₁) * (α - (α + d * p₂ + c₁) / 2 + d * p₂)) ∧
    (∀ P, tieBundle (fun x y => α - x + d * y) c c₁ v P p₂ ≤
      tieBundle (fun x y => α - x + d * y) c c₁ v ((α + d * p₂ + c₁ - (v - c)) / 2 + v) p₂) ∧
    ((α + d * p₂ + c₁ - (v - c)) / 2 < (α + d * p₂ + c₁) / 2 ↔ c < v) := by
  refine ⟨fun x => ?_, fun P => ?_, by constructor <;> intro h <;> linarith⟩
  · have := tax_linear_br (A := α + d * p₂) (c₀ := c₁) (p := (α + d * p₂ + c₁) / 2) (by ring) x
    convert this using 1 <;> ring
  have := tax_linear_br (A := α + d * p₂) (c₀ := c₁ - (v - c))
    (p := (α + d * p₂ + c₁ - (v - c)) / 2) (by ring) (P - v)
  simp only [tieBundle]
  convert this using 1 <;> ring_nf

/-- Firm 1's equilibrium profit in the market-`B` price game with marginal cost `c₁ − K`
(§8.3's `tsdP₁` with `g = 0`) is the square of its equilibrium demand. -/
theorem tie_eqm_val {α d c₁ : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    tsdP₁ α d c₁ 0 K (tsdp₁ α d c₁ K) (tsdp₂ α d c₁ K) = (tsdp₁ α d c₁ K - c₁ + K) ^ 2 ∧
      tsdP₂ α d c₁ 0 K (tsdp₁ α d c₁ K) (tsdp₂ α d c₁ K) = (tsdp₂ α d c₁ K - c₁) ^ 2 := by
  obtain ⟨h1, h2⟩ := tsdp_foc (a := α) (c := c₁) hd K
  constructor
  · simp only [tsdP₁]
    rw [show α - tsdp₁ α d c₁ K + d * tsdp₂ α d c₁ K = tsdp₁ α d c₁ K - c₁ + K by linarith]
    ring
  · simp only [tsdP₂]
    rw [show α - tsdp₂ α d c₁ K + d * tsdp₁ α d c₁ K = tsdp₂ α d c₁ K - c₁ by linarith]
    ring

/-- Firm 1's payoff in the bundle-then-price game (Tirole, §8.4, Example 8, pp. 334–335): with
bundling (`true`) its profit is `tsdP₁` at marginal cost `c₁ − K`, `K = v − c` (fictitious price
`p̃₁`); without bundling it earns `K = v − c` in market `A` plus `tsdP₁` at marginal cost `c₁`.
Firm 2 (cost `c₁`) has no first-stage move (`Unit`). -/
noncomputable def tieU₁ (α d c₁ K : ℝ) (h : Bool × Unit) (p₁ p₂ : ℝ) : ℝ :=
  if h.1 then tsdP₁ α d c₁ 0 K p₁ p₂ else K + tsdP₁ α d c₁ 0 0 p₁ p₂

/-- Firm 2's payoff in the bundle-then-price game (own price first). -/
def tieU₂ (α d c₁ K : ℝ) (h : Bool × Unit) (p₂ p₁ : ℝ) : ℝ :=
  tsdP₂ α d c₁ 0 (if h.1 then K else 0) p₁ p₂

/-- The second-stage price strategies: the Bertrand prices given the bundling decision. -/
noncomputable def tieS₁ (α d c₁ K : ℝ) (h : Bool × Unit) : ℝ :=
  tsdp₁ α d c₁ (if h.1 then K else 0)

noncomputable def tieS₂ (α d c₁ K : ℝ) (h : Bool × Unit) : ℝ :=
  tsdp₂ α d c₁ (if h.1 then K else 0)

/-- **Claim** (Tirole, §8.4, Example 8, pp. 334–335), the bundle-then-price game under
accommodation, in §8.3's linear price game for market `B` (`0 < d < 2`, `K = v − c > 0`,
equilibrium demands of firm 1 in `[0, 1]` as unit demands require, firm 2 active). Bundling
hurts firm 1 (`q₁(K)² < K + q₁(0)²`) and firm 2 (lower price, `(p₂(K) − c₁)² < (p₂(0) − c₁)²`),
and "no bundling, then Bertrand prices" is a subgame-perfect equilibrium (Ch 5's
`IsTwoStageSPE`): the puppy dog (no bundling) is optimal under accommodation. -/
theorem claim_8_4_m {α d c₁ K : ℝ} (hd0 : 0 < d) (hd : d < 2) (hK : 0 < K)
    (h0 : 0 ≤ tsdp₁ α d c₁ 0 - c₁) (h01 : tsdp₁ α d c₁ 0 - c₁ ≤ 1)
    (hK0 : 0 ≤ tsdp₁ α d c₁ K - c₁ + K) (hK1 : tsdp₁ α d c₁ K - c₁ + K ≤ 1)
    (h2 : c₁ < tsdp₂ α d c₁ K) :
    (tsdp₁ α d c₁ K - c₁ + K) ^ 2 < K + (tsdp₁ α d c₁ 0 - c₁) ^ 2 ∧
      (tsdp₂ α d c₁ K - c₁) ^ 2 < (tsdp₂ α d c₁ 0 - c₁) ^ 2 ∧
      ShortRunPriceCompetition.IsTwoStageSPE (tieU₁ α d c₁ K) (tieU₂ α d c₁ K) false ()
        (tieS₁ α d c₁ K) (tieS₂ α d c₁ K) := by
  have hd2 : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  have h4' : 4 - d ^ 2 ≠ 0 := h4.ne'
  -- firm 1's equilibrium demand rises by `Kθ`, `θ = (2 − d²)/(4 − d²) < 1/2`
  set θ := (2 - d ^ 2) / (4 - d ^ 2) with hθ
  have hdiff : tsdp₁ α d c₁ K - c₁ + K - (tsdp₁ α d c₁ 0 - c₁) = K * θ := by
    simp only [tsdp₁, hθ]; field_simp; ring
  have hθ2 : θ < 1 / 2 := by
    rw [hθ, div_lt_iff₀ h4]; nlinarith [pow_pos hd0 2]
  have hkey : (tsdp₁ α d c₁ K - c₁ + K) ^ 2 < K + (tsdp₁ α d c₁ 0 - c₁) ^ 2 := by
    set qK := tsdp₁ α d c₁ K - c₁ + K
    set q0 := tsdp₁ α d c₁ 0 - c₁
    have hsq : qK ^ 2 - q0 ^ 2 = K * (θ * (qK + q0)) := by
      rw [show qK = q0 + K * θ by linarith]; ring
    have hlt : θ * (qK + q0) < 1 := by
      rcases le_or_gt θ 0 with h | h
      · nlinarith
      · nlinarith
    nlinarith
  have hp2 : tsdp₂ α d c₁ K < tsdp₂ α d c₁ 0 := by
    simp only [tsdp₂]; rw [div_lt_div_iff_of_pos_right h4]; nlinarith
  have hfirm2 : (tsdp₂ α d c₁ K - c₁) ^ 2 < (tsdp₂ α d c₁ 0 - c₁) ^ 2 := by nlinarith
  refine ⟨hkey, hfirm2, ?_, ?_, ?_⟩
  · rintro ⟨b, u⟩
    cases b
    · obtain ⟨n1, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
      exact ⟨fun x => by simpa [tieU₁, tieS₁, tieS₂] using n1 x,
        fun y => by simpa [tieU₂, tieS₁, tieS₂] using n2 y⟩
    · obtain ⟨n1, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 K
      exact ⟨fun x => by simpa [tieU₁, tieS₁, tieS₂] using n1 x,
        fun y => by simpa [tieU₂, tieS₁, tieS₂] using n2 y⟩
  · intro y t
    obtain ⟨n1, -⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
    obtain ⟨m1, -⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 K
    have v0 := (tie_eqm_val (α := α) (c₁ := c₁) hd2 0).1
    have vK := (tie_eqm_val (α := α) (c₁ := c₁) hd2 K).1
    cases y
    · simpa [tieU₁, tieS₁, tieS₂] using n1 (t (false, ()))
    · have := m1 (t (true, ()))
      simp only [tieU₁, tieS₁, tieS₂, ↓reduceIte, Bool.false_eq_true]
      simp only at this
      rw [v0]; rw [vK] at this
      linarith
  · intro y t
    obtain ⟨-, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
    simpa [tieU₂, tieS₁, tieS₂] using n2 (t (false, y))

/-- The hypotheses of `claim_8_4_m` hold for `α = 1/2`, `d = 1`, `c₁ = 0`, `K = v − c = 3/4`:
equilibrium demands `q₁(0) = 1/2`, `q₁(K) = 3/4`, firm 2's price `1/4`. -/
theorem claim_8_4_m_instance :
    0 ≤ tsdp₁ (1 / 2) 1 0 0 - 0 ∧ tsdp₁ (1 / 2) 1 0 0 - 0 ≤ 1 ∧
      0 ≤ tsdp₁ (1 / 2) 1 0 (3 / 4) - 0 + 3 / 4 ∧ tsdp₁ (1 / 2) 1 0 (3 / 4) - 0 + 3 / 4 ≤ 1 ∧
      (0 : ℝ) < tsdp₂ (1 / 2) 1 0 (3 / 4) := by
  simp only [tsdp₁, tsdp₂]; norm_num

/-- **Claim** (Tirole, §8.4, Example 8, p. 335), deterrence or exit inducement. Bundling makes
firm 1 tough (firm 2's equilibrium price and profit fall) and prices are strategic complements,
so it is the top dog strategy for deterrence (`taxTable`). In the instance `α = 1/2`, `d = 1`,
`c₁ = 0`, `v − c = 3/4`, entry (or exit) cost `f = 1/8`: bundling deters entry (firm 2's profit
`1/16 − 1/8 < 0`) while no bundling accommodates it (`1/4 − 1/8 > 0`). Whether bundling is then
profitable depends on firm 1's monopoly profit in market `B`, which the text does not model. -/
theorem claim_8_4_m_deter :
    IsEntryDeterred (tsdP₂ (1 / 2) 1 0 (1 / 8)) (tsdp₁ (1 / 2) 1 0) (tsdp₂ (1 / 2) 1 0) (3 / 4) ∧
      IsEntryAccommodated (tsdP₂ (1 / 2) 1 0 (1 / 8)) (tsdp₁ (1 / 2) 1 0) (tsdp₂ (1 / 2) 1 0) 0 ∧
      taxTable true false true = taxTopDog ∧ taxTable true false false = taxPuppyDog := by
  have hd : (1 : ℝ) ^ 2 < 4 := by norm_num
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp only [IsEntryDeterred, tsd_price_entrant hd, tsdp₂]; norm_num
  · simp only [IsEntryAccommodated, tsd_price_entrant hd, tsdp₂]; norm_num

/-! ## Example 9: systems and product compatibility (pp. 335–336) -/

/-- Distance of a consumer at coordinate `x ∈ [0, 1]` from firm 1's component (`false`, at `0`)
or firm 2's (`true`, at `1`). -/
def mrDist (i : Bool) (x : ℝ) : ℝ := if i then 1 - x else x

/-- The generalised price paid by the consumer at `(x, y)` for the system made of firm `i`'s `X`
and firm `j`'s `Y` (Tirole, §8.4, Example 9, p. 335): `pᵢˣ + pⱼʸ + t[dist + dist]`. Under
incompatibility only the systems `(false, false)` (`X₁Y₁`) and `(true, true)` (`X₂Y₂`) exist. -/
def mrSysPrice (t pX₁ pX₂ pY₁ pY₂ x y : ℝ) (i j : Bool) : ℝ :=
  (if i then pX₂ else pX₁) + (if j then pY₂ else pY₁) + t * (mrDist i x + mrDist j y)

/-- **Figure 8.13** (Tirole, p. 335). Firm 1 at the origin, firm 2 at `(1, 1)`: firm 1's system
costs `p̃₁ = p₁ + t(x₁ + y₁)` with `p₁ = p₁ˣ + p₁ʸ`, firm 2's `p̃₂ = p₂ + t[(1 − x₁) + (1 − y₁)]`,
and the mixed system `X₁Y₂` costs `p₁ˣ + p₂ʸ + t[x₁ + (1 − y₁)]`. -/
theorem figure_8_13 (t pX₁ pX₂ pY₁ pY₂ x y : ℝ) :
    mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false = (pX₁ + pY₁) + t * (x + y) ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true = (pX₂ + pY₂) + t * ((1 - x) + (1 - y)) ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true = pX₁ + pY₂ + t * (x + (1 - y)) := by
  simp [mrSysPrice, mrDist]

/-- **Figure 8.14** (Tirole, p. 336), the demand regions. (a) The generalised price of a system
is separable, the cost of its `X` plus the cost of its `Y`, so under compatibility the consumer
chooses each component independently. (b) Incompatibility, equal system prices: the consumer
strictly prefers `X₁Y₁` iff `x + y < 1` (the diagonal split). (c) Compatibility, each component
priced equally by both firms: the system of the nearer firm in each component,
`(x > 1/2, y > 1/2)`, is cheapest among the four (the four quadrants). -/
theorem figure_8_14 {t : ℝ} (ht : 0 < t) (pX₁ pX₂ pY₁ pY₂ x y P π ρ : ℝ) :
    (∀ i j, mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y i j =
      ((if i then pX₂ else pX₁) + t * mrDist i x) + ((if j then pY₂ else pY₁) + t * mrDist j y)) ∧
    (P + t * (x + y) < P + t * ((1 - x) + (1 - y)) ↔ x + y < 1) ∧
    ∀ i j, mrSysPrice t π π ρ ρ x y (decide (1 / 2 < x)) (decide (1 / 2 < y)) ≤
      mrSysPrice t π π ρ ρ x y i j := by
  refine ⟨fun i j => by simp only [mrSysPrice]; ring, ?_, fun i j => ?_⟩
  · constructor <;> intro h <;> nlinarith
  · have hd : ∀ (k : Bool) (z : ℝ), mrDist (decide (1 / 2 < z)) z ≤ mrDist k z := by
      intro k z
      by_cases hz : 1 / 2 < z
      · rw [decide_eq_true hz]
        cases k <;> simp only [mrDist, ↓reduceIte, Bool.false_eq_true] <;> linarith
      · rw [decide_eq_false hz]
        cases k <;> simp only [mrDist, ↓reduceIte, Bool.false_eq_true] <;> linarith
    have h1 := hd i x
    have h2 := hd j y
    simp only [mrSysPrice, ite_self]
    nlinarith

/-- **Claim** (Tirole, §8.4, Example 9, p. 336), (i) compatibility raises demand. At any prices
(firm `k`'s system price being `pₖˣ + pₖʸ`), the cheapest of the four compatible systems costs
no more than the cheapest incompatible one, so demand `a − bp̃` (`b ≥ 0`) is weakly higher for
every consumer. With each component priced equally by both firms, a consumer in the north-west
(`x < 1/2 < y`) strictly gains: `X₁Y₂` is strictly cheaper than both `X₁Y₁` and `X₂Y₂`, and
her demand strictly rises when `b > 0` (symmetrically in the south-east). -/
theorem claim_8_4_n {t a b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (pX₁ pX₂ pY₁ pY₂ x y π ρ : ℝ) :
    (min (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
        (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true))
        (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true)) ≤
      min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
        (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true) ∧
      a - b * min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true) ≤
        a - b * min (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true))
          (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false)
            (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true))) ∧
    (x < 1 / 2 → 1 / 2 < y →
      mrSysPrice t π π ρ ρ x y false true < min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) ∧
      (0 < b → a - b * min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) < a - b * mrSysPrice t π π ρ ρ x y false true)) := by
  refine ⟨?_, fun hx hy => ?_⟩
  · set A := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false
    set B := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true
    set C := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false
    set D := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true
    have h : min (min A B) (min C D) ≤ min A D :=
      le_min (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨h, by nlinarith [mul_le_mul_of_nonneg_left h hb]⟩
  · have hlt : mrSysPrice t π π ρ ρ x y false true < min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) := by
      simp only [mrSysPrice, mrDist, ↓reduceIte, Bool.false_eq_true]
      exact lt_min (by nlinarith) (by nlinarith)
    exact ⟨hlt, fun hb0 => by nlinarith⟩

/-- **Claim** (Tirole, §8.4, Example 9, p. 336), (ii) compatibility softens price competition.
Under compatibility, firm 2's revenue `p₂ʸ(a − bp̃)` from a consumer buying `X₁Y₂` strictly
falls as firm 1 raises `p₁ˣ` (`b > 0`, `p₂ʸ > 0`): part of the benefit of a cut in `p₁ˣ`
accrues to firm 2. Under incompatibility firm 2's revenue from any consumer,
`p₂(a − bp̃₂)` if she strictly prefers `X₂Y₂` and `0` otherwise, is nondecreasing in firm 1's
system price `p₁` (when `p₂(a − bp̃₂) ≥ 0`): firm 1's price cut only takes customers away. -/
theorem claim_8_4_n_spillover {t a b pX₂ pY₁ pY₂ x y p₂ : ℝ} (hb : 0 < b) (hp : 0 < pY₂) :
    StrictAnti (fun pX₁ => pY₂ * (a - b * mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true)) ∧
      (0 ≤ p₂ * (a - b * (p₂ + t * ((1 - x) + (1 - y)))) →
        Monotone (fun p₁ => if p₂ + t * ((1 - x) + (1 - y)) < p₁ + t * (x + y)
          then p₂ * (a - b * (p₂ + t * ((1 - x) + (1 - y)))) else 0)) := by
  refine ⟨fun u v huv => ?_, fun h u v huv => ?_⟩
  · simp only [mrSysPrice, mrDist, ↓reduceIte, Bool.false_eq_true]
    nlinarith [mul_pos hp (mul_pos hb (sub_pos.2 huv))]
  · dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 (by linarith)) h2
    · exact h
    · exact le_rfl

/-- The area of `{(x, y) ∈ [0, 1]² : x + y < s}`: `0`, `s²/2`, `1 − (2 − s)²/2`, `1` on the four
ranges of `s`. Under incompatibility with unit demands, firm 1's system sells to this area with
`s = 1 + (p₂ − p₁)/2t` (closed form; see `figure_8_14`). -/
noncomputable def mrF (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s ^ 2 / 2 else if s ≤ 2 then 1 - (2 - s) ^ 2 / 2 else 1

/-- The two firms' unit-demand incompatible demands add up to one: `F(s) + F(2 − s) = 1`. -/
theorem mrF_symm (s : ℝ) : mrF s + mrF (2 - s) = 1 := by
  unfold mrF
  split_ifs <;> first | ring1 | linarith | nlinarith

open MeasureTheory in
/-- The Lebesgue measure of `{y ∈ [0, 1] : y < a}` is `max(0, min(1, a))`. -/
theorem mr_slice_volume (a : ℝ) :
    volume {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = ENNReal.ofReal (max 0 (min 1 a)) := by
  rcases le_or_gt a 0 with ha | ha
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt, and_imp]
      intro h0 _; linarith
    rw [this, measure_empty, max_eq_left (by simp [ha]), ENNReal.ofReal_zero]
  rcases le_or_gt a 1 with ha1 | ha1
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = Set.Ico 0 a := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩; exact ⟨⟨h0, by linarith⟩, h⟩
    rw [this, Real.volume_Ico, min_eq_right ha1, max_eq_right ha.le, sub_zero]
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = Set.Icc 0 1 := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, by linarith⟩
    rw [this, Real.volume_Icc, min_eq_left ha1.le, max_eq_right zero_le_one, sub_zero]

open MeasureTheory in
/-- `∫₀¹ max(0, min(1, s − x)) dx = F(s)`: the slice lengths integrate to `mrF`. -/
theorem mr_integral_clamp (s : ℝ) :
    ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = mrF s := by
  have hc : Continuous fun x : ℝ => max 0 (min 1 (s - x)) := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => max 0 (min 1 (s - x))) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hlin : ∀ a b : ℝ, ∫ x in a..b, (s - x) = ((s - a) ^ 2 - (s - b) ^ 2) / 2 := by
    intro a b
    rw [intervalIntegral.integral_comp_sub_left (fun x => x) s, integral_id]
  have hz : ∀ x : ℝ, s - x ≤ 0 → max 0 (min 1 (s - x)) = 0 := fun x h =>
    max_eq_left (le_trans (min_le_right _ _) h)
  have hm : ∀ x : ℝ, 0 ≤ s - x → s - x ≤ 1 → max 0 (min 1 (s - x)) = s - x := fun x h h' => by
    rw [min_eq_right h', max_eq_right h]
  have ho : ∀ x : ℝ, 1 ≤ s - x → max 0 (min 1 (s - x)) = 1 := fun x h => by
    rw [min_eq_left h, max_eq_right zero_le_one]
  unfold mrF
  split_ifs with h0 h1 h2
  · have e : ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hz x (by linarith [hx.1])
    rw [e]; simp
  · push Not at h0
    have e1 : ∫ x in (0 : ℝ)..s, max 0 (min 1 (s - x)) = ∫ x in (0 : ℝ)..s, (s - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h0.le] at hx
      exact hm x (by linarith [hx.2]) (by linarith [hx.1])
    have e2 : ∫ x in s..1, max 0 (min 1 (s - x)) = ∫ _ in s..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1] at hx
      exact hz x (by linarith [hx.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s 1), e1, e2, hlin]
    simp
  · push Not at h0 h1
    have e1 : ∫ x in (0 : ℝ)..(s - 1), max 0 (min 1 (s - x)) =
        ∫ _ in (0 : ℝ)..(s - 1), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ho x (by linarith [hx.2])
    have e2 : ∫ x in (s - 1)..1, max 0 (min 1 (s - x)) = ∫ x in (s - 1)..1, (s - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hm x (by linarith [hx.2]) (by linarith [hx.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s - 1)) (hi (s - 1) 1), e1, e2,
      hlin]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  · push Not at h0 h1 h2
    have e : ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact ho x (by linarith [hx.2])
    rw [e]; simp

open MeasureTheory in
/-- `mrF` is the Lebesgue measure of `{(x, y) ∈ [0, 1]² : x + y < s}` (Tirole, §8.4,
Example 9, p. 336, Figure 8.14(b)): the closed-form area is derived from product Lebesgue
measure on the unit square. -/
theorem mrF_volume (s : ℝ) :
    volume {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 < s} =
      ENNReal.ofReal (mrF s) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      p.1 + p.2 < s} :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 < s}) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (max 0 (min 1 (s - x)))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ← mr_slice_volume]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, hx, true_and]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩
    · rw [Set.indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h => absurd h.1 hx
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    mr_integral_clamp]
  · exact (by fun_prop : Continuous fun x : ℝ => max 0 (min 1 (s - x))).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun x => le_max_left _ _

open MeasureTheory in
/-- **Claim** (Tirole, §8.4, Example 9, p. 336, Figure 8.14(b)), the incompatible demand from the
uniform distribution of consumers. With unit demands and `t > 0`, the Lebesgue measure of the
set of consumers in the unit square who strictly prefer firm 1's system `X₁Y₁` to firm 2's
`X₂Y₂` is `F(1 + (p₂ − p₁)/2t)`, `pₖ = pₖˣ + pₖʸ`: firm 1's demand in `mrIncProfit`. -/
theorem mr_incompat_demand_volume {t : ℝ} (ht : 0 < t) (pX₁ pX₂ pY₁ pY₂ : ℝ) :
    volume {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ p.1 p.2 false false <
        mrSysPrice t pX₁ pX₂ pY₁ pY₂ p.1 p.2 true true} =
      ENNReal.ofReal (mrF (1 + ((pX₂ + pY₂) - (pX₁ + pY₁)) / (2 * t))) := by
  rw [← mrF_volume]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, mrSysPrice, mrDist, Bool.false_eq_true, ↓reduceIte]
  refine and_congr_right fun _ => ?_
  have h2t : 0 < 2 * t := by positivity
  constructor
  · intro h
    have h1 : (p.1 + p.2 - 1) * (2 * t) < pX₂ + pY₂ - (pX₁ + pY₁) := by linarith
    linarith [(lt_div_iff₀ h2t).2 h1]
  · intro h
    have h1 : p.1 + p.2 - 1 < (pX₂ + pY₂ - (pX₁ + pY₁)) / (2 * t) := by linarith
    linarith [(lt_div_iff₀ h2t).1 h1]

/-- Firm `i`'s profit in the incompatible game with unit demands, system unit cost `C`, own
system price `p`, rival's `q`: `(p − C)F(1 + (q − p)/2t)`. -/
noncomputable def mrIncProfit (t C p q : ℝ) : ℝ := (p - C) * mrF (1 + (q - p) / (2 * t))

/-- The unit-demand incompatible game: `(C + t, C + t)` is a Nash equilibrium (global best
responses) with profit `t/2` per firm. -/
theorem mr_incompat_nash {t C : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mrIncProfit t C) (mrIncProfit t C) (C + t) (C + t) ∧
      mrIncProfit t C (C + t) (C + t) = t / 2 := by
  have hval : mrIncProfit t C (C + t) (C + t) = t / 2 := by
    have h1 : 1 + (C + t - (C + t)) / (2 * t) = 1 := by ring
    simp only [mrIncProfit, h1]
    norm_num [mrF]
    ring
  have hb : ∀ p, mrIncProfit t C p (C + t) ≤ t / 2 := by
    intro p
    set s := 1 + (C + t - p) / (2 * t) with hs
    have hp : p - C = t * (3 - 2 * s) := by rw [hs]; field_simp; ring
    simp only [mrIncProfit, ← hs, hp, mrF]
    split_ifs with h1 h2 h3
    · linarith
    · nlinarith [mul_nonneg ht.le (mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ 2 * s + 1 by linarith))]
    · nlinarith [mul_nonneg ht.le (mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ 7 - 2 * s by linarith))]
    · nlinarith
  exact ⟨⟨fun p => hval ▸ hb p, fun p => hval ▸ hb p⟩, hval⟩

/-- Firm 1's profit in the compatible game with unit demands: two of Ch 7's Hotelling lines
(linear transport cost, stores at the ends), one per component; strategies are pairs
`(pˣ, pʸ)`. -/
noncomputable def mrCompProfit₁ (t c : ℝ) (s₁ s₂ : ℝ × ℝ) : ℝ :=
  TIO.ProductDifferentiation.linProfit₁ t c s₁.1 s₂.1 +
    TIO.ProductDifferentiation.linProfit₁ t c s₁.2 s₂.2

/-- Firm 2's profit in the compatible game (own prices first). -/
noncomputable def mrCompProfit₂ (t c : ℝ) (s₂ s₁ : ℝ × ℝ) : ℝ :=
  TIO.ProductDifferentiation.linProfit₂ t c s₂.1 s₁.1 +
    TIO.ProductDifferentiation.linProfit₂ t c s₂.2 s₁.2

/-- For a consumer in the unit square, Ch 7's linear generalised costs of the two stores at
the ends of the line are this example's component costs `p + t·dist`: the `X` decision depends
only on `x` (and `X` prices), so the compatible demand for each component is Ch 7's
covered-market demand on the marginal `x ∈ [0, 1]`. -/
theorem mr_component_cost {t p x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    TIO.ProductDifferentiation.linCost t p 0 x = p + t * mrDist false x ∧
      TIO.ProductDifferentiation.linCost t p 1 x = p + t * mrDist true x := by
  simp only [TIO.ProductDifferentiation.linCost, mrDist, Bool.false_eq_true, ↓reduceIte,
    sub_zero, abs_of_nonneg hx0, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  exact ⟨trivial, by ring⟩

/-- **Claim** (Tirole, §8.4, Example 9, p. 336; Matutes and Regibeau 1986), unit-demand
case (`b = 0`, so only the competition effect (ii) operates), equal unit cost `c` per
component. Incompatible: the system price `2c + t` is an equilibrium with profit `t/2` per
firm. Compatible: component prices `c + t` form an equilibrium (Ch 7's `eq_7_1` on each line)
with profit `t` per firm. Firms have a common interest in compatibility (`t/2 < t`), and
consumers pay `2c + 2t > 2c + t` for a system. -/
theorem claim_8_4_n_unitDemand {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mrIncProfit t (2 * c)) (mrIncProfit t (2 * c))
        (2 * c + t) (2 * c + t) ∧ mrIncProfit t (2 * c) (2 * c + t) (2 * c + t) = t / 2 ∧
      ShortRunPriceCompetition.IsNashPair (mrCompProfit₁ t c) (mrCompProfit₂ t c)
        (c + t, c + t) (c + t, c + t) ∧
      mrCompProfit₁ t c (c + t, c + t) (c + t, c + t) = t ∧
      mrCompProfit₂ t c (c + t, c + t) (c + t, c + t) = t ∧
      t / 2 < t ∧ 2 * c + t < (c + t) + (c + t) := by
  obtain ⟨hN, hv⟩ := mr_incompat_nash (C := 2 * c) ht
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := TIO.ProductDifferentiation.eq_7_1 (c := c) ht
  obtain ⟨-, -, v1, v2⟩ := TIO.ProductDifferentiation.eq_7_2 (c := c) ht
  refine ⟨hN, hv, ⟨fun s => ?_, fun s => ?_⟩, ?_, ?_, by linarith, by linarith⟩
  · simp only [mrCompProfit₁]; linarith [n1 s.1, n1 s.2]
  · simp only [mrCompProfit₂]; linarith [n2 s.1, n2 s.2]
  · simp only [mrCompProfit₁, v1]; ring
  · simp only [mrCompProfit₂, v2]; ring

/-- **Footnote 66** (Tirole, p. 336), welfare comparisons in the unit-demand equilibria of
`claim_8_4_n_unitDemand`. A consumer at `(x, y) ∈ [0, 1]²` buying `X₁Y₁` in both regimes pays
more under compatibility (`2c + 2t + t(x + y)` against `2c + t + t(x + y)`); every consumer's
best generalised price is weakly higher under compatibility; yet her transport cost is weakly
lower (`min(x, 1 − x) + min(y, 1 − y) ≤ min(x + y, 2 − x − y)`), strictly so in the north-west
(`x < 1/2 < y`), where she buys a better-suited system at a higher price. -/
theorem footnote_8_66 {t c x y : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    (2 * c + t) + t * (x + y) < mrSysPrice t (c + t) (c + t) (c + t) (c + t) x y false false ∧
      min ((2 * c + t) + t * (x + y)) ((2 * c + t) + t * ((1 - x) + (1 - y))) ≤
        (c + t) + (c + t) + t * (min x (1 - x) + min y (1 - y)) ∧
      min x (1 - x) + min y (1 - y) ≤ min (x + y) ((1 - x) + (1 - y)) ∧
      (x < 1 / 2 → 1 / 2 < y →
        min x (1 - x) + min y (1 - y) < min (x + y) ((1 - x) + (1 - y))) := by
  refine ⟨?_, ?_, ?_, fun hx hy => ?_⟩
  · simp only [mrSysPrice, mrDist, Bool.false_eq_true, ↓reduceIte]; nlinarith
  · have h1 : min ((2 * c + t) + t * (x + y)) ((2 * c + t) + t * ((1 - x) + (1 - y))) ≤
        (2 * c + t) + t * 1 := by
      rcases le_total (x + y) 1 with h | h
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    have h2 : 0 ≤ min x (1 - x) := le_min hx0 (by linarith)
    have h3 : 0 ≤ min y (1 - y) := le_min hy0 (by linarith)
    nlinarith
  · exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  · rw [min_eq_left (by linarith : x ≤ 1 - x), min_eq_right (by linarith : 1 - y ≤ y)]
    exact lt_min (by linarith) (by linarith)

end TIO.EntryAccommodationExit
