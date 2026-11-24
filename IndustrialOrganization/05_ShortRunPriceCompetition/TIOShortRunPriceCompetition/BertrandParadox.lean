/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import MWGMarketPower.CapacityConstraints

/-!
# The Bertrand paradox

Tirole, *The Theory of Industrial Organization*, §5.1-§5.2, pp. 209-212, Exercise 5.1 (p. 211)
and its Answer (p. 234).

Two firms sell perfect substitutes; demand is `D`; firm `i` has unit cost `cᵢ`; consumers buy
from the cheaper firm and split equally at a tie. Firm `i`'s profit (5.1) is MWG's `mbProfit`
(MWG Ch 12), reused here: `eq_5_1` shows it is Tirole's `(pᵢ − c)Dᵢ(pᵢ, pⱼ)`. A Bertrand
equilibrium (`IsBertrandEqm`) is a Nash equilibrium (`IsNashPair`) in prices; with a common cost it
is MWG's `IsNashEquilibrium` of `bertrandGame` (`isBertrandEqm_iff_mwg`). Demand hypotheses
(`IsTiroleDemand`): `D` continuous, nonnegative and nonincreasing; MWG's `IsBertrandDemand`
implies them (`isTiroleDemand_of_mwg`).

* `claim_5_1_a`, `claim_5_1_b`: aggregate profit is the profit at the lower price, so
  `Π¹ + Π² ≤ Πᵐ`; each firm guarantees `0`, so `0 ≤ Π¹ + Π² ≤ Πᵐ` in equilibrium.
* `claim_5_1_c` (`bertrand_paradox`): if moreover `D(c) > 0`, the unique Bertrand equilibrium is
  `p₁ = p₂ = c`, with zero profits. `claim_5_1_c_needs_demand`: without `D(c) > 0` it fails.
* `footnote_5_1`: with an entry cost `F > 0`, if one firm enters the other stays out.
* Asymmetric costs `c₁ < c₂` (conclusions iii and iv, Exercise 5.1):
  `exercise_5_1_iii_no_eqm`: if `c₂ < pᵐ(c₁)` there is no Nash equilibrium under (5.1);
  `exercise_5_1_iii_tie`: if ties go to the low-cost firm, `(c₂, c₂)` is the unique equilibrium in
  which firm 2 does not price below cost, with profits `(c₂ − c₁)D(c₂)` and `0`;
  `exercise_5_1_iii_eps`: under (5.1), `(c₂ − δ, c₂)` is an `ε`-equilibrium for small `δ`, with
  profits within `ε` of `(c₂ − c₁)D(c₂)` and `0`; `exercise_5_1_iv_drastic`: if
  `pᵐ(c₁) ≤ c₂` firm 1 charges `pᵐ(c₁)`. The Answer's steps are `exercise_5_1_answer_a` ... `_e`;
  `footnote_5_37` (prices below `c₂` are weakly dominated) and `footnote_5_38` (firms free to
  supply less than demand).
* `claim_5_2_a`: Edgeworth: if firm 1's capacity is below `D(c)`, `(c, c)` is not an
  equilibrium.

Departures (see the corrections file): conclusions (iii)-(iv) hold only in the precise forms
above (no exact equilibrium under (5.1) when `c₂ < pᵐ(c₁)`); "`c₂ ≤ pᵐ(c₁)`" is read as
"`c₂` maximises `(p − c₁)D(p)` over `p ≤ c₂`" (strictly increasing on `[c₁, pᵐ]` for the strict
form); footnote 38 is read with the supply rule "serve demand only at a price above cost" and no
spill-over of unserved consumers.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.MarketPower

/-! ### The model (pp. 209-210) -/

/-- Tirole's demand assumptions for §5.1: `D` is continuous, nonnegative and nonincreasing. -/
structure IsTiroleDemand (D : ℝ → ℝ) : Prop where
  cont : Continuous D
  nonneg : ∀ p, 0 ≤ D p
  anti : Antitone D

/-- MWG's Bertrand demand assumptions imply Tirole's. -/
theorem isTiroleDemand_of_mwg {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) :
    IsTiroleDemand x :=
  ⟨hx.cont, hx.nonneg, fun _ _ h => mb_x_anti hx h⟩

/-- Linear demand `max{0, a − p}` satisfies Tirole's demand assumptions. -/
theorem isTiroleDemand_bcLinDemand (a : ℝ) : IsTiroleDemand (bcLinDemand a) :=
  isTiroleDemand_of_mwg (bcLinDemand_isBertrand a)

/-- The demand facing firm `i` (Tirole, p. 210): `D(pᵢ)` if `pᵢ < pⱼ`, `D(pᵢ)/2` if `pᵢ = pⱼ`,
`0` if `pᵢ > pⱼ`. -/
noncomputable def tieDemand (D : ℝ → ℝ) (p q : ℝ) : ℝ :=
  if p < q then D p else if p = q then D p / 2 else 0

theorem tieDemand_nonneg {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (p q : ℝ) : 0 ≤ tieDemand D p q := by
  unfold tieDemand
  split_ifs
  · exact hnn p
  · exact div_nonneg (hnn p) (by norm_num)
  · exact le_rfl

/-- **Equation (5.1)** (Tirole, §5.1, p. 210). Firm `i`'s profit `Πⁱ(pᵢ, pⱼ) = (pᵢ − c)Dᵢ(pᵢ, pⱼ)`
is MWG's `mbProfit`, which is MWG's two-firm `bertrandProfit`. -/
theorem eq_5_1 (D : ℝ → ℝ) (c p q : ℝ) :
    mbProfit D c p q = (p - c) * tieDemand D p q ∧
      bertrandProfit D c ![p, q] 0 = mbProfit D c p q :=
  ⟨rfl, mbProfit_fst D c p q⟩

/-- A Bertrand equilibrium (Tirole, p. 210): a Nash equilibrium in prices of the duopoly with
unit costs `c₁`, `c₂` and profits (5.1). -/
def IsBertrandEqm (D : ℝ → ℝ) (c₁ c₂ p₁ p₂ : ℝ) : Prop :=
  IsNashPair (mbProfit D c₁) (mbProfit D c₂) p₁ p₂

/-- Bridge to MWG: with a common cost, a Bertrand equilibrium is a Nash equilibrium of MWG's
`bertrandGame` with two firms. -/
theorem isBertrandEqm_iff_mwg (D : ℝ → ℝ) (c p₁ p₂ : ℝ) :
    IsBertrandEqm D c c p₁ p₂ ↔ IsNashEquilibrium (bertrandGame (Fin 2) D c) ![p₁, p₂] := by
  have u0 : ∀ t, Function.update ![p₁, p₂] 0 t = ![t, p₂] := fun t => by
    funext k; fin_cases k <;> simp
  have u1 : ∀ t, Function.update ![p₁, p₂] 1 t = ![p₁, t] := fun t => by
    funext k; fin_cases k <;> simp
  constructor
  · intro h i t
    fin_cases i
    · change bertrandProfit D c (Function.update ![p₁, p₂] 0 t) 0 ≤ bertrandProfit D c ![p₁, p₂] 0
      rw [u0, mbProfit_fst, mbProfit_fst]
      exact h.1 t
    · change bertrandProfit D c (Function.update ![p₁, p₂] 1 t) 1 ≤ bertrandProfit D c ![p₁, p₂] 1
      rw [u1, mbProfit_snd, mbProfit_snd]
      exact h.2 t
  · intro h
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have := h 0 t
      change bertrandProfit D c (Function.update ![p₁, p₂] 0 t) 0 ≤
        bertrandProfit D c ![p₁, p₂] 0 at this
      rwa [u0, mbProfit_fst, mbProfit_fst] at this
    · have := h 1 t
      change bertrandProfit D c (Function.update ![p₁, p₂] 1 t) 1 ≤
        bertrandProfit D c ![p₁, p₂] 1 at this
      rwa [u1, mbProfit_snd, mbProfit_snd] at this

/-- In any Bertrand equilibrium each firm's profit is nonnegative (it can price out of the
market). -/
theorem bp_eqm_nonneg {D : ℝ → ℝ} {c₁ c₂ p₁ p₂ : ℝ} (h : IsBertrandEqm D c₁ c₂ p₁ p₂) :
    0 ≤ mbProfit D c₁ p₁ p₂ ∧ 0 ≤ mbProfit D c₂ p₂ p₁ := by
  have h1 := h.1 (|p₂| + 1)
  have h2 := h.2 (|p₁| + 1)
  rw [mbProfit_high] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Aggregate profit (p. 210) -/

/-- **Claim** (Tirole, §5.1, p. 210). Aggregate profit is the profit `(p − c)D(p)` at the lower
price `p = min(p₁, p₂)`, so it cannot exceed the monopoly profit `Πᵐ = max_p (p − c)D(p)`. -/
theorem claim_5_1_a (D : ℝ → ℝ) (c p₁ p₂ : ℝ) :
    mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ = (min p₁ p₂ - c) * D (min p₁ p₂) ∧
      ∀ Pm, (∀ p, (p - c) * D p ≤ Pm) → mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ≤ Pm := by
  have hsum : mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ = (min p₁ p₂ - c) * D (min p₁ p₂) := by
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · rw [mbProfit_of_lt D h, mbProfit_of_gt D h, min_eq_left h.le]; ring
    · rw [mbProfit_self, min_self]; ring
    · rw [mbProfit_of_gt D h, mbProfit_of_lt D h, min_eq_right h.le]; ring
  exact ⟨hsum, fun Pm hPm => hsum ▸ hPm _⟩

/-- **Claim** (Tirole, §5.1, p. 210). Each firm can guarantee itself a nonnegative profit by
charging a price at least `c`; hence in every Bertrand equilibrium `0 ≤ Π¹ + Π² ≤ Πᵐ`. -/
theorem claim_5_1_b {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c : ℝ) :
    (∀ p q, c ≤ p → 0 ≤ mbProfit D c p q) ∧
      ∀ Pm, (∀ p, (p - c) * D p ≤ Pm) → ∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ →
        0 ≤ mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ∧
          mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ≤ Pm := by
  refine ⟨fun p q hp => mbProfit_nonneg hnn hp q, fun Pm hPm p₁ p₂ h => ?_⟩
  have h0 := bp_eqm_nonneg h
  exact ⟨by linarith [h0.1, h0.2], (claim_5_1_a D c p₁ p₂).2 Pm hPm⟩

/-! ### The Bertrand paradox (p. 210) -/

open Filter Topology in
/-- If `D(c) > 0` and `D` is continuous, some price in `(c, m)` earns a positive margin. -/
theorem bp_positive_near {D : ℝ → ℝ} (hcont : Continuous D) {c m : ℝ} (hDc : 0 < D c)
    (hm : c < m) : ∃ p, c < p ∧ p < m ∧ 0 < (p - c) * D p := by
  have hev : ∀ᶠ p in 𝓝 c, 0 < D p := (hcont.tendsto c).eventually (lt_mem_nhds hDc)
  have hev' : ∀ᶠ p in 𝓝[>] c, 0 < D p := nhdsWithin_le_nhds hev
  obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsGT hm)).exists
  exact ⟨p, hpI.1, hpI.2, mul_pos (sub_pos.2 hpI.1) hp⟩

open Filter Topology in
/-- The undercutting deviation (Tirole, p. 210): if `m > c` and `D(c) > 0`, some price
`p ∈ (c, m)` earns `(p − c)D(p) > (m − c)D(m)/2`, the profit of sharing the market at `m`. -/
theorem bp_deviation {D : ℝ → ℝ} (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c m : ℝ}
    (hDc : 0 < D c) (hm : c < m) : ∃ p, c < p ∧ p < m ∧ (m - c) * D m / 2 < (p - c) * D p := by
  by_cases hg : 0 < (m - c) * D m
  · have hcg : Continuous fun p => (p - c) * D p :=
      (continuous_id.sub continuous_const).mul hcont
    have hev : ∀ᶠ p in 𝓝 m, (m - c) * D m / 2 < (p - c) * D p :=
      (hcg.tendsto m).eventually (lt_mem_nhds (by linarith))
    have hev' : ∀ᶠ p in 𝓝[<] m, (m - c) * D m / 2 < (p - c) * D p := nhdsWithin_le_nhds hev
    obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsLT hm)).exists
    exact ⟨p, hpI.1, hpI.2, hp⟩
  · have h0 : (m - c) * D m = 0 :=
      le_antisymm (not_lt.1 hg) (mul_nonneg (by linarith) (hnn m))
    obtain ⟨p, h1, h2, h3⟩ := bp_positive_near hcont hDc hm
    exact ⟨p, h1, h2, by rw [h0]; linarith⟩

/-- With a common cost, a pair with `c ≤ p₁ < p₂` is not a Bertrand equilibrium. -/
theorem bp_lt_not_eqm {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c p₁ p₂ : ℝ} (hDc : 0 < D c)
    (h1 : c ≤ p₁) (h12 : p₁ < p₂) : ¬ IsBertrandEqm D c c p₁ p₂ := by
  intro h
  rcases h1.lt_or_eq with h1 | h1
  · -- firm 2 sells nothing; it undercuts firm 1
    obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hDc h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_gt D h12] at this
    linarith
  · -- firm 1 prices at cost; it raises its price
    subst h1
    obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hDc h12
    have := h.1 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_lt D h12] at this
    simp only [sub_self, zero_mul] at this
    linarith

/-- The lower-priced firm does not price below cost in a Bertrand equilibrium. -/
theorem bp_low_ge_cost {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c p₁ p₂ : ℝ} (hDc : 0 < D c)
    (h : IsBertrandEqm D c c p₁ p₂) (h12 : p₁ ≤ p₂) : c ≤ p₁ := by
  by_contra hlt
  have hlt : p₁ < c := lt_of_not_ge hlt
  have hD : 0 < D p₁ := lt_of_lt_of_le hDc (hT.anti hlt.le)
  have h0 := (bp_eqm_nonneg h).1
  rcases h12.lt_or_eq with h12 | rfl
  · rw [mbProfit_of_lt D h12] at h0
    nlinarith
  · rw [mbProfit_self] at h0
    nlinarith

/-- **Claim, the Bertrand paradox** (Tirole, §5.1, p. 210). If demand is continuous,
nonnegative, nonincreasing and `D(c) > 0`, the unique Bertrand equilibrium is `p₁* = p₂* = c`:
(i) firms price at marginal cost and (ii) make no profit. -/
theorem claim_5_1_c {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c) ∧
      mbProfit D c c c = 0 := by
  have h00 : mbProfit D c c c = 0 := by rw [mbProfit_self]; ring
  have hdev : ∀ b, mbProfit D c b c ≤ mbProfit D c c c := fun b => by
    rw [h00]
    rcases le_or_gt b c with hb | hb
    · exact mbProfit_nonpos hT.nonneg hb c
    · rw [mbProfit_of_gt D hb]
  refine ⟨⟨hdev, hdev⟩, fun p₁ p₂ h => ?_, h00⟩
  rcases lt_trichotomy p₁ p₂ with h12 | rfl | h12
  · exact absurd h (bp_lt_not_eqm hT hDc (bp_low_ge_cost hT hDc h h12.le) h12)
  · have hc := bp_low_ge_cost hT hDc h le_rfl
    rcases hc.lt_or_eq with hc | hc
    · obtain ⟨p, hp1, hp2, hp3⟩ := bp_deviation hT.cont hT.nonneg hDc hc
      have := h.1 p
      rw [mbProfit_of_lt D hp2, mbProfit_self] at this
      linarith
    · exact ⟨hc.symm, hc.symm⟩
  · have h' : IsBertrandEqm D c c p₂ p₁ := ⟨h.2, h.1⟩
    exact absurd h' (bp_lt_not_eqm hT hDc (bp_low_ge_cost hT hDc h' h12.le) h12)

/-- **The Bertrand paradox**: alias of `claim_5_1_c`. -/
theorem bertrand_paradox {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c) ∧
      mbProfit D c c c = 0 :=
  claim_5_1_c hT hDc

/-- **Claim, the Bertrand paradox: the hypothesis `D(c) > 0` is needed** (Tirole, §5.1,
p. 210). With `D(p) = max{0, 1 − p}` and `c = 1` (so `D(c) = 0`), `(2, 2)` is also a Bertrand
equilibrium. -/
theorem claim_5_1_c_needs_demand : IsBertrandEqm (bcLinDemand 1) 1 1 2 2 := by
  have hle : ∀ b q, mbProfit (bcLinDemand 1) 1 b q ≤ 0 := fun b q => by
    have hg : (b - 1) * bcLinDemand 1 b ≤ 0 := by
      unfold bcLinDemand
      rcases le_total b 1 with hb | hb
      · rw [max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_left (by linarith)]; ring_nf; exact le_rfl
    rcases lt_trichotomy b q with h | rfl | h
    · rw [mbProfit_of_lt _ h]; exact hg
    · rw [mbProfit_self]; linarith
    · rw [mbProfit_of_gt _ h]
  have h22 : mbProfit (bcLinDemand 1) 1 2 2 = 0 := by
    rw [mbProfit_self]; simp [bcLinDemand]
  exact ⟨fun b => h22 ▸ hle b 2, fun b => h22 ▸ hle b 2⟩

/-! ### Footnote 1: entry (p. 211) -/

/-- The reduced entry game of footnote 1 (Tirole, p. 211): each firm decides whether to enter
(`true`) at cost `F`; an entrant alone earns the monopoly profit `Πᵐ`, two entrants earn the
Bertrand profit `0` (`claim_5_1_c`); a firm that stays out earns `0`. -/
noncomputable def entryPayoff (F Pm : ℝ) (e o : Bool) : ℝ :=
  if e then (if o then 0 else Pm) - F else 0

/-- **Footnote 1** (Tirole, §5.1, p. 211). With a fixed entry cost `F > 0`: (a) if both firms
enter, in every Bertrand equilibrium each earns `0 − F < 0`; (b) in the reduced entry game the
unique best response to entry is to stay out; (c) if `F < Πᵐ`, the pure Nash equilibria of the
entry game are exactly those where one firm enters: the market is a monopoly. -/
theorem footnote_5_1 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c F Pm : ℝ} (hDc : 0 < D c)
    (hF : 0 < F) :
    (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ →
        mbProfit D c p₁ p₂ - F < 0 ∧ mbProfit D c p₂ p₁ - F < 0) ∧
      (IsBestResp (entryPayoff F Pm) true false ∧ ¬ IsBestResp (entryPayoff F Pm) true true) ∧
      (F < Pm → ∀ e₁ e₂, IsNashPair (entryPayoff F Pm) (entryPayoff F Pm) e₁ e₂ ↔
        (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true)) := by
  refine ⟨fun p₁ p₂ h => ?_, ⟨fun b => ?_, fun h => ?_⟩, fun hFP e₁ e₂ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (claim_5_1_c hT hDc).2.1 p₁ p₂ h
    rw [(claim_5_1_c hT hDc).2.2]
    exact ⟨by linarith, by linarith⟩
  · cases b <;> simp [entryPayoff, hF.le]
  · have := h false
    simp [entryPayoff] at this
    linarith
  · cases e₁ <;> cases e₂ <;>
      simp [IsNashPair, entryPayoff, Bool.forall_bool, hF, hF.le, hFP, hFP.le]

/-! ### Asymmetric costs (p. 211) and Exercise 5.1 -/

/-- From the strict form of `c₂ < pᵐ(c₁)` (firm 1's monopoly profit `(p − c₁)D(p)` strictly
increasing on `[c₁, pᵐ]` with `pᵐ > c₂`) follows the weak form: `c₂` strictly beats every lower
price, and `(c₂ − c₁)D(c₂) > 0`. -/
theorem bp_weak_of_strict {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hpm : c₂ < pm) (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p, p < c₂ → (p - c₁) * D p < (c₂ - c₁) * D c₂) ∧ 0 < (c₂ - c₁) * D c₂ := by
  have hc2 : (c₁ - c₁) * D c₁ < (c₂ - c₁) * D c₂ :=
    hmono ⟨le_rfl, by linarith⟩ ⟨h12.le, hpm.le⟩ h12
  rw [sub_self, zero_mul] at hc2
  refine ⟨fun p hp => ?_, hc2⟩
  rcases le_or_gt c₁ p with h1 | h1
  · exact hmono ⟨h1, by linarith⟩ ⟨h12.le, hpm.le⟩ hp
  · have : (p - c₁) * D p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn p)
    linarith

/-- **Answer to Exercise 5.1, first step** (Tirole, p. 234). With `D(c₂) > 0` there is no
Bertrand equilibrium in which both prices strictly exceed `c₂`. -/
theorem exercise_5_1_answer_a {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (p₁ p₂ : ℝ) (h1 : c₂ < p₁) (h2 : c₂ < p₂) :
    ¬ IsBertrandEqm D c₁ c₂ p₁ p₂ := by
  intro h
  rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
  · obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hD2 h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_gt D h12'] at this
    linarith
  · obtain ⟨p, hp1, hp2, hp3⟩ := bp_deviation hT.cont hT.nonneg hD2 h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_self] at this
    linarith
  · have := h.1 c₂
    rw [mbProfit_of_lt D h2, mbProfit_of_gt D h12'] at this
    have : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
    linarith

/-- **Footnote 37** (Tirole, p. 234). Under (5.1), every price `p₂ < c₂` is weakly dominated
for firm 2 (by the price `c₂`): it never earns more and earns strictly less when firm 2 sells.
So a firm 2 that does not play weakly dominated strategies does not charge less than `c₂`. -/
theorem footnote_5_37 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (hD2 : 0 < D c₂)
    {p₂ : ℝ} (hp : p₂ < c₂) :
    WeaklyDominated (bcGame ℝ (mbProfit D c₁) (mbProfit D c₂)) 1 p₂ := by
  rw [bcGame_weaklyDominated_one]
  have hc : ∀ r, mbProfit D c₂ c₂ r = 0 := fun r => by unfold mbProfit; ring
  refine ⟨c₂, fun r => (hc r).symm ▸ mbProfit_nonpos hT.nonneg hp.le r, p₂ + 1, ?_⟩
  rw [hc, mbProfit_of_lt D (by linarith)]
  exact mul_neg_of_neg_of_pos (by linarith) (lt_of_lt_of_le hD2 (hT.anti hp.le))

/-- **Footnote 37, the price `c₂` itself** (Tirole, p. 234). Under (5.1) the price `c₂` is
also weakly dominated for firm 2 (by a price slightly above `c₂`), so the refinement excludes
exactly the prices `p₂ ≤ c₂`, not only those below `c₂`. -/
theorem footnote_5_37_c2 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (hD2 : 0 < D c₂) :
    WeaklyDominated (bcGame ℝ (mbProfit D c₁) (mbProfit D c₂)) 1 c₂ := by
  rw [bcGame_weaklyDominated_one]
  obtain ⟨p, hp1, -, hp3⟩ := bp_positive_near hT.cont hD2 (lt_add_one c₂)
  have hc : ∀ r, mbProfit D c₂ c₂ r = 0 := fun r => by unfold mbProfit; ring
  refine ⟨p, fun r => (hc r).symm ▸ mbProfit_nonneg hT.nonneg hp1.le r, p + 1, ?_⟩
  rw [hc, mbProfit_of_lt D (by linarith)]
  exact hp3

open Filter Topology in
/-- **Answer to Exercise 5.1, third step** (Tirole, p. 234). Firm 1 can guarantee itself a
profit arbitrarily close to `(c₂ − c₁)D(c₂)` by charging `c₂ − ε`: for every `ε > 0` some price
`p₁ < c₂` earns at least `(c₂ − c₁)D(c₂) − ε` against every `p₂ ≥ c₂`. Conversely, if
`(p − c₁)D(p) ≤ (c₂ − c₁)D(c₂)` for `p ≤ c₂`, firm 1 earns at most `(c₂ − c₁)D(c₂)` whenever the
market price `min(p₁, p₂)` does not exceed `c₂`. -/
theorem exercise_5_1_answer_b {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂) :
    (∀ ε, 0 < ε → ∀ η, 0 < η → ∃ p₁, c₂ - η < p₁ ∧ p₁ < c₂ ∧
      (c₂ - c₁) * D c₂ - ε < (p₁ - c₁) * D p₁ ∧
      ∀ p₂, c₂ ≤ p₂ → mbProfit D c₁ p₁ p₂ = (p₁ - c₁) * D p₁) ∧
    ((∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) →
      ∀ p₁ p₂, min p₁ p₂ ≤ c₂ → mbProfit D c₁ p₁ p₂ ≤ (c₂ - c₁) * D c₂) := by
  constructor
  · intro ε hε η hη
    have hcg : Continuous fun p => (p - c₁) * D p :=
      (continuous_id.sub continuous_const).mul hT.cont
    have hev : ∀ᶠ p in 𝓝 c₂, (c₂ - c₁) * D c₂ - ε < (p - c₁) * D p :=
      (hcg.tendsto c₂).eventually (lt_mem_nhds (by linarith))
    have hev' : ∀ᶠ p in 𝓝[<] c₂, (c₂ - c₁) * D c₂ - ε < (p - c₁) * D p := nhdsWithin_le_nhds hev
    obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsLT (show c₂ - η < c₂ by linarith))).exists
    exact ⟨p, hpI.1, hpI.2, hp, fun p₂ hp₂ => mbProfit_of_lt D (by linarith [hpI.2])⟩
  · intro hweak p₁ p₂ hmin
    have hg : 0 ≤ (c₂ - c₁) * D c₂ := mul_nonneg (by linarith) (hT.nonneg _)
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · rw [mbProfit_of_lt D h]
      exact hweak p₁ (by rwa [min_eq_left h.le] at hmin)
    · rw [mbProfit_self]
      have := hweak p₁ (by rwa [min_self] at hmin)
      rcases le_or_gt 0 ((p₁ - c₁) * D p₁) with h0 | h0 <;> linarith
    · rw [mbProfit_of_gt D h]; exact hg

/-- **Answer to Exercise 5.1, the "openness problem"** (Tirole, p. 234). If firm 1's profit
`(p − c₁)D(p)` is strictly below `(c₂ − c₁)D(c₂) > 0` at every `p < c₂`, then against `p₂ = c₂`
firm 1 earns strictly less than `(c₂ − c₁)D(c₂)` at every price, gets arbitrarily close to it,
and so has no best response: there is no equilibrium stricto sensu with `p₂ = c₂`. -/
theorem exercise_5_1_answer_c {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hstrict : ∀ p, p < c₂ → (p - c₁) * D p < (c₂ - c₁) * D c₂) :
    (∀ p₁, mbProfit D c₁ p₁ c₂ < (c₂ - c₁) * D c₂) ∧
      (∀ ε, 0 < ε → ∃ p₁, (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ p₁ c₂) ∧
      ∀ p₁, ¬ IsBestResp (mbProfit D c₁) c₂ p₁ := by
  have hg : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
  have hlt : ∀ p₁, mbProfit D c₁ p₁ c₂ < (c₂ - c₁) * D c₂ := fun p₁ => by
    rcases lt_trichotomy p₁ c₂ with h | rfl | h
    · rw [mbProfit_of_lt D h]; exact hstrict p₁ h
    · rw [mbProfit_self]; linarith
    · rw [mbProfit_of_gt D h]; exact hg
  have happ : ∀ ε, 0 < ε → ∃ p₁, (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ p₁ c₂ := fun ε hε => by
    obtain ⟨p, -, hp2, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε 1 one_pos
    exact ⟨p, by rw [hp4 c₂ le_rfl]; exact hp3⟩
  refine ⟨hlt, happ, fun p₁ hbr => ?_⟩
  obtain ⟨p, hp⟩ := happ ((c₂ - c₁) * D c₂ - mbProfit D c₁ p₁ c₂) (sub_pos.2 (hlt p₁))
  have := hbr p
  linarith

/-- **Exercise 5.1, conclusion (iii): no exact equilibrium** (Tirole, p. 211). If `c₂ < pᵐ(c₁)`,
in the sense that firm 1's profit `(p − c₁)D(p)` is strictly increasing on `[c₁, pᵐ]` with
`pᵐ > c₂`, then under the tie-splitting rule (5.1) the duopoly has no Bertrand (Nash)
equilibrium at all: "both charge `c₂`" holds only up to the technical considerations below. -/
theorem exercise_5_1_iii_no_eqm {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ}
    (h12 : c₁ < c₂) (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) (p₁ p₂ : ℝ) :
    ¬ IsBertrandEqm D c₁ c₂ p₁ p₂ := by
  intro h
  have hpos : ∀ p, p ≤ c₂ → 0 < D p := fun p hp => lt_of_lt_of_le hD2 (hT.anti hp)
  have hD1 : 0 < D c₁ := hpos c₁ h12.le
  obtain ⟨n1, n2⟩ := bp_eqm_nonneg h
  rcases le_or_gt p₂ c₁ with hp2 | hp2
  · have hDp2 := hpos p₂ (by linarith)
    rcases lt_trichotomy p₂ p₁ with h21 | rfl | h21
    · rw [mbProfit_of_lt D h21] at n2
      nlinarith
    · rw [mbProfit_self] at n2
      nlinarith
    · rw [mbProfit_of_lt D h21] at n1
      have := hpos p₁ (by linarith)
      nlinarith
  · rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
    · rw [mbProfit_of_lt D h12'] at n1
      rcases lt_or_ge p₁ c₁ with hp1 | hp1
      · have := hpos p₁ (by linarith)
        nlinarith
      rcases lt_or_ge p₁ pm with hp1m | hp1m
      · set q := (p₁ + min p₂ pm) / 2 with hq
        have hm1 : p₁ < min p₂ pm := lt_min h12' hp1m
        have hq1 : p₁ < q := by rw [hq]; linarith
        have hq2 : q < p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
        have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
        have hinc := hmono ⟨hp1, by linarith⟩ ⟨by linarith, hq3⟩ hq1
        have := h.1 q
        rw [mbProfit_of_lt D hq2, mbProfit_of_lt D h12'] at this
        simp only at hinc
        linarith
      · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_positive_near hT.cont hD2 (show c₂ < p₁ by linarith)
        have := h.2 p
        rw [mbProfit_of_lt D hp2', mbProfit_of_gt D h12'] at this
        linarith
    · obtain ⟨p, hp1, hp2', hp3⟩ := bp_deviation hT.cont hT.nonneg hD1 hp2
      have := h.1 p
      rw [mbProfit_of_lt D hp2', mbProfit_self] at this
      linarith
    · obtain ⟨p, hp1, hp2', hp3⟩ := bp_positive_near hT.cont hD1 hp2
      have := h.1 p
      rw [mbProfit_of_lt D hp2', mbProfit_of_gt D h12'] at this
      linarith

/-- **Exercise 5.1, conclusions (iii)-(iv) with ties to the low-cost firm** (Tirole, p. 211 and
the Answer, p. 234: "unless one assumes that at common price `c₂` firm 1 gets all the demand").
If a tie gives the whole market to firm 1 (MWG's `bcTieProfit₁`, `bcTieProfit₂`) and `c₂`
maximises `(p − c₁)D(p)` over `p ≤ c₂` (`c₂ ≤ pᵐ(c₁)`), then `(c₂, c₂)` is a Nash equilibrium
with profits `(c₂ − c₁)D(c₂)` for firm 1 and `0` for firm 2. If moreover `c₂ < pᵐ(c₁)` in the
strict sense of `exercise_5_1_iii_no_eqm`, it is the unique equilibrium in which firm 2 does not
price below its cost. -/
theorem exercise_5_1_iii_tie {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) :
    IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) c₂ c₂ ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      ∀ pm, c₂ < pm → StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm) → 0 < D c₂ →
        ∀ p₁ p₂, c₂ ≤ p₂ → IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) p₁ p₂ →
          p₁ = c₂ ∧ p₂ = c₂ := by
  have hv1 : bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ := by simp [bcTieProfit₁]
  have hv2 : bcTieProfit₂ D c₂ c₂ c₂ = 0 := by simp [bcTieProfit₂]
  have hg : 0 ≤ (c₂ - c₁) * D c₂ := mul_nonneg (by linarith) (hT.nonneg _)
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, hv1, hv2, fun pm hpm hmono hD2 p₁ p₂ hp₂ h => ?_⟩
  · rw [hv1]; unfold bcTieProfit₁
    split_ifs with hb
    · exact hweak b hb
    · rw [mul_zero]; exact hg
  · rw [hv2]; unfold bcTieProfit₂
    split_ifs with hb
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hT.nonneg b)
    · rw [mul_zero]
  · obtain ⟨hstrict, hgpos⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
    have hdev1 : (c₂ - c₁) * D c₂ ≤ bcTieProfit₁ D c₁ p₁ p₂ := by
      have := h.1 c₂; unfold bcTieProfit₁ at this ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp₂)] at this; exact this
    -- firm 1 wins the market
    have hle : p₁ ≤ p₂ := by
      by_contra hgt
      unfold bcTieProfit₁ at hdev1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt), mul_zero] at hdev1
      linarith
    have hv : bcTieProfit₁ D c₁ p₁ p₂ = (p₁ - c₁) * D p₁ := by
      unfold bcTieProfit₁; rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    rw [hv] at hdev1
    -- firm 1's price is at most c₂
    have hp1c : p₁ ≤ c₂ := by
      by_contra hgt
      have hgt : c₂ < p₁ := lt_of_not_ge hgt
      obtain ⟨p, hp1, hp2', hp3⟩ := bp_positive_near hT.cont hD2 hgt
      have := h.2 p
      unfold bcTieProfit₂ at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp2'),
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hle)),
        mul_zero] at this
      linarith
    have hp1c' : p₁ = c₂ := by
      by_contra hne
      have := hstrict p₁ (lt_of_le_of_ne hp1c hne)
      linarith
    refine ⟨hp1c', ?_⟩
    by_contra hne
    have hgt : c₂ < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hne)
    set q := (c₂ + min p₂ pm) / 2 with hq
    have hm : c₂ < min p₂ pm := lt_min hgt hpm
    have hq1 : c₂ < q := by rw [hq]; linarith
    have hq2 : q ≤ p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
    have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
    have hinc := hmono ⟨h12.le, hpm.le⟩ ⟨by linarith, hq3⟩ hq1
    have := h.1 q
    rw [hv, hp1c'] at this
    unfold bcTieProfit₁ at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true hq2)] at this
    simp only at hinc
    linarith

/-- **Exercise 5.1, conclusions (iii)-(iv) as a limit** (Tirole, p. 211, and the Answer,
p. 234: "one can define the equilibrium as the limit"). Under the tie-splitting rule (5.1), if
`c₂` maximises `(p − c₁)D(p)` over `p ≤ c₂`, then for every `ε > 0` and every `η > 0` there is
`δ ∈ (0, η)` such that `(c₂ − δ, c₂)` is an `ε`-Nash equilibrium in which firm 1 earns within `ε`
of `(c₂ − c₁)D(c₂)` (and at most that) and firm 2 earns `0`. -/
theorem exercise_5_1_iii_eps {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) (ε : ℝ) (hε : 0 < ε) (η : ℝ)
    (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ IsEpsNashPair (mbProfit D c₁) (mbProfit D c₂) ε (c₂ - δ) c₂ ∧
      (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ (c₂ - δ) c₂ ∧
      mbProfit D c₁ (c₂ - δ) c₂ ≤ (c₂ - c₁) * D c₂ ∧ mbProfit D c₂ c₂ (c₂ - δ) = 0 := by
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε η hη
  have hup := (exercise_5_1_answer_b hT h12).2 hweak
  have hpr1 : mbProfit D c₁ p c₂ = (p - c₁) * D p := hp4 c₂ le_rfl
  have hpr2 : mbProfit D c₂ c₂ p = 0 := mbProfit_of_gt D hp2
  refine ⟨c₂ - p, by linarith, by linarith, ?_⟩
  rw [show c₂ - (c₂ - p) = p by ring]
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, by rw [hpr1]; exact hp3,
    hup p c₂ (min_le_right _ _), hpr2⟩
  · have := hup b c₂ (min_le_right _ _)
    rw [hpr1]; linarith
  · rw [hpr2]
    have : mbProfit D c₂ b p ≤ 0 := by
      rcases le_or_gt b p with hb | hb
      · exact mbProfit_nonpos hT.nonneg (by linarith) p
      · rw [mbProfit_of_gt D hb]
    linarith

/-- **Answer to Exercise 5.1, the limit** (Tirole, p. 234). Defining the equilibrium as the
limit `δ → 0` of the `ε`-equilibria `(c₂ − δ, c₂)` of `exercise_5_1_iii_eps`: firm 1's price
tends to `c₂` and its profit `(p₁ − c₁)D(p₁)` tends to `(c₂ − c₁)D(c₂)`. -/
theorem exercise_5_1_answer_d {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} :
    Filter.Tendsto (fun p₁ => (p₁, mbProfit D c₁ p₁ c₂)) (nhdsWithin c₂ (Set.Iio c₂))
      (nhds (c₂, (c₂ - c₁) * D c₂)) := by
  have hcg : Continuous fun p => (p - c₁) * D p :=
    (continuous_id.sub continuous_const).mul hT.cont
  have h1 : Filter.Tendsto (fun p₁ => (p₁ - c₁) * D p₁) (nhdsWithin c₂ (Set.Iio c₂))
      (nhds ((c₂ - c₁) * D c₂)) := (hcg.tendsto c₂).mono_left nhdsWithin_le_nhds
  have h2 : (fun p₁ => mbProfit D c₁ p₁ c₂) =ᶠ[nhdsWithin c₂ (Set.Iio c₂)]
      fun p₁ => (p₁ - c₁) * D p₁ := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact mbProfit_of_lt D hp
  exact (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).prodMk_nhds (h1.congr' h2.symm)

/-- **Exercise 5.1, conclusion (iv), the drastic case** (Tirole, p. 211, and the Answer,
p. 234). If `pᵐ` maximises firm 1's profit `(p − c₁)D(p)` and `pᵐ ≤ c₂`, firm 1 charges its
monopoly price "without worrying about firm 2's threat": `(pᵐ, p₂)` is a Bertrand equilibrium
under (5.1) for every `p₂ > pᵐ` with `p₂ ≥ c₂`, with profits `Πᵐ(c₁)` and `0`. If `pᵐ < c₂` is
the unique maximiser, `c₁ < c₂` and `D(c₂) > 0`, every Bertrand equilibrium in which firm 2 does
not price below its cost has `p₁ = pᵐ`, with these profits. -/
theorem exercise_5_1_iv_drastic {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ}
    (hmax : ∀ p, (p - c₁) * D p ≤ (pm - c₁) * D pm) (hpmc : pm ≤ c₂) :
    (∀ p₂, pm < p₂ → c₂ ≤ p₂ → IsBertrandEqm D c₁ c₂ pm p₂ ∧
      mbProfit D c₁ pm p₂ = (pm - c₁) * D pm ∧ mbProfit D c₂ p₂ pm = 0) ∧
    ((∀ p, p ≠ pm → (p - c₁) * D p < (pm - c₁) * D pm) → pm < c₂ → c₁ < c₂ → 0 < D c₂ →
      ∀ p₁ p₂, c₂ ≤ p₂ → IsBertrandEqm D c₁ c₂ p₁ p₂ →
        p₁ = pm ∧ mbProfit D c₁ p₁ p₂ = (pm - c₁) * D pm ∧ mbProfit D c₂ p₂ p₁ = 0) := by
  have hg0 : 0 ≤ (pm - c₁) * D pm := by have := hmax c₁; rwa [sub_self, zero_mul] at this
  constructor
  · intro p₂ hp₂ hc₂
    have hpr1 : mbProfit D c₁ pm p₂ = (pm - c₁) * D pm := mbProfit_of_lt D hp₂
    have hpr2 : mbProfit D c₂ p₂ pm = 0 := mbProfit_of_gt D hp₂
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hpr1, hpr2⟩
    · rw [hpr1]
      rcases lt_trichotomy b p₂ with hb | rfl | hb
      · rw [mbProfit_of_lt D hb]; exact hmax b
      · rw [mbProfit_self]
        have := hmax b
        rcases le_or_gt 0 ((b - c₁) * D b) with h0 | h0 <;> linarith
      · rw [mbProfit_of_gt D hb]; exact hg0
    · rw [hpr2]
      rcases le_or_gt b pm with hb | hb
      · exact mbProfit_nonpos hT.nonneg (by linarith) pm
      · rw [mbProfit_of_gt D hb]
  · intro huniq hpmc' h12 hD2 p₁ p₂ hc₂ h
    have hgpos : 0 < (pm - c₁) * D pm := by
      have := hmax c₂
      have : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
      linarith
    have hdev := h.1 pm
    rw [mbProfit_of_lt D (lt_of_lt_of_le hpmc' hc₂)] at hdev
    rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
    · rw [mbProfit_of_lt D h12'] at hdev ⊢
      have hp : p₁ = pm := by
        by_contra hne
        have := huniq p₁ hne
        linarith
      subst hp
      exact ⟨rfl, rfl, mbProfit_of_gt D h12'⟩
    · rw [mbProfit_self] at hdev
      have := hmax p₁
      linarith
    · rw [mbProfit_of_gt D h12'] at hdev
      linarith

/-- **Answer to Exercise 5.1, the monopoly-price case** (Tirole, p. 234): when `pᵐ(c₁) < c₂`,
firm 1 charges its monopoly price; this is `exercise_5_1_iv_drastic`, here for the linear demand
`D(p) = max{0, 10 − p}` with `c₁ = 1`, `c₂ = 8`, `pᵐ(c₁) = 11/2`: every Bertrand equilibrium in
which firm 2 does not price below cost has `p₁ = 11/2`, and `(11/2, 9)` is one. -/
theorem exercise_5_1_answer_e :
    IsBertrandEqm (bcLinDemand 10) 1 8 (11 / 2) 9 ∧
      ∀ p₁ p₂, 8 ≤ p₂ → IsBertrandEqm (bcLinDemand 10) 1 8 p₁ p₂ → p₁ = 11 / 2 := by
  have hval : ((11 : ℝ) / 2 - 1) * bcLinDemand 10 (11 / 2) = 81 / 4 := by
    simp only [bcLinDemand]; rw [max_eq_right (by norm_num)]; norm_num
  have hlt : ∀ p : ℝ, p ≠ 11 / 2 →
      (p - 1) * bcLinDemand 10 p < (11 / 2 - 1) * bcLinDemand 10 (11 / 2) := by
    intro p hp
    rw [hval]; simp only [bcLinDemand]
    have hsq : 0 < (p - 11 / 2) ^ 2 := by positivity
    rcases le_total (10 - p) 0 with h | h
    · rw [max_eq_left h]; norm_num
    · rw [max_eq_right h]; nlinarith
  have hmax : ∀ p : ℝ, (p - 1) * bcLinDemand 10 p ≤ (11 / 2 - 1) * bcLinDemand 10 (11 / 2) :=
    fun p => by
      rcases eq_or_ne p (11 / 2) with rfl | hp
      · exact le_rfl
      · exact (hlt p hp).le
  have hT := isTiroleDemand_bcLinDemand 10
  obtain ⟨hex, huniq⟩ := exercise_5_1_iv_drastic hT hmax (by norm_num : (11 : ℝ) / 2 ≤ 8)
  refine ⟨(hex 9 (by norm_num) (by norm_num)).1, fun p₁ p₂ hp₂ h => ?_⟩
  exact (huniq hlt (by norm_num) (by norm_num) (by simp [bcLinDemand]; norm_num) p₁ p₂ hp₂ h).1

/-- **Exercise 5.1, the strict hypotheses have an instance** (Tirole, p. 211). For
`D(p) = max{0, 10 − p}`, `c₁ = 1`, `c₂ = 2`, firm 1's profit is strictly increasing on
`[1, 11/2]` with `11/2 > c₂`, so `exercise_5_1_iii_no_eqm` applies: there is no Bertrand
equilibrium, and with ties to firm 1 the unique equilibrium with `p₂ ≥ c₂` is `(2, 2)`. -/
theorem exercise_5_1_iii_instance :
    (∀ p₁ p₂, ¬ IsBertrandEqm (bcLinDemand 10) 1 2 p₁ p₂) ∧
      IsNashPair (bcTieProfit₁ (bcLinDemand 10) 1) (bcTieProfit₂ (bcLinDemand 10) 2) 2 2 := by
  have hT := isTiroleDemand_bcLinDemand 10
  have hmono : StrictMonoOn (fun p => (p - 1) * bcLinDemand 10 p) (Set.Icc 1 (11 / 2)) := by
    intro p hp q hq hpq
    simp only [bcLinDemand]
    rw [max_eq_right (by linarith [hp.2]), max_eq_right (by linarith [hq.2])]
    nlinarith [hp.1, hq.2]
  have hD2 : 0 < bcLinDemand 10 2 := by simp [bcLinDemand]; norm_num
  refine ⟨exercise_5_1_iii_no_eqm (pm := 11 / 2) hT (by norm_num) hD2 (by norm_num) hmono, ?_⟩
  obtain ⟨hstrict, -⟩ :=
    bp_weak_of_strict (c₂ := 2) (pm := 11 / 2) hT.nonneg (by norm_num) (by norm_num) hmono
  refine (exercise_5_1_iii_tie hT (by norm_num) fun p hp => ?_).1
  rcases hp.lt_or_eq with hp | rfl
  · exact (hstrict p hp).le
  · exact le_rfl

/-- **Exercise 5.1, conclusions (iii)-(iv)** (Tirole, p. 211), summary in the non-drastic case
`c₂ < pᵐ(c₁)` (strict form). (a) Under (5.1) there is no exact Bertrand equilibrium. (b) With
ties to firm 1, both firms charge `c₂` in the unique equilibrium in which firm 2 does not price
below cost; firm 1 earns `(c₂ − c₁)D(c₂)`, firm 2 nothing. (c) Under (5.1), firm 1 "an `ε` below
`c₂`" and firm 2 at `c₂` form an `ε`-equilibrium with the same profits up to `ε`. -/
theorem exercise_5_1 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p₁ p₂, ¬ IsBertrandEqm D c₁ c₂ p₁ p₂) ∧
      (∀ p₁ p₂, c₂ ≤ p₂ → (IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) p₁ p₂ ↔
        p₁ = c₂ ∧ p₂ = c₂)) ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ IsEpsNashPair (mbProfit D c₁) (mbProfit D c₂) ε (c₂ - δ) c₂ ∧
        (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ (c₂ - δ) c₂ ∧ mbProfit D c₂ c₂ (c₂ - δ) = 0 := by
  obtain ⟨hstrict, -⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
  have hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂ := fun p hp => by
    rcases hp.lt_or_eq with hp | rfl
    · exact (hstrict p hp).le
    · exact le_rfl
  obtain ⟨hne, hv1, hv2, huniq⟩ := exercise_5_1_iii_tie hT h12 hweak
  refine ⟨exercise_5_1_iii_no_eqm hT h12 hD2 hpm hmono, fun p₁ p₂ hp₂ => ⟨fun h =>
    huniq pm hpm hmono hD2 p₁ p₂ hp₂ h, ?_⟩, hv1, hv2, fun ε hε => ?_⟩
  · rintro ⟨rfl, rfl⟩; exact hne
  · obtain ⟨δ, hδ, -, h1, h2, -, h3⟩ := exercise_5_1_iii_eps hT h12 hweak ε hε 1 one_pos
    exact ⟨δ, hδ, h1, h2, h3⟩

/-! ### Footnote 38: firms free to supply whatever demand they face -/

/-- Footnote 38's model (Tirole, p. 234): a firm facing demand `Dᵢ(pᵢ, pⱼ)` may serve any
quantity in `[0, Dᵢ]`; it serves all of it if `pᵢ ≥ cᵢ` and nothing otherwise, so its profit is
`max(pᵢ − cᵢ, 0)Dᵢ(pᵢ, pⱼ)` (unserved consumers do not turn to the rival). -/
noncomputable def freeProfit (D : ℝ → ℝ) (c p q : ℝ) : ℝ :=
  max (p - c) 0 * tieDemand D p q

/-- `freeProfit` is the optimal profit over the quantities the firm may supply. -/
theorem freeProfit_isGreatest {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c p q : ℝ) :
    IsGreatest ((fun s => (p - c) * s) '' Set.Icc 0 (tieDemand D p q)) (freeProfit D c p q) := by
  have ht := tieDemand_nonneg hnn p q
  unfold freeProfit
  constructor
  · rcases le_total 0 (p - c) with h | h
    · exact ⟨tieDemand D p q, ⟨ht, le_rfl⟩, by rw [max_eq_left h]⟩
    · exact ⟨0, ⟨le_rfl, ht⟩, by rw [max_eq_right h]; ring⟩
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases le_total 0 (p - c) with h | h
    · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_left hs1 h
    · rw [max_eq_right h, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg h hs0

theorem freeProfit_of_le {D : ℝ → ℝ} {c p : ℝ} (h : c ≤ p) (q : ℝ) :
    freeProfit D c p q = mbProfit D c p q := by
  unfold freeProfit mbProfit tieDemand; rw [max_eq_left (by linarith)]

theorem freeProfit_of_ge {D : ℝ → ℝ} {c p : ℝ} (h : p ≤ c) (q : ℝ) : freeProfit D c p q = 0 := by
  unfold freeProfit; rw [max_eq_right (by linarith), zero_mul]

theorem freeProfit_nonneg {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c p q : ℝ) :
    0 ≤ freeProfit D c p q :=
  mul_nonneg (le_max_right _ _) (tieDemand_nonneg hnn p q)

/-- **Footnote 38** (Tirole, p. 234). When firms are free to supply whatever demand they face
(`freeProfit`), the same result obtains under the assumption that firm 2 does not play a weakly
dominated strategy: (a) every price `p₂ ≤ c₂` is weakly dominated for firm 2; (b) if
`c₂ < pᵐ(c₁)` (strict form) there is no Nash equilibrium in which firm 2 prices above `c₂`;
(c) firm 1 guarantees a profit within any `ε` of `(c₂ − c₁)D(c₂)` against every `p₂ ≥ c₂`, and
earns at most `(c₂ − c₁)D(c₂)` whenever the market price is at most `c₂`. (d) Without the
refinement, `(c₁, c₁)` is a Nash equilibrium (firm 2 posting `c₁ < c₂` and supplying nothing), so
the assumption is needed. -/
theorem footnote_5_38 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p₂, p₂ ≤ c₂ → WeaklyDominated (bcGame ℝ (freeProfit D c₁) (freeProfit D c₂)) 1 p₂) ∧
      (∀ p₁ p₂, c₂ < p₂ → ¬ IsNashPair (freeProfit D c₁) (freeProfit D c₂) p₁ p₂) ∧
      (∀ ε, 0 < ε → ∃ p₁, ∀ p₂, c₂ ≤ p₂ → (c₂ - c₁) * D c₂ - ε < freeProfit D c₁ p₁ p₂) ∧
      (∀ p₁ p₂, min p₁ p₂ ≤ c₂ → freeProfit D c₁ p₁ p₂ ≤ (c₂ - c₁) * D c₂) ∧
      IsNashPair (freeProfit D c₁) (freeProfit D c₂) c₁ c₁ := by
  obtain ⟨hstrict, hgpos⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
  have hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂ := fun p hp => by
    rcases hp.lt_or_eq with hp | rfl
    · exact (hstrict p hp).le
    · exact le_rfl
  have hD1 : 0 < D c₁ := lt_of_lt_of_le hD2 (hT.anti h12.le)
  refine ⟨fun p₂ hp₂ => ?_, fun p₁ p₂ hp₂ h => ?_, fun ε hε => ?_, fun p₁ p₂ hmin => ?_, ?_⟩
  · -- (a) dominated by a price slightly above c₂
    rw [bcGame_weaklyDominated_one]
    obtain ⟨p, hp1, -, hp3⟩ := bp_positive_near hT.cont hD2 (lt_add_one c₂)
    refine ⟨p, fun r => ?_, p + 1, ?_⟩
    · rw [freeProfit_of_ge hp₂]; exact freeProfit_nonneg hT.nonneg _ _ _
    · rw [freeProfit_of_ge hp₂, freeProfit_of_le hp1.le, mbProfit_of_lt D (by linarith)]
      exact hp3
  · -- (b) no equilibrium with p₂ > c₂
    have hdev1 : (c₂ - c₁) * D c₂ ≤ freeProfit D c₁ p₁ p₂ := by
      have := h.1 c₂
      rwa [freeProfit_of_le h12.le, mbProfit_of_lt D hp₂] at this
    have hle : p₁ ≤ p₂ := by
      by_contra hgt
      have hgt : p₂ < p₁ := lt_of_not_ge hgt
      have : freeProfit D c₁ p₁ p₂ = 0 := by
        unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hgt.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hgt.ne'), mul_zero]
      linarith
    rcases le_or_gt p₁ c₁ with hp1 | hp1
    · rw [freeProfit_of_ge hp1] at hdev1; linarith
    rw [freeProfit_of_le hp1.le] at hdev1
    rcases hle.lt_or_eq with hlt | rfl
    · rw [mbProfit_of_lt D hlt] at hdev1
      rcases le_or_gt p₁ c₂ with hp1c | hp1c
      · set q := (p₁ + min p₂ pm) / 2 with hq
        have hm1 : p₁ < min p₂ pm := lt_min hlt (by linarith)
        have hq1 : p₁ < q := by rw [hq]; linarith
        have hq2 : q < p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
        have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
        have hinc := hmono ⟨hp1.le, by linarith⟩ ⟨by linarith, hq3⟩ hq1
        have := h.1 q
        rw [freeProfit_of_le (by linarith), freeProfit_of_le hp1.le, mbProfit_of_lt D hq2,
          mbProfit_of_lt D hlt] at this
        simp only at hinc
        linarith
      · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_positive_near hT.cont hD2 hp1c
        have := h.2 p
        rw [freeProfit_of_le hp1'.le, freeProfit_of_le hp₂.le, mbProfit_of_lt D hp2',
          mbProfit_of_gt D hlt] at this
        linarith
    · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_deviation hT.cont hT.nonneg hD1 hp1
      have := h.1 p
      rw [freeProfit_of_le hp1'.le, freeProfit_of_le hp1.le, mbProfit_of_lt D hp2',
        mbProfit_self] at this
      linarith
  · -- (c) the guarantee
    obtain ⟨p, hp1, -, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε (c₂ - c₁) (by linarith)
    refine ⟨p, fun p₂ hp₂ => ?_⟩
    have hpc : c₁ ≤ p := by linarith
    rw [freeProfit_of_le hpc, hp4 p₂ hp₂]
    exact hp3
  · -- (c') the upper bound
    rcases le_total c₁ p₁ with hp1 | hp1
    · rw [freeProfit_of_le hp1]
      exact (exercise_5_1_answer_b hT h12).2 hweak p₁ p₂ hmin
    · rw [freeProfit_of_ge hp1]; exact hgpos.le
  · -- (d) the equilibrium (c₁, c₁) in weakly dominated strategies
    refine ⟨fun b => ?_, fun b => ?_⟩
    · rw [freeProfit_of_ge le_rfl]
      rcases le_or_gt b c₁ with hb | hb
      · rw [freeProfit_of_ge hb]
      · unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hb.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hb.ne'), mul_zero]
    · rw [freeProfit_of_ge h12.le]
      rcases le_or_gt b c₁ with hb | hb
      · rw [freeProfit_of_ge (by linarith)]
      · unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hb.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hb.ne'), mul_zero]

/-! ### §5.2.1 The Edgeworth solution (pp. 211-212) -/

/-- **Claim, the Edgeworth solution** (Tirole, §5.2.1, p. 211). Suppose firm 1's capacity `k₁`
is smaller than `D(c)` and demand is continuous. At `(c, c)` both firms earn `0`. If firm 2
raises its price slightly to `p > c`, rationing sends some consumers to it: under any rationing
rule giving firm 2 at least `min{k₂, D(p) − k₁}` (efficient rationing gives exactly this), with
capacity `k₂ > 0`, firm 2 has a nonzero residual demand at a price above cost and a positive
profit. Hence `(c, c)` is not an equilibrium; in MWG's capacity-constrained pricing game
(`capProfit`, efficient rationing) this is `¬ IsCapNE`. -/
theorem claim_5_2_a {D : ℝ → ℝ} (hcont : Continuous D) {c k₁ k₂ : ℝ} (hk : k₁ < D c)
    (hk₂ : 0 < k₂) :
    (∀ s : ℝ → ℝ, (∀ p, c < p → min k₂ (D p - k₁) ≤ s p) → ∃ p, c < p ∧ 0 < (p - c) * s p) ∧
      capProfit D c k₂ k₁ c c = 0 ∧ ¬ IsCapNE D c k₁ k₂ c c := by
  have hev : ∀ᶠ p in nhds c, k₁ < D p := (hcont.tendsto c).eventually (lt_mem_nhds hk)
  have hev' : ∀ᶠ p in nhdsWithin c (Set.Ioi c), k₁ < D p := nhdsWithin_le_nhds hev
  obtain ⟨p, hp, hpc⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hpc : c < p := hpc
  have hmin : 0 < min k₂ (D p - k₁) := lt_min hk₂ (by linarith)
  refine ⟨fun s hs => ⟨p, hpc, mul_pos (sub_pos.2 hpc) (lt_of_lt_of_le hmin (hs p hpc))⟩,
    by unfold capProfit; ring, fun hne => ?_⟩
  have h2 := hne.2 p
  have h0 : capProfit D c k₂ k₁ c c = 0 := by unfold capProfit; ring
  rw [h0] at h2
  unfold capProfit at h2
  rw [capSales_gt hpc] at h2
  have : 0 < min k₂ (max (D p - k₁) 0) :=
    lt_min hk₂ (lt_max_of_lt_left (by linarith))
  have : 0 < (p - c) * min k₂ (max (D p - k₁) 0) := mul_pos (sub_pos.2 hpc) this
  linarith

end TIO.ShortRunPriceCompetition
