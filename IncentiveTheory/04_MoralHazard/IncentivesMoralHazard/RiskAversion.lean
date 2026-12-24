/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.LimitedLiability
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Insurance against efficiency

Laffont and Martimort, Section 4.5 (pp. 159-163) and Section 4.10 (p. 180). The agent is strictly
risk averse.

* `proposition_4_4`: if the utility levels (4.32)-(4.33) are available, they give the **unique**
  optimal contract inducing effort; both constraints bind and insurance is partial.
* `feasible_iff_of_deep`: with utility unbounded below effort can be induced exactly when the high
  level in (4.32) is available. `proposition_4_4_bounded_utility`: if utility is bounded below by an
  attained level above (4.33), the participation constraint is slack at the unique optimum;
  `no_optimum_of_open_levels`: if the bound is not attained there is no optimal contract.
* `equation_4_26_4_31`: the first-order conditions and the multipliers.
* `equation_4_36`, `proposition_4_5`: the second-best cost exceeds `h(ψ)`, so effort is induced
  less often. `proposition_4_5_risk_neutral`, `proposition_4_5_printed_false`: the comparison with a
  risk-neutral agent needs a normalization of `u`.
* `claim_4_10_reinsurance`: after effort is sunk the principal gains from full insurance.
-/

namespace Incentives.MoralHazard

/-- The chord of a convex function through `a < b`, prolonged, lies below the function. -/
theorem chord_le {L : Set ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ L h) {a b x : ℝ} (ha : a ∈ L)
    (hb : b ∈ L) (hab : a < b) (hx : x ∈ L) (hout : x ≤ a ∨ b ≤ x) :
    h a + (h b - h a) / (b - a) * (x - a) ≤ h x := by
  have hba := sub_pos.2 hab
  rcases hout with hxa | hxb
  · rcases hxa.lt_or_eq with hlt | rfl
    · have := hc.slope_mono_adjacent hx hb hlt hab
      rw [div_le_iff₀ (sub_pos.2 hlt)] at this
      linarith
    · simp
  · rcases hxb.lt_or_eq with hlt | rfl
    · have := hc.slope_mono_adjacent ha hx hab hlt
      rw [le_div_iff₀ (sub_pos.2 hlt)] at this
      have e : (h b - h a) / (b - a) * (b - a) = h b - h a := div_mul_cancel₀ _ hba.ne'
      nlinarith
    · rw [div_mul_cancel₀ _ hba.ne']; linarith

/-- The strict version for a strictly convex function. -/
theorem chord_lt {L : Set ℝ} {h : ℝ → ℝ} (hc : StrictConvexOn ℝ L h) {a b x : ℝ} (ha : a ∈ L)
    (hb : b ∈ L) (hab : a < b) (hx : x ∈ L) (hout : x < a ∨ b < x) :
    h a + (h b - h a) / (b - a) * (x - a) < h x := by
  have hba := sub_pos.2 hab
  rcases hout with hlt | hlt
  · have := hc.slope_strict_mono_adjacent hx hb hlt hab
    rw [div_lt_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · have := hc.slope_strict_mono_adjacent ha hx hab hlt
    rw [lt_div_iff₀ (sub_pos.2 hlt)] at this
    have e : (h b - h a) / (b - a) * (b - a) = h b - h a := div_mul_cancel₀ _ hba.ne'
    nlinarith

namespace Binary

variable {B : Binary} {U : Utility} {U0 : ℝ}

theorem binding_lt (B : Binary) (U0 : ℝ) : (B.binding U0).lo < (B.binding U0).hi := by
  linarith [B.binding_spread U0, B.spread_pos]

/-- The first-best utility level lies strictly between the two binding levels. -/
theorem binding_between (B : Binary) (U0 : ℝ) :
    (B.binding U0).lo < U0 + B.psi ∧ U0 + B.psi < (B.binding U0).hi := by
  have h1 := mul_pos B.p1_pos B.spread_pos
  have h2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  constructor <;> simp only [binding] <;> linarith

/-- The utility level after the high output is at least the binding one, in every
incentive-feasible contract. -/
theorem binding_hi_le {v : Pair} (h1 : v.mean B.p0 ≤ v.mean B.p1 - B.psi)
    (h2 : U0 ≤ v.mean B.p1 - B.psi) : (B.binding U0).hi ≤ v.hi := by
  have h1' := mul_le_mul_of_nonneg_left (level_ic_iff.1 h1) (sub_pos.2 B.p1_lt_one).le
  have e : v.mean B.p1 = v.hi - (1 - B.p1) * (v.hi - v.lo) := by unfold Pair.mean; ring
  simp only [binding]; linarith

/-- The binding contract, in transfers: `t̄ = h(U₀ + ψ + (1 - π₁) ψ / Δπ)` and
`t̲ = h(U₀ + ψ - π₁ ψ / Δπ)`. -/
noncomputable def bindingContract (B : Binary) (U : Utility) (U0 : ℝ) : Pair :=
  (B.binding U0).map U.h

/-- **The second-best cost (4.35)** (p. 161; (4.78) for another reservation utility). -/
noncomputable def secondBestCost (B : Binary) (U : Utility) (U0 : ℝ) : ℝ :=
  B.p1 * U.h (U0 + B.psi + (1 - B.p1) * (B.psi / B.dp)) +
    (1 - B.p1) * U.h (U0 + B.psi - B.p1 * (B.psi / B.dp))

theorem secondBestCost_eq : B.secondBestCost U U0 = (B.bindingContract U U0).mean B.p1 := rfl

/-- The core inequality: among utility levels satisfying (4.24)-(4.25) the binding ones are the
cheapest, and strictly so for a strictly convex `h`. -/
theorem binding_cheapest (hb : (B.binding U0).InSet U.levels) {v : Pair}
    (hv : B.LevelFeasible U U0 v) :
    B.secondBestCost U U0 ≤ (v.map U.h).mean B.p1 ∧
      (U.RiskAverse → (v.map U.h).mean B.p1 ≤ B.secondBestCost U U0 → v = B.binding U0) := by
  obtain ⟨hvL, h1, h2⟩ := hv
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hhi := binding_hi_le h1 h2
  have hab := B.binding_lt U0
  have hC : B.secondBestCost U U0 =
      B.p1 * U.h (B.binding U0).hi + (1 - B.p1) * U.h (B.binding U0).lo := rfl
  have hV : (v.map U.h).mean B.p1 = B.p1 * U.h v.hi + (1 - B.p1) * U.h v.lo := rfl
  set a := (B.binding U0).lo with ha
  set b := (B.binding U0).hi with hb'
  have hhb : U.h b ≤ U.h v.hi := (U.h_le_iff hb.1 hvL.1).2 hhi
  rcases lt_or_ge a v.lo with hlo | hlo
  · have hla : U.h a < U.h v.lo := (U.h_lt_iff hb.2 hvL.2).2 hlo
    have e1 := mul_le_mul_of_nonneg_left hhb hp.le
    have e2 := mul_lt_mul_of_pos_left hla hq
    rw [hC, hV]
    exact ⟨by linarith, fun _ h => absurd h (not_le.2 (by linarith))⟩
  · have hba := sub_pos.2 hab
    set s := (U.h b - U.h a) / (b - a) with hs
    have hspos : 0 < s := div_pos (sub_pos.2 ((U.h_lt_iff hb.2 hb.1).2 hab)) hba
    have hsm : s * (b - a) = U.h b - U.h a := div_mul_cancel₀ _ hba.ne'
    have hmean : a + B.p1 * (b - a) ≤ v.lo + B.p1 * (v.hi - v.lo) := by
      have e1 : a + B.p1 * (b - a) = U0 + B.psi := by
        have := B.binding_mean U0
        unfold Pair.mean at this; rw [← ha, ← hb'] at this; linarith
      have e2 : v.lo + B.p1 * (v.hi - v.lo) = v.mean B.p1 := by unfold Pair.mean; ring
      rw [e1, e2]; linarith
    have hsmean := mul_le_mul_of_nonneg_left hmean hspos.le
    have c1 := chord_le U.h_convex hb.2 hb.1 hab hvL.1 (Or.inr hhi)
    have c2 := chord_le U.h_convex hb.2 hb.1 hab hvL.2 (Or.inl hlo)
    rw [← hs] at c1 c2
    have hbase : B.p1 * U.h b + (1 - B.p1) * U.h a = U.h a + s * (B.p1 * (b - a)) := by
      linear_combination -B.p1 * hsm
    have m1 := mul_le_mul_of_nonneg_left c1 hp.le
    have m2 := mul_le_mul_of_nonneg_left c2 hq.le
    rw [hC, hV, hbase]
    refine ⟨by linarith, fun hU hle => ?_⟩
    have elo : v.lo = a := by
      by_contra hne
      have := chord_lt hU hb.2 hb.1 hab hvL.2 (Or.inl (lt_of_le_of_ne hlo hne))
      rw [← hs] at this
      have := mul_lt_mul_of_pos_left this hq
      linarith
    have ehi : v.hi = b := by
      by_contra hne
      have := chord_lt hU hb.2 hb.1 hab hvL.1 (Or.inr (lt_of_le_of_ne hhi (Ne.symm hne)))
      rw [← hs] at this
      have := mul_lt_mul_of_pos_left this hp
      linarith
    ext
    · exact ehi
    · exact elo

theorem binding_levelFeasible (hb : (B.binding U0).InSet U.levels) :
    B.LevelFeasible U U0 (B.binding U0) :=
  ⟨hb, (B.binding_constraints U0).1.le, (B.binding_constraints U0).2.ge⟩

/-- The binding contract is optimal for every agent, risk averse or not, whenever its utility
levels are available. -/
theorem binding_isCostMin (hb : (B.binding U0).InSet U.levels) :
    B.IsCostMin U U0 (B.bindingContract U U0) := by
  refine ⟨(binding_levelFeasible hb).contract, fun c hc => ?_⟩
  have := (binding_cheapest hb hc.levels).1
  rwa [map_h_map_u hc.1] at this

/-- **Proposition 4.4** (Laffont-Martimort, pp. 160-161). Let the agent be strictly risk averse,
with reservation utility `U₀`, and let the two utility levels in (4.32)-(4.33) be available. Then
among **all** incentive-feasible contracts there is exactly one that induces effort at least cost,
`t̄ = h(U₀ + ψ + (1 - π₁) ψ / Δπ)`, `t̲ = h(U₀ + ψ - π₁ ψ / Δπ)`. Both the incentive and the
participation constraint bind, and insurance is not full: `t̲ < h(U₀ + ψ) < t̄`. -/
theorem proposition_4_4 (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    B.IsCostMin U U0 (B.bindingContract U U0) ∧
    (∀ c, B.IsCostMin U U0 c → c = B.bindingContract U U0) ∧
    ((B.bindingContract U U0).map U.u).mean B.p0 =
      ((B.bindingContract U U0).map U.u).mean B.p1 - B.psi ∧
    ((B.bindingContract U U0).map U.u).mean B.p1 - B.psi = U0 ∧
    (B.bindingContract U U0).lo < U.h (U0 + B.psi) ∧
    U.h (U0 + B.psi) < (B.bindingContract U U0).hi := by
  have hmin := binding_isCostMin hb
  obtain ⟨b1, b2⟩ := B.binding_between U0
  have hm : U0 + B.psi ∈ U.levels := U.mem_of_between hb.2 hb.1 b1.le b2.le
  have e : (B.bindingContract U U0).map U.u = B.binding U0 := map_u_map_h hb
  refine ⟨hmin, fun c hc => ?_, by rw [e]; exact (B.binding_constraints U0).1,
    by rw [e]; exact (B.binding_constraints U0).2, (U.h_lt_iff hb.2 hm).2 b1,
    (U.h_lt_iff hm hb.1).2 b2⟩
  have h1 := hc.2 _ hmin.1
  rw [← secondBestCost_eq] at h1
  have := (binding_cheapest hb hc.1.levels).2 hU (by rwa [map_h_map_u hc.1.1])
  rw [← map_h_map_u hc.1.1, this]; rfl

/-- **Full insurance is not incentive compatible** (p. 160): no constant payment induces effort. -/
theorem claim_4_full_insurance (t : ℝ) : ¬ B.IC U (Pair.const t) := by
  intro h
  have e : (Pair.const t).map U.u = Pair.const (U.u t) := rfl
  unfold IC at h
  rw [e, Pair.mean_const, Pair.mean_const] at h
  linarith [B.psi_pos]

/-- **When effort can be induced at all.** With utility unbounded below, an incentive-feasible
contract exists if and only if the high level `U₀ + ψ + (1 - π₁) ψ / Δπ` is available. For a utility
bounded above, such as `caraUtility`, this fails when `ψ / Δπ` is large. -/
theorem feasible_iff_of_deep (hd : U.DeepPunishment) :
    (∃ c, B.IncentiveFeasible U U0 c) ↔ (B.binding U0).hi ∈ U.levels := by
  constructor
  · rintro ⟨c, hc⟩
    have hv := hc.levels
    exact hd.mem hv.1.1 (binding_hi_le hv.2.1 hv.2.2)
  · intro h
    exact ⟨_, (binding_levelFeasible ⟨h, hd.mem h (B.binding_lt U0).le⟩).contract⟩

/-- **Proposition 4.4 with utility bounded below** (the hypothesis missing on p. 160). Suppose there
is a lowest utility level `l`, higher than the level (4.33), and `l + ψ / Δπ` is available. Then the
unique optimal contract pays `h(l)` after the low output and `h(l + ψ / Δπ)` after the high one.
The incentive constraint binds, but the participation constraint does **not**: the agent keeps the
rent `l + π₀ ψ / Δπ - U₀ > 0`, as under limited liability. -/
theorem proposition_4_4_bounded_utility {l : ℝ} (hl : l ∈ U.levels) (hmin : ∀ v ∈ U.levels, l ≤ v)
    (hhi : l + B.psi / B.dp ∈ U.levels) (hgt : (B.binding U0).lo < l) :
    let c : Pair := ⟨U.h (l + B.psi / B.dp), U.h l⟩
    B.IsCostMin U U0 c ∧ (∀ c', B.IsCostMin U U0 c' → c' = c) ∧
      (c.map U.u).mean B.p0 = (c.map U.u).mean B.p1 - B.psi ∧
      (c.map U.u).mean B.p1 - B.psi = l + B.p0 / B.dp * B.psi ∧
      U0 < (c.map U.u).mean B.p1 - B.psi := by
  intro c
  have hk : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have hcu : c.map U.u = ⟨l + B.psi / B.dp, l⟩ := by
    ext
    · exact U.u_h _ hhi
    · exact U.u_h _ hl
  have e1 : (c.map U.u).mean B.p1 - B.psi = l + B.p0 / B.dp * B.psi := by
    rw [hcu]; simp only [Pair.mean]
    rw [show B.p0 / B.dp * B.psi = B.p0 * (B.psi / B.dp) by ring]
    linear_combination hk
  have e0 : (c.map U.u).mean B.p0 = (c.map U.u).mean B.p1 - B.psi := by
    rw [e1, hcu]; simp only [Pair.mean]; ring
  have hrent : U0 < (c.map U.u).mean B.p1 - B.psi := by
    rw [e1, show B.p0 / B.dp * B.psi = B.p0 * (B.psi / B.dp) by ring]
    simp only [binding] at hgt
    linarith
  have hf : B.IncentiveFeasible U U0 c := ⟨⟨U.h_mem _ hhi, U.h_mem _ hl⟩, e0.le, hrent.le⟩
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hlow : ∀ c', B.IncentiveFeasible U U0 c' → c.lo ≤ c'.lo ∧ c.hi ≤ c'.hi := by
    intro c' hc'
    have hv := hc'.levels
    have h1 := hmin _ hv.1.2
    have h2 := level_ic_iff.1 hv.2.1
    rw [← U.h_u _ hc'.1.2, ← U.h_u _ hc'.1.1]
    exact ⟨(U.h_le_iff hl hv.1.2).2 h1, (U.h_le_iff hhi hv.1.1).2 (by linarith)⟩
  refine ⟨⟨hf, fun c' hc' => ?_⟩, fun c' hc' => ?_, e0, e1, hrent⟩
  · obtain ⟨h1, h2⟩ := hlow c' hc'
    unfold Pair.mean
    linarith [mul_le_mul_of_nonneg_left h1 hq.le, mul_le_mul_of_nonneg_left h2 hp.le]
  · obtain ⟨h1, h2⟩ := hlow c' hc'.1
    have h3 := hc'.2 c hf
    unfold Pair.mean at h3
    have m1 := mul_le_mul_of_nonneg_left h1 hq.le
    have m2 := mul_le_mul_of_nonneg_left h2 hp.le
    ext
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hp) h2
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hq) h1

/-- **Non-existence.** If the utility levels have no least element and the level (4.33) is not
available, no contract induces effort at least cost: every incentive-feasible contract can be made
cheaper. -/
theorem no_optimum_of_open_levels (hopen : ∀ v ∈ U.levels, ∃ w ∈ U.levels, w < v)
    (hlo : (B.binding U0).lo ∉ U.levels) (c : Pair) : ¬ B.IsCostMin U U0 c := by
  intro hc
  have hv := hc.1.levels
  set v := c.map U.u with hvdef
  have hhi := binding_hi_le hv.2.1 hv.2.2
  have hgt : (B.binding U0).lo < v.lo := by
    by_contra hcon
    exact hlo (U.mem_of_between hv.1.2 hv.1.1 (not_lt.1 hcon)
      ((B.binding_lt U0).le.trans hhi))
  have hsp := mul_le_mul_of_nonneg_left (level_ic_iff.1 hv.2.1) B.p1_pos.le
  have hslack : U0 < v.mean B.p1 - B.psi := by
    have e : v.mean B.p1 = v.lo + B.p1 * (v.hi - v.lo) := by unfold Pair.mean; ring
    simp only [binding] at hgt
    linarith
  obtain ⟨w, hw, hwv⟩ := hopen _ hv.1.2
  set ε := min (v.lo - w) (v.mean B.p1 - B.psi - U0) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 hwv) (sub_pos.2 hslack)
  have hε1 : ε ≤ v.lo - w := min_le_left _ _
  have hε2 : ε ≤ v.mean B.p1 - B.psi - U0 := min_le_right _ _
  have hlohi : v.lo < v.hi := by linarith [level_ic_iff.1 hv.2.1, B.spread_pos]
  have m1 : v.hi - ε ∈ U.levels := U.mem_of_between hw hv.1.1 (by linarith) (by linarith)
  have m2 : v.lo - ε ∈ U.levels := U.mem_of_between hw hv.1.2 (by linarith) (by linarith)
  have hmean : ∀ p : ℝ, (⟨v.hi - ε, v.lo - ε⟩ : Pair).mean p = v.mean p - ε := by
    intro p; unfold Pair.mean; ring
  have hf : B.LevelFeasible U U0 ⟨v.hi - ε, v.lo - ε⟩ :=
    ⟨⟨m1, m2⟩, by rw [hmean, hmean]; linarith [hv.2.1], by rw [hmean]; linarith⟩
  have := hc.2 _ hf.contract
  rw [← map_h_map_u hc.1.1, ← hvdef] at this
  have l1 := (U.h_lt_iff m1 hv.1.1).2 (by linarith : v.hi - ε < v.hi)
  have l2 := (U.h_lt_iff m2 hv.1.2).2 (by linarith : v.lo - ε < v.lo)
  simp only [Pair.mean, Pair.map] at this
  linarith [mul_lt_mul_of_pos_left l1 B.p1_pos,
    mul_lt_mul_of_pos_left l2 (sub_pos.2 B.p1_lt_one)]

/-- **The first-order conditions (4.26)-(4.31)** (p. 160). At the optimal contract, with interior
utility levels, the multipliers `μ = π₁ / u'(t̄) + (1 - π₁) / u'(t̲)` (4.30) and
`λ = π₁ (1 - π₁) / Δπ (1 / u'(t̄) - 1 / u'(t̲))` (4.31) are strictly positive and satisfy
(4.26)-(4.29). -/
theorem equation_4_26_4_31 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hb : (B.binding U0).InSet (interior U.levels)) :
    let c := B.bindingContract U U0
    let mu := B.p1 / du c.hi + (1 - B.p1) / du c.lo
    let lam := B.p1 * (1 - B.p1) / B.dp * (1 / du c.hi - 1 / du c.lo)
    0 < mu ∧ 0 < lam ∧
      -B.p1 / du c.hi + lam * B.dp + mu * B.p1 = 0 ∧
      -(1 - B.p1) / du c.lo - lam * B.dp + mu * (1 - B.p1) = 0 ∧
      1 / du c.hi = mu + lam * (B.dp / B.p1) ∧
      1 / du c.lo = mu - lam * (B.dp / (1 - B.p1)) := by
  intro c mu lam
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have h1 := Utility.inv_marginal_pos hdu hb.1
  have h2 := Utility.inv_marginal_pos hdu hb.2
  have h3 := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt U0)
  have hmu : mu = B.p1 * (1 / du c.hi) + (1 - B.p1) * (1 / du c.lo) := by simp only [mu]; ring
  have hla : lam * B.dp = B.p1 * (1 - B.p1) * (1 / du c.hi - 1 / du c.lo) := by
    simp only [lam]; field_simp
  change 0 < 1 / du c.hi at h1
  change 0 < 1 / du c.lo at h2
  change 1 / du c.lo < 1 / du c.hi at h3
  have e1 : lam * (B.dp / B.p1) = (1 - B.p1) * (1 / du c.hi - 1 / du c.lo) := by
    rw [← mul_div_assoc, hla]; field_simp
  have e2 : lam * (B.dp / (1 - B.p1)) = B.p1 * (1 / du c.hi - 1 / du c.lo) := by
    rw [← mul_div_assoc, hla]; field_simp
  refine ⟨by rw [hmu]; exact add_pos (mul_pos hp h1) (mul_pos hq h2),
    mul_pos (div_pos (mul_pos hp hq) hd) (sub_pos.2 h3), ?_, ?_, ?_, ?_⟩
  · rw [hla, hmu]; ring
  · rw [hla, hmu]; ring
  · rw [e1, hmu]; ring
  · rw [e2, hmu]; ring

/-- **(4.27) as printed** (p. 160) has `μ π₁` where `μ (1 - π₁)` is meant in its first expression.
With the multipliers of `equation_4_26_4_31` the printed expression equals `μ (2 π₁ - 1)`, which
is zero only if `π₁ = 1/2`. -/
theorem equation_4_27_printed_false (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hb : (B.binding U0).InSet (interior U.levels)) (hp : B.p1 ≠ 1 / 2) :
    let c := B.bindingContract U U0
    let mu := B.p1 / du c.hi + (1 - B.p1) / du c.lo
    let lam := B.p1 * (1 - B.p1) / B.dp * (1 / du c.hi - 1 / du c.lo)
    0 ≠ -(1 - B.p1) / du c.lo - lam * B.dp + mu * B.p1 := by
  intro c mu lam h
  obtain ⟨h1, -, -, h4, -, -⟩ := equation_4_26_4_31 hU hdu hb
  have : mu * (2 * B.p1 - 1) = 0 := by
    change -(1 - B.p1) / du c.lo - lam * B.dp + mu * (1 - B.p1) = 0 at h4
    linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (show 0 < mu from h1).ne'
  · exact hp (by linarith)

/-- **(4.34)-(4.36)** (p. 161). The second-best cost strictly exceeds the first-best cost
`h(U₀ + ψ)`: the agent receives a risk premium. Equivalently the utility of the expected transfer
exceeds the expected utility `U₀ + ψ`. -/
theorem equation_4_34 (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    U.h (U0 + B.psi) < B.secondBestCost U U0 ∧
      U0 + B.psi < U.u ((B.bindingContract U U0).mean B.p1) := by
  have h := hU.jensen_pair_lt B.p1_pos B.p1_lt_one hb (B.binding_lt U0).ne'
  rw [B.binding_mean] at h
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have hT : (B.bindingContract U U0).mean B.p1 ∈ U.transfers :=
    U.transfers_convex (U.h_mem _ hb.1) (U.h_mem _ hb.2) B.p1_pos.le
      (sub_pos.2 B.p1_lt_one).le (by ring)
  refine ⟨h, ?_⟩
  rw [← U.h_lt_iff hm (U.u_mem _ hT), U.h_u _ hT]
  exact h

/-- **(4.36)** (p. 161), with reservation utility `U₀`: effort is second-best optimal exactly when
`Δπ ΔS ≥ C^SB - h(U₀)`; in the book `U₀ = 0` and `h(0) = 0`. -/
theorem equation_4_36 (hl0 : U0 ∈ U.levels) (hb : (B.binding U0).InSet U.levels) (S : Pair) :
    ((∃ c, B.IsSecondBest U U0 S true c) ↔ B.secondBestCost U U0 - U.h U0 ≤ B.benefit S) ∧
    ((∃ c, B.IsSecondBest U U0 S false c) ↔ B.benefit S ≤ B.secondBestCost U U0 - U.h U0) := by
  have := second_best_effort hl0 (binding_isCostMin hb) S
  exact ⟨this.1, this.2.1⟩

/-- **Proposition 4.5** (Laffont-Martimort, p. 162; Figure 4.4), made precise for one strictly
risk-averse agent with observable and with unobservable effort. Second-best optimal effort is
first-best optimal. If the benefit lies strictly between `C^FB - h(U₀)` and `C^SB - h(U₀)`, effort 1
is the only first-best effort and effort 0 the only second-best effort, and such benefits exist.
Whenever effort is induced the agent bears risk. -/
theorem proposition_4_5 (hU : U.RiskAverse) (hl0 : U0 ∈ U.levels)
    (hb : (B.binding U0).InSet U.levels) :
    (∀ S, (∃ c, B.IsSecondBest U U0 S true c) → ∃ c, B.IsFirstBest U U0 S true c) ∧
    (∀ S, U.h (U0 + B.psi) - U.h U0 < B.benefit S →
      B.benefit S < B.secondBestCost U U0 - U.h U0 →
      (∀ e c, B.IsFirstBest U U0 S e c → e = true) ∧
      ∀ e c, B.IsSecondBest U U0 S e c → e = false) ∧
    (∃ S, U.h (U0 + B.psi) - U.h U0 < B.benefit S ∧
      B.benefit S < B.secondBestCost U U0 - U.h U0) ∧
    (∀ S c, B.IsSecondBest U U0 S true c → c.lo < c.hi) := by
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have hsb := fun S => equation_4_36 hl0 hb S
  have hfb := fun S => (first_best_effort (B := B) hl0 hm S).2.2
  have hgap := (equation_4_34 hU hb).1
  refine ⟨fun S h => ?_, fun S h1 h2 => ⟨fun e c hc => ?_, fun e c hc => ?_⟩, ?_, fun S c hc => ?_⟩
  · rw [(hfb S).1]; linarith [(hsb S).1.1 h]
  · cases e
    · exact absurd ((hfb S).2.1 ⟨c, hc⟩) (not_le.2 h1)
    · rfl
  · cases e
    · rfl
    · exact absurd ((hsb S).1.1 ⟨c, hc⟩) (not_le.2 h2)
  · obtain ⟨x, hx1, hx2⟩ := exists_between
      (show U.h (U0 + B.psi) - U.h U0 < B.secondBestCost U U0 - U.h U0 by linarith)
    refine ⟨⟨x / B.dp, 0⟩, ?_⟩
    have : B.benefit ⟨x / B.dp, 0⟩ = x := by
      unfold Binary.benefit; rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    rw [this]; exact ⟨hx1, hx2⟩
  · have hc' := (B.induces_true_iff U U0 c).1 hc.1
    have := level_ic_iff.1 hc'.levels.2.1
    have hsp := B.spread_pos
    exact (U.u_strictMono.lt_iff_lt hc'.1.2 hc'.1.1).1
      (show (c.map U.u).lo < (c.map U.u).hi by linarith)

/-- **Proposition 4.5, "than with risk neutrality"** (p. 162). With `U₀ = 0`, `u(0) = 0` and
`h(ψ) ≥ ψ` (true when `u'(0) = 1`, as for `logUtility`, `caraUtility` and the quadratic example),
the risk-averse agent is induced to work less often than a risk-neutral agent with the same
disutility. -/
theorem proposition_4_5_risk_neutral (hU : U.RiskAverse) (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) (hh : B.psi ≤ U.h B.psi) :
    B.psi < B.secondBestCost U 0 ∧
    ∀ S, (∃ c, B.IsSecondBest U 0 S true c) → ∃ c, B.IsSecondBest riskNeutral 0 S true c := by
  have hgap := (equation_4_34 hU hb).1
  rw [zero_add] at hgap
  refine ⟨by linarith, fun S h => ?_⟩
  have h1 := (equation_4_36 hn.zero_level hb S).1.1 h
  rw [hn.h_zero] at h1
  rw [(second_best_effort (Set.mem_univ _) (rn_binding_cost_min B 0).1 S).1, B.binding_mean]
  simp only [riskNeutral, id]; linarith

/-- **Renegotiation after effort** (Section 4.10, p. 180). Once effort is sunk, the principal can
replace the optimal contract by the constant payment `h(U₀ + ψ)`, which gives the agent the same
expected utility and costs strictly less. If the agent foresees this full insurance, effort is not
incentive compatible. -/
theorem claim_4_10_reinsurance (hU : U.RiskAverse) (hb : (B.binding U0).InSet U.levels) :
    U.u (U.h (U0 + B.psi)) = ((B.bindingContract U U0).map U.u).mean B.p1 ∧
      U.h (U0 + B.psi) < (B.bindingContract U U0).mean B.p1 ∧
      ¬ B.IC U (Pair.const (U.h (U0 + B.psi))) := by
  have hm : U0 + B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between U0
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  have e : (B.bindingContract U U0).map U.u = B.binding U0 := map_u_map_h hb
  exact ⟨by rw [e, B.binding_mean, U.u_h _ hm], (equation_4_34 hU hb).1,
    claim_4_full_insurance _⟩

end Binary

/-- A change of units: `k u(t)` with `k > 0` represents the same preferences over money. -/
noncomputable def Utility.scale (U : Utility) (k : ℝ) (hk : 0 < k) : Utility where
  transfers := U.transfers
  levels := {v | v / k ∈ U.levels}
  u := fun t => k * U.u t
  h := fun v => U.h (v / k)
  transfers_convex := U.transfers_convex
  u_mem := fun t ht => by
    simpa [mul_div_cancel_left₀ _ hk.ne'] using U.u_mem t ht
  h_mem := fun v hv => U.h_mem _ hv
  h_u := fun t ht => by rw [mul_div_cancel_left₀ _ hk.ne', U.h_u t ht]
  u_h := fun v hv => by rw [U.u_h _ hv, mul_div_cancel₀ _ hk.ne']
  h_strictMono := fun _ hv _ hw hvw => U.h_strictMono hv hw (div_lt_div_of_pos_right hvw hk)
  h_convex := by
    refine ⟨fun v hv w hw a b ha hb hab => ?_, fun v hv w hw a b ha hb hab => ?_⟩
    · have := U.levels_convex hv hw ha hb hab
      simp only [smul_eq_mul, Set.mem_ofPred_eq] at this ⊢
      rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]
    · have := U.h_convex.2 hv hw ha hb hab
      simp only [smul_eq_mul] at this ⊢
      rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]

theorem Utility.scale_riskAverse {U : Utility} (hU : U.RiskAverse) {k : ℝ} (hk : 0 < k) :
    (U.scale k hk).RiskAverse := by
  refine ⟨(U.scale k hk).levels_convex, fun v hv w hw hvw a b ha hb hab => ?_⟩
  have hne : v / k ≠ w / k := fun h => hvw ((div_left_inj' hk.ne').1 h)
  have := hU.2 hv hw hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  change U.h ((a * v + b * w) / k) < _
  rwa [show (a * v + b * w) / k = a * (v / k) + b * (w / k) by ring]

/-- **Proposition 4.5, "than with risk neutrality", fails without a normalization of `u`**
(p. 162). With `u(t) = 10 log(1 + t)`, `π₀ = 1/4`, `π₁ = 1/2` and `ψ = 1`, there are returns for
which the risk-averse agent is optimally induced to work and a risk-neutral agent with the same
disutility is not. -/
theorem proposition_4_5_printed_false :
    let U := logUtility.scale 10 (by norm_num)
    let B := Binary.instanceA
    U.RiskAverse ∧ U.Normalized ∧ ∃ S, (∃ c, B.IsSecondBest U 0 S true c) ∧
      ¬ ∃ c, B.IsSecondBest riskNeutral 0 S true c := by
  intro U B
  have hn : U.Normalized := ⟨logUtility_normalized.1, by
    change 10 * logUtility.u 0 = 0; rw [logUtility_normalized.2, mul_zero]⟩
  have hb : (B.binding 0).InSet U.levels := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hdp : B.dp = 1 / 4 := by simp only [B, Binary.dp, Binary.instanceA]; norm_num
  have hC : B.secondBestCost U 0 < 1 := by
    have h1 : Real.exp (3 / 10) < 2.7182818286 :=
      (Real.exp_lt_exp.2 (by norm_num)).trans Real.exp_one_lt_d9
    have h2 : Real.exp (-1 / 10) < 1 := (Real.exp_lt_exp.2 (by norm_num)).trans_eq Real.exp_zero
    have : B.secondBestCost U 0 =
        1 / 2 * (Real.exp (3 / 10) - 1) + 1 / 2 * (Real.exp (-1 / 10) - 1) := by
      unfold Binary.secondBestCost
      rw [hdp]
      simp only [B, Binary.instanceA, U, Utility.scale, logUtility]
      norm_num
    rw [this]; linarith
  refine ⟨Utility.scale_riskAverse logUtility_riskAverse _, hn,
    ⟨B.secondBestCost U 0 / B.dp, 0⟩, ?_, ?_⟩
  · rw [(Binary.equation_4_36 hn.zero_level hb _).1, hn.h_zero]
    unfold Binary.benefit
    rw [sub_zero, sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
  · rw [(Binary.second_best_effort (Set.mem_univ _) (rn_binding_cost_min B 0).1 _).1,
      B.binding_mean]
    unfold Binary.benefit
    rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    simp only [riskNeutral, id, B, Binary.instanceA] at hC ⊢
    linarith

/-- **An instance of Proposition 4.4** with `u(t) = log(1 + t)`: every utility level is available,
so the hypotheses hold for every technology and every reservation utility. -/
theorem proposition_4_4_instance (B : Binary) (U0 : ℝ) :
    logUtility.RiskAverse ∧ (B.binding U0).InSet (interior logUtility.levels) ∧
      B.IsCostMin logUtility U0 (B.bindingContract logUtility U0) := by
  have h : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  exact ⟨logUtility_riskAverse, ⟨h _, h _⟩,
    Binary.binding_isCostMin ⟨interior_subset (h _), interior_subset (h _)⟩⟩

/-- The cost (4.35) with `u(t) = log(1 + t)`. -/
theorem secondBestCost_log (B : Binary) (U0 : ℝ) : B.secondBestCost logUtility U0 =
    B.p1 * Real.exp (B.binding U0).hi + (1 - B.p1) * Real.exp (B.binding U0).lo - 1 := by
  simp only [Binary.secondBestCost, Binary.binding, logUtility]; ring

end Incentives.MoralHazard
