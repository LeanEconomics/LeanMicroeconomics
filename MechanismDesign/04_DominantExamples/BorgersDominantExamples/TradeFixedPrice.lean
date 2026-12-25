/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.TradeCanonical

/-!
# Bilateral trade with an exactly balanced budget: fixed prices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.4.4 (pp. 92-93), and the
reference to Hagerty and Rogerson in Section 4.5 (p. 93).

* `proposition_4_12`: a deterministic mechanism for which the set of trading types is closed is
  dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
  balanced iff there is never trade and no transfer, or there is a fixed price at which the good is
  traded iff both agree. The book omits the proof.
* `proposition_4_12_general`: the exact characterisation without closedness. The price is still
  fixed, but indifferent types may refuse to trade. `proposition_4_12_closed_needed`: Proposition
  4.12 is false without closedness.
* `claim_4_4_canonical_balanced`: a canonical mechanism is exactly balanced only in degenerate
  cases.
* `claim_4_4_weak_balance`: if the designer may keep a surplus, other mechanisms are possible, but
  none of them creates larger gains from trade than some fixed price, at any type vector.
* `claim_4_4_pivot_deficit`, `claim_4_4_efficient_weak_balance`: the pivot mechanism has a deficit,
  and so has every other mechanism with a first-best rule, if the type intervals overlap.
-/

namespace Borgers.DominantExamples

open Filter Topology
open Borgers.BayesianExamples (TradeMechanism tradePrices tradePostedPrice)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### The transfers -/

/-- In an ex post individually rational and exactly balanced mechanism the utilities are
nonnegative, the transfer is the same for both traders, and it lies between `θ_S q` and `θ_B q`. In
particular there is no transfer without trade. -/
theorem trade_transfer_bounds (hIR : IsExPostIR lo hi M.toDirect)
    (hB : ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ) {s b : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    M.tB ![s, b] = M.tS ![s, b] ∧
      s * M.q ![s, b] ≤ M.tS ![s, b] ∧ M.tS ![s, b] ≤ b * M.q ![s, b] := by
  have h1 := hB _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
  obtain ⟨h2, h3⟩ := isExPostIR_trade_iff.1 hIR s hs b hb
  exact ⟨h1, h2, h1 ▸ h3⟩

/-- All trades take place at the same price: if `(s, b)` and `(s', b')` trade, they pay the same.
The seller `s` could report `s'` if the buyer is `b`, and the buyer `b` could report `b'`. -/
theorem trade_price_unique (hq : IsDeterministicTrade lo hi M) (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect) (hB : ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ)
    {s b s' b' : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1))
    (hs' : s' ∈ Set.Icc (lo 0) (hi 0)) (hb' : b' ∈ Set.Icc (lo 1) (hi 1))
    (h : M.q ![s, b] = 1) (h' : M.q ![s', b'] = 1) : M.tS ![s, b] = M.tS ![s', b'] := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hmono : ∀ {s b s' b' : ℝ}, s ∈ Set.Icc (lo 0) (hi 0) → b ∈ Set.Icc (lo 1) (hi 1) →
      s' ∈ Set.Icc (lo 0) (hi 0) → b' ∈ Set.Icc (lo 1) (hi 1) → M.q ![s, b] = 1 → s' ≤ s → b ≤ b' →
      M.q ![s', b'] = 1 ∧ M.tS ![s', b'] = M.tS ![s, b] := by
    intro s b s' b' hs hb hs' hb' h h1 h2
    have step1 : M.q ![s', b] = 1 ∧ M.tS ![s', b] = M.tS ![s, b] := by
      have a1 := i0 b hb s' hs' s hs
      have a2 := i0 b hb s hs s' hs'
      have a3 := (trade_transfer_bounds hIR hB hs hb).2.1
      have a4 := (trade_transfer_bounds hIR hB hs' hb).2
      rw [h] at a1 a2 a3
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩) with a5 | a5
      · rw [a5] at a1 a2 a4
        have e : M.tS ![s', b] = 0 := le_antisymm (by linarith [a4.2]) (by linarith [a4.1])
        have : s' = s := by linarith
        rw [this] at a5
        exact absurd (a5.symm.trans h) zero_ne_one
      · rw [a5] at a1 a2
        exact ⟨a5, by linarith⟩
    have a1 := i1 s' hs' b' hb' b hb
    have a2 := i1 s' hs' b hb b' hb'
    obtain ⟨e1, -, a3⟩ := trade_transfer_bounds hIR hB hs' hb
    obtain ⟨e2, a4⟩ := trade_transfer_bounds hIR hB hs' hb'
    rw [step1.1, e1, e2] at a1 a2
    rw [step1.1] at a3
    rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb'⟩) with a5 | a5
    · rw [a5] at a1 a2 a4
      have : b' = b := by linarith [a4.1, a4.2]
      rw [this] at a5
      exact absurd (a5.symm.trans step1.1) zero_ne_one
    · rw [a5] at a1 a2
      exact ⟨a5, by linarith [step1.2]⟩
  have hsm : min s s' ∈ Set.Icc (lo 0) (hi 0) :=
    ⟨le_min hs.1 hs'.1, (min_le_left _ _).trans hs.2⟩
  have hbm : max b b' ∈ Set.Icc (lo 1) (hi 1) :=
    ⟨hb.1.trans (le_max_left _ _), max_le hb.2 hb'.2⟩
  rw [← (hmono hs hb hsm hbm h (min_le_left _ _) (le_max_left _ _)).2,
    (hmono hs' hb' hsm hbm h' (min_le_right _ _) (le_max_right _ _)).2]

/-! ### Proposition 4.12 -/

/-- The mechanism trades at the fixed price `p`, and only types that do not lose by it trade. If a
seller below `p` trades with a buyer `b`, all sellers below `p` trade with `b` (`seller`), and
similarly for the buyers above `p`. So the decision to trade is the consent of both, where a trader
whose value is `p` may refuse. -/
structure IsFixedPriceTrade (lo hi : Fin 2 → ℝ) (p : ℝ) (M : TradeMechanism) : Prop where
  transfers : ∀ θ, IsTypeProfile lo hi θ → M.tS θ = p * M.q θ ∧ M.tB θ = p * M.q θ
  willing : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1
  seller : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
    ∀ s' ∈ Set.Icc (lo 0) (hi 0), s' < p → M.q ![s', b] = 1
  buyer : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
    ∀ b' ∈ Set.Icc (lo 1) (hi 1), p < b' → M.q ![s, b'] = 1

/-- **Proposition 4.12 without closedness.** A direct mechanism with a deterministic trading rule is
dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
balanced iff it trades at a fixed price in the sense of `IsFixedPriceTrade`. The mechanism without
trade is included. -/
theorem proposition_4_12_general (hq : IsDeterministicTrade lo hi M) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      IsExactlyBalanced lo hi M.toDirect fun _ => 0) ↔ ∃ p, IsFixedPriceTrade lo hi p M := by
  rw [isBalanced_trade_iff]
  constructor
  · rintro ⟨hIC, hIR, hB⟩
    obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
    by_cases hne : ∃ s ∈ Set.Icc (lo 0) (hi 0), ∃ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1
    · obtain ⟨s₀, hs₀, b₀, hb₀, h₀⟩ := hne
      have hp : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
          M.tS ![s, b] = M.tS ![s₀, b₀] := fun s hs b hb h =>
        trade_price_unique hq hIC hIR hB hs hb hs₀ hb₀ h h₀
      set p := M.tS ![s₀, b₀]
      have h0 : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 0 →
          M.tS ![s, b] = 0 := fun s hs b hb h => by
        obtain ⟨-, a1, a2⟩ := trade_transfer_bounds hIR hB hs hb
        rw [h] at a1 a2
        exact le_antisymm (by linarith) (by linarith)
      refine ⟨p, ⟨fun θ hθ => ?_, fun θ hθ h => ?_, fun s hs b hb h s' hs' hlt => ?_,
        fun s hs b hb h b' hb' hlt => ?_⟩⟩
      · rw [hB θ hθ, and_self]
        rcases hq θ hθ with h | h
        · rw [h, mul_zero]
          have := h0 _ (hθ 0) _ (hθ 1)
          rw [trade_eta] at this
          exact this h
        · rw [h, mul_one]
          have := hp _ (hθ 0) _ (hθ 1)
          rw [trade_eta] at this
          exact this h
      · have h1 := (trade_transfer_bounds hIR hB (hθ 0) (hθ 1)).2
        have h2 := hp _ (hθ 0) _ (hθ 1)
        rw [trade_eta] at h1 h2
        rw [h, h2 h, mul_one, mul_one] at h1
        exact h1
      · by_contra hcon
        have h1 := (hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)).resolve_right hcon
        have h2 := i0 b hb s' hs' s hs
        rw [h, h1, hp s hs b hb h, h0 s' hs' b hb h1] at h2
        linarith
      · by_contra hcon
        have h1 := (hq _ (trade_isTypeProfile_mk.2 ⟨hs, hb'⟩)).resolve_right hcon
        have h2 := i1 s hs b' hb' b hb
        rw [h, h1, (trade_transfer_bounds hIR hB hs hb).1, hp s hs b hb h,
          (trade_transfer_bounds hIR hB hs hb').1, h0 s hs b' hb' h1] at h2
        linarith
    · push Not at hne
      have h1 : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 := fun θ hθ => by
        have := hne _ (hθ 0) _ (hθ 1)
        rw [trade_eta] at this
        exact (hq θ hθ).resolve_right this
      refine ⟨0, ⟨fun θ hθ => ?_, fun θ hθ h => ?_, fun s hs b hb h => absurd h (hne s hs b hb),
        fun s hs b hb h => absurd h (hne s hs b hb)⟩⟩
      · have h2 := (trade_transfer_bounds hIR hB (hθ 0) (hθ 1)).2
        rw [trade_eta, h1 θ hθ] at h2
        rw [hB θ hθ, zero_mul, and_self]
        exact le_antisymm (by linarith) (by linarith)
      · exact absurd ((h1 θ hθ).symm.trans h) zero_ne_one
  · rintro ⟨p, hT, hw, hS, hBu⟩
    have hT' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![s, b] = p * M.q ![s, b] ∧ M.tB ![s, b] = p * M.q ![s, b] := fun s hs b hb =>
      hT _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have hw' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
        s ≤ p ∧ p ≤ b := fun s hs b hb h => by
      simpa using hw _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h
    refine ⟨isDSIC_trade_iff.2 ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩,
      isExPostIR_trade_iff.2 fun s hs b hb => ?_, fun θ hθ => (hT θ hθ).2.trans (hT θ hθ).1.symm⟩
    · rw [(hT' z hz b hb).1, (hT' x hx b hb).1]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) with h1 | h1 <;>
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hz, hb⟩) with h2 | h2 <;> rw [h1, h2]
      · have : p ≤ x := by
          by_contra hcon
          exact zero_ne_one (h1.symm.trans (hS z hz b hb h2 x hx (not_le.1 hcon)))
        linarith
      · linarith [(hw' x hx b hb h1).1]
    · rw [(hT' s hs z hz).2, (hT' s hs x hx).2]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hx⟩) with h1 | h1 <;>
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hz⟩) with h2 | h2 <;> rw [h1, h2]
      · have : x ≤ p := by
          by_contra hcon
          exact zero_ne_one (h1.symm.trans (hBu s hs z hz h2 x hx (not_le.1 hcon)))
        linarith
      · linarith [(hw' s hs x hx h1).2]
    · rw [(hT' s hs b hb).1, (hT' s hs b hb).2]
      rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) with h1 | h1
      · simp [h1]
      · have := hw' s hs b hb h1
        rw [h1]
        constructor <;> linarith

/-- If some types trade at the price `p` and the set of types that trade is closed, all types trade
that do not lose by it. -/
theorem IsFixedPriceTrade.trade_of_closed {p : ℝ} (h : IsFixedPriceTrade lo hi p M)
    (hc : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) {θ₀ : Fin 2 → ℝ}
    (hθ₀ : IsTypeProfile lo hi θ₀) (h₀ : M.q θ₀ = 1) {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ)
    (hs : θ 0 ≤ p) (hb : p ≤ θ 1) : M.q θ = 1 := by
  have h1 := h.willing θ₀ hθ₀ h₀
  -- the types on the segment from `θ` to `(lo_S, hi_B)` trade
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)] ∈
        {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} := by
    intro t ht
    have m0 : θ 0 + t * (lo 0 - θ 0) ∈ Set.Icc (lo 0) (hi 0) := by
      have a1 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hθ 0).1)
      have a2 := mul_nonneg ht.1.le (sub_nonneg.2 (hθ 0).1)
      constructor <;> linarith [(hθ 0).2]
    have m1 : θ 1 + t * (hi 1 - θ 1) ∈ Set.Icc (lo 1) (hi 1) := by
      have a1 := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hθ 1).2)
      have a2 := mul_nonneg ht.1.le (sub_nonneg.2 (hθ 1).2)
      constructor <;> linarith [(hθ 1).1]
    have s1 : M.q ![θ 0 + t * (lo 0 - θ 0), θ₀ 1] = 1 := by
      rcases lt_or_eq_of_le (hθ 0).1 with hlt | heq
      · refine h.seller _ (hθ₀ 0) _ (hθ₀ 1) (by rwa [trade_eta]) _ m0 ?_
        linarith [mul_pos ht.1 (sub_pos.2 hlt)]
      · rcases lt_or_eq_of_le hs with hlt | hp
        · refine h.seller _ (hθ₀ 0) _ (hθ₀ 1) (by rwa [trade_eta]) _ m0 ?_
          rw [heq, sub_self, mul_zero, add_zero]
          exact hlt
        · have e : θ 0 + t * (lo 0 - θ 0) = θ₀ 0 := by
            rw [heq, sub_self, mul_zero, add_zero]
            exact le_antisymm (heq ▸ (hθ₀ 0).1) (hp ▸ h1.1)
          rwa [e, trade_eta]
    refine ⟨trade_isTypeProfile_mk.2 ⟨m0, m1⟩, ?_⟩
    rcases lt_or_eq_of_le (hθ 1).2 with hlt | heq
    · refine h.buyer _ m0 _ (hθ₀ 1) s1 _ m1 ?_
      linarith [mul_pos ht.1 (sub_pos.2 hlt)]
    · rcases lt_or_eq_of_le hb with hlt | hp
      · refine h.buyer _ m0 _ (hθ₀ 1) s1 _ m1 ?_
        rw [heq, sub_self, mul_zero, add_zero]
        exact hlt.trans_eq heq
      · have e : θ 1 + t * (hi 1 - θ 1) = θ₀ 1 := by
          rw [← heq, sub_self, mul_zero, add_zero]
          exact le_antisymm (hp ▸ h1.2) (heq ▸ (hθ₀ 1).2)
        rwa [e]
  have hcont : Continuous fun t : ℝ => ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)] :=
    Continuous.finCons (by fun_prop) (Continuous.finCons (by fun_prop) continuous_const)
  have hlim : Tendsto (fun t : ℝ => ![θ 0 + t * (lo 0 - θ 0), θ 1 + t * (hi 1 - θ 1)])
      (𝓝[>] 0) (𝓝 θ) := by
    have := hcont.tendsto 0
    simp only [zero_mul, add_zero, trade_eta] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := hc.mem_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht)
  exact this.2

/-- **Proposition 4.12** (Börgers, p. 93; Hagerty and Rogerson, 1987). Suppose that the trading rule
is deterministic and that the set `{θ ∈ Θ | q(θ) = 1}` is closed. Then a direct mechanism is
dominant strategy incentive-compatible, ex post individually rational and ex post exactly budget
balanced iff either there is no trade and no transfer at any type vector, or there is a price `p`
such that the good is traded at the price `p` if `θ_S ≤ p ≤ θ_B`, and there is no trade and no
transfer otherwise. The book states the result without proof. -/
theorem proposition_4_12 (hq : IsDeterministicTrade lo hi M)
    (hc : IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}) :
    (IsDSIC lo hi M.toDirect ∧ IsExPostIR lo hi M.toDirect ∧
      IsExactlyBalanced lo hi M.toDirect fun _ => 0) ↔
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0) ∨
    ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ →
      (θ 0 ≤ p ∧ p ≤ θ 1 → M.q θ = 1 ∧ M.tS θ = p ∧ M.tB θ = p) ∧
      (p < θ 0 ∨ θ 1 < p → M.q θ = 0 ∧ M.tS θ = 0 ∧ M.tB θ = 0) := by
  rw [proposition_4_12_general hq]
  constructor
  · rintro ⟨p, h⟩
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, h₀⟩ := hne
      refine Or.inr ⟨p, fun θ hθ => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
      · have h2 := h.trade_of_closed hc hθ₀ h₀ hθ h1.1 h1.2
        rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_one]
        exact ⟨rfl, rfl, rfl⟩
      · have h2 : M.q θ = 0 := (hq θ hθ).resolve_right fun h3 => by
          have := h.willing θ hθ h3
          rcases h1 with h1 | h1 <;> linarith
        rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_zero]
        exact ⟨rfl, rfl, rfl⟩
    · push Not at hne
      refine Or.inl fun θ hθ => ?_
      have h2 : M.q θ = 0 := (hq θ hθ).resolve_right (hne θ hθ)
      rw [(h.transfers θ hθ).1, (h.transfers θ hθ).2, h2, mul_zero]
      exact ⟨rfl, rfl, rfl⟩
  · rintro (h | ⟨p, h⟩)
    · have hno : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] ≠ 1 :=
        fun s hs b hb => by
          rw [(h _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)).1]; exact zero_ne_one
      refine ⟨0, ⟨fun θ hθ => ?_, fun θ hθ h1 => ?_, fun s hs b hb h1 => absurd h1 (hno s hs b hb),
        fun s hs b hb h1 => absurd h1 (hno s hs b hb)⟩⟩
      · rw [(h θ hθ).2.1, (h θ hθ).2.2]; simp
      · exact absurd ((h θ hθ).1.symm.trans h1) zero_ne_one
    · have h1 : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1 := fun θ hθ h1 => by
        by_contra hcon
        rw [not_and_or, not_le, not_le] at hcon
        exact zero_ne_one (((h θ hθ).2 hcon).1.symm.trans h1)
      refine ⟨p, ⟨fun θ hθ => ?_, h1, fun s hs b hb h2 s' hs' h3 => ?_,
        fun s hs b hb h2 b' hb' h3 => ?_⟩⟩
      · by_cases h2 : θ 0 ≤ p ∧ p ≤ θ 1
        · obtain ⟨a1, a2, a3⟩ := (h θ hθ).1 h2
          rw [a1, a2, a3, mul_one, and_self]
        · rw [not_and_or, not_le, not_le] at h2
          obtain ⟨a1, a2, a3⟩ := (h θ hθ).2 h2
          rw [a1, a2, a3, mul_zero, and_self]
      · have h4 := h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h2
        refine ((h _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)).1 ⟨by simpa using h3.le, ?_⟩).1
        simpa using h4.2
      · have h4 := h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) h2
        refine ((h _ (trade_isTypeProfile_mk.2 ⟨hs, hb'⟩)).1 ⟨?_, by simpa using h3.le⟩).1
        simpa using h4.1

/-- An instance of all assumptions of Proposition 4.12, for every price `p` and all intervals of
types: the posted price mechanism of Chapter 3. -/
theorem tradePostedPrice_fixedPrice (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsDeterministicTrade lo hi (tradePostedPrice p) ∧
      IsClosed {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} ∧
      (∀ θ : Fin 2 → ℝ,
        (θ 0 ≤ p ∧ p ≤ θ 1 → (tradePostedPrice p).q θ = 1 ∧ (tradePostedPrice p).tS θ = p ∧
          (tradePostedPrice p).tB θ = p) ∧
        (p < θ 0 ∨ θ 1 < p → (tradePostedPrice p).q θ = 0 ∧ (tradePostedPrice p).tS θ = 0 ∧
          (tradePostedPrice p).tB θ = 0)) ∧
      IsDSIC lo hi (tradePostedPrice p).toDirect ∧ IsExPostIR lo hi (tradePostedPrice p).toDirect ∧
      IsExactlyBalanced lo hi (tradePostedPrice p).toDirect fun _ => 0 := by
  have h1 : ∀ θ : Fin 2 → ℝ, (tradePostedPrice p).q θ = 1 ↔ θ 0 ≤ p ∧ p ≤ θ 1 := fun θ => by
    rw [BayesianExamples.tradePrices_q]
    split_ifs with h <;> simp [h]
  have h2 : IsDeterministicTrade lo hi (tradePostedPrice p) := fun θ _ => by
    rw [BayesianExamples.tradePrices_q]
    split_ifs <;> simp
  have h3 : IsClosed {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} := by
    have e : {θ | IsTypeProfile lo hi θ ∧ (tradePostedPrice p).q θ = 1} =
        Set.univ.pi (fun i => Set.Icc (lo i) (hi i)) ∩
          ({θ : Fin 2 → ℝ | θ 0 ≤ p} ∩ {θ | p ≤ θ 1}) := by
      ext θ
      rw [Set.mem_inter_iff, Set.mem_univ_pi]
      exact and_congr Iff.rfl (h1 θ)
    rw [e]
    exact (isClosed_set_pi fun i _ => isClosed_Icc).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 1)))
  have h4 : ∀ θ : Fin 2 → ℝ,
      (θ 0 ≤ p ∧ p ≤ θ 1 → (tradePostedPrice p).q θ = 1 ∧ (tradePostedPrice p).tS θ = p ∧
        (tradePostedPrice p).tB θ = p) ∧
      (p < θ 0 ∨ θ 1 < p → (tradePostedPrice p).q θ = 0 ∧ (tradePostedPrice p).tS θ = 0 ∧
        (tradePostedPrice p).tB θ = 0) := fun θ => by
    rw [(BayesianExamples.tradePrices_t p p θ).1, (BayesianExamples.tradePrices_t p p θ).2,
      BayesianExamples.tradePrices_q]
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have : ¬(θ 0 ≤ p ∧ p ≤ θ 1) := by rwa [not_and_or, not_le, not_le]
    simp [this]
  exact ⟨h2, h3, h4, (proposition_4_12 h2 h3).2 (Or.inr ⟨p, fun θ _ => h4 θ⟩)⟩

/-- The mechanism in which both traders refuse to trade at the price `1/2` if they are indifferent:
trade iff `θ_S < 1/2 < θ_B`. -/
noncomputable def strictPriceTrade : TradeMechanism where
  q := {θ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator 1
  tS := {θ : Fin 2 → ℝ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator fun _ => 1 / 2
  tB := {θ : Fin 2 → ℝ | θ 0 < 1 / 2 ∧ 1 / 2 < θ 1}.indicator fun _ => 1 / 2

/-- The assumption that `{θ | q(θ) = 1}` is closed cannot be dropped in Proposition 4.12: with types
in `[0, 1]` the mechanism `strictPriceTrade` is deterministic, dominant strategy
incentive-compatible, ex post individually rational and exactly balanced, but it has neither of the
two forms of the proposition. -/
theorem proposition_4_12_closed_needed :
    IsDeterministicTrade (fun _ => 0) (fun _ => 1) strictPriceTrade ∧
      IsDSIC (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) strictPriceTrade.toDirect (fun _ => 0) ∧
      ¬((∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ → strictPriceTrade.q θ = 0) ∨
        ∃ p : ℝ, ∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
          (θ 0 ≤ p ∧ p ≤ θ 1 → strictPriceTrade.q θ = 1) ∧
          (p < θ 0 ∨ θ 1 < p → strictPriceTrade.q θ = 0)) := by
  have h1 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.q θ =
      if θ 0 < 1 / 2 ∧ 1 / 2 < θ 1 then 1 else 0 := fun θ => by
    simp only [strictPriceTrade, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have h2 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.tS θ = 1 / 2 * strictPriceTrade.q θ ∧
      strictPriceTrade.tB θ = 1 / 2 * strictPriceTrade.q θ := fun θ => by
    simp only [strictPriceTrade, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have h3 : ∀ θ : Fin 2 → ℝ, strictPriceTrade.q θ = 1 ↔ θ 0 < 1 / 2 ∧ 1 / 2 < θ 1 := fun θ => by
    rw [h1]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩
  have hd : IsDeterministicTrade (fun _ => 0) (fun _ => 1) strictPriceTrade := fun θ _ => by
    rw [h1]
    split_ifs <;> simp
  have hf : IsFixedPriceTrade (fun _ => 0) (fun _ => 1) (1 / 2) strictPriceTrade := by
    refine ⟨fun θ _ => h2 θ, fun θ _ h => ⟨((h3 θ).1 h).1.le, ((h3 θ).1 h).2.le⟩,
      fun s _ b _ h s' _ h' => ?_, fun s _ b _ h b' _ h' => ?_⟩
    · rw [h3] at h ⊢
      exact ⟨h', h.2⟩
    · rw [h3] at h ⊢
      exact ⟨h.1, h'⟩
  obtain ⟨a1, a2, a3⟩ := (proposition_4_12_general hd).2 ⟨1 / 2, hf⟩
  refine ⟨hd, a1, a2, a3, ?_⟩
  · have mem : ∀ {s b : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ b → b ≤ 1 →
        IsTypeProfile (fun _ => 0) (fun _ => 1) ![s, b] := fun a1 a2 a3 a4 =>
      trade_isTypeProfile_mk.2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rintro (h | ⟨p, h⟩)
    · have a1 := h ![0, 1] (mem le_rfl zero_le_one zero_le_one le_rfl)
      rw [(h3 _).2 (by norm_num)] at a1
      exact one_ne_zero a1
    · -- the types 0 and 1 trade, so `0 ≤ p ≤ 1`; then the types `(p, 1)` and `(0, p)` trade
      have a1 : 0 ≤ p ∧ p ≤ 1 := by
        by_contra hcon
        rw [not_and_or, not_le, not_le] at hcon
        have a2 := (h ![0, 1] (mem le_rfl zero_le_one zero_le_one le_rfl)).2 (by simpa using hcon)
        rw [(h3 _).2 (by norm_num)] at a2
        exact one_ne_zero a2
      have a2 := (h3 _).1 ((h ![p, 1] (mem a1.1 a1.2 zero_le_one le_rfl)).1 (by simpa using a1.2))
      have a3 := (h3 _).1 ((h ![0, p] (mem le_rfl zero_le_one a1.1 a1.2)).1 (by simpa using a1.1))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a2 a3
      linarith [a2.1, a3.2]

/-! ### Canonical mechanisms and the budget -/

/-- A canonical mechanism is exactly balanced only in degenerate cases: if it is exactly balanced
and trade takes place at some type vector, then the highest type of one trader is the lowest type of
the other trader. So a fixed price mechanism with a price in the interior of both intervals is not
canonical. -/
theorem claim_4_4_canonical_balanced (hl : ∀ i, lo i < hi i) (h : IsCanonicalTrade lo hi M)
    (hB : IsExactlyBalanced lo hi M.toDirect fun _ => 0) :
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = 0) ∨ hi 0 = lo 1 ∨ hi 1 = lo 0 := by
  obtain ⟨hIC, hIR, -⟩ := proposition_4_11 (fun i => (hl i).le) h
  obtain ⟨ψ, hψ, hC⟩ := h
  have hd := hC.isDeterministic
  obtain ⟨p, hp⟩ := (proposition_4_12_general hd).1 ⟨hIC, hIR, hB⟩
  by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
  swap
  · push Not at hne
    exact Or.inl fun θ hθ => (hd θ hθ).resolve_right (hne θ hθ)
  obtain ⟨θ, hθ, h1⟩ := hne
  have htr : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      M.q ![s, b] = 1 → ψ 0 s ≤ ψ 1 b := fun s hs b hb h' => by
    by_contra hcon
    have := (hC.no_trade ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) (by simpa using hcon)).1
    exact zero_ne_one (this.symm.trans h')
  -- the price is a type of both traders, and these types trade
  have hψθ : ψ 0 (θ 0) ≤ ψ 1 (θ 1) := htr _ (hθ 0) _ (hθ 1) (by rwa [trade_eta])
  obtain ⟨-, a1, a2⟩ := hC.trade θ hθ hψθ
  rw [(hp.transfers θ hθ).1, h1, mul_one] at a1
  rw [(hp.transfers θ hθ).2, h1, mul_one] at a2
  have m0 := a1.1.1
  have m1 := a2.1.1
  have hq0 : M.q ![p, θ 1] = 1 :=
    (hC.trade _ (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩) (by simpa using a1.1.2)).1
  obtain ⟨-, -, a3⟩ := hC.trade ![p, θ 1] (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩)
    (by simpa using a1.1.2)
  rw [(hp.transfers _ (trade_isTypeProfile_mk.2 ⟨m0, hθ 1⟩)).2, hq0, mul_one] at a3
  have hpp : ψ 0 p ≤ ψ 1 p := by simpa using a3.1.2
  -- the buyer `hi_B` does not trade with sellers above the price
  have up : p < hi 0 → p < hi 1 → False := fun h0 h1 => by
    have b1 : ψ 1 p < ψ 1 (hi 1) := (hψ 1).1 m1 ⟨(hl 1).le, le_rfl⟩ h1
    have b2 : ∀ᶠ s in 𝓝[>] p, ψ 0 s < ψ 1 (hi 1) := by
      have c1 : Tendsto (ψ 0) (𝓝[>] p) (𝓝 (ψ 0 p)) := by
        refine ((hψ 0).2 p m0).mono_left ?_
        rw [← nhdsWithin_Ioc_eq_nhdsGT h0]
        exact nhdsWithin_mono _ fun x hx => ⟨m0.1.trans hx.1.le, hx.2⟩
      exact c1.eventually (gt_mem_nhds (hpp.trans_lt b1))
    obtain ⟨s, c2, c3⟩ := (b2.and (Ioc_mem_nhdsGT h0)).exists
    have ms : s ∈ Set.Icc (lo 0) (hi 0) := ⟨m0.1.trans c3.1.le, c3.2⟩
    have mp := trade_isTypeProfile_mk.2 ⟨ms, (⟨(hl 1).le, le_rfl⟩ : hi 1 ∈ Set.Icc (lo 1) (hi 1))⟩
    have c4 := (hp.willing _ mp (hC.trade _ mp (by simpa using c2.le)).1).1
    simp only [Matrix.cons_val_zero] at c4
    exact absurd c3.1 c4.not_gt
  -- the seller `lo_S` does not trade with buyers below the price
  have down : lo 0 < p → lo 1 < p → False := fun h0 h1 => by
    have b1 : ψ 0 (lo 0) < ψ 0 p := (hψ 0).1 ⟨le_rfl, (hl 0).le⟩ m0 h0
    have b2 : ∀ᶠ b in 𝓝[<] p, ψ 0 (lo 0) < ψ 1 b := by
      have c1 : Tendsto (ψ 1) (𝓝[<] p) (𝓝 (ψ 1 p)) := by
        refine ((hψ 1).2 p m1).mono_left ?_
        rw [← nhdsWithin_Ico_eq_nhdsLT h1]
        exact nhdsWithin_mono _ fun x hx => ⟨hx.1, hx.2.le.trans m1.2⟩
      exact c1.eventually (lt_mem_nhds (b1.trans_le hpp))
    obtain ⟨b, c2, c3⟩ := (b2.and (Ico_mem_nhdsLT h1)).exists
    have mb : b ∈ Set.Icc (lo 1) (hi 1) := ⟨c3.1, c3.2.le.trans m1.2⟩
    have mp := trade_isTypeProfile_mk.2 ⟨(⟨le_rfl, (hl 0).le⟩ : lo 0 ∈ Set.Icc (lo 0) (hi 0)), mb⟩
    have c4 := (hp.willing _ mp (hC.trade _ mp (by simpa using c2.le)).1).2
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at c4
    exact absurd c3.2 c4.not_gt
  refine Or.inr ?_
  rcases lt_or_eq_of_le m0.2 with h0 | h0
  · have h3 : p = hi 1 := le_antisymm m1.2 (not_lt.1 fun h3 => up h0 h3)
    have h4 : lo 0 = p := le_antisymm m0.1 (not_lt.1 fun h4 => down h4 (h3 ▸ hl 1))
    exact Or.inr (h3.symm.trans h4.symm)
  · have h4 : lo 1 = p := le_antisymm m1.1 (not_lt.1 fun h4 => down (h0 ▸ hl 0) h4)
    exact Or.inl (h0.symm.trans h4.symm)

/-- **Weak budget balance.** Suppose that the designer may keep a surplus but never pays a deficit,
`t_S(θ) ≤ t_B(θ)`. For every deterministic, dominant strategy incentive-compatible and ex post
individually rational mechanism there is a price `p` such that all trades of the mechanism are also
trades at the price `p`. Hence at every type vector the gains from trade under the posted price `p`
are at least those of the mechanism, and so is the sum of the traders' utilities. -/
theorem claim_4_4_weak_balance (hq : IsDeterministicTrade lo hi M) (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect) (hB : ∀ θ, IsTypeProfile lo hi θ → M.tS θ ≤ M.tB θ) :
    ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ →
      (M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1) ∧
      M.q θ * (θ 1 - θ 0) ≤ (tradePostedPrice p).q θ * (θ 1 - θ 0) ∧
      M.welfareAt θ ≤ (tradePostedPrice p).welfareAt θ := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hIR' := isExPostIR_trade_iff.1 hIR
  -- a seller who trades is below every buyer who trades
  have key : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      ∀ s' ∈ Set.Icc (lo 0) (hi 0), ∀ b' ∈ Set.Icc (lo 1) (hi 1), M.q ![s, b] = 1 →
      M.q ![s', b'] = 1 → s ≤ b' := by
    intro s hs b hb s' hs' b' hb' h h'
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a1, a2⟩ := hIR' s hs b hb
    obtain ⟨b1, b2⟩ := hIR' s' hs' b' hb'
    obtain ⟨c1, c2⟩ := hIR' s' hs' b hb
    have d1 := i0 b hb s' hs' s hs
    have d2 := i1 s' hs' b hb b' hb'
    have d3 := hB _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩)
    have d4 := hB _ (trade_isTypeProfile_mk.2 ⟨hs', hb'⟩)
    have d5 := hB _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    rw [h] at a1 a2 d1
    rw [h'] at b1 b2 d2
    rcases hq _ (trade_isTypeProfile_mk.2 ⟨hs', hb⟩) with e | e <;> rw [e] at c1 c2 d1 d2 <;>
      linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → θ 0 ≤ p ∧ p ≤ θ 1 := by
    by_cases hne : ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1
    · obtain ⟨θ₀, hθ₀, h₀⟩ := hne
      have hk : ∀ θ, IsTypeProfile lo hi θ → M.q θ = 1 → ∀ θ', IsTypeProfile lo hi θ' →
          M.q θ' = 1 → θ 0 ≤ θ' 1 := fun θ hθ h θ' hθ' h' =>
        key _ (hθ 0) _ (hθ 1) _ (hθ' 0) _ (hθ' 1) (by rwa [trade_eta]) (by rwa [trade_eta])
      refine ⟨sSup {x | ∃ θ, IsTypeProfile lo hi θ ∧ M.q θ = 1 ∧ θ 0 = x}, fun θ hθ h => ⟨?_, ?_⟩⟩
      · refine le_csSup ⟨θ₀ 1, ?_⟩ ⟨θ, hθ, h, rfl⟩
        rintro x ⟨θ', hθ', h', rfl⟩
        exact hk θ' hθ' h' θ₀ hθ₀ h₀
      · refine csSup_le ⟨θ₀ 0, θ₀, hθ₀, h₀, rfl⟩ ?_
        rintro x ⟨θ', hθ', h', rfl⟩
        exact hk θ' hθ' h' θ hθ h
    · push Not at hne
      exact ⟨0, fun θ hθ h => absurd h (hne θ hθ)⟩
  refine ⟨p, fun θ hθ => ⟨hp θ hθ, ?_⟩⟩
  have h1 : M.q θ * (θ 1 - θ 0) ≤ (tradePostedPrice p).q θ * (θ 1 - θ 0) := by
    rw [BayesianExamples.tradePrices_q]
    rcases hq θ hθ with h | h
    · rw [h, zero_mul]
      split_ifs with h2
      · linarith [h2.1.trans h2.2]
      · rw [zero_mul]
    · rw [h, ite_eq_left (hp θ hθ h)]
  refine ⟨h1, ?_⟩
  have e : (tradePostedPrice p).tS θ = (tradePostedPrice p).tB θ := rfl
  rw [TradeMechanism.equation_3_60, TradeMechanism.equation_3_60, e]
  linarith [hB θ hθ]

/-- Under weak budget balance there are mechanisms without fixed price. With types in `[0, 1]` the
canonical mechanism `gapTrade (1/2)` is dominant strategy incentive-compatible, ex post individually
rational and never has a deficit, but its prices depend on the reports. -/
theorem claim_4_4_weak_balance_instance :
    IsDeterministicTrade (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)) ∧
      IsDSIC (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)).toDirect ∧
      IsExPostIR (fun _ => 0) (fun _ => 1) (gapTrade (1 / 2)).toDirect ∧
      (∀ θ, IsTypeProfile (fun _ => 0) (fun _ => 1) θ →
        (gapTrade (1 / 2)).tS θ ≤ (gapTrade (1 / 2)).tB θ) ∧
      (gapTrade (1 / 2)).tB ![0, 1] = 1 / 2 ∧ (gapTrade (1 / 2)).tB ![1 / 2, 1] = 1 ∧
      ¬∃ p, IsFixedPriceTrade (fun _ => 0) (fun _ => 1) p (gapTrade (1 / 2)) := by
  have hC := gapTrade_isCanonical (s := 1 / 2) (by norm_num)
  obtain ⟨h1, h2, -⟩ := proposition_4_11 (fun _ => zero_le_one) hC
  have a1 := gapTrade_of_le (s := 1 / 2) (θ := ![0, 1]) (by norm_num)
  have a2 := gapTrade_of_le (s := 1 / 2) (θ := ![1 / 2, 1]) (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a1 a2
  obtain ⟨ψ, -, hψ⟩ := hC
  refine ⟨hψ.isDeterministic, h1, h2, (gapTrade_surplus _).2.2 le_rfl, by rw [a1.2.2]; norm_num,
    by rw [a2.2.2]; norm_num, ?_⟩
  rintro ⟨p, hp⟩
  have b1 := (hp.transfers ![0, 1] (trade_isTypeProfile_mk.2 (by simp))).2
  have b2 := (hp.transfers ![1 / 2, 1] (trade_isTypeProfile_mk.2 (by norm_num))).2
  rw [a1.1, a1.2.2] at b1
  rw [a2.1, a2.2.2] at b2
  linarith

/-! ### The deficit of the pivot mechanism -/

/-- The budget of the pivot mechanism (Börgers, Definition 3.10), which is canonical: if there is
trade, the seller receives `min {hi_S, θ_B}` and the buyer pays `max {lo_B, θ_S}`. If
`lo_B ≤ hi_S` there is never a surplus. There is a deficit at every type vector with
`θ_S < θ_B`, `θ_S < hi_S`, `lo_B < θ_B`, provided that `lo_B < hi_S`. -/
theorem claim_4_4_pivot_deficit (D : Fin 2 → TypeDensity) {θ : Fin 2 → ℝ}
    (hθ : BayesianExamples.IsProfile D θ) :
    (θ 0 ≤ θ 1 → (BayesianExamples.tradePivot D).tS θ = min (D 0).hi (θ 1) ∧
      (BayesianExamples.tradePivot D).tB θ = max (D 1).lo (θ 0)) ∧
    ((D 1).lo ≤ (D 0).hi →
      (BayesianExamples.tradePivot D).tB θ ≤ (BayesianExamples.tradePivot D).tS θ) ∧
    ((D 1).lo < (D 0).hi → θ 0 < θ 1 → θ 0 < (D 0).hi → (D 1).lo < θ 1 →
      (BayesianExamples.tradePivot D).tB θ < (BayesianExamples.tradePivot D).tS θ) := by
  have key := fun h : θ 0 ≤ θ 1 => tradePivot_transfers D h
  refine ⟨key, fun h => sub_nonpos.1 (BayesianExamples.tradePivot_surplus_nonpos h hθ),
    fun h h2 h3 h4 => ?_⟩
  rw [(key h2.le).1, (key h2.le).2]
  exact max_lt (lt_min h h4) (lt_min h3 h2)

/-- **First-best trade needs a subsidy.** Let the good be traded if `θ_S < θ_B` and not if
`θ_S > θ_B`, with any decision for equal values, in a dominant strategy incentive-compatible and ex
post individually rational mechanism. If `lo_B < hi_S`, then `t_S(θ) > t_B(θ)` at every type vector
with `θ_S < θ_B`, `θ_S < hi_S` and `lo_B < θ_B`; there are such type vectors if the type intervals
overlap, that is if also `lo_S < hi_B`. No distribution of the types is involved; compare
Proposition 3.12. -/
theorem claim_4_4_efficient_weak_balance (hIC : IsDSIC lo hi M.toDirect)
    (hIR : IsExPostIR lo hi M.toDirect)
    (he : ∀ θ, IsTypeProfile lo hi θ → (θ 0 < θ 1 → M.q θ = 1) ∧ (θ 1 < θ 0 → M.q θ = 0))
    (h1 : lo 1 < hi 0) {θ : Fin 2 → ℝ} (hθ : IsTypeProfile lo hi θ)
    (h3 : θ 0 < θ 1) (h4 : θ 0 < hi 0) (h5 : lo 1 < θ 1) : M.tB θ < M.tS θ := by
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 hIC
  have hIR' := isExPostIR_trade_iff.1 hIR
  have he' : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), s < b → M.q ![s, b] = 1 :=
    fun s hs b hb h => (he _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)).1 (by simpa using h)
  have e1 := he' _ (hθ 0) _ (hθ 1) h3
  -- the seller receives at least every `s < min {hi_S, θ_B}`
  have hS : ∀ s ∈ Set.Icc (lo 0) (hi 0), s < θ 1 → s ≤ M.tS ![θ 0, θ 1] := fun s hs h => by
    have a1 := i0 _ (hθ 1) _ (hθ 0) s hs
    have a2 := (hIR' s hs _ (hθ 1)).1
    rw [he' s hs _ (hθ 1) h] at a1 a2
    rw [e1] at a1
    linarith
  -- the buyer pays at most every `b > max {lo_B, θ_S}`
  have hB : ∀ b ∈ Set.Icc (lo 1) (hi 1), θ 0 < b → M.tB ![θ 0, θ 1] ≤ b := fun b hb h => by
    have a1 := i1 _ (hθ 0) _ (hθ 1) b hb
    have a2 := (hIR' _ (hθ 0) b hb).2
    rw [he' _ (hθ 0) b hb h] at a1 a2
    rw [e1] at a1
    linarith
  -- two numbers between `max {lo_B, θ_S}` and `min {hi_S, θ_B}`
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt (lt_min h1 h5) (lt_min h4 h3))
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have b1 := hB x ⟨(le_max_left _ _).trans hx1.le,
    (hx2.le.trans (min_le_right _ _)).trans (hθ 1).2⟩ ((le_max_right _ _).trans_lt hx1)
  have b2 := hS y ⟨(hθ 0).1.trans ((le_max_right _ _).trans (hx1.trans hy1).le),
    hy2.le.trans (min_le_left _ _)⟩ (hy2.trans_le (min_le_right _ _))
  rw [trade_eta] at b1 b2
  linarith

end Borgers.DominantExamples
