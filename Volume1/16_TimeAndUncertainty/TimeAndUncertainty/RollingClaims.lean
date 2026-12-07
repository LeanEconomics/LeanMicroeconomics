/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FullClaims
import TimeAndUncertainty.TreeTransfers

/-!
# Rolling contingent claims

Kreps I, pp. 404 and 413–414, and Problem 16.6, p. 433. Each nonroot node has a
unit claim traded only at its immediate predecessor. Its actual transfer is the
purchase cost at that predecessor followed by one unit at its named node. Viability
forces each quote to be positive, and chaining these edge transfers proves completeness.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- A unit claim for every noninitial contingency, traded only at its immediate predecessor. -/
noncomputable def rollingClaims (T : EventTree (Option N)) (q : N → ℝ) :
    Securities (Option N) N := by
  classical
  exact ⟨T.predecessor, fun n s => T.predecessor (some s) = some n,
    fun n s => if T.predecessor (some s) = some n then q s else 0,
    fun n s => if n = some s then 1 else 0⟩

variable [Fintype N]

open Classical in
/-- A rolling claim's entire future dividend value is its single named payout. -/
theorem rollingClaims_future_value (T : EventTree (Option N)) (q : N → ℝ)
    (π : Option N → ℝ) (n : Option N) (s : N) :
    futureDividendValue T (rollingClaims T q) π n s =
      if StrictDescendant T n (some s) then π (some s) else 0 := by
  classical
  simp [futureDividendValue, rollingClaims, mul_ite, ← ite_and, and_comm]
  simp [ite_and]

/-- Unit quotes give an explicit viable rolling-claim market on every finite event tree. -/
theorem rollingClaims_one_viable (T : EventTree (Option N)) :
    Viable (rollingClaims T (fun _ => 1)) := by
  apply (lemma_16_11b T (rollingClaims T (fun _ => 1)) rfl
    (fun _ => zero_lt_one) ?_).1
  intro n s hn
  change T.predecessor (some s) = some n at hn
  have hd : StrictDescendant T n (some s) :=
    (strictDescendant_step T hn n).mpr (self_mem_ancestry T n)
  rw [presentValuePrice, rollingClaims_future_value]
  simp [rollingClaims, hn, hd]

open Classical in
/-- Buying one rolling claim releases its precise local unit-transfer vector. -/
theorem rollingClaims_unit_transfer (T : EventTree (Option N)) (q : N → ℝ)
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    transfer (rollingClaims T q) (buyAndHold T p s) =
      Pi.single p (-q s) + Pi.single (some s) 1 := by
  classical
  have hps : p ≠ some s := by
    intro he
    have h := T.earlier (some s) p hp
    rw [he] at h
    exact (lt_irrefl _ h)
  funext m
  rw [buyAndHold_transfer T (rollingClaims T q) rfl]
  by_cases hm : m = p
  · subst m
    simp [rollingClaims, hp, StrictDescendant, hps]
  · by_cases hs : m = some s
    · subst m
      have hd : StrictDescendant T p (some s) :=
        (strictDescendant_step T hp p).mpr (self_mem_ancestry T p)
      simp [rollingClaims, hm, hd]
    · simp [rollingClaims, hm, hs]

open Classical in
/-- Each rolling unit-transfer vector is attained by a legitimate buy-and-hold plan. -/
theorem rollingClaims_edge_mem (T : EventTree (Option N)) (q : N → ℝ)
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    Pi.single p (-q s) + Pi.single (some s) 1 ∈ transferSpace (rollingClaims T q) := by
  classical
  exact (mem_transferSpace _ _).mpr ⟨buyAndHold T p s,
    buyAndHold_legitimate T (rollingClaims T q) rfl hp,
    rollingClaims_unit_transfer T q hp⟩

/-- The quote of a viable rolling claim equals the positive ratio of its two node prices. -/
theorem rollingClaims_price_ratio (T : EventTree (Option N)) {q : N → ℝ}
    {π : Option N → ℝ} (hπ : π ∈ PricingVectors (transferSpace (rollingClaims T q)))
    {s : N} {p : Option N} (hp : T.predecessor (some s) = some p) :
    q s = π (some s) / π p := by
  classical
  have hz := hπ.2 _ (rollingClaims_edge_mem T q hp)
  rw [dotProduct_add, dotProduct_single, dotProduct_single] at hz
  apply (eq_div_iff (hπ.1 p).ne').mpr
  linarith

/-- Every rolling-claim quote is strictly positive in a viable market. -/
theorem rollingClaims_price_positive (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (rollingClaims T q)) (s : N) : 0 < q s := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  obtain ⟨p, hp⟩ := fullClaims_predecessor T hr s
  rw [rollingClaims_price_ratio T hπ hp]
  exact div_pos (hπ.1 (some s)) (hπ.1 p)

/-- **Problem 16.6, rolling claims:** the literal predecessor-to-node securities
give complete markets at every viable vector of quotes. -/
theorem problem_16_6_rolling (T : EventTree (Option N)) (hr : T.root = none)
    {q : N → ℝ} (hv : Viable (rollingClaims T q)) :
    Module.finrank ℝ (transferSpace (rollingClaims T q)) = Fintype.card (Option N) - 1 := by
  classical
  apply (lemma_16_10 hv T.root).mpr
  apply root_claims_of_edge_claims T
  intro n p hp
  cases n with
  | none =>
    have he : T.predecessor none = none := hr ▸ T.root_predecessor
    rw [he] at hp
    cases hp
  | some s =>
    exact ⟨-q s, neg_neg_of_pos (rollingClaims_price_positive T hr hv s),
      rollingClaims_edge_mem T q hp⟩

end Kreps.TimeAndUncertainty
