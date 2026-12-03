/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SubtreeCashFlows
import TimeAndUncertainty.PricingCone
import TimeAndUncertainty.SecuritiesAssumptions

/-!
# State-based financial contingent claims

Kreps I, pp. 413–414 and Problem 16.6, p. 433. Each terminal state has a security
paying one there and zero elsewhere, traded precisely at its strict ancestors.
The present-value formula forces all positive pricing vectors to be proportional.
The previously proved annihilator characterization then proves completeness.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- A terminal contingency has no strictly later descendant. -/
def Terminal (T : EventTree N) (n : N) : Prop := ∀ m, ¬ StrictDescendant T n m

/-- Securities in the state-based family are indexed by terminal contingencies. -/
abbrev TerminalState (T : EventTree N) := {n : N // Terminal T n}

/-- Every contingency in a finite event tree lies on a terminal state's history. -/
theorem terminal_descendant [Finite N] (T : EventTree N) (n : N) :
    ∃ s : TerminalState T, n ∈ ancestry T s.val := by
  classical
  let := Fintype.ofFinite N
  let D := Finset.univ.filter (fun m => n ∈ ancestry T m)
  have hn : n ∈ D := by simp [D, self_mem_ancestry]
  obtain ⟨s, hs, hmax⟩ := D.exists_max_image T.date ⟨n, hn⟩
  have hns : n ∈ ancestry T s := (Finset.mem_filter.mp hs).2
  refine ⟨⟨s, ?_⟩, hns⟩
  intro m hm
  have hnm := ancestry_trans T hns hm.1
  have hle := hmax m (by simp [D, hnm])
  exact (not_lt_of_ge hle) (strictDescendant_date_lt T hm)

open Classical in
/-- The literal state-based claims: trade on the strict history and pay one at its terminal node. -/
noncomputable def stateClaims (T : EventTree N) (q : N → TerminalState T → ℝ) :
    Securities N (TerminalState T) where
  predecessor := T.predecessor
  trades := fun n s => StrictDescendant T n s.val
  price := q
  dividend := fun n s => if n = s.val then 1 else 0

/-- On a nontrivial horizon, the state-based family satisfies Assumption 16.5. -/
theorem stateClaims_bookSecurities (T : EventTree N) (q : N → TerminalState T → ℝ)
    (hr : ¬ Terminal T T.root) : BookSecurities T (stateClaims T q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [stateClaims]
    split_ifs <;> norm_num
  · intro n s hn
    exact ⟨s.val, hn⟩
  · intro n s hn
    have he : n = s.val := by
      by_contra he
      simp [stateClaims, he] at hn
    subst n
    have hs : T.root ≠ s.val := fun h => hr (h ▸ s.property)
    exact ⟨T.root, ⟨root_mem_ancestry T s.val, hs⟩,
      ⟨root_mem_ancestry T s.val, hs⟩⟩

variable [Fintype N]

open Classical in
/-- A terminal unit claim has state-price value equal to its one possible future payout. -/
theorem stateClaims_future_value (T : EventTree N) (q : N → TerminalState T → ℝ)
    (π : N → ℝ) (n : N) (s : TerminalState T) :
    futureDividendValue T (stateClaims T q) π n s =
      if StrictDescendant T n s.val then π s.val else 0 := by
  classical
  unfold futureDividendValue
  rw [Finset.sum_eq_single s.val]
  · simp [stateClaims]
  · intro m _ hm
    simp [stateClaims, hm]
  · simp

open Classical in
/-- Every traded state-based claim costs the ratio of terminal and current state prices. -/
theorem stateClaims_price_ratio (T : EventTree N) (q : N → TerminalState T → ℝ)
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace (stateClaims T q)))
    {n : N} {s : TerminalState T} (h : StrictDescendant T n s.val) :
    q n s = π s.val / π n := by
  have he := lemma_16_11a_formula T (stateClaims T q) rfl hπ h
  change q n s = presentValuePrice T (stateClaims T q) π n s at he
  simpa only [presentValuePrice, stateClaims_future_value, h, ite_true] using he

open Classical in
/-- Present-value quotes explicitly witness viability of the state-based security structure. -/
theorem stateClaims_viable (T : EventTree N) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    Viable (stateClaims T (fun n s =>
      if StrictDescendant T n s.val then π s.val / π n else 0)) := by
  classical
  apply (lemma_16_11b T _ rfl hπ ?_).1
  intro n s hs
  change StrictDescendant T n s.val at hs
  change (if StrictDescendant T n s.val then π s.val / π n else 0) = _
  simp only [presentValuePrice, stateClaims_future_value, hs, ite_true]

open Classical in
/-- All positive pricing vectors of state-based claims have the same normalized node prices. -/
theorem stateClaims_pricing_proportional (T : EventTree N)
    (q : N → TerminalState T → ℝ) {π σ : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace (stateClaims T q)))
    (hσ : σ ∈ PricingVectors (transferSpace (stateClaims T q))) :
    σ = (σ T.root / π T.root) • π := by
  classical
  funext n
  change σ n = (σ T.root / π T.root) * π n
  by_cases hn : n = T.root
  · subst n
    exact (div_mul_cancel₀ _ (hπ.1 T.root).ne').symm
  obtain ⟨s, hs⟩ := terminal_descendant T n
  have hsr : T.root ≠ s.val := by
    intro he
    rw [← he, ancestry_root] at hs
    exact hn (by simpa using hs)
  have hroot : StrictDescendant T T.root s.val := ⟨root_mem_ancestry T _, hsr⟩
  have hrπ := stateClaims_price_ratio T q hπ hroot
  have hrσ := stateClaims_price_ratio T q hσ hroot
  have hleaf : σ s.val = (σ T.root / π T.root) * π s.val := by
    have he := (div_eq_div_iff (hπ.1 T.root).ne' (hσ.1 T.root).ne').mp
      (hrπ.symm.trans hrσ)
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (hπ.1 T.root).ne').mpr
    nlinarith
  by_cases he : n = s.val
  · simpa [he] using hleaf
  have hd : StrictDescendant T n s.val := ⟨hs, he⟩
  have hnπ := (eq_div_iff (hπ.1 n).ne').mp (stateClaims_price_ratio T q hπ hd)
  have hnσ := (eq_div_iff (hσ.1 n).ne').mp (stateClaims_price_ratio T q hσ hd)
  have hq : q n s ≠ 0 := by
    rw [stateClaims_price_ratio T q hπ hd]
    exact (div_pos (hπ.1 s.val) (hπ.1 n)).ne'
  apply mul_left_cancel₀ hq
  calc
    q n s * σ n = σ s.val := hnσ
    _ = (σ T.root / π T.root) * π s.val := hleaf
    _ = q n s * ((σ T.root / π T.root) * π n) := by rw [← hnπ]; ring

open Classical in
/-- **Problem 16.6, state-based claims:** every viable quote vector gives complete markets. -/
theorem problem_16_6_state (T : EventTree N) (q : N → TerminalState T → ℝ)
    (hv : Viable (stateClaims T q)) :
    Module.finrank ℝ (transferSpace (stateClaims T q)) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply lemma_16_10_sufficient hπ T.root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [stateClaims_pricing_proportional T q hπ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 T.root).ne']
  ring

end Kreps.TimeAndUncertainty
