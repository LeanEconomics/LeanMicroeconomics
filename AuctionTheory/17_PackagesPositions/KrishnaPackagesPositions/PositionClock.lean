/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.PositionsVCG
import KrishnaPrivateValues.EnglishAuction

/-!
# The generalised English auction

Krishna, *Auction Theory*, §17.2, pp. 245-246: the rules of the auction and the strategies.

The states of the auction and the strategies are those of the English auction of Chapter 1
(`ClockState`, `EnglishStrategy`): the public information is who dropped out and at what price, and
the current price. A strategy names the price at which the bidder will drop out if nobody else does
so before; a price below the current one means dropping out at once. Whenever somebody drops out,
the others can revise their plans.

* Bidders drop out one at a time. If several plan to leave at the same price, a tie-breaking rule
  selects one of them, and the others may revise their plans at the new history. The book neglects
  ties; all results hold for every tie-breaking rule (`IsTieRule`).
* The bidder who drops out when `k` bidders are active gets position `k` if `k ≤ K`, at the price
  per unit at which the previous bidder dropped out. The last bidder gets position `1`.
* `positionStrategy` is the strategy (17.5)-(17.6). `equation_17_6_indifferent` is the indifference
  that characterises it, and `positionBid_strictMono` says that it increases with the value.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-! ### The rules -/

open Classical in
/-- The active bidders who plan to drop out first. -/
noncomputable def firstLeavers (σ : ι → EnglishStrategy ι) (s : ClockState ι) : Finset ι :=
  (active s).filter fun i => planned σ s i = lowestExit σ s (active s)

/-- A tie-breaking rule selects one of the bidders who drop out at the same price. It may depend on
the history. -/
def IsTieRule (τ : ClockState ι → Finset ι → ι) : Prop := ∀ s T, T.Nonempty → τ s T ∈ T

omit [Fintype ι] in
/-- Tie-breaking rules exist. -/
theorem exists_tieRule [Nonempty ι] : ∃ τ : ClockState ι → Finset ι → ι, IsTieRule τ := by
  classical
  refine ⟨fun _ T => if h : T.Nonempty then h.choose else Classical.arbitrary ι, fun _ T h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The bidder who drops out next. -/
noncomputable def leaver (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (s : ClockState ι) : ι := τ s (firstLeavers σ s)

open Classical in
/-- One round of the generalised English auction: the price rises until the next bidder drops
out. -/
noncomputable def positionStep (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (s : ClockState ι) : ClockState ι :=
  ⟨fun i => if i = leaver τ σ s then some (lowestExit σ s (active s)) else s.exit i,
    lowestExit σ s (active s)⟩

/-- The state after `n` bidders have dropped out. -/
noncomputable def positionStage (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι) :
    ℕ → ClockState ι
  | 0 => englishStart ι
  | n + 1 => positionStep τ σ (positionStage τ σ n)

/-- Krishna, p. 245: the bidder who gets position `k`: the one who drops out when `k` bidders are
active. For `k = 1` it is the bidder who remains at the end. For `k > K` there is no position. -/
noncomputable def positionWinner (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (k : ℕ) : ι := leaver τ σ (positionStage τ σ (Fintype.card ι - k))

/-- Krishna, p. 245: the price per unit of position `k`, which is the price at which the previous
bidder dropped out, when `k + 1` bidders were active. The book writes `p^{k+1}` or `b^{k+1}`. -/
noncomputable def unitPrice (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (k : ℕ) : ℝ := (positionStage τ σ (Fintype.card ι - k)).price

open Classical in
/-- The payoff of bidder `i` with value `v` in the generalised English auction: `α_k (v - p)` if he
gets position `k` at the price `p` per unit. For `k > K` this is `0`, since `α_k = 0`. -/
noncomputable def clockPayoff (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) (i : ι) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
    if positionWinner τ σ k = i then α k * (v - unitPrice τ σ k) else 0

open Classical in
/-- The total payment of bidder `i`: `α_k p` if he gets position `k` at the price `p` per unit. -/
noncomputable def clockPayment (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) (i : ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
    if positionWinner τ σ k = i then α k * unitPrice τ σ k else 0

/-! ### The course of the auction -/

variable {τ : ClockState ι → Finset ι → ι}

/-- The next leaver is active, and nobody plans to leave earlier. -/
theorem leaver_spec (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {s : ClockState ι}
    (h : (active s).Nonempty) : leaver τ σ s ∈ active s ∧
      planned σ s (leaver τ σ s) = lowestExit σ s (active s) := by
  classical
  obtain ⟨i, hi, he⟩ := exists_lowestExit σ s h
  have := hτ s (firstLeavers σ s) ⟨i, Finset.mem_filter.2 ⟨hi, he.symm⟩⟩
  exact Finset.mem_filter.1 this

/-- After a round all but the leaver are still active. -/
theorem active_step [DecidableEq ι] (σ : ι → EnglishStrategy ι) (s : ClockState ι) :
    active (positionStep τ σ s) = (active s).erase (leaver τ σ s) := by
  ext i
  rw [mem_active, Finset.mem_erase, mem_active, positionStep]
  by_cases h : i = leaver τ σ s <;> simp [h]

/-- After `n` rounds `N - n` bidders are active. -/
theorem card_active (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {n : ℕ}
    (hn : n ≤ Fintype.card ι) :
    (active (positionStage τ σ n)).card = Fintype.card ι - n := by
  classical
  induction n with
  | zero => rw [positionStage, active_englishStart, Finset.card_univ, Nat.sub_zero]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : (active (positionStage τ σ n)).Nonempty := Finset.card_pos.1 (by omega)
    rw [positionStage, active_step, Finset.card_erase_of_mem (leaver_spec hτ σ h2).1, h1]
    omega

/-- While `k ≥ 1` bidders are active, the one who drops out next is among them. -/
theorem positionWinner_active (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card ι) :
    positionWinner τ σ k ∈ active (positionStage τ σ (Fintype.card ι - k)) ∧
      ∀ i ∈ active (positionStage τ σ (Fintype.card ι - k)),
        planned σ (positionStage τ σ (Fintype.card ι - k)) (positionWinner τ σ k) ≤
          planned σ (positionStage τ σ (Fintype.card ι - k)) i := by
  have h1 := card_active hτ σ (n := Fintype.card ι - k) (by omega)
  have h2 := leaver_spec hτ σ (s := positionStage τ σ (Fintype.card ι - k))
    (Finset.card_pos.1 (by omega))
  exact ⟨h2.1, fun i hi => h2.2.trans_le (lowestExit_le σ _ hi)⟩

/-- The state with `k` active bidders follows from the state with `k + 1`. -/
theorem stage_pred (σ : ι → EnglishStrategy ι) {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) :
    positionStage τ σ (Fintype.card ι - k) =
      positionStep τ σ (positionStage τ σ (Fintype.card ι - (k + 1))) := by
  have : Fintype.card ι - k = (Fintype.card ι - (k + 1)) + 1 := by omega
  rw [this]; rfl

/-- The active bidders after one more exit. -/
theorem active_pred [DecidableEq ι] (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    active (positionStage τ σ (Fintype.card ι - k)) =
      (active (positionStage τ σ (Fintype.card ι - (k + 1)))).erase
        (positionWinner τ σ (k + 1)) := by
  rw [stage_pred σ hk, active_step]; rfl

/-- The price of position `k` is the exit price of the bidder who gets position `k + 1`. -/
theorem unitPrice_pred (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    unitPrice τ σ k = planned σ (positionStage τ σ (Fintype.card ι - (k + 1)))
      (positionWinner τ σ (k + 1)) := by
  have h1 := card_active hτ σ (n := Fintype.card ι - (k + 1)) (by omega)
  rw [unitPrice, stage_pred σ hk, positionWinner,
    (leaver_spec hτ σ (Finset.card_pos.1 (by omega))).2]
  rfl

/-- Active sets shrink. -/
theorem active_mono (σ : ι → EnglishStrategy ι) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ Fintype.card ι) :
    active (positionStage τ σ (Fintype.card ι - j)) ⊆
      active (positionStage τ σ (Fintype.card ι - k)) := by
  classical
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rw [active_pred σ hk]
    exact Finset.erase_subset _ _

/-- Different positions go to different bidders. -/
theorem positionWinner_inj (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {j k : ℕ} (hj : 1 ≤ j)
    (hjN : j ≤ Fintype.card ι) (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι)
    (h : positionWinner τ σ j = positionWinner τ σ k) : j = k := by
  classical
  have key : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι →
      positionWinner τ σ j ≠ positionWinner τ σ k := by
    intro j k hj hjk hk he
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := active_mono (τ := τ) σ (show j ≤ m by omega) (by omega)
      (positionWinner_active hτ σ hj (by omega)).1
    rw [active_pred σ hk, he] at h1
    exact Finset.notMem_erase _ _ h1
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact absurd h (key j k hj h1 hkN)
  · exact h1
  · exact absurd h.symm (key k j hk h1 hjN)

/-- Every bidder drops out once, or remains at the end. -/
theorem exists_position (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) (i : ι) :
    ∃ k, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ positionWinner τ σ k = i := by
  classical
  have h : (Finset.Icc 1 (Fintype.card ι)).image (positionWinner τ σ) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj k hk hjk
    rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
    exact positionWinner_inj hτ σ hj.1 hj.2 hk.1 hk.2 hjk
  have h1 := Finset.mem_univ i
  rw [← h] at h1
  obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h1
  rw [Finset.mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, he⟩

/-- The payoff of the bidder who gets position `k`. -/
theorem clockPayoff_eq (hτ : IsTieRule τ) (α : ℕ → ℝ) (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (v : ℝ) :
    clockPayoff α τ σ (positionWinner τ σ k) v = α k * (v - unitPrice τ σ k) ∧
      clockPayment α τ σ (positionWinner τ σ k) = α k * unitPrice τ σ k := by
  classical
  have h : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 (Fintype.card ι),
      if positionWinner τ σ j = positionWinner τ σ k then f j else 0) = f k := fun f => by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have : positionWinner τ σ j ≠ positionWinner τ σ k := fun he =>
        hne (positionWinner_inj hτ σ hj.1 hj.2 hk hkN he)
      simp [this]
    · intro hc
      exact absurd (Finset.mem_Icc.2 ⟨hk, hkN⟩) hc
  constructor
  · rw [clockPayoff]; convert h fun j => α j * (v - unitPrice τ σ j)
  · rw [clockPayment]; convert h fun j => α j * unitPrice τ σ j

/-! ### The strategies (17.5) and (17.6) -/

/-- **Equations (17.5) and (17.6)** (Krishna, p. 246): the drop-out price `β_k(x, p)` of a bidder
with value `x` when `k` bidders are active and the last one dropped out at the price `p`: it is `x`
if `k > K`, and `x - (α_k / α_{k-1}) (x - p)` if `k ≤ K`. -/
noncomputable def positionBid (α : ℕ → ℝ) (K k : ℕ) (x p : ℝ) : ℝ :=
  if K < k then x else x - α k / α (k - 1) * (x - p)

/-- The strategy `β = (β_N, …, β_2)` of (17.5) and (17.6) for a bidder with value `x`. It depends
only on the number of active bidders and on the last drop-out price, which is the current price. -/
noncomputable def positionStrategy (ι : Type*) [Fintype ι] (α : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    EnglishStrategy ι := fun s => positionBid α K (active s).card x s.price

variable {α : ℕ → ℝ} {K : ℕ}

/-- **Claim** (Krishna, p. 246): with the drop-out price `β_k(x, p)` a bidder with value `x` is
indifferent between position `k` at the price `p` and position `k - 1` at the price `β_k(x, p)`.
This also holds for `k > K`, where position `k` is worth nothing. -/
theorem equation_17_6_indifferent (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (x p : ℝ) :
    α (k - 1) * (x - positionBid α K k x p) = α k * (x - p) := by
  unfold positionBid
  split_ifs with h
  · rw [hα.zero k h]; ring
  · have := hα.pos (k - 1) (by omega) (by omega)
    field_simp
    ring

/-- The slope of `β_k`. -/
theorem positionBid_eq (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x p, positionBid α K k x p = (1 - ρ) * x + ρ * p := by
  unfold positionBid
  by_cases h : K < k
  · exact ⟨0, le_rfl, one_pos, fun x p => by simp [h]⟩
  · have h1 := hα.pos (k - 1) (by omega) (by omega)
    have h2 := hα.lt_succ (k := k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h2
    exact ⟨α k / α (k - 1), div_nonneg (hα.nonneg (by omega)) h1.le, (div_lt_one h1).2 h2,
      fun x p => by simp only [h, ↓reduceIte]; ring⟩

/-- **Claim** (Krishna, p. 246): `β_k(x, p)` is a strictly increasing function of `x`. -/
theorem positionBid_strictMono (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (p : ℝ) :
    StrictMono fun x => positionBid α K k x p := by
  obtain ⟨ρ, -, h1, h⟩ := positionBid_eq hα hk
  intro x y hxy
  simp only [h]
  have := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
  linarith

/-- The prescribed drop-out price is between the current price and the value, if the current price
does not exceed the value. Otherwise it is below the current price: the bidder leaves at once. -/
theorem positionBid_mem (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) {x p : ℝ} :
    (p ≤ x → p ≤ positionBid α K k x p ∧ positionBid α K k x p ≤ x) ∧
      (x < p → positionBid α K k x p ≤ p) := by
  obtain ⟨ρ, h0, h1, h⟩ := positionBid_eq hα hk
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [h]
    constructor <;> nlinarith
  · rw [h]
    nlinarith

/-- The price of a position when a bidder with value `x` who follows the strategy has dropped out,
in terms of total payments: `α_{k-1} β_k(x, p) = (α_{k-1} - α_k) x + α_k p` (Krishna, p. 247). -/
theorem positionBid_total (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (x p : ℝ) :
    α (k - 1) * positionBid α K k x p = (α (k - 1) - α k) * x + α k * p := by
  have := equation_17_6_indifferent hα hk x p
  linarith

end Krishna.PackagesPositions
