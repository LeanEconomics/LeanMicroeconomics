/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.PositionClock

/-!
# Equilibrium of the generalised English auction

Krishna, *Auction Theory*, Proposition 17.2, pp. 245-247.

* `followers_state`: as long as only bidders who follow the strategy (17.5)-(17.6) have dropped
  out, they have left in the order of their values, and the total price of each position is (17.4)
  for the values of those who left.
* `deviation_payoff`: a bidder whose rivals follow the strategy can only choose his position from a
  fixed menu of positions and prices, whatever he does.
* `proposition_17_2_equilibrium`: the strategy is an ex post equilibrium against all
  history-dependent deviations.
* `proposition_17_2_outcome`, `proposition_17_2`: the allocation is efficient and the payments are
  those of the VCG mechanism.
* `positionGame`, `proposition_17_2_noRegret`: the statement for the game of incomplete information,
  with any joint distribution of the values.

Values are nonnegative; the book takes them from `[0, 1]`. Ties are allowed, and are broken by any
rule. It is needed that there are fewer positions than bidders, as the book assumes.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.PrivateValues Krishna.Foundations

variable {ι : Type*} [Fintype ι] {τ : ClockState ι → Finset ι → ι} {α : ℕ → ℝ} {K : ℕ}

/-- **The course of the auction while followers drop out.** Suppose that the bidders in `F` follow
the strategy (17.5)-(17.6), and that all who dropped out before `k` bidders remained belong to `F`.
Then the current price does not exceed the value of any active follower, all who left have lower or
equal values than he has, and the total price of position `k` is
`∑_{j=k+1}^{K+1} (α_{j-1} - α_j) x^j`, where `x^j` is the value of the bidder who left when `j` were
active. -/
theorem followers_state (hτ : IsTieRule τ) (hα : IsPositions α K) (hK : K < Fintype.card ι)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {F : ι → Prop}
    (hF : ∀ j, F j → σ j = positionStrategy ι α K (x j)) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card ι)
    (hw : ∀ m, k < m → m ≤ Fintype.card ι → F (positionWinner τ σ m)) :
    (∀ a ∈ active (positionStage τ σ (Fintype.card ι - k)), F a → unitPrice τ σ k ≤ x a ∧
      ∀ m, k < m → m ≤ Fintype.card ι → x (positionWinner τ σ m) ≤ x a) ∧
      α k * unitPrice τ σ k = positionPay α K (fun j => x (positionWinner τ σ j)) k := by
  classical
  induction hkN using Nat.decreasingInduction with
  | self =>
    have h0 : unitPrice τ σ (Fintype.card ι) = 0 := by
      rw [unitPrice, Nat.sub_self]; rfl
    refine ⟨fun a _ _ => ⟨by rw [h0]; exact hx a, fun m h1 h2 => absurd h1 (by omega)⟩, ?_⟩
    rw [h0, positionPay_eq_menu, menuPrice_of_lt hK, mul_zero]
  | of_succ k hkN ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega) fun m h1 h2 => hw m (by omega) h2
    have hact := positionWinner_active hτ σ (k := k + 1) (by omega) hkN
    have hcard := card_active hτ σ (n := Fintype.card ι - (k + 1)) (by omega)
    have hcard' : Fintype.card ι - (Fintype.card ι - (k + 1)) = k + 1 := by omega
    rw [hcard'] at hcard
    have hplan : ∀ a ∈ active (positionStage τ σ (Fintype.card ι - (k + 1))), F a →
        planned σ (positionStage τ σ (Fintype.card ι - (k + 1))) a =
          positionBid α K (k + 1) (x a) (unitPrice τ σ (k + 1)) := fun a ha hFa => by
      rw [planned, hF a hFa, positionStrategy, hcard]
      exact max_eq_right ((positionBid_mem hα (by omega)).1 (ih1 a ha hFa).1).1
    have hFl := hw (k + 1) (by omega) hkN
    have hprice : unitPrice τ σ k = positionBid α K (k + 1) (x (positionWinner τ σ (k + 1)))
        (unitPrice τ σ (k + 1)) := by
      rw [unitPrice_pred hτ σ hkN, hplan _ hact.1 hFl]
    constructor
    · intro a ha hFa
      rw [active_pred σ hkN] at ha
      have ha' := Finset.mem_of_mem_erase ha
      have h1 : x (positionWinner τ σ (k + 1)) ≤ x a := by
        have h2 := hact.2 a ha'
        rw [hplan _ hact.1 hFl, hplan a ha' hFa] at h2
        exact (positionBid_strictMono hα (by omega) _).le_iff_le.1 h2
      refine ⟨?_, fun m hm hmN => ?_⟩
      · rw [hprice]
        exact ((positionBid_mem hα (by omega)).1 (ih1 _ hact.1 hFl).1).2.trans h1
      · rcases (Nat.succ_le_of_lt hm).eq_or_lt with h2 | h2
        · rw [← h2]; exact h1
        · exact (ih1 a ha' hFa).2 m h2 hmN
    · have h1 := positionBid_total hα (k := k + 1) (by omega) (x (positionWinner τ σ (k + 1)))
        (unitPrice τ σ (k + 1))
      rw [Nat.add_sub_cancel] at h1
      rw [hprice, h1, ih2, positionPay_eq_menu, positionPay_eq_menu]
      rcases le_or_gt k K with h2 | h2
      · rw [menuPrice_step h2]
      · rw [hα.zero _ h2, hα.zero _ (h2.trans (Nat.lt_succ_self k)), menuPrice_of_lt h2,
          menuPrice_of_lt (h2.trans (Nat.lt_succ_self k))]
        ring

/-- If a set `A` contains the bidders with the highest values, then its lowest value has the rank
`|A|`. -/
theorem IsRanking.lowest {κ : Type*} [Fintype κ] {x : κ → ℝ} {e : ℕ → κ} (h : IsRanking x e)
    {A : Finset κ} {a : κ} (ha : a ∈ A) (hmin : ∀ c ∈ A, x a ≤ x c)
    (hout : ∀ c ∈ A, ∀ l, l ∉ A → x l ≤ x c) : x a = x (e A.card) := by
  classical
  have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨a, ha⟩
  have hle : A.card ≤ Fintype.card κ := Finset.card_le_univ A
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : A ⊆ (Finset.Icc 1 (A.card - 1)).image e := fun c hc => by
      obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank c
      refine Finset.mem_image.2 ⟨r, Finset.mem_Icc.2 ⟨hr, ?_⟩, rfl⟩
      by_contra hn
      have := h.anti A.card r hpos (by omega) hrN
      linarith [hmin _ hc]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.Icc 1 (A.card - 1)) (f := e)
    rw [Nat.card_Icc] at h2
    omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.Icc 1 A.card).image e ⊆ A.erase a := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_Icc] at hr
      have h1 := h.anti r A.card hr.1 hr.2 hle
      refine Finset.mem_erase.2 ⟨fun he => ?_, ?_⟩
      · rw [he] at h1; linarith
      · by_contra hn
        linarith [hout a ha _ hn]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn fun j hj k hk hjk => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
        exact h.inj j k hj.1 (by omega) hk.1 (by omega) hjk,
      Nat.card_Icc, Finset.card_erase_of_mem ha] at h1
    omega

/-- Let the rivals of bidder `i` follow the strategy, and let `e` rank them by their values. If `i`
gets position `k`, then the rival who gets position `j + 1 > k` is the one with rank `j`. -/
theorem rival_rank [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {i : ι}
    (hF : ∀ j, j ≠ i → σ j = positionStrategy ι α K (x j)) {e : ℕ → {j // j ≠ i}}
    (he : IsRanking (fun j : {j // j ≠ i} => x j) e) {k : ℕ} (hk : 1 ≤ k)
    (hi : positionWinner τ σ k = i) {j : ℕ} (hj : k ≤ j) (hjN : j + 1 ≤ Fintype.card ι) :
    x (positionWinner τ σ (j + 1)) = x (e j) := by
  have hne : ∀ m, k < m → m ≤ Fintype.card ι → positionWinner τ σ m ≠ i := fun m h1 h2 hc => by
    have := positionWinner_inj hτ σ hk (by omega) (by omega) h2 (hi.trans hc.symm)
    omega
  have hs := followers_state hτ hα hK hx hF hk (by omega) hne
  have hs1 := followers_state hτ hα hK hx hF (k := j) (by omega) (by omega)
    fun m h1 h2 => hne m (by omega) h2
  have hs2 := followers_state hτ hα hK hx hF (k := j + 1) (by omega) hjN
    fun m h1 h2 => hne m (by omega) h2
  let B := active (positionStage τ σ (Fintype.card ι - (j + 1)))
  have hiB : i ∈ B := by
    have h1 := (positionWinner_active hτ σ hk (by omega)).1
    rw [hi] at h1
    exact active_mono σ (by omega) hjN h1
  have hwB := (positionWinner_active hτ σ (k := j + 1) (by omega) hjN).1
  let A : Finset {j // j ≠ i} := B.subtype fun j => j ≠ i
  have hcard : A.card = j := by
    rw [Finset.card_subtype, Finset.filter_ne' B i, Finset.card_erase_of_mem hiB,
      card_active hτ σ (by omega)]
    omega
  have h1 := he.lowest (A := A) (a := ⟨positionWinner τ σ (j + 1), hne _ (by omega) hjN⟩)
    (Finset.mem_subtype.2 hwB) (fun c hc => ?_) fun c hc l hl => ?_
  · rw [hcard] at h1
    exact h1
  · rw [Finset.mem_subtype] at hc
    by_cases hcw : c.1 = positionWinner τ σ (j + 1)
    · simp only [hcw, le_refl]
    · refine (hs1.1 c.1 ?_ c.2).2 (j + 1) (by omega) hjN
      rw [active_pred σ hjN]
      exact Finset.mem_erase.2 ⟨hcw, hc⟩
  · rw [Finset.mem_subtype] at hc hl
    obtain ⟨m, hm, hmN, hml⟩ := exists_position hτ σ l.1
    have hjm : j + 1 < m := by
      by_contra hn
      refine hl ?_
      rw [← hml]
      exact active_mono σ (by omega) hjN (positionWinner_active hτ σ hm hmN).1
    have := (hs2.1 c.1 hc c.2).2 m hjm hmN
    rwa [hml] at this

/-- **The menu of a deviating bidder** (Krishna, p. 246): if the rivals of bidder `i` follow the
strategy (17.5)-(17.6) and `y₁ ≥ y₂ ≥ …` are their values, then whatever strategy bidder `i` uses,
he gets some position `k`, and his payoff is `α_k xⁱ - ∑_{j=k}^{K} (α_j - α_{j+1}) y_j`. So the
price of each position does not depend on what he does. -/
theorem deviation_payoff [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {i : ι}
    (hF : ∀ j, j ≠ i → σ j = positionStrategy ι α K (x j)) {e : ℕ → {j // j ≠ i}}
    (he : IsRanking (fun j : {j // j ≠ i} => x j) e) :
    ∃ k, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ positionWinner τ σ k = i ∧
      clockPayoff α τ σ i (x i) = α k * x i - menuPrice α K (fun j => x (e j)) k := by
  obtain ⟨k, hk, hkN, hi⟩ := exists_position hτ σ i
  refine ⟨k, hk, hkN, hi, ?_⟩
  have h1 := (clockPayoff_eq hτ α σ hk hkN (x i)).1
  have h2 := (followers_state hτ hα hK hx hF hk hkN fun m h1 h2 hc => by
    have := positionWinner_inj hτ σ hk hkN (by omega) h2 (hi.trans hc.symm)
    omega).2
  rw [hi] at h1
  rw [h1, mul_sub, h2, positionPay_eq_menu, menuPrice, menuPrice]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [rival_rank hτ hα hK hx hF he hk hi hj.1 (by omega)]

/-- **Proposition 17.2, equilibrium** (Krishna, pp. 245-246): in the generalised English auction
with fewer positions than bidders, the symmetric strategy (17.5)-(17.6) is an *ex post* equilibrium:
for all values, no bidder can gain by any other strategy, which may depend on the whole history,
even if he knew the values of the others. Ties may be broken by any rule. -/
theorem proposition_17_2_equilibrium [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) (d : EnglishStrategy ι) :
    clockPayoff α τ (Function.update (fun j => positionStrategy ι α K (x j)) i d) i (x i) ≤
      clockPayoff α τ (fun j => positionStrategy ι α K (x j)) i (x i) := by
  rcases Nat.eq_zero_or_pos K with h0 | hK0
  · have h1 : ∀ σ : ι → EnglishStrategy ι, clockPayoff α τ σ i (x i) = 0 := fun σ =>
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_Icc] at hk
        rw [hα.zero k (by omega), zero_mul, ite_self]
    rw [h1, h1]
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
  have : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he⟩ := exists_ranking fun j : {j // j ≠ i} => x j
  obtain ⟨k, hk, -, -, h1⟩ := deviation_payoff (α := α) hτ hα hK hx
    (σ := Function.update (fun j => positionStrategy ι α K (x j)) i d) (i := i)
    (fun j hj => Function.update_of_ne hj _ _) he
  obtain ⟨r, hr, hrN, hi, h2⟩ := deviation_payoff (α := α) hτ hα hK hx
    (σ := fun j => positionStrategy ι α K (x j)) (i := i) (fun j _ => rfl) he
  rw [h1, h2]
  have hs := fun m (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card ι) => followers_state hτ hα hK hx
    (σ := fun j => positionStrategy ι α K (x j)) (F := fun _ => True) (fun j _ => rfl) h1 h2
    fun _ _ _ => trivial
  have hact := positionWinner_active hτ (fun j => positionStrategy ι α K (x j)) hr hrN
  rw [hi] at hact
  refine menu_optimal hα hr (fun j hj hjr => ?_) (fun j hj hjK => ?_) hk
  · -- the rivals who are still active have higher values
    let B := active (positionStage τ (fun j => positionStrategy ι α K (x j)) (Fintype.card ι - r))
    let A : Finset {j // j ≠ i} := B.subtype fun j => j ≠ i
    have hAc : A.card = r - 1 := by
      rw [Finset.card_subtype, Finset.filter_ne' B i, Finset.card_erase_of_mem hact.1,
        card_active hτ _ (by omega)]
      omega
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun c => x c) hAne
    have h3 := he.lowest ha hmin fun c hc l hl => by
      rw [Finset.mem_subtype] at hc hl
      obtain ⟨m, hm, hmN, hml⟩ := exists_position hτ (fun j => positionStrategy ι α K (x j)) l.1
      have hrm : r < m := by
        by_contra hn
        refine hl ?_
        rw [← hml]
        exact active_mono _ (by omega) hrN (positionWinner_active hτ _ hm hmN).1
      have := ((hs r hr hrN).1 c.1 hc trivial).2 m hrm hmN
      rwa [hml] at this
    have h4 := he.anti j A.card hj (by omega) (by omega)
    have h5 : x i ≤ x a := by
      rw [Finset.mem_subtype] at ha
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have h6 := ((hs m (by omega) (by omega)).1 a.1 (by
        rw [active_pred _ hrN, hi]
        exact Finset.mem_erase.2 ⟨a.2, ha⟩) trivial).2 (m + 1) (by omega) hrN
      rwa [hi] at h6
    linarith
  · have h3 := rival_rank hτ hα hK hx (σ := fun j => positionStrategy ι α K (x j)) (i := i)
      (fun j _ => rfl) he hr hi hj (by omega)
    rw [← h3]
    exact ((hs r hr hrN).1 i hact.1 trivial).2 (j + 1) (by omega) (by omega)

/-- Krishna, p. 245: the allocation of the positions in the generalised English auction. -/
noncomputable def clockAlloc [DecidableEq ι] (K : ℕ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) : Allocation ι (Fin K) := posAlloc K (positionWinner τ σ)

/-- **Proposition 17.2, outcome** (Krishna, pp. 246-247): if all bidders follow the strategy
(17.5)-(17.6), positions are allotted in the order of the values, and the total payment for position
`k` is `M^k = ∑_{j=k+1}^{K+1} (α_{j-1} - α_j) x^j`. -/
theorem proposition_17_2_outcome (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let σ : ι → EnglishStrategy ι := fun j => positionStrategy ι α K (x j)
    IsRanking x (positionWinner τ σ) ∧ ∀ k, 1 ≤ k → k ≤ Fintype.card ι →
      clockPayment α τ σ (positionWinner τ σ k) =
        positionPay α K (fun j => x (positionWinner τ σ j)) k := by
  intro σ
  have hs := fun m (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card ι) => followers_state hτ hα hK hx
    (σ := σ) (F := fun _ => True) (fun j _ => rfl) h1 h2 fun _ _ _ => trivial
  refine ⟨⟨fun j k hj hjN hk hkN h => positionWinner_inj hτ σ hj hjN hk hkN h,
    fun j k hj hjk hkN => ?_⟩, fun k hk hkN => ?_⟩
  · rcases hjk.eq_or_lt with h | h
    · rw [h]
    · exact ((hs j hj (by omega)).1 _
        (positionWinner_active hτ σ hj (by omega)).1 trivial).2 k h hkN
  · rw [(clockPayoff_eq hτ α σ hk hkN 0).2, (hs k hk hkN).2]

/-- **Proposition 17.2** (Krishna, p. 245): the generalised English auction with `K < N` positions
has a symmetric *ex post* equilibrium, given by (17.5) and (17.6). For all values `x` its allocation
of the positions is efficient, and every VCG mechanism that selects this allocation has the same
payments. If the values of the bidders are different, every VCG mechanism selects this
allocation. -/
theorem proposition_17_2 [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ (i : ι) (d : EnglishStrategy ι),
      clockPayoff α τ (Function.update (fun j => positionStrategy ι α K (x j)) i d) i (x i) ≤
        clockPayoff α τ (fun j => positionStrategy ι α K (x j)) i (x i)) ∧
    ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      let σ : ι → EnglishStrategy ι := fun j => positionStrategy ι α K (x j)
      let y : ι → PackageValue (Fin K) := fun j => posValue α K (x j)
      IsEfficient y (clockAlloc K τ σ) ∧
      ∀ (X : ι → Set (PackageValue (Fin K))) (S : AllocationRule ι (Fin K)), EfficientOn X S →
        (∀ i, 0 ∈ X i) → (∀ i, y i ∈ X i) →
          (S y = clockAlloc K τ σ → ∀ i, clockPayment α τ σ i = vcgPay S y i) ∧
          (Function.Injective x →
            S y = clockAlloc K τ σ ∧ ∀ i, clockPayment α τ σ i = vcgPay S y i) := by
  refine ⟨fun x hx i d => proposition_17_2_equilibrium hτ hα hK hx i d, fun x hx => ?_⟩
  intro σ y
  obtain ⟨h1, h2⟩ := proposition_17_2_outcome hτ hα hK hx
  refine ⟨positions_efficient hα hx h1 hK, fun X S hS h0 hX => ?_⟩
  have key : S y = clockAlloc K τ σ → ∀ i, clockPayment α τ σ i = vcgPay S y i := fun h i => by
    obtain ⟨k, hk, hkN, rfl⟩ := exists_position hτ σ i
    rw [h2 k hk hkN]
    exact (vcgPay_positions hα hx h1 hK hS h0 hX h hk hkN).symm
  refine ⟨key, fun hinj => ?_⟩
  have h3 := positions_unique hα hx hinj h1 hK (hS y hX)
  exact ⟨h3, key h3⟩

/-! ### The game of incomplete information -/

/-- The generalised English auction as a game of incomplete information, as in Appendix F. Values
lie in `V`, such as `[0, 1]`, with any joint distribution; the book assumes independence. -/
noncomputable def positionGame (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι) {V : Set ℝ}
    (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => EnglishStrategy ι) (fun _ : ι => V) where
  signals := S
  payoff i σ x := clockPayoff α τ σ i (x i)

/-- **Proposition 17.2** (Krishna, p. 245) in the terms of Appendix F: the strategy has the
no-regret property for every distribution of the values. So it is an ex post equilibrium, and in
particular a Bayesian-Nash equilibrium, provided that the expected payoffs exist. -/
theorem proposition_17_2_noRegret [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (positionGame α τ S).NoRegret (fun _ x => positionStrategy ι α K x) ∧
      ((positionGame α τ S).InterimIntegrable (fun _ x => positionStrategy ι α K x) →
        (positionGame α τ S).IsExPost fun _ x => positionStrategy ι α K x) := by
  have h : (positionGame α τ S).NoRegret fun _ x => positionStrategy ι α K x := fun i x d =>
    proposition_17_2_equilibrium hτ hα hK (x := fun j => (x j : ℝ)) (fun j => hV (x j).2) i d
  exact ⟨h, fun hint => h.isExPost hint⟩

end Krishna.PackagesPositions
