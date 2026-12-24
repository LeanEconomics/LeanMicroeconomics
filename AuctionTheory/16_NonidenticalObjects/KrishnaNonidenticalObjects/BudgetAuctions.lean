/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.BundlingExamples
import Mathlib.Data.EReal.Basic

/-!
# Sequential English auctions with budget constraints

Krishna, *Auction Theory*, §16.6, pp. 235-236. Object `a` (`0 : Fin 2`) and then object `b` (`1 :
Fin 2`) are sold in English auctions to two bidders with commonly known values and budgets.

**The game.** In a clock auction with two bidders the auction ends when one of them drops out, so a
strategy in one auction is a drop-out price, and the outcome is that the bidder with the higher
drop-out price wins and pays the lower one (`clockPay`; ties are broken by a fair coin). A strategy
in the whole game is a drop-out price for `a` and, for every winner `j` and price `p` of the first
auction, a drop-out price for `b`. No bidder may stay in beyond what is left of his budget; `⊤`
stands for no budget. The value of `b` for the bidder who holds `a` is `x(ab) - x(a)`.

**The equilibrium notion** (`IsSequentialEq`): in the second auction, after every result of the
first one, each bidder uses a weakly dominant drop-out price; given this, the drop-out prices in the
first auction are best responses to each other, and none of them is weakly dominated.

**Correction.** The table gives `x¹(ab) = 16`, but the text uses the value `3` of `b` for bidder 1
also when he holds `a`, which means `x¹(ab) = 14 + 3 = 17`.

* With `x¹(ab) = 17` the book's results are right for every equilibrium: `claim_16_no_budgets`
  (prices `8` and `3`, revenue `11`) and `claim_16_budgets` (prices `11` and `2`, revenue `13`).
* With the printed `x¹(ab) = 16` every equilibrium has prices `7` and `2` and revenue `9`, both with
  and without the budgets: `claim_16_no_budgets_printed_false`, `claim_16_budgets_printed_false`.
-/

namespace Krishna.NonidenticalObjects

/-! ### One clock auction -/

/-- The payoff in a clock auction with two bidders of a bidder who drops out at `b` when his rival
drops out at `c`: `W p` is his payoff if he wins at the price `p`, and `L p` his payoff if he loses
and the price is `p`. -/
noncomputable def clockPay (W L : ℝ → ℝ) (b c : ℝ) : ℝ :=
  if c < b then W c else if b < c then L b else (W c + L b) / 2

/-- The bidder with the higher drop-out price wins. -/
theorem clockPay_win {W L : ℝ → ℝ} {b c : ℝ} (h : c < b) : clockPay W L b c = W c := by
  simp [clockPay, h]

/-- The bidder with the lower drop-out price loses. -/
theorem clockPay_lose {W L : ℝ → ℝ} {b c : ℝ} (h : b < c) : clockPay W L b c = L b := by
  simp [clockPay, h, not_lt.2 h.le]

/-- Ties are broken by a fair coin. -/
theorem clockPay_tie (W L : ℝ → ℝ) (b : ℝ) : clockPay W L b b = (W b + L b) / 2 := by
  simp [clockPay]

/-- Only the payoffs at the price that is reached matter. -/
theorem clockPay_congr {W W' L L' : ℝ → ℝ} {b c : ℝ} (hW : c ≤ b → W c = W' c)
    (hL : b ≤ c → L b = L' b) : clockPay W L b c = clockPay W' L' b c := by
  rcases lt_trichotomy c b with h | rfl | h
  · rw [clockPay_win h, clockPay_win h, hW h.le]
  · rw [clockPay_tie, clockPay_tie, hW le_rfl, hL le_rfl]
  · rw [clockPay_lose h, clockPay_lose h, hL h.le]

/-- If winning at the price `q` gives `A - q` and losing gives `C`, it is dominant to stay in until
the price reaches `A - C`, or as long as is affordable if this is less. -/
theorem clockPay_dominant {A C t : ℝ} {afford : ℝ → Prop} (ht : t ≤ A - C)
    (hmax : ∀ b, afford b → b ≤ t ∨ t = A - C) {b : ℝ} (hb : afford b) (c : ℝ) :
    clockPay (fun q => A - q) (fun _ => C) b c ≤ clockPay (fun q => A - q) (fun _ => C) t c := by
  rcases lt_trichotomy c t with h | rfl | h
  · rw [clockPay_win h]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
    · rw [clockPay_tie]; linarith
    · rw [clockPay_lose k]; linarith
  · rw [clockPay_tie]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
      rcases hmax b hb with h1 | h1 <;> linarith
    · rw [clockPay_tie]
    · rw [clockPay_lose k]; linarith
  · rw [clockPay_lose h]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
      rcases hmax b hb with h1 | h1 <;> linarith
    · rw [clockPay_tie]
      rcases hmax c hb with h1 | h1 <;> linarith
    · rw [clockPay_lose k]

/-- Any other drop-out price does strictly worse against some drop-out price of the rival, which
lies strictly between the two. -/
theorem clockPay_strict {A C t : ℝ} {afford : ℝ → Prop} (ht : t ≤ A - C)
    (hmax : ∀ b, afford b → b ≤ t ∨ t = A - C) {b : ℝ} (hb : afford b) (hne : b ≠ t) :
    ∃ c, min b t < c ∧ c < max b t ∧
      clockPay (fun q => A - q) (fun _ => C) b c <
        clockPay (fun q => A - q) (fun _ => C) t c := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(b + t) / 2, ?_, ?_, ?_⟩
    · rw [min_eq_left h.le]; linarith
    · rw [max_eq_right h.le]; linarith
    · rw [clockPay_lose (by linarith), clockPay_win (by linarith)]; linarith
  · refine ⟨(b + t) / 2, ?_, ?_, ?_⟩
    · rw [min_eq_right h.le]; linarith
    · rw [max_eq_left h.le]; linarith
    · rw [clockPay_win (by linarith), clockPay_lose (by linarith)]
      rcases hmax b hb with h1 | h1 <;> linarith

/-! ### The two auctions -/

/-- The other bidder. -/
def rival (i : Fin 2) : Fin 2 := 1 - i

/-- What bidder `i` holds after the first auction if `j` won it. -/
def heldAfter (i j : Fin 2) : Finset (Fin 2) := if i = j then {0} else ∅

/-- What bidder `i` has spent in the first auction if `j` won it at the price `p`. -/
def spentAfter (i j : Fin 2) (p : ℝ) : ℝ := if i = j then p else 0

/-- The value of `b` for bidder `i` in the second auction if `j` won the first one. -/
def marginalB (v : Fin 2 → PackageValue (Fin 2)) (i j : Fin 2) : ℝ :=
  v i (insert 1 (heldAfter i j)) - v i (heldAfter i j)

/-- Bidder `i`'s final payoff, the value of the objects that he holds less his payments, if `j` won
`a` at the price `p` and the drop-out prices in the second auction are `b` and, for the rival, `c`.
-/
noncomputable def secondPay (v : Fin 2 → PackageValue (Fin 2)) (i j : Fin 2) (p b c : ℝ) : ℝ :=
  clockPay (fun q => v i (insert 1 (heldAfter i j)) - spentAfter i j p - q)
    (fun _ => v i (heldAfter i j) - spentAfter i j p) b c

variable (v : Fin 2 → PackageValue (Fin 2)) (w : Fin 2 → EReal) in
/-- `b` is a feasible and weakly dominant drop-out price for bidder `i` in the second auction: his
total payments stay within his budget, and no other feasible price does better against any drop-out
price of the rival. -/
structure IsDominantSecond (i j : Fin 2) (p b : ℝ) : Prop where
  nonneg : 0 ≤ b
  afford : ((spentAfter i j p + b : ℝ) : EReal) ≤ w i
  best : ∀ b', 0 ≤ b' → ((spentAfter i j p + b' : ℝ) : EReal) ≤ w i →
    ∀ c, 0 ≤ c → secondPay v i j p b' c ≤ secondPay v i j p b c

/-- Bidder `i`'s payoff as a function of the drop-out prices `b` and, for the rival, `c` in the
first auction, when `β i j p` is the drop-out price of bidder `i` in the second auction after `j`
won the first one at the price `p`. -/
noncomputable def firstPay (v : Fin 2 → PackageValue (Fin 2)) (β : Fin 2 → Fin 2 → ℝ → ℝ)
    (i : Fin 2) (b c : ℝ) : ℝ :=
  clockPay (fun p => secondPay v i i p (β i i p) (β (rival i) i p))
    (fun p => secondPay v i (rival i) p (β i (rival i) p) (β (rival i) (rival i) p)) b c

variable (v : Fin 2 → PackageValue (Fin 2)) (w : Fin 2 → EReal) in
/-- An equilibrium of the two sequential English auctions with values `v` and budgets `w`, where `d`
are the drop-out prices in the first auction and `β` those in the second one. After every possible
result of the first auction the second-auction prices are weakly dominant. The first-auction prices
are best responses to each other, and no feasible price weakly dominates them: if another price is
never worse, it is never better either. -/
structure IsSequentialEq (d : Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  afford : ∀ i, (d i : EReal) ≤ w i
  second : ∀ i j (p : ℝ), 0 ≤ p → (∀ k, (p : EReal) ≤ w k) → IsDominantSecond v w i j p (β i j p)
  nash : ∀ i (b : ℝ), 0 ≤ b → (b : EReal) ≤ w i →
    firstPay v β i b (d (rival i)) ≤ firstPay v β i (d i) (d (rival i))
  undominated : ∀ i (b : ℝ), 0 ≤ b → (b : EReal) ≤ w i →
    (∀ c : ℝ, 0 ≤ c → (c : EReal) ≤ w (rival i) → firstPay v β i (d i) c ≤ firstPay v β i b c) →
    ∀ c : ℝ, 0 ≤ c → (c : EReal) ≤ w (rival i) → firstPay v β i b c = firstPay v β i (d i) c

/-- The seller's revenue: the price of `a` plus the price of `b`, averaged over the coin in case of
a tie in the first auction. -/
noncomputable def salesRevenue (d : Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ → ℝ) : ℝ :=
  if d 1 < d 0 then d 1 + min (β 0 0 (d 1)) (β 1 0 (d 1))
  else if d 0 < d 1 then d 0 + min (β 0 1 (d 0)) (β 1 1 (d 0))
  else d 0 + (min (β 0 0 (d 0)) (β 1 0 (d 0)) + min (β 0 1 (d 0)) (β 1 1 (d 0))) / 2

/-! ### The second auction -/

/-- The weakly dominant drop-out price in the second auction is unique: the value of `b`, or
whatever is affordable if this is less. -/
theorem isDominantSecond_iff {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal}
    {i j : Fin 2} {p t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ marginalB v i j)
    (hta : ((spentAfter i j p + t : ℝ) : EReal) ≤ w i)
    (hmax : ∀ b : ℝ, ((spentAfter i j p + b : ℝ) : EReal) ≤ w i → b ≤ t ∨ t = marginalB v i j)
    (b : ℝ) : IsDominantSecond v w i j p b ↔ b = t := by
  have e : marginalB v i j = (v i (insert 1 (heldAfter i j)) - spentAfter i j p) -
      (v i (heldAfter i j) - spentAfter i j p) := by rw [marginalB]; ring
  rw [e] at ht
  have hmax' : ∀ b : ℝ, ((spentAfter i j p + b : ℝ) : EReal) ≤ w i → b ≤ t ∨
      t = (v i (insert 1 (heldAfter i j)) - spentAfter i j p) -
        (v i (heldAfter i j) - spentAfter i j p) := fun b hb => by rw [← e]; exact hmax b hb
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc, -, hlt⟩ := clockPay_strict ht hmax' h.afford hne
    exact absurd (h.best t h0 hta c ((le_min h.nonneg h0).trans hc.le)) (not_le.2 hlt)
  · rintro rfl
    exact ⟨h0, hta, fun b' _ hb' c _ => clockPay_dominant ht hmax' hb' c⟩

/-- **Claim, corrected** (Krishna, p. 236): in the second auction bidder `i` stays in until the
price reaches the minimum of his residual budget `ω - (what he spent)` and his value of `b`. This
value is `xⁱ(ab) - xⁱ(a)` if he holds `a`; the book writes `xⁱ(b)` in both cases. The price is the
only weakly dominant one. -/
theorem claim_16_second_bid {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal} {i j : Fin 2}
    {p ω : ℝ} (hw : w i = (ω : EReal)) (hm : 0 ≤ marginalB v i j) (hp : spentAfter i j p ≤ ω)
    (b : ℝ) :
    IsDominantSecond v w i j p b ↔ b = min (ω - spentAfter i j p) (marginalB v i j) := by
  refine isDominantSecond_iff (le_min (by linarith) hm) (min_le_right _ _) ?_ (fun b hb => ?_) b
  · rw [hw, EReal.coe_le_coe_iff]
    linarith [min_le_left (ω - spentAfter i j p) (marginalB v i j)]
  · rw [hw, EReal.coe_le_coe_iff] at hb
    rcases le_total (ω - spentAfter i j p) (marginalB v i j) with h | h
    · left; rw [min_eq_left h]; linarith
    · right; exact min_eq_right h

/-- Without a budget bidder `i` stays in the second auction until the price reaches his value of
`b`. -/
theorem claim_16_second_bid_top {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal}
    {i j : Fin 2} {p : ℝ} (hw : w i = ⊤) (hm : 0 ≤ marginalB v i j) (b : ℝ) :
    IsDominantSecond v w i j p b ↔ b = marginalB v i j :=
  isDominantSecond_iff hm le_rfl (hw ▸ le_top) (fun _ _ => Or.inr rfl) b

/-! ### The example -/

/-- The values of the example (Krishna, p. 235), with `s` in place of `x¹(ab)`. The table has `s =
16`. -/
def salesValues (s : ℝ) : Fin 2 → PackageValue (Fin 2) := ![twoGoods 14 3 s, twoGoods 8 4 12]

/-- No budget constraints. -/
noncomputable def noBudgets : Fin 2 → EReal := fun _ => ⊤

/-- The budgets `13` and `11` of the example (Krishna, p. 236). -/
noncomputable def exBudgets : Fin 2 → EReal := ![((13 : ℝ) : EReal), ((11 : ℝ) : EReal)]

/-- The values of `b` in the second auction. -/
theorem marginalB_sales (s : ℝ) :
    marginalB (salesValues s) 0 0 = s - 14 ∧ marginalB (salesValues s) 0 1 = 3 ∧
      marginalB (salesValues s) 1 0 = 4 ∧ marginalB (salesValues s) 1 1 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [marginalB, salesValues, heldAfter, twoGoods]
  norm_num

/-- The final payoffs of bidder 1 in terms of the prices in the second auction. -/
theorem secondPay_zero (s p b c : ℝ) :
    secondPay (salesValues s) 0 0 p b c = clockPay (fun q => s - p - q) (fun _ => 14 - p) b c ∧
      secondPay (salesValues s) 0 1 p b c = clockPay (fun q => 3 - q) (fun _ => 0) b c := by
  constructor <;> simp [secondPay, salesValues, heldAfter, spentAfter, twoGoods]

/-- The final payoffs of bidder 2 in terms of the prices in the second auction. -/
theorem secondPay_one (s p b c : ℝ) :
    secondPay (salesValues s) 1 1 p b c = clockPay (fun q => 12 - p - q) (fun _ => 8 - p) b c ∧
      secondPay (salesValues s) 1 0 p b c = clockPay (fun q => 4 - q) (fun _ => 0) b c := by
  constructor <;> simp [secondPay, salesValues, heldAfter, spentAfter, twoGoods]

/-! ### No budgets -/

/-- The first auction without budgets, given dominant play in the second one. Bidder 1 gets `14 - p`
if he wins `a` at the price `p` and `0` otherwise. Bidder 2 gets `9 - p` if he wins `a` at the price
`p` and `18 - s` otherwise. -/
theorem firstPay_noBudgets {s : ℝ} (hs' : s < 18) {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    firstPay (salesValues s) β 0 b c = clockPay (fun p => 14 - p) (fun _ => 0) b c ∧
      firstPay (salesValues s) β 1 b c = clockPay (fun p => 9 - p) (fun _ => 18 - s) b c := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  constructor
  · refine clockPay_congr (fun _ => ?_) (fun _ => ?_)
    · simp only [r0]
      rw [hβ 0 0 c hc, hβ 1 0 c hc, m00, m10, (secondPay_zero s c _ _).1,
        clockPay_lose (by linarith)]
    · simp only [r0]
      rw [hβ 0 1 b hb, hβ 1 1 b hb, m01, m11, (secondPay_zero s b _ _).2,
        clockPay_lose (by norm_num)]
  · refine clockPay_congr (fun _ => ?_) (fun _ => ?_)
    · simp only [r1]
      rw [hβ 1 1 c hc, hβ 0 1 c hc, m01, m11, (secondPay_one s c _ _).1,
        clockPay_win (by norm_num)]
      ring
    · simp only [r1]
      rw [hβ 1 0 b hb, hβ 0 0 b hb, m00, m10, (secondPay_one s b _ _).2,
        clockPay_win (by linarith)]
      ring

/-- Without budgets, for `14 ≤ s < 18`, the only equilibrium drop-out prices for `a` are `14` and `s
- 9`. Bidder 1 wins `a` at the price `s - 9`, bidder 2 wins `b` at the price `s - 14`, and the
revenue is `2s - 23`. An equilibrium exists. -/
theorem noBudgets_equilibrium {s : ℝ} (hs : 14 ≤ s) (hs' : s < 18) :
    (∃ d β, IsSequentialEq (salesValues s) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues s) noBudgets d β →
        d 0 = 14 ∧ d 1 = s - 9 ∧ β 0 0 (d 1) = s - 14 ∧ β 1 0 (d 1) = 4 ∧
          salesRevenue d β = 2 * s - 23 := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have hm : ∀ i j, 0 ≤ marginalB (salesValues s) i j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [m00]; linarith
    · rw [m01]; norm_num
    · rw [m10]; norm_num
    · rw [m11]; norm_num
  have hdom0 : ∀ b c : ℝ, clockPay (fun p => 14 - p) (fun _ => 0) b c ≤
      clockPay (fun p => 14 - p) (fun _ => 0) 14 c := fun b c =>
    clockPay_dominant (afford := fun _ => True) (by norm_num) (fun _ _ => Or.inr (by norm_num))
      trivial c
  have hdom1 : ∀ b c : ℝ, clockPay (fun p => 9 - p) (fun _ => 18 - s) b c ≤
      clockPay (fun p => 9 - p) (fun _ => 18 - s) (s - 9) c := fun b c =>
    clockPay_dominant (afford := fun _ => True) (by linarith) (fun _ _ => Or.inr (by ring))
      trivial c
  constructor
  · let β : Fin 2 → Fin 2 → ℝ → ℝ := fun i j _ => marginalB (salesValues s) i j
    have hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j := fun _ _ _ _ => rfl
    let d : Fin 2 → ℝ := ![14, s - 9]
    have hd : ∀ i, 0 ≤ d i := Fin.forall_fin_two.2
      ⟨by simp [d], by change 0 ≤ s - 9; linarith⟩
    have hbest : ∀ i b c, 0 ≤ b → 0 ≤ c →
        firstPay (salesValues s) β i b c ≤ firstPay (salesValues s) β i (d i) c := by
      refine Fin.forall_fin_two.2 ⟨fun b c hb hc => ?_, fun b c hb hc => ?_⟩
      · rw [(firstPay_noBudgets hs' hβ hb hc).1, (firstPay_noBudgets hs' hβ (hd 0) hc).1]
        exact hdom0 b c
      · rw [(firstPay_noBudgets hs' hβ hb hc).2, (firstPay_noBudgets hs' hβ (hd 1) hc).2]
        exact hdom1 b c
    exact ⟨d, β, hd, fun _ => le_top,
      fun i j p _ _ => (claim_16_second_bid_top rfl (hm i j) _).2 rfl,
      fun i b hb _ => hbest i b _ hb (hd _),
      fun i b hb _ h c hc hc' => le_antisymm (hbest i b c hb hc) (h c hc hc')⟩
  · intro d β h
    have hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j := fun i j p hp =>
      (claim_16_second_bid_top rfl (hm i j) _).1 (h.second i j p hp fun _ => le_top)
    have hs9 : 0 ≤ s - 9 := by linarith
    have hd0 : d 0 = 14 := by
      by_contra hne
      obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (A := 14) (C := 0) (t := 14)
        (afford := fun _ => True) (by norm_num) (fun _ _ => Or.inr (by norm_num)) trivial hne
      have hc0 : 0 ≤ c := (le_min (h.nonneg 0) (by norm_num)).trans hc.le
      have := h.undominated 0 14 (by norm_num) le_top (fun c hc _ => by
        rw [(firstPay_noBudgets hs' hβ (h.nonneg 0) hc).1,
          (firstPay_noBudgets hs' hβ (by norm_num) hc).1]
        exact hdom0 _ _) c hc0 le_top
      rw [(firstPay_noBudgets hs' hβ (h.nonneg 0) hc0).1,
        (firstPay_noBudgets hs' hβ (by norm_num) hc0).1] at this
      exact absurd this hlt.ne'
    have hd1 : d 1 = s - 9 := by
      by_contra hne
      obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (A := 9) (C := 18 - s) (t := s - 9)
        (afford := fun _ => True) (by linarith) (fun _ _ => Or.inr (by ring)) trivial hne
      have hc0 : 0 ≤ c := (le_min (h.nonneg 1) hs9).trans hc.le
      have := h.undominated 1 (s - 9) hs9 le_top (fun c hc _ => by
        rw [(firstPay_noBudgets hs' hβ (h.nonneg 1) hc).2,
          (firstPay_noBudgets hs' hβ hs9 hc).2]
        exact hdom1 _ _) c hc0 le_top
      rw [(firstPay_noBudgets hs' hβ (h.nonneg 1) hc0).2,
        (firstPay_noBudgets hs' hβ hs9 hc0).2] at this
      exact absurd this hlt.ne'
    have b0 : β 0 0 (d 1) = s - 14 := (hβ 0 0 _ (h.nonneg 1)).trans m00
    have b1 : β 1 0 (d 1) = 4 := (hβ 1 0 _ (h.nonneg 1)).trans m10
    refine ⟨hd0, hd1, b0, b1, ?_⟩
    have hlt : d 1 < d 0 := by rw [hd0, hd1]; linarith
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [b0, b1, hd1, min_eq_left (by linarith)]
    ring

/-- **Claim, corrected** (Krishna, p. 236): without budgets, and with `x¹(ab) = 17`, bidder 1 wins
`a` at the price `8`, bidder 2 wins `b` at the price `3`, and the revenue is `11`, in every
equilibrium. -/
theorem claim_16_no_budgets :
    (∃ d β, IsSequentialEq (salesValues 17) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 17) noBudgets d β →
        d 1 < d 0 ∧ d 1 = 8 ∧ β 0 0 8 = 3 ∧ β 0 0 8 < β 1 0 8 ∧ salesRevenue d β = 11 := by
  obtain ⟨h1, h2⟩ := noBudgets_equilibrium (s := 17) (by norm_num) (by norm_num)
  refine ⟨h1, fun d β h => ?_⟩
  obtain ⟨d0, d1, b0, b1, hr⟩ := h2 d β h
  norm_num at d1 b0 hr
  rw [d1] at b0 b1
  exact ⟨by rw [d0, d1]; norm_num, d1, b0, by rw [b0, b1]; norm_num, hr⟩

/-- **The claim on p. 236 is false as printed** (Krishna): with the table's `x¹(ab) = 16` and no
budgets, the prices are `7` and `2`, and the revenue is `9` and not `11`, in every equilibrium. -/
theorem claim_16_no_budgets_printed_false :
    (∃ d β, IsSequentialEq (salesValues 16) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 16) noBudgets d β →
        d 1 < d 0 ∧ d 1 = 7 ∧ β 0 0 7 = 2 ∧ β 0 0 7 < β 1 0 7 ∧ salesRevenue d β = 9 := by
  obtain ⟨h1, h2⟩ := noBudgets_equilibrium (s := 16) (by norm_num) (by norm_num)
  refine ⟨h1, fun d β h => ?_⟩
  obtain ⟨d0, d1, b0, b1, hr⟩ := h2 d β h
  norm_num at d1 b0 hr
  rw [d1] at b0 b1
  exact ⟨by rw [d0, d1]; norm_num, d1, b0, by rw [b0, b1]; norm_num, hr⟩

/-! ### Budgets -/

/-- The drop-out prices in the second auction with the budgets `13` and `11`. -/
noncomputable def budgetBid (s : ℝ) : Fin 2 → Fin 2 → ℝ → ℝ := fun i j p =>
  min (![13, 11] i - spentAfter i j p) (marginalB (salesValues s) i j)

/-- Bidder 2's payoff from winning `a` at the price `p` with the budgets `13` and `11`. For `p < 8`
he can still outbid bidder 1 in the second auction. -/
noncomputable def winPayTwo (p : ℝ) : ℝ := if p < 8 then 9 - p else if p = 8 then 1 / 2 else 8 - p

/-- Winning `a` at the price `p` gives bidder 2 at most `9 - p`. -/
theorem winPayTwo_le (p : ℝ) : winPayTwo p ≤ 9 - p := by
  unfold winPayTwo; split_ifs <;> linarith

/-- The budgets are respected iff the prices are at most `13` and `11`. -/
theorem exBudgets_iff (b : ℝ) :
    ((b : EReal) ≤ exBudgets 0 ↔ b ≤ 13) ∧ ((b : EReal) ≤ exBudgets 1 ↔ b ≤ 11) :=
  ⟨EReal.coe_le_coe_iff, EReal.coe_le_coe_iff⟩

/-- `budgetBid` gives the weakly dominant prices of the second auction after every possible result
of the first one, and there are no others. -/
theorem budgetBid_iff {s : ℝ} (hs : 14 ≤ s) (i j : Fin 2) {p : ℝ} (hp' : p ≤ 11)
    (b : ℝ) : IsDominantSecond (salesValues s) exBudgets i j p b ↔ b = budgetBid s i j p := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have hm : 0 ≤ marginalB (salesValues s) i j := by
    revert i j
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [m00]; linarith
    · rw [m01]; norm_num
    · rw [m10]; norm_num
    · rw [m11]; norm_num
  have hsp : spentAfter i j p ≤ 11 := by unfold spentAfter; split_ifs <;> linarith
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hm hsp => ?_, fun hm hsp => ?_⟩
  · exact claim_16_second_bid (ω := 13) rfl hm (by linarith) b
  · exact claim_16_second_bid (ω := 11) rfl hm hsp b

/-- The values of `budgetBid`. -/
theorem budgetBid_eq (s p : ℝ) :
    budgetBid s 0 0 p = min (13 - p) (s - 14) ∧ budgetBid s 0 1 p = 3 ∧
      budgetBid s 1 0 p = 4 ∧ budgetBid s 1 1 p = min (11 - p) 4 := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [budgetBid, m00, spentAfter]
  · simp [budgetBid, m01, spentAfter]; norm_num
  · simp [budgetBid, m10, spentAfter]; norm_num
  · simp [budgetBid, m11, spentAfter]

/-- The first auction with the budgets `13` and `11`, given dominant play in the second one. Bidder
1 gets `14 - p` if he wins `a` at the price `p`, and `max 0 (p - 8)` if he loses it at the price
`p`. If bidder 2 loses `a` at the price `p`, he buys `b` for bidder 1's drop-out price `min (13 - p)
(s - 14)`. -/
theorem firstPay_budgets {s : ℝ} (hs' : s < 18) {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (c ≤ 11 → firstPay (salesValues s) β 0 b c =
      clockPay (fun p => 14 - p) (fun p => max 0 (p - 8)) b c) ∧
    (b ≤ 11 → firstPay (salesValues s) β 1 b c =
      clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c) := by
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  constructor
  · intro hc1
    refine clockPay_congr (fun _ => ?_) (fun hbc => ?_)
    · obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s c
      simp only [r0]
      rw [hβ 0 0 c hc hc1, hβ 1 0 c hc hc1, e1, e3, (secondPay_zero s c _ _).1,
        clockPay_lose ((min_le_right _ _).trans_lt (by linarith))]
    · have hb1 := hbc.trans hc1
      obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s b
      simp only [r0]
      rw [hβ 0 1 b hb hb1, hβ 1 1 b hb hb1, e2, e4, (secondPay_zero s b _ _).2]
      rcases lt_trichotomy b 8 with h | rfl | h
      · rw [clockPay_lose (lt_min (by linarith) (by norm_num)), max_eq_left (by linarith)]
      · norm_num [clockPay]
      · have h3 : min (11 - b) 4 = 11 - b := min_eq_left (by linarith)
        rw [h3, clockPay_win (by linarith), max_eq_right (by linarith)]
        ring
  · intro hb1
    refine clockPay_congr (fun hcb => ?_) (fun _ => ?_)
    · have hc1 := hcb.trans hb1
      obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s c
      simp only [r1]
      rw [hβ 1 1 c hc hc1, hβ 0 1 c hc hc1, e2, e4, (secondPay_one s c _ _).1]
      rcases lt_trichotomy c 8 with h | rfl | h
      · rw [clockPay_win (lt_min (by linarith) (by norm_num))]
        simp only [winPayTwo, h, ↓reduceIte]
        ring
      · norm_num [clockPay, winPayTwo]
      · have h3 : min (11 - c) 4 = 11 - c := min_eq_left (by linarith)
        rw [h3, clockPay_lose (by linarith)]
        simp only [winPayTwo, not_lt.2 h.le, h.ne', ↓reduceIte]
    · obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s b
      simp only [r1]
      rw [hβ 1 0 b hb hb1, hβ 0 0 b hb hb1, e1, e3, (secondPay_one s b _ _).2,
        clockPay_win ((min_le_right _ _).trans_lt (by linarith))]

/-- **Claim** (Krishna, p. 236): as long as the price of `a` is at most `11`, it is not in bidder
1's interest to drop out. Staying in until the end is weakly dominant for him in the first auction:
winning `a` at `p ≤ 11` gives at least `3`, and dropping out gives at most `3`. -/
theorem claim_16_stay_in (b : ℝ) {c : ℝ} (hc : c ≤ 11) :
    clockPay (fun p => 14 - p) (fun p => max 0 (p - 8)) b c ≤ 14 - c := by
  rcases lt_trichotomy c b with h | rfl | h
  · rw [clockPay_win h]
  · rw [clockPay_tie]
    have : max 0 (c - 8) ≤ 14 - c := max_le (by linarith) (by linarith)
    linarith
  · rw [clockPay_lose h]
    exact max_le (by linarith) (by linarith)

/-- In every equilibrium with the budgets `13` and `11` bidder 1 stays in the first auction at least
until the price `11`. -/
theorem budgets_bidder_one {s : ℝ} (hs' : s < 18) {d : Fin 2 → ℝ}
    {β : Fin 2 → Fin 2 → ℝ → ℝ} (h : IsSequentialEq (salesValues s) exBudgets d β)
    (hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p) : 11 ≤ d 0 := by
  have r0 : rival 0 = 1 := by decide
  by_contra hlt
  rw [not_le] at hlt
  have h1 := h.undominated 0 13 (by norm_num) ((exBudgets_iff 13).1.2 le_rfl) (fun c hc hc' => by
    rw [r0] at hc'
    have hc1 := (exBudgets_iff c).2.1 hc'
    rw [(firstPay_budgets hs' hβ (h.nonneg 0) hc).1 hc1,
      (firstPay_budgets hs' hβ (by norm_num) hc).1 hc1, clockPay_win (b := 13) (by linarith)]
    exact claim_16_stay_in _ hc1) 11 (by norm_num)
      (by rw [r0]; exact (exBudgets_iff 11).2.2 le_rfl)
  rw [(firstPay_budgets hs' hβ (h.nonneg 0) (by norm_num)).1 le_rfl,
    (firstPay_budgets hs' hβ (by norm_num) (by norm_num)).1 le_rfl,
    clockPay_win (b := 13) (by norm_num), clockPay_lose hlt] at h1
  have h2 : max 0 (d 0 - 8) < 3 := max_lt (by norm_num) (by linarith)
  linarith

/-- Dominant play in the second auction, as it follows from an equilibrium. -/
theorem budgets_second {s : ℝ} (hs : 14 ≤ s) {d : Fin 2 → ℝ} {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (h : IsSequentialEq (salesValues s) exBudgets d β) :
    ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p := fun i j p hp hp' =>
  (budgetBid_iff hs i j hp' _).1 (h.second i j p hp (Fin.forall_fin_two.2
    ⟨(exBudgets_iff p).1.2 (by linarith), (exBudgets_iff p).2.2 hp'⟩))

/-- An equilibrium with the budgets `13` and `11`: bidder 1 stays in the first auction as long as he
can, and bidder 2's price `d₂` is a best response to this which no price weakly dominates. -/
theorem budgets_exists {s : ℝ} (hs : 14 ≤ s) (hs' : s < 18) {d₂ : ℝ} (h0 : 0 ≤ d₂) (h1 : d₂ ≤ 11)
    (hbest : ∀ b, 0 ≤ b → b ≤ 11 → 4 - min (13 - b) (s - 14) ≤ 4 - min (13 - d₂) (s - 14))
    (hund : ∀ b, 0 ≤ b → b ≤ 11 →
      (∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) d₂ c ≤
          clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c) →
      ∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c =
          clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) d₂ c) :
    IsSequentialEq (salesValues s) exBudgets ![13, d₂] (budgetBid s) := by
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  have hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → budgetBid s i j p = budgetBid s i j p :=
    fun _ _ _ _ _ => rfl
  have hd0 : (![13, d₂] : Fin 2 → ℝ) 0 = 13 := rfl
  have hd1 : (![13, d₂] : Fin 2 → ℝ) 1 = d₂ := rfl
  have hdom : ∀ b c, 0 ≤ b → 0 ≤ c → c ≤ 11 → firstPay (salesValues s) (budgetBid s) 0 b c ≤
      firstPay (salesValues s) (budgetBid s) 0 13 c := fun b c hb hc hc1 => by
    rw [(firstPay_budgets hs' hβ hb hc).1 hc1, (firstPay_budgets hs' hβ (by norm_num) hc).1 hc1,
      clockPay_win (b := 13) (by linarith)]
    exact claim_16_stay_in b hc1
  refine ⟨Fin.forall_fin_two.2 ⟨by rw [hd0]; norm_num, by rwa [hd1]⟩,
    Fin.forall_fin_two.2 ⟨(exBudgets_iff _).1.2 le_rfl, (exBudgets_iff _).2.2 h1⟩,
    fun i j p hp hp' => (budgetBid_iff hs i j ((exBudgets_iff p).2.1 (hp' 1)) _).2 rfl,
    Fin.forall_fin_two.2 ⟨fun b hb _ => ?_, fun b hb hb' => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun b hb _ h c hc hc' => ?_, fun b hb hb' h c hc hc' => ?_⟩⟩
  · rw [r0, hd0, hd1]; exact hdom b d₂ hb h0 h1
  · have hb1 := (exBudgets_iff b).2.1 hb'
    rw [r1, hd0, hd1, (firstPay_budgets hs' hβ hb (by norm_num)).2 hb1,
      (firstPay_budgets hs' hβ h0 (by norm_num)).2 h1, clockPay_lose (by linarith),
      clockPay_lose (by linarith)]
    exact hbest b hb hb1
  · rw [r0] at hc'
    exact le_antisymm (hdom b c hb hc ((exBudgets_iff c).2.1 hc')) (h c hc (by rwa [r0]))
  · have hb1 := (exBudgets_iff b).2.1 hb'
    rw [r1] at hc' h
    rw [hd1, (firstPay_budgets hs' hβ hb hc).2 hb1, (firstPay_budgets hs' hβ h0 hc).2 h1]
    refine hund b hb hb1 (fun c hc hc' => ?_) c hc ((exBudgets_iff c).1.1 hc')
    have := h c hc ((exBudgets_iff c).1.2 hc')
    rwa [hd1, (firstPay_budgets hs' hβ hb hc).2 hb1, (firstPay_budgets hs' hβ h0 hc).2 h1] at this

/-- **Claim, corrected** (Krishna, p. 236): with the budgets `13` and `11`, and with `x¹(ab) = 17`,
bidder 1 wins `a` at the price `11`, bidder 2 wins `b` at the price `2`, and the revenue is `13`, in
every equilibrium. Bidder 2 stays in the first auction until his budget is exhausted, beyond his
value `8` of `a`. So the budgets raise the revenue from `11` to `13`. -/
theorem claim_16_budgets :
    (∃ d β, IsSequentialEq (salesValues 17) exBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 17) exBudgets d β →
        d 1 < d 0 ∧ d 1 = 11 ∧ β 0 0 11 = 2 ∧ β 0 0 11 < β 1 0 11 ∧ salesRevenue d β = 13 := by
  constructor
  · refine ⟨_, _, budgets_exists (s := 17) (d₂ := 11) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (fun b _ hb => ?_) fun b _ hb h => ?_⟩
    · have h1 : (2 : ℝ) ≤ min (13 - b) (17 - 14) := le_min (by linarith) (by norm_num)
      have h2 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      linarith
    · -- against a rival who stays in until `13`, only `b = 11` does as well as `11`
      have h1 := h 13 (by norm_num) le_rfl
      rw [clockPay_lose (by norm_num), clockPay_lose (by linarith)] at h1
      have h2 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      have h3 : b = 11 := by
        refine le_antisymm hb ?_
        by_contra hlt
        have : (2 : ℝ) < min (13 - b) (17 - 14) := lt_min (by linarith) (by norm_num)
        linarith
      intro c _ _
      rw [h3]
  · intro d β h
    have r1 : rival 1 = 0 := by decide
    have hβ := budgets_second (by norm_num) h
    have hs' : (17 : ℝ) < 18 := by norm_num
    have hd0 := budgets_bidder_one hs' h hβ
    have hd1n := h.nonneg 1
    have hd1 := (exBudgets_iff (d 1)).2.1 (h.afford 1)
    have hnash : ∀ b, 0 ≤ b → b ≤ 11 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (17 - 14)) b (d 0) ≤
          clockPay winPayTwo (fun p => 4 - min (13 - p) (17 - 14)) (d 1) (d 0) := by
      intro b hb hb1
      have := h.nash 1 b hb ((exBudgets_iff b).2.2 hb1)
      rwa [r1, (firstPay_budgets hs' hβ hb (h.nonneg 0)).2 hb1,
        (firstPay_budgets hs' hβ hd1n (h.nonneg 0)).2 hd1] at this
    have hd0' : 11 < d 0 := by
      refine lt_of_le_of_ne hd0 fun he => ?_
      rcases hd1.eq_or_lt with h11 | h11
      · -- at a tie at `11` bidder 2 prefers to drop out at `0`
        have := hnash 0 le_rfl (by norm_num)
        rw [h11, ← he, clockPay_lose (by norm_num), clockPay_tie] at this
        norm_num [winPayTwo] at this
      · -- against `11` bidder 2 always wants to stay in a little longer
        set b := (max (d 1) 10 + 11) / 2 with hb
        have h10 : max (d 1) 10 < 11 := max_lt h11 (by norm_num)
        have hb1 : b < 11 := by rw [hb]; linarith
        have hb2 : d 1 < b := by
          have := le_max_left (d 1) 10; rw [hb]; linarith
        have hb3 : 10 < b := by
          have := le_max_right (d 1) 10; rw [hb]; linarith
        have := hnash b (by linarith) hb1.le
        rw [← he, clockPay_lose hb1, clockPay_lose h11] at this
        have h4 : min (13 - b) (17 - 14) = 13 - b := min_eq_left (by linarith)
        have h5 : 13 - b < min (13 - d 1) (17 - 14) := lt_min (by linarith) (by linarith)
        linarith
    have hd1' : d 1 = 11 := by
      refine le_antisymm hd1 ?_
      by_contra hlt
      have := hnash 11 (by norm_num) le_rfl
      rw [clockPay_lose hd0', clockPay_lose (hd1.trans_lt hd0')] at this
      have h4 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      have h5 : (2 : ℝ) < min (13 - d 1) (17 - 14) := lt_min (by linarith) (by norm_num)
      linarith
    have b0 : β 0 0 11 = 2 := by
      rw [hβ 0 0 11 (by norm_num) le_rfl, (budgetBid_eq 17 11).1]; norm_num
    have b1 : β 1 0 11 = 4 := by
      rw [hβ 1 0 11 (by norm_num) le_rfl, (budgetBid_eq 17 11).2.2.1]
    have hlt : d 1 < d 0 := hd1' ▸ hd0'
    refine ⟨hlt, hd1', b0, by rw [b0, b1]; norm_num, ?_⟩
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [hd1', b0, b1]; norm_num

/-- **The claim on p. 236 is false as printed** (Krishna): with the table's `x¹(ab) = 16`, the
budgets `13` and `11` do not change anything. In every equilibrium the prices are `7` and `2`,
bidder 2 does not overbid, and the revenue is `9` and not `13`. The reason is that bidder 1, once he
holds `a`, bids only `2` for `b`, which his residual budget always allows. -/
theorem claim_16_budgets_printed_false :
    (∃ d β, IsSequentialEq (salesValues 16) exBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 16) exBudgets d β →
        d 1 < d 0 ∧ d 1 = 7 ∧ β 0 0 7 = 2 ∧ β 0 0 7 < β 1 0 7 ∧ salesRevenue d β = 9 := by
  have hL : ∀ b : ℝ, b ≤ 11 → 4 - min (13 - b) (16 - 14) = 2 := fun b hb => by
    have : min (13 - b) (16 - 14) = 2 := by
      rw [min_eq_right (by linarith)]; norm_num
    rw [this]; norm_num
  have hW7 : ∀ c : ℝ, c < 8 → winPayTwo c = 9 - c := fun c hc => by
    simp only [winPayTwo, hc, ↓reduceIte]
  -- dropping out at `7` is weakly dominant for bidder 2
  have hdom : ∀ b c, b ≤ 11 →
      clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) b c ≤
        clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) 7 c := by
    intro b c hb
    have hc := winPayTwo_le c
    rcases lt_trichotomy c 7 with h | rfl | h
    · rw [clockPay_win h, hW7 c (by linarith)]
      rcases lt_trichotomy c b with k | rfl | k
      · rw [clockPay_win k]; exact hc
      · rw [clockPay_tie, hL c hb]; linarith
      · rw [clockPay_lose k, hL b hb]; linarith
    · rw [clockPay_tie, hL 7 (by norm_num), hW7 7 (by norm_num)]
      rcases lt_trichotomy 7 b with k | rfl | k
      · rw [clockPay_win k]; linarith
      · rw [clockPay_tie, hL 7 (by norm_num)]; linarith
      · rw [clockPay_lose k, hL b hb]; norm_num
    · rw [clockPay_lose h, hL 7 (by norm_num)]
      rcases lt_trichotomy c b with k | rfl | k
      · rw [clockPay_win k]; linarith
      · rw [clockPay_tie, hL c hb]; linarith
      · rw [clockPay_lose k, hL b hb]
  constructor
  · refine ⟨_, _, budgets_exists (s := 16) (d₂ := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun b _ hb => ?_) fun b _ hb h c hc hc' =>
        le_antisymm (hdom b c hb) (h c hc hc')⟩
    rw [hL b hb, hL 7 (by norm_num)]
  · intro d β h
    have r1 : rival 1 = 0 := by decide
    have hβ := budgets_second (by norm_num) h
    have hs' : (16 : ℝ) < 18 := by norm_num
    have hd0 := budgets_bidder_one hs' h hβ
    have hd1n := h.nonneg 1
    have hd1 := (exBudgets_iff (d 1)).2.1 (h.afford 1)
    have hund : ∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) 7 c =
          clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) (d 1) c := by
      intro c hc hc'
      have := h.undominated 1 7 (by norm_num) ((exBudgets_iff 7).2.2 (by norm_num))
        (fun c hc _ => by
          rw [(firstPay_budgets hs' hβ hd1n hc).2 hd1,
            (firstPay_budgets hs' hβ (by norm_num) hc).2 (by norm_num)]
          exact hdom _ _ hd1) c hc (by rw [r1]; exact (exBudgets_iff c).1.2 hc')
      rwa [(firstPay_budgets hs' hβ hd1n hc).2 hd1,
        (firstPay_budgets hs' hβ (by norm_num) hc).2 (by norm_num)] at this
    have hd1' : d 1 = 7 := by
      rcases lt_trichotomy (d 1) 7 with k | k | k
      · have := hund ((d 1 + 7) / 2) (by linarith) (by linarith)
        rw [clockPay_win (by linarith), clockPay_lose (by linarith), hL _ hd1,
          hW7 _ (by linarith)] at this
        linarith
      · exact k
      · set m := min (d 1) 8 with hm
        have h1 : 7 < m := lt_min k (by norm_num)
        have h2 : m ≤ d 1 := min_le_left _ _
        have h3 : m ≤ 8 := min_le_right _ _
        have := hund ((m + 7) / 2) (by linarith) (by linarith)
        rw [clockPay_lose (by linarith), clockPay_win (by linarith), hL 7 (by norm_num),
          hW7 _ (by linarith)] at this
        linarith
    have b0 : β 0 0 7 = 2 := by
      rw [hβ 0 0 7 (by norm_num) (by norm_num), (budgetBid_eq 16 7).1]; norm_num
    have b1 : β 1 0 7 = 4 := by
      rw [hβ 1 0 7 (by norm_num) (by norm_num), (budgetBid_eq 16 7).2.2.1]
    have hlt : d 1 < d 0 := by rw [hd1']; linarith
    refine ⟨hlt, hd1', b0, by rw [b0, b1]; norm_num, ?_⟩
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [hd1', b0, b1]; norm_num

/-! ### One object -/

/-- **Claim** (Krishna, p. 236): overbidding and an increase in revenue through budgets cannot occur
if a single object is sold. In an English auction for one object, a bidder with value `m` and budget
`ω` has the weakly dominant drop-out price `min ω m ≤ m`, and every other affordable price is weakly
dominated by it. The resulting price is at most the price `min m₁ m₂` without budgets. -/
theorem claim_16_single_object {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) :
    (0 ≤ min ω m ∧ min ω m ≤ ω ∧ min ω m ≤ m) ∧
      (∀ b, 0 ≤ b → b ≤ ω → b ≠ min ω m →
        (∀ c, clockPay (fun q => m - q) (fun _ => 0) b c ≤
          clockPay (fun q => m - q) (fun _ => 0) (min ω m) c) ∧
        ∃ c, 0 ≤ c ∧ clockPay (fun q => m - q) (fun _ => 0) b c <
          clockPay (fun q => m - q) (fun _ => 0) (min ω m) c) ∧
      ∀ m' ω' : ℝ, min (min ω m) (min ω' m') ≤ min m m' := by
  have h1 : min ω m ≤ m - 0 := by rw [sub_zero]; exact min_le_right _ _
  have h2 : ∀ b, b ≤ ω → b ≤ min ω m ∨ min ω m = m - 0 := fun b hb => by
    rcases le_total ω m with h | h
    · left; rwa [min_eq_left h]
    · right; rw [min_eq_right h, sub_zero]
  refine ⟨⟨le_min hω hm, min_le_left _ _, min_le_right _ _⟩, fun b hb0 hb hne => ⟨fun c =>
    clockPay_dominant (afford := fun b => b ≤ ω) h1 h2 hb c, ?_⟩, fun m' ω' =>
      min_le_min (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (afford := fun b => b ≤ ω) h1 h2 hb hne
  exact ⟨c, (le_min hb0 (le_min hω hm)).trans hc.le, hlt⟩

end Krishna.NonidenticalObjects
