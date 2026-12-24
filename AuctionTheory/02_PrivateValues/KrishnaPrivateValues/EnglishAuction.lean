/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.DutchAuction
import KrishnaPrivateValues.SecondPrice

/-!
# The English auction

Krishna, *Auction Theory*, §1.1 and §1.3 (pp. 1-2, 4-5).

The English auction is a clock game with observed exits. The price rises continuously from `0`. A
state (`ClockState`) records who has dropped out and at what price, and the current price, at which
somebody last dropped out. A strategy (`EnglishStrategy`) gives for every state the price at which
the bidder plans to drop out if nobody else does so first; it can depend on the whole history of
exits. After an exit everybody can revise his plan. The auction ends when only one bidder is
active; he wins and pays the price at which the last rival dropped out. If all remaining bidders
drop out at the same time, each of them gets the object with equal probability at that price.

* `rivalExit σ i`: the price at which the last rival of `i` drops out if `i` stays in throughout. It
  does not depend on `i`'s own strategy.
* `english_payoff_truthful`, `claim_1_c`: with private values, staying in until the price reaches
  one's value yields `max(v - p, 0)`, where `p` is that price, and no strategy does better,
  whatever strategies the others follow. So it is always optimal, and an ex post equilibrium for
  any joint distribution of the values.
* `claim_1_d`: if everybody has a fixed drop-out price, winner and price are those of the
  second-price auction with these prices as bids. In particular the outcomes with truthful
  strategies are the same.
* The equivalence is weaker than for the Dutch auction: with three bidders the two games are not
  strategically equivalent (`claim_1_e`). With two bidders they are (`claim_1_f`), because the first
  exit ends the auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

/-! ### The clock game -/

/-- The public information in an English auction: who has dropped out and at what price, and the
current price. -/
structure ClockState (ι : Type*) where
  exit : ι → Option ℝ
  price : ℝ

/-- A strategy in the English auction: the price at which the bidder plans to drop out, as a
function of the history of exits. A price below the current price means dropping out at once. -/
abbrev EnglishStrategy (ι : Type*) := ClockState ι → ℝ

variable {ι : Type*}

/-- At the start nobody has dropped out and the price is `0`. -/
def englishStart (ι : Type*) : ClockState ι := ⟨fun _ => none, 0⟩

/-- The price at which bidder `i` drops out after the history `s` if nobody else does so first. -/
noncomputable def planned (σ : ι → EnglishStrategy ι) (s : ClockState ι) (i : ι) : ℝ :=
  max s.price (σ i s)

variable [Fintype ι]

open Classical in
/-- The bidders who are still active. -/
noncomputable def active (s : ClockState ι) : Finset ι :=
  Finset.univ.filter fun i => s.exit i = none

theorem mem_active {s : ClockState ι} {i : ι} : i ∈ active s ↔ s.exit i = none := by
  simp [active]

open Classical in
/-- The lowest planned exit price among the bidders in `T`, or the current price if `T` is empty. -/
noncomputable def lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) : ℝ :=
  if h : T.Nonempty then T.inf' h (planned σ s) else s.price

open Classical in
/-- The state after the price has risen to `q` and the bidders in `T` who planned to drop out at `q`
have done so. -/
noncomputable def exitAt (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) (q : ℝ) :
    ClockState ι :=
  ⟨fun i => if i ∈ T ∧ planned σ s i = q then some q else s.exit i, q⟩

open Classical in
/-- The outcome of the English auction from the state `s` on, as winning probabilities and a price,
within `n` rounds of exits. The number of active bidders is always enough rounds. -/
noncomputable def englishRun (σ : ι → EnglishStrategy ι) : ℕ → ClockState ι → (ι → ℝ) × ℝ
  | 0, s => (fun _ => 0, s.price)
  | n + 1, s =>
    if (active s).card ≤ 1 then (fun i => if i ∈ active s then 1 else 0, s.price)
    else if ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s) then
      (fun i => if i ∈ active s then ((active s).card : ℝ)⁻¹ else 0, lowestExit σ s (active s))
    else englishRun σ n (exitAt σ s (active s) (lowestExit σ s (active s)))

/-- The outcome of the English auction: the probability with which each bidder gets the object, and
the price. -/
noncomputable def englishOutcome (σ : ι → EnglishStrategy ι) : (ι → ℝ) × ℝ :=
  englishRun σ (Fintype.card ι) (englishStart ι)

/-- The expected profit of bidder `i` in the English auction if the object is worth `v` to him. -/
noncomputable def englishPayoff (σ : ι → EnglishStrategy ι) (i : ι) (v : ℝ) : ℝ :=
  (englishOutcome σ).1 i * (v - (englishOutcome σ).2)

/-! ### Rounds -/

omit [Fintype ι] in
theorem price_le_planned (σ : ι → EnglishStrategy ι) (s : ClockState ι) (i : ι) :
    s.price ≤ planned σ s i := le_max_left _ _

omit [Fintype ι] in
theorem lowestExit_le (σ : ι → EnglishStrategy ι) (s : ClockState ι) {T : Finset ι} {i : ι}
    (h : i ∈ T) : lowestExit σ s T ≤ planned σ s i := by
  have hT : T.Nonempty := ⟨i, h⟩
  simp only [lowestExit, hT, ↓reduceDIte]
  exact Finset.inf'_le _ h

omit [Fintype ι] in
theorem exists_lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) {T : Finset ι}
    (hT : T.Nonempty) : ∃ i ∈ T, lowestExit σ s T = planned σ s i := by
  simp only [lowestExit, hT, ↓reduceDIte]
  exact Finset.exists_mem_eq_inf' hT _

omit [Fintype ι] in
theorem price_le_lowestExit (σ : ι → EnglishStrategy ι) (s : ClockState ι) (T : Finset ι) :
    s.price ≤ lowestExit σ s T := by
  rcases T.eq_empty_or_nonempty with h | h
  · simp [lowestExit, h]
  · obtain ⟨i, -, hi⟩ := exists_lowestExit σ s h
    exact hi ▸ price_le_planned σ s i

omit [Fintype ι] in
/-- `q` is the lowest planned exit if it is planned by somebody and nobody plans to leave
earlier. -/
theorem lowestExit_eq {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι} {q : ℝ} {i : ι}
    (hi : i ∈ T) (hq : planned σ s i = q) (h : ∀ j ∈ T, q ≤ planned σ s j) :
    lowestExit σ s T = q := by
  obtain ⟨j, hj, hjq⟩ := exists_lowestExit σ s ⟨i, hi⟩
  exact le_antisymm (hq ▸ lowestExit_le σ s hi) (hjq ▸ h j hj)

theorem mem_active_exitAt {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι} {q : ℝ}
    {i : ι} : i ∈ active (exitAt σ s T q) ↔ i ∈ active s ∧ ¬ (i ∈ T ∧ planned σ s i = q) := by
  classical
  rw [mem_active, mem_active]
  by_cases h : i ∈ T ∧ planned σ s i = q
  · simp [exitAt, h]
  · simp only [exitAt, h, ↓reduceIte, not_false_eq_true, and_true]

/-- Every round with an exit leaves fewer active bidders. -/
theorem card_active_exitAt_lt {σ : ι → EnglishStrategy ι} {s : ClockState ι} {T : Finset ι}
    (hT : T ⊆ active s) (hne : T.Nonempty) :
    (active (exitAt σ s T (lowestExit σ s T))).card < (active s).card := by
  obtain ⟨i, hi, hiq⟩ := exists_lowestExit σ s hne
  refine Finset.card_lt_card ⟨fun j hj => (mem_active_exitAt.1 hj).1, fun h => ?_⟩
  exact (mem_active_exitAt.1 (h (hT hi))).2 ⟨hi, hiq.symm⟩

theorem englishRun_of_card_le_one (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι}
    (h : (active s).card ≤ 1) :
    (∀ i ∈ active s, (englishRun σ (n + 1) s).1 i = 1) ∧
      (∀ i, i ∉ active s → (englishRun σ (n + 1) s).1 i = 0) ∧
      (englishRun σ (n + 1) s).2 = s.price := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp [englishRun, h, hi]
  · simp [englishRun, h, hi]
  · simp [englishRun, h]

theorem englishRun_of_all_leave {σ : ι → EnglishStrategy ι} (n : ℕ) {s : ClockState ι}
    (h : 1 < (active s).card) (hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)) :
    (∀ i ∈ active s, (englishRun σ (n + 1) s).1 i = ((active s).card : ℝ)⁻¹) ∧
      (∀ i, i ∉ active s → (englishRun σ (n + 1) s).1 i = 0) ∧
      (englishRun σ (n + 1) s).2 = lowestExit σ s (active s) := by
  have h' : ¬ (active s).card ≤ 1 := not_le.2 h
  have he : englishRun σ (n + 1) s = (fun i => open Classical in
      if i ∈ active s then ((active s).card : ℝ)⁻¹ else 0, lowestExit σ s (active s)) := by
    rw [englishRun]
    split_ifs
    rfl
  rw [he]
  refine ⟨fun i hi => ?_, fun i hi => ?_, rfl⟩ <;> simp [hi]

theorem englishRun_of_some_stay {σ : ι → EnglishStrategy ι} (n : ℕ) {s : ClockState ι}
    (h : 1 < (active s).card)
    (hsome : ¬ ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)) :
    englishRun σ (n + 1) s =
      englishRun σ n (exitAt σ s (active s) (lowestExit σ s (active s))) := by
  have h' : ¬ (active s).card ≤ 1 := not_le.2 h
  rw [englishRun]
  split_ifs
  rfl

/-- Winning probabilities lie between `0` and `1`. -/
theorem englishRun_mem_Icc (σ : ι → EnglishStrategy ι) (n : ℕ) (s : ClockState ι) (i : ι) :
    (englishRun σ n s).1 i ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        by_cases hi : i ∈ active s
        · rw [h1 i hi]
          exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast h.le)⟩
        · rw [h2 i hi]; simp
      · rw [englishRun_of_some_stay n h hall]; exact ih _
    · obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      by_cases hi : i ∈ active s
      · rw [h1 i hi]; simp
      · rw [h2 i hi]; simp

/-- A bidder who has dropped out does not get the object. -/
theorem englishRun_of_not_active (σ : ι → EnglishStrategy ι) (n : ℕ) (s : ClockState ι) {i : ι}
    (hi : i ∉ active s) : (englishRun σ n s).1 i = 0 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · exact (englishRun_of_all_leave n h hall).2.1 i hi
      · rw [englishRun_of_some_stay n h hall]
        exact ih _ fun h' => hi (mem_active_exitAt.1 h').1
    · exact (englishRun_of_card_le_one σ n h).2.1 i hi

/-! ### The last rival's exit -/

variable [DecidableEq ι]

/-- The price at which the last rival of bidder `i` drops out if `i` stays in throughout, starting
from the state `s`, within `n` rounds. -/
noncomputable def rivalExitRun (σ : ι → EnglishStrategy ι) (i : ι) : ℕ → ClockState ι → ℝ
  | 0, s => s.price
  | n + 1, s =>
    if (active s).erase i = ∅ then s.price
    else rivalExitRun σ i n
      (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))

/-- The price at which bidder `i` gets the object if he never drops out. -/
noncomputable def rivalExit (σ : ι → EnglishStrategy ι) (i : ι) : ℝ :=
  rivalExitRun σ i (Fintype.card ι) (englishStart ι)

theorem rivalExitRun_of_empty (σ : ι → EnglishStrategy ι) (i : ι) (n : ℕ) {s : ClockState ι}
    (h : (active s).erase i = ∅) : rivalExitRun σ i n s = s.price := by
  cases n <;> simp [rivalExitRun, h]

theorem price_le_rivalExitRun (σ : ι → EnglishStrategy ι) (i : ι) (n : ℕ) (s : ClockState ι) :
    s.price ≤ rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [rivalExitRun]
    split_ifs with h
    · exact le_rfl
    · exact (price_le_lowestExit σ s _).trans
        (ih (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i))))

omit [Fintype ι] in
/-- The plans of the others do not change when bidder `i` changes his strategy. -/
theorem planned_update_of_ne (σ : ι → EnglishStrategy ι) {i j : ι} (hj : j ≠ i)
    (τ : EnglishStrategy ι) (s : ClockState ι) :
    planned (Function.update σ i τ) s j = planned σ s j := by
  simp [planned, Function.update_of_ne hj]

/-- `rivalExit` does not depend on bidder `i`'s own strategy: while he is active the others learn
nothing about it. -/
theorem rivalExitRun_update (σ : ι → EnglishStrategy ι) (i : ι) (τ : EnglishStrategy ι) (n : ℕ)
    (s : ClockState ι) : rivalExitRun (Function.update σ i τ) i n s = rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h1 : lowestExit (Function.update σ i τ) s ((active s).erase i) =
        lowestExit σ s ((active s).erase i) := by
      rcases ((active s).erase i).eq_empty_or_nonempty with h | h
      · simp [lowestExit, h]
      · obtain ⟨j, hj, hjq⟩ := exists_lowestExit σ s h
        refine lowestExit_eq hj ?_ fun k hk => ?_
        · rw [planned_update_of_ne σ (Finset.ne_of_mem_erase hj), hjq]
        · rw [planned_update_of_ne σ (Finset.ne_of_mem_erase hk)]
          exact lowestExit_le σ s hk
    have h2 : ∀ q, exitAt (Function.update σ i τ) s ((active s).erase i) q =
        exitAt σ s ((active s).erase i) q := by
      intro q
      unfold exitAt
      congr 1
      funext j
      by_cases hj : j = i
      · simp [hj]
      · rw [planned_update_of_ne σ hj]
    rw [rivalExitRun, rivalExitRun, h1, h2, ih]

/-- One round of the auction in which bidder `i` is active and has active rivals. Let `q` be the
lowest exit price planned by a rival. Either `i` stays in beyond `q`, and the round is the same
as if he stayed in throughout; or he leaves at `q` together with all rivals; or he leaves at a
price of at most `q` and does not get the object. -/
theorem english_round (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    (hi : i ∈ active s) (hr : (active s).erase i ≠ ∅) :
    (lowestExit σ s ((active s).erase i) < planned σ s i ∧
        englishRun σ (n + 1) s = englishRun σ n
          (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))) ∨
      (planned σ s i = lowestExit σ s ((active s).erase i) ∧
        (englishRun σ (n + 1) s).2 = rivalExitRun σ i (n + 1) s ∧
        rivalExitRun σ i (n + 1) s = planned σ s i) ∨
      (planned σ s i ≤ lowestExit σ s ((active s).erase i) ∧
        (englishRun σ (n + 1) s).1 i = 0) := by
  have hne : ((active s).erase i).Nonempty := Finset.nonempty_iff_ne_empty.2 hr
  have hcard : 1 < (active s).card := by
    obtain ⟨j, hj⟩ := hne
    exact Finset.one_lt_card.2 ⟨i, hi, j, Finset.mem_of_mem_erase hj,
      (Finset.ne_of_mem_erase hj).symm⟩
  set q := lowestExit σ s ((active s).erase i) with hq
  obtain ⟨k, hk, hkq⟩ := exists_lowestExit σ s hne
  rw [← hq] at hkq
  have hqle : ∀ j ∈ active s, j ≠ i → q ≤ planned σ s j := fun j hj hji =>
    lowestExit_le σ s (Finset.mem_erase.2 ⟨hji, hj⟩)
  rcases lt_or_ge q (planned σ s i) with hlt | hge
  · left
    have hlow : lowestExit σ s (active s) = q := by
      refine lowestExit_eq (Finset.mem_of_mem_erase hk) hkq.symm fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]; exact hlt.le
      · exact hqle j hj hji
    have hsome : ¬ ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s) := fun h =>
      absurd (h i hi) (by rw [hlow]; exact hlt.ne')
    refine ⟨hlt, ?_⟩
    rw [englishRun_of_some_stay n hcard hsome, hlow]
    congr 1
    unfold exitAt
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp [hlt.ne']
    · simp [hji]
  · right
    have hlow : lowestExit σ s (active s) = planned σ s i := by
      refine lowestExit_eq hi rfl fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]
      · exact hge.trans (hqle j hj hji)
    by_cases hall : ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s)
    · left
      have hqi : q = planned σ s i := by
        rw [hkq, hall k (Finset.mem_of_mem_erase hk), hlow]
      have hrun : rivalExitRun σ i (n + 1) s = q := by
        rw [rivalExitRun]
        simp only [hr, ↓reduceIte]
        rw [← hq, rivalExitRun_of_empty]
        · rfl
        · refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
          have hj' := mem_active_exitAt.1 (Finset.mem_of_mem_erase hj)
          refine hj'.2 ⟨Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, hj'.1⟩, ?_⟩
          rw [hall j hj'.1, hlow, hqi]
      refine ⟨hqi.symm, ?_, by rw [hrun, hqi]⟩
      rw [(englishRun_of_all_leave n hcard hall).2.2, hrun, hlow, hqi]
    · right
      refine ⟨hge, ?_⟩
      rw [englishRun_of_some_stay n hcard hall]
      refine englishRun_of_not_active σ n _ fun h => ?_
      exact (mem_active_exitAt.1 h).2 ⟨hi, hlow.symm⟩

/-- Whatever the strategies, a bidder either does not get the object or pays the price at which his
last rival would have dropped out had he stayed in throughout. -/
theorem english_price (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    (hi : i ∈ active s) (hn : (active s).card ≤ n) :
    (englishRun σ n s).1 i = 0 ∨ (englishRun σ n s).2 = rivalExitRun σ i n s := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hi⟩) (by omega)
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem hi
        rw [hr, Finset.card_empty] at this
        omega
      right
      rw [(englishRun_of_card_le_one σ n hcard).2.2, rivalExitRun_of_empty σ i _ hr]
    · rcases english_round σ n hi hr with ⟨hlt, heq⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
      · rw [heq, rivalExitRun]
        simp only [hr, ↓reduceIte]
        refine ih (mem_active_exitAt.2 ⟨hi, fun h => Finset.notMem_erase i _ h.1⟩) ?_
        have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s))
          (Finset.nonempty_iff_ne_empty.2 hr)
        omega
      · exact Or.inr h
      · exact Or.inl h

/-- The profit of a bidder who stays in until the price reaches his value `v`, from a state on in
which the price has not passed `v`. -/
theorem english_truthful_run (σ : ι → EnglishStrategy ι) (n : ℕ) {s : ClockState ι} {i : ι}
    {v : ℝ} (hσ : σ i = fun _ => v) (hi : i ∈ active s) (hn : (active s).card ≤ n)
    (hv : s.price ≤ v) :
    (englishRun σ n s).1 i * (v - (englishRun σ n s).2) = max (v - rivalExitRun σ i n s) 0 := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hi⟩) (by omega)
  | succ n ih =>
    have hplan : planned σ s i = v := by simp [planned, hσ, hv]
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem hi
        rw [hr, Finset.card_empty] at this
        omega
      obtain ⟨h1, -, h3⟩ := englishRun_of_card_le_one σ n hcard
      rw [h1 i hi, h3, rivalExitRun_of_empty σ i _ hr, one_mul, max_eq_left (sub_nonneg.2 hv)]
    · rcases english_round σ n hi hr with ⟨hlt, heq⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩
      · rw [heq, rivalExitRun]
        simp only [hr, ↓reduceIte]
        refine ih (mem_active_exitAt.2 ⟨hi, fun h => Finset.notMem_erase i _ h.1⟩) ?_ ?_
        · have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s))
            (Finset.nonempty_iff_ne_empty.2 hr)
          omega
        · rw [hplan] at hlt; exact hlt.le
      · rw [h1, h2, hplan, sub_self, mul_zero, max_self]
      · rw [h2, zero_mul, max_eq_right]
        rw [hplan] at h1
        have h3 : lowestExit σ s ((active s).erase i) ≤ rivalExitRun σ i (n + 1) s := by
          rw [rivalExitRun]
          simp only [hr, ↓reduceIte]
          exact price_le_rivalExitRun σ i n
            (exitAt σ s ((active s).erase i) (lowestExit σ s ((active s).erase i)))
        linarith

omit [DecidableEq ι] in
theorem active_englishStart : active (englishStart ι) = Finset.univ := by
  ext i; simp [mem_active, englishStart]

/-! ### Private values: staying in until one's value -/

/-- **p. 4** (Krishna): with a private value `v ≥ 0`, staying in until the price reaches `v` yields
`max(v - p, 0)`, where `p` is the price at which the last rival drops out if the bidder stays
in. -/
theorem english_payoff_truthful (σ : ι → EnglishStrategy ι) (i : ι) {v : ℝ} (hv : 0 ≤ v) :
    englishPayoff (Function.update σ i fun _ => v) i v = max (v - rivalExit σ i) 0 := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have h := english_truthful_run (Function.update σ i fun _ => v) (Fintype.card ι)
    (Function.update_self i _ _) hi (by rw [active_englishStart, Finset.card_univ]) hv
  rw [rivalExitRun_update] at h
  exact h

/-- **p. 4** (Krishna): with private values, no strategy in the English auction, however it uses the
information about the others' exits, does better than staying in until the price reaches one's
value. This holds against all strategies of the others. -/
theorem claim_1_c (σ : ι → EnglishStrategy ι) (i : ι) (τ : EnglishStrategy ι) {v : ℝ}
    (hv : 0 ≤ v) : englishPayoff (Function.update σ i τ) i v ≤
      englishPayoff (Function.update σ i fun _ => v) i v := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  rw [english_payoff_truthful σ i hv]
  have h := english_price (Function.update σ i τ) (Fintype.card ι) hi
    (by rw [active_englishStart, Finset.card_univ])
  rw [rivalExitRun_update] at h
  have hw := englishRun_mem_Icc (Function.update σ i τ) (Fintype.card ι) (englishStart ι) i
  unfold englishPayoff englishOutcome
  rcases h with h | h
  · rw [h, zero_mul]; exact le_max_right _ _
  · rw [h]
    change _ * (v - rivalExit σ i) ≤ _
    rcases le_total (v - rivalExit σ i) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h0).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h0 hw.2).trans (le_max_left _ _)

/-! ### Fixed drop-out prices: the second-price outcome -/

/-- If the rivals of `i` have fixed drop-out prices `b_j`, the last of them leaves at the highest of
these. -/
theorem rivalExitRun_const [Nontrivial ι] {σ : ι → EnglishStrategy ι} {b : ι → ℝ} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = fun _ => b j) (n : ℕ) {s : ClockState ι}
    (hn : ((active s).erase i).card ≤ n) (hout : ∀ j, j ≠ i → j ∉ active s → b j ≤ s.price)
    (hin : ∀ j, j ≠ i → j ∈ active s → s.price ≤ b j)
    (hend : (active s).erase i = ∅ → s.price = highestRival b i) :
    rivalExitRun σ i n s = highestRival b i := by
  induction n generalizing s with
  | zero =>
    have h : (active s).erase i = ∅ := Finset.card_eq_zero.1 (by omega)
    exact hend h
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · rw [rivalExitRun_of_empty σ i _ hr]; exact hend hr
    · rw [rivalExitRun]
      simp only [hr, ↓reduceIte]
      have hne := Finset.nonempty_iff_ne_empty.2 hr
      have hplan : ∀ j, j ≠ i → j ∈ active s → planned σ s j = b j := fun j hj hja => by
        simp [planned, hσ j hj, hin j hj hja]
      set q := lowestExit σ s ((active s).erase i) with hq
      obtain ⟨k, hk, hkq⟩ := exists_lowestExit σ s hne
      have hki := Finset.ne_of_mem_erase hk
      have hkb : q = b k := by rw [hq, hkq, hplan k hki (Finset.mem_of_mem_erase hk)]
      have hqle : ∀ j, j ≠ i → j ∈ active s → q ≤ b j := fun j hj hja => by
        rw [← hplan j hj hja]; exact lowestExit_le σ s (Finset.mem_erase.2 ⟨hj, hja⟩)
      have hout' : ∀ j, j ≠ i → j ∉ active (exitAt σ s ((active s).erase i) q) → b j ≤ q := by
        intro j hj hja
        by_cases h : j ∈ active s
        · by_contra hlt
          refine hja (mem_active_exitAt.2 ⟨h, fun h' => hlt ?_⟩)
          rw [← hplan j hj h, h'.2]
        · exact (hout j hj h).trans (price_le_lowestExit σ s _)
      refine ih ?_ hout' (fun j hj hja => hqle j hj (mem_active_exitAt.1 hja).1) fun h => ?_
      · have hsub : (active (exitAt σ s ((active s).erase i) q)).erase i ⊂ (active s).erase i := by
          refine ⟨Finset.erase_subset_erase i fun j hj => (mem_active_exitAt.1 hj).1, fun h => ?_⟩
          exact (mem_active_exitAt.1 (Finset.mem_of_mem_erase (h hk))).2 ⟨hk, hkq.symm⟩
        have := Finset.card_lt_card hsub
        omega
      · refine le_antisymm ?_ ?_
        · change q ≤ _
          rw [hkb]; exact le_highestRival b hki
        · refine (highestRival_le_iff b i _).2 fun j hj => hout' j hj fun hja => ?_
          have : j ∈ (active (exitAt σ s ((active s).erase i) q)).erase i :=
            Finset.mem_erase.2 ⟨hj, hja⟩
          rw [h] at this
          exact Finset.notMem_empty j this

omit [DecidableEq ι] in
/-- If everybody has a fixed drop-out price `b_j ≥ 0`, the object goes to those with the highest
one, with equal probability. -/
theorem englishRun_const {σ : ι → EnglishStrategy ι} {b : ι → ℝ} (hσ : ∀ j, σ j = fun _ => b j)
    (hb : ∀ j, 0 ≤ b j) (n : ℕ) {s : ClockState ι} (hn : (active s).card ≤ n)
    (hne : (active s).Nonempty) (hin : ∀ j ∈ active s, s.price ≤ b j)
    (hout : ∀ j, j ∉ active s → ∀ k ∈ active s, b j < b k) (i : ι) :
    (englishRun σ n s).1 i = winProb 0 b i := by
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 hne) (by omega)
  | succ n ih =>
    have hplan : ∀ j ∈ active s, planned σ s j = b j := fun j hj => by
      simp [planned, hσ j, hin j hj]
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ j ∈ active s, planned σ s j = lowestExit σ s (active s)
      · have hw : winners 0 b = active s := by
          ext j
          rw [mem_winners]
          constructor
          · intro hj
            by_contra hja
            obtain ⟨k, hk⟩ := hne
            exact absurd (hj.2 k) (not_le.2 (hout j hja k hk))
          · intro hj
            refine ⟨hb j, fun k => ?_⟩
            by_cases hk : k ∈ active s
            · rw [← hplan k hk, ← hplan j hj, hall k hk, hall j hj]
            · exact (hout k hk j hj).le
        obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        by_cases hi : i ∈ active s
        · rw [h1 i hi, winProb_of_mem (hw ▸ hi), hw]
        · rw [h2 i hi, winProb_of_notMem (hw ▸ hi)]
      · rw [englishRun_of_some_stay n h hall]
        have hlow : ∀ j ∈ active s, lowestExit σ s (active s) ≤ b j := fun j hj =>
          hplan j hj ▸ lowestExit_le σ s hj
        have hstay : ∀ j, j ∈ active (exitAt σ s (active s) (lowestExit σ s (active s))) →
            lowestExit σ s (active s) < b j := fun j hj => by
          obtain ⟨h1, h2⟩ := mem_active_exitAt.1 hj
          refine lt_of_le_of_ne (hlow j h1) fun h3 => h2 ⟨h1, ?_⟩
          rw [hplan j h1, h3]
        refine ih ?_ ?_ (fun j hj => (hstay j hj).le) fun j hj k hk => ?_
        · have := card_active_exitAt_lt (σ := σ) (Finset.Subset.refl (active s)) hne
          omega
        · push Not at hall
          obtain ⟨j, hj, hjq⟩ := hall
          exact ⟨j, mem_active_exitAt.2 ⟨hj, fun h' => hjq h'.2⟩⟩
        · by_cases hja : j ∈ active s
          · have : planned σ s j = lowestExit σ s (active s) := by
              by_contra hne'
              exact hj (mem_active_exitAt.2 ⟨hja, fun h' => hne' h'.2⟩)
            rw [← hplan j hja, this]
            exact hstay k hk
          · exact hout j hja k (mem_active_exitAt.1 hk).1
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (le_antisymm h (Finset.card_pos.2 hne))
      obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      have hka : k ∈ active s := by rw [hk]; exact Finset.mem_singleton_self k
      have hlt : ∀ j, j ≠ k → b j < b k := fun j hj =>
        hout j (by rw [hk]; exact fun h' => hj (Finset.mem_singleton.1 h')) k hka
      by_cases hi : i = k
      · rw [hi, h1 k hka, winProb_of_forall_lt (hb k) hlt]
      · rw [h2 i (by rw [hk]; exact fun h' => hi (Finset.mem_singleton.1 h')),
          winProb_of_lt (hlt i hi)]

/-- **p. 4** (Krishna), and the remark on proxy bidding (p. 8): if every bidder `j` stays in until a
fixed price `b_j ≥ 0`, the English auction has the outcome of the second-price auction with the
bids `b_j`. The object goes to the same bidders with the same probabilities, whoever gets it pays
the same price, the highest of the others' `b_j`, and all payoffs are the same. -/
theorem claim_1_d [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (i : ι) :
    (englishOutcome fun j _ => b j).1 i = winProb 0 b i ∧
      (0 < winProb 0 b i → (englishOutcome fun j _ => b j).2 = highestRival b i) ∧
      ∀ v, englishPayoff (fun j _ => b j) i v = (secondPrice ι 0).payoff b i v := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have hcard : (active (englishStart ι)).card ≤ Fintype.card ι := by
    rw [active_englishStart, Finset.card_univ]
  have hall : ∀ j : ι, j ∈ active (englishStart ι) := fun j => by
    rw [active_englishStart]; exact Finset.mem_univ j
  have h1 : (englishOutcome fun j _ => b j).1 i = winProb 0 b i :=
    englishRun_const (σ := fun j _ => b j) (fun _ => rfl) hb _ hcard ⟨i, hi⟩ (fun j _ => hb j)
      (fun j hj => absurd (hall j) hj) i
  have h2 : 0 < winProb 0 b i → (englishOutcome fun j _ => b j).2 = highestRival b i := by
    intro hpos
    rcases english_price (fun j _ => b j) (Fintype.card ι) hi hcard with h | h
    · exact absurd (h1.symm.trans h) hpos.ne'
    · refine h.trans (rivalExitRun_const (fun _ _ => rfl) _
        ((Finset.card_erase_le).trans hcard) (fun j _ hj => absurd (hall j) hj)
        (fun j _ _ => hb j) fun hempty => ?_)
      obtain ⟨j, hj⟩ := exists_ne i
      have : j ∈ (active (englishStart ι)).erase i := Finset.mem_erase.2 ⟨hj, hall j⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty j)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [secondPrice_payoff, englishPayoff, h1]
  by_cases hpos : 0 < winProb 0 b i
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    rw [h2 hpos, max_eq_right (hj ▸ hb j)]
  · rw [le_antisymm (not_lt.1 hpos) (winProb_nonneg _ _ _), zero_mul, zero_mul]

/-- **p. 4** (Krishna): it cannot be optimal to plan to leave before or after the price reaches the
value `v`. A bidder who stays in until `z ≠ v` does strictly worse than with `v` if the others
leave halfway between `z` and `v`: he forgoes a gain or makes a loss. -/
theorem claim_1_c_strict [Nontrivial ι] {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (hne : z ≠ v)
    (i : ι) :
    englishPayoff (Function.update (fun _ _ => (z + v) / 2) i fun _ => z) i v <
      englishPayoff (Function.update (fun _ _ => (z + v) / 2) i fun _ => v) i v := by
  have h : ∀ c : ℝ, (Function.update (fun (_ : ι) (_ : ClockState ι) => (z + v) / 2) i fun _ => c) =
      fun j _ => Function.update (fun _ => (z + v) / 2) i c j := by
    intro c
    funext j s
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hb : ∀ c : ℝ, 0 ≤ c → ∀ j, 0 ≤ Function.update (fun _ : ι => (z + v) / 2) i c j := by
    intro c hc j
    by_cases hj : j = i
    · subst hj; simpa using hc
    · rw [Function.update_of_ne hj]; linarith
  rw [h, h, (claim_1_d (hb z hz) i).2.2, (claim_1_d (hb v hv) i).2.2]
  exact secondPrice_payoff_lt_self hv hz hne i

/-! ### The English auction as a game of incomplete information -/

omit [DecidableEq ι] in
/-- The English auction with private values in the set `V` (such as `[0, ω]`) and any joint
distribution of the values. The strategies map values to history-dependent exit plans. -/
noncomputable def englishGame {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => EnglishStrategy ι) (fun _ : ι => V) where
  signals := S
  payoff i σ x := englishPayoff σ i (x i)

/-- **p. 4** (Krishna): with private values, "stay in until the price reaches the value" is optimal
for every bidder, whatever the values and whatever strategies the others follow. It is not
dominant in the strict sense of Appendix F, because a strategy that differs from it only after
histories that cannot occur is a duplicate. -/
theorem english_isAlwaysOptimal {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (i : ι) :
    (englishGame S).IsAlwaysOptimal i fun x _ => (x : ℝ) :=
  fun x σ τ => claim_1_c σ i τ (hV (x i).2)

/-- Staying in until the price reaches one's value is an ex post equilibrium of the English auction,
and so a Bayesian-Nash equilibrium, for any joint distribution of the values. -/
theorem english_isExPost [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (englishGame S).IsExPost fun _ x _ => (x : ℝ) := by
  have hreg := IncompleteGame.noRegret_of_isAlwaysOptimal fun i => english_isAlwaysOptimal hV S i
  refine ⟨fun i t τ => ?_, hreg⟩
  have hK := (S.post_spec i).markov
  have : IsProbabilityMeasure (((englishGame S).post i) t) := hK.isProbabilityMeasure t
  -- the truthful payoff is that of the second-price auction
  have hv : ∀ x : ι → V, ∀ j, 0 ≤ ((x j : V) : ℝ) := fun x j => hV (x j).2
  have hc : Measurable fun x : ι → V => fun j => ((x j : V) : ℝ) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hi : Measurable fun x : ι → V => ((x i : V) : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hm := ((secondPrice_isMeasurable (ι := ι) 0).payoff i).comp (hc.prodMk hi)
  have hself : (englishGame S).interim (fun _ x _ => (x : ℝ)) i t (fun _ => (t : ℝ)) =
      ∫ x, (secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i)
        ∂((englishGame S).post i t) :=
    ((englishGame S).interim_self (fun _ x _ => (x : ℝ)) i t).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => (claim_1_d (hv x) i).2.2 _))
  have hnonneg : ∀ x : ι → V, 0 ≤ (secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i) := by
    intro x
    have h := secondPrice_payoff_self 0 (fun j => ((x j : V) : ℝ)) i (x i)
    rw [Function.update_eq_self i (fun j => ((x j : V) : ℝ))] at h
    rw [h]; exact le_max_right _ _
  rw [hself]
  by_cases hint : Integrable ((englishGame S).devPayoff (fun _ x _ => (x : ℝ)) i τ)
      ((englishGame S).post i t)
  · refine integral_mono_ae hint ?_ ?_
    · refine Integrable.of_bound (C := |(t : ℝ)| + (|0| + |(t : ℝ)|)) hm.aestronglyMeasurable ?_
      filter_upwards [(S.post_spec i).own t] with x hx
      have h := abs_secondPrice_payoff_le 0 (fun j => ((x j : V) : ℝ)) i (x i)
      rw [hx] at h
      rw [Real.norm_eq_abs]
      change |(secondPrice ι 0).payoff (fun j => ((x j : V) : ℝ)) i (x i)| ≤ _
      rw [hx]
      exact h
    · refine Filter.Eventually.of_forall fun x => ?_
      have h := hreg i x τ
      exact h.trans_eq ((claim_1_d (hv x) i).2.2 _)
  · rw [IncompleteGame.interim, integral_undef hint]
    exact integral_nonneg hnonneg

/-- **§1.3** (Krishna, p. 4): with private values the English and the second-price auction are
equivalent in the sense that the optimal strategies, staying in until one's value and bidding
one's value, lead to the same winners, the same price and the same payoffs at all values. The
object goes to a bidder with the highest value at the second-highest value. -/
theorem english_second_price_outcome [Nontrivial ι] (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    (englishOutcome fun j _ => x j).1 i = winProb 0 x i ∧
      (0 < winProb 0 x i →
        (∀ j, x j ≤ x i) ∧ (englishOutcome fun j _ => x j).2 = orderStat 2 x) ∧
      englishPayoff (fun j _ => x j) i (x i) = (secondPrice ι 0).payoff x i (x i) := by
  obtain ⟨h1, h2, h3⟩ := claim_1_d hx i
  refine ⟨h1, fun h => ?_, h3 _⟩
  have hmax := (mem_winners.1 (winProb_pos_iff.1 h)).2
  exact ⟨hmax, (h2 h).trans (highestRival_eq_orderStat_two hmax)⟩

/-! ### In what sense the equivalence is weak -/

omit [DecidableEq ι] in
/-- With two bidders the outcome depends only on the initial exit plans, since the first exit ends
the auction. -/
theorem englishOutcome_two (h2 : Fintype.card ι = 2) {σ τ : ι → EnglishStrategy ι}
    (h : ∀ i, planned σ (englishStart ι) i = planned τ (englishStart ι) i) :
    englishOutcome σ = englishOutcome τ := by
  have hcard : (active (englishStart ι)).card = 2 := by
    rw [active_englishStart, Finset.card_univ, h2]
  have hp : planned σ (englishStart ι) = planned τ (englishStart ι) := funext h
  have hlow : lowestExit σ (englishStart ι) (active (englishStart ι)) =
      lowestExit τ (englishStart ι) (active (englishStart ι)) := by
    unfold lowestExit; rw [hp]
  have hne : (active (englishStart ι)).Nonempty := Finset.card_pos.1 (by omega)
  unfold englishOutcome
  rw [h2]
  by_cases hall : ∀ i ∈ active (englishStart ι), planned σ (englishStart ι) i =
      lowestExit σ (englishStart ι) (active (englishStart ι))
  · have hall' : ∀ i ∈ active (englishStart ι), planned τ (englishStart ι) i =
        lowestExit τ (englishStart ι) (active (englishStart ι)) := by rwa [← hp, ← hlow]
    obtain ⟨a1, a2, a3⟩ := englishRun_of_all_leave 1 (by omega) hall
    obtain ⟨b1, b2, b3⟩ := englishRun_of_all_leave 1 (by omega) hall'
    refine Prod.ext (funext fun i => ?_) (by rw [a3, b3, hlow])
    by_cases hi : i ∈ active (englishStart ι)
    · rw [a1 i hi, b1 i hi]
    · rw [a2 i hi, b2 i hi]
  · have hall' : ¬ ∀ i ∈ active (englishStart ι), planned τ (englishStart ι) i =
        lowestExit τ (englishStart ι) (active (englishStart ι)) := by rwa [← hp, ← hlow]
    have hstate : ∀ q, exitAt σ (englishStart ι) (active (englishStart ι)) q =
        exitAt τ (englishStart ι) (active (englishStart ι)) q := by
      intro q; unfold exitAt; rw [hp]
    rw [englishRun_of_some_stay 1 (by omega) hall, englishRun_of_some_stay 1 (by omega) hall',
      hlow, hstate]
    have hlt := card_active_exitAt_lt (σ := τ) (Finset.Subset.refl (active (englishStart ι))) hne
    obtain ⟨a1, a2, a3⟩ := englishRun_of_card_le_one σ 0
      (s := exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι)))) (by omega)
    obtain ⟨b1, b2, b3⟩ := englishRun_of_card_le_one τ 0
      (s := exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι)))) (by omega)
    refine Prod.ext (funext fun i => ?_) (by rw [a3, b3])
    by_cases hi : i ∈ active (exitAt τ (englishStart ι) (active (englishStart ι))
        (lowestExit τ (englishStart ι) (active (englishStart ι))))
    · rw [a1 i hi, b1 i hi]
    · rw [a2 i hi, b2 i hi]

/-- With exactly two bidders the English and the second-price auction are strategically equivalent:
a strategy in the English auction amounts to its initial exit price. So the statement on p. 4 that
they are not strategically equivalent needs at least three bidders. -/
theorem claim_1_f (h2 : Fintype.card ι = 2) {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    StrategicallyEquivalent (englishGame S) (secondPriceGame S) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun i τ b => (b : ℝ) = max 0 (τ (englishStart ι)), rfl, fun i τ => ?_, fun i b => ?_,
    fun i σ b x h => ?_⟩
  · exact ⟨⟨max 0 (τ (englishStart ι)), Set.mem_Ici.2 (le_max_left _ _)⟩, rfl⟩
  · exact ⟨fun _ => (b : ℝ), (max_eq_right b.2).symm⟩
  · have h1 : englishOutcome σ = englishOutcome fun j _ => (b j : ℝ) := by
      refine englishOutcome_two h2 fun j => ?_
      have hj : (b j : ℝ) = max 0 (σ j (englishStart ι)) := h j
      simp [planned, englishStart, hj]
    have h3 := (claim_1_d (b := fun j => (b j : ℝ)) (fun j => (b j).2) i).2.2 (x i)
    change englishPayoff σ i (x i) = (secondPrice ι 0).payoff (fun j => (b j : ℝ)) i (x i)
    rw [← h3, englishPayoff, h1, englishPayoff]

/-- In a second-price auction in which all values are equal, two bidders cannot swap the roles of
winner and loser when a third one changes his bid. -/
theorem secondPrice_no_swap [Nontrivial ι] {b b' : ι → ℝ} {i j : ι} {v : ℝ} (hi : b' i = b i)
    (hj : b' j = b j) (h1 : 0 < (secondPrice ι 0).payoff b j v)
    (h2 : (secondPrice ι 0).payoff b i v = 0) (h3 : 0 < (secondPrice ι 0).payoff b' i v) :
    False := by
  have win : ∀ (c : ι → ℝ) k, 0 < (secondPrice ι 0).payoff c k v → k ∈ winners 0 c := by
    intro c k h
    by_contra hk
    rw [secondPrice_payoff, winProb_of_notMem hk, zero_mul] at h
    exact lt_irrefl _ h
  have hjw := mem_winners.1 (win b j h1)
  have hiw := mem_winners.1 (win b' i h3)
  have hij : b i = b j := le_antisymm (hjw.2 i) (by rw [← hi, ← hj]; exact hiw.2 j)
  have hib : i ∈ winners 0 b := mem_winners.2 ⟨hij ▸ hjw.1, fun k => hij ▸ hjw.2 k⟩
  have hrival : highestRival b i = highestRival b j := by
    rw [highestRival_eq_orderStat_two (mem_winners.1 hib).2, highestRival_eq_orderStat_two hjw.2]
  rw [secondPrice_payoff] at h1 h2
  rw [winProb_of_mem hib, hrival, ← winProb_of_mem (win b j (by rwa [secondPrice_payoff]))] at h2
  exact h1.ne' h2

omit [DecidableEq ι] in
/-- One round in which only bidder `k` drops out, at the price `q`. -/
theorem englishRun_single_exit (σ : ι → EnglishStrategy ι) (n : ℕ) {s t : ClockState ι} {k : ι}
    {q : ℝ} (hk : k ∈ active s) (hq : planned σ s k = q)
    (hstay : ∀ j ∈ active s, j ≠ k → q < planned σ s j) (hother : ∃ j ∈ active s, j ≠ k)
    (hprice : t.price = q) (hexit : t.exit k = some q) (hrest : ∀ j, j ≠ k → t.exit j = s.exit j) :
    englishRun σ (n + 1) s = englishRun σ n t := by
  classical
  obtain ⟨j, hj, hjk⟩ := hother
  have hlow : lowestExit σ s (active s) = q := lowestExit_eq hk hq fun l hl => by
    by_cases hlk : l = k
    · rw [hlk, hq]
    · exact (hstay l hl hlk).le
  rw [englishRun_of_some_stay n (Finset.one_lt_card.2 ⟨j, hj, k, hk, hjk⟩)
    fun h => absurd (h j hj) (by rw [hlow]; exact (hstay j hj hjk).ne'), hlow]
  congr 1
  obtain ⟨e, p⟩ := t
  simp only at hprice hexit hrest
  subst hprice
  unfold exitAt
  congr 1
  funext l
  by_cases hlk : l = k
  · subst hlk; simp [hk, hq, hexit]
  · rw [hrest l hlk]
    by_cases hl : l ∈ active s
    · simp [(hstay l hl hlk).ne']
    · simp [hl]

/-- **§1.3** (Krishna, p. 4): the English and the second-price auction are not strategically
equivalent. With three bidders with the same value `10`, let bidder `0` stay in until `5`, and let
bidder `1` stay in until `7`, except that he leaves at once if bidder `2` leaves at `2`. Then `1`
wins if bidder `2` leaves at `1`, and `0` wins if bidder `2` leaves at `2`. No bids of `0` and `1`
in a second-price auction have this property. -/
theorem claim_1_e {V : Set ℝ} (hV : (10 : ℝ) ∈ V) (S : SignalStructure fun _ : Fin 3 => V) :
    ¬ StrategicallyEquivalent (englishGame S) (secondPriceGame S) := by
  rintro ⟨R, hR⟩
  set τ₀ : EnglishStrategy (Fin 3) := fun _ => 5
  set τ₁ : EnglishStrategy (Fin 3) := fun s => open Classical in
    if s.exit 2 = some 2 then 0 else 7 with hτ₁
  set τ : ℝ → EnglishStrategy (Fin 3) := fun q _ => q
  set σ : ℝ → Fin 3 → EnglishStrategy (Fin 3) := fun q => ![τ₀, τ₁, τ q] with hσ
  -- first round: bidder `2` leaves at `q`
  have first : ∀ q, 0 ≤ q → q < 5 → englishOutcome (σ q) =
      englishRun (σ q) 2 ⟨![none, none, some q], q⟩ := by
    intro q h0 h5
    refine englishRun_single_exit (σ q) 2 (k := 2) (q := q) (by simp [active_englishStart]) ?_ ?_
      ⟨0, by simp [active_englishStart], by decide⟩ rfl rfl ?_
    · simp [planned, englishStart, hσ, τ, h0]
    · intro j _ hj
      fin_cases j
      · simp [planned, englishStart, hσ, τ₀, h5]
      · simp only [planned, englishStart, hσ, hτ₁]
        simp
        linarith
      · exact absurd rfl hj
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj
  -- if `2` leaves at `1`, bidder `0` leaves next, at `5`
  have hA : englishOutcome (σ 1) =
      englishRun (σ 1) 1 ⟨![some 5, none, some 1], 5⟩ := by
    rw [first 1 (by norm_num) (by norm_num)]
    refine englishRun_single_exit (σ 1) 1 (k := 0) (q := 5) (by simp [mem_active]) ?_ ?_
      ⟨1, by simp [mem_active], by decide⟩ rfl rfl ?_
    · simp [planned, hσ, τ₀]
    · intro j hj hj0
      fin_cases j
      · exact absurd rfl hj0
      · simp only [planned, hσ, hτ₁]
        simp
        norm_num
      · simp [mem_active] at hj
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  -- if `2` leaves at `2`, bidder `1` leaves next, at once
  have hB : englishOutcome (σ 2) =
      englishRun (σ 2) 1 ⟨![none, some 2, some 2], 2⟩ := by
    rw [first 2 (by norm_num) (by norm_num)]
    refine englishRun_single_exit (σ 2) 1 (k := 1) (q := 2) (by simp [mem_active]) ?_ ?_
      ⟨0, by simp [mem_active], by decide⟩ rfl rfl ?_
    · simp [planned, hσ, hτ₁]
    · intro j hj hj0
      fin_cases j
      · simp [planned, hσ, τ₀]; norm_num
      · exact absurd rfl hj0
      · simp [mem_active] at hj
    · intro j hj
      fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  have actA : active (⟨![some 5, none, some 1], 5⟩ : ClockState (Fin 3)) = {1} := by
    ext j; fin_cases j <;> simp [mem_active]
  have actB : active (⟨![none, some 2, some 2], 2⟩ : ClockState (Fin 3)) = {0} := by
    ext j; fin_cases j <;> simp [mem_active]
  obtain ⟨a1, a2, a3⟩ := englishRun_of_card_le_one (σ 1) 0
    (s := ⟨![some 5, none, some 1], 5⟩) (by rw [actA]; simp)
  obtain ⟨b1, b2, b3⟩ := englishRun_of_card_le_one (σ 2) 0
    (s := ⟨![none, some 2, some 2], 2⟩) (by rw [actB]; simp)
  have payA1 : englishPayoff (σ 1) 1 10 = 5 := by
    rw [englishPayoff, hA, a1 1 (by rw [actA]; simp), a3]; norm_num
  have payA0 : englishPayoff (σ 1) 0 10 = 0 := by
    rw [englishPayoff, hA, a2 0 (by rw [actA]; simp), zero_mul]
  have payB0 : englishPayoff (σ 2) 0 10 = 8 := by
    rw [englishPayoff, hB, b1 0 (by rw [actB]; simp), b3]; norm_num
  -- matching bids
  obtain ⟨c₀, hc₀⟩ := hR.left 0 τ₀
  obtain ⟨c₁, hc₁⟩ := hR.left 1 τ₁
  obtain ⟨d, hd⟩ := hR.left 2 (τ 1)
  obtain ⟨d', hd'⟩ := hR.left 2 (τ 2)
  have match1 : ∀ j, R j (σ 1 j) ((![c₀, c₁, d] : Fin 3 → Set.Ici (0 : ℝ)) j) := by
    intro j; fin_cases j
    · exact hc₀
    · exact hc₁
    · exact hd
  have match2 : ∀ j, R j (σ 2 j) ((![c₀, c₁, d'] : Fin 3 → Set.Ici (0 : ℝ)) j) := by
    intro j; fin_cases j
    · exact hc₀
    · exact hc₁
    · exact hd'
  have p1 := fun i => hR.payoff i _ _ (fun _ => ⟨10, hV⟩) match1
  have p2 := fun i => hR.payoff i _ _ (fun _ => ⟨10, hV⟩) match2
  simp only [englishGame, secondPriceGame] at p1 p2
  refine secondPrice_no_swap (i := 0) (j := 1) (v := 10)
    (b := fun j => ((![c₀, c₁, d] : Fin 3 → Set.Ici (0 : ℝ)) j : ℝ))
    (b' := fun j => ((![c₀, c₁, d'] : Fin 3 → Set.Ici (0 : ℝ)) j : ℝ)) rfl rfl ?_ ?_ ?_
  · rw [← p1 1, payA1]; norm_num
  · rw [← p1 0, payA0]
  · rw [← p2 0, payB0]; norm_num

end Krishna.PrivateValues
