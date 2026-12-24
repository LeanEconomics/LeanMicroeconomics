/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.SealedBidAuctions

/-!
# A clock for multiunit auctions

Krishna, *Auction Theory*, §12.2 (pp. 179-182). The three open auctions of the text are run by one
clock procedure.

* At every moment each bidder holds some of his `K` claims `(i, k)`, one for each unit. The state
  (`UnitClock`) is the public history: which claims have been closed, at what price, and the
  current price.
* `plan s c` is the price at which the holder of claim `c` intends to close it if nothing else
  happens after the state `s`. After every event everybody can revise his plans.
* `clockStep`: the clock moves on to the lowest planned price, and all claims with this planned
  price are closed. A plan below the current price is carried out at the current price.
* `clockPath plan s₀ t`: the state after `t` events. `stopRound plan s₀ m`: the first event after
  which at most `m` claims are open.

In the ascending auctions closing a claim means reducing one's demand by a unit. In the descending
auction the clock measures the *negative* of the price, and closing a claim means buying a unit.

`clockPath_const`: if some claims have fixed plans `y`, then they are closed at the prices `y`. If
all claims have fixed plans, the claims open before and after the event at the price `q` are those
with `y ≥ q` and those with `y > q`.
-/

namespace Krishna.MultiunitPrivate

variable {ι : Type*} {K : ℕ}

/-- The public history of a multiunit clock auction: the price at which each claim has been closed
(`none` for open claims), and the current price. -/
structure UnitClock (ι : Type*) (K : ℕ) where
  exit : ι × Fin K → Option ℝ
  price : ℝ

variable (ι K) in
/-- The start of the auction at the price `p`: all claims are open. -/
def clockStart (p : ℝ) : UnitClock ι K := ⟨fun _ => none, p⟩

/-- The price at which claim `c` will be closed if nothing else happens after the state `s`. -/
noncomputable def closingPlan (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K)
    (c : ι × Fin K) : ℝ := max s.price (plan s c)

variable [Fintype ι]

open Classical in
/-- The open claims. -/
noncomputable def openClaims (s : UnitClock ι K) : Finset (ι × Fin K) :=
  Finset.univ.filter fun c => s.exit c = none

theorem mem_openClaims {s : UnitClock ι K} {c : ι × Fin K} :
    c ∈ openClaims s ↔ s.exit c = none := by
  simp [openClaims]

theorem openClaims_start (p : ℝ) : openClaims (clockStart ι K p) = Finset.univ := by
  ext c; simp [mem_openClaims, clockStart]

open Classical in
/-- The price of the next event: the lowest planned price of an open claim. -/
noncomputable def nextPrice (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K) : ℝ :=
  if h : (openClaims s).Nonempty then (openClaims s).inf' h (closingPlan plan s) else s.price

open Classical in
/-- The state after the next event: all open claims with the lowest planned price are closed. -/
noncomputable def clockStep (plan : UnitClock ι K → ι × Fin K → ℝ) (s : UnitClock ι K) :
    UnitClock ι K where
  exit c := if c ∈ openClaims s ∧ closingPlan plan s c = nextPrice plan s then
    some (nextPrice plan s) else s.exit c
  price := nextPrice plan s

/-- The state after `t` events. -/
noncomputable def clockPath (plan : UnitClock ι K → ι × Fin K → ℝ) (s₀ : UnitClock ι K) :
    ℕ → UnitClock ι K
  | 0 => s₀
  | t + 1 => clockStep plan (clockPath plan s₀ t)

/-- The first event after which at most `m` claims are open. -/
noncomputable def stopRound (plan : UnitClock ι K → ι × Fin K → ℝ) (s₀ : UnitClock ι K) (m : ℕ) :
    ℕ := sInf {t | (openClaims (clockPath plan s₀ t)).card ≤ m}

/-! ### One event -/

variable (plan : UnitClock ι K → ι × Fin K → ℝ)

theorem nextPrice_le {s : UnitClock ι K} {c : ι × Fin K} (h : c ∈ openClaims s) :
    nextPrice plan s ≤ closingPlan plan s c := by
  have hne : (openClaims s).Nonempty := ⟨c, h⟩
  simp only [nextPrice, hne, ↓reduceDIte]
  exact Finset.inf'_le _ h

theorem exists_nextPrice {s : UnitClock ι K} (h : (openClaims s).Nonempty) :
    ∃ c ∈ openClaims s, nextPrice plan s = closingPlan plan s c := by
  simp only [nextPrice, h, ↓reduceDIte]
  exact Finset.exists_mem_eq_inf' h _

/-- A price planned by the holder of an open claim, such that no open claim is to be closed
earlier. -/
theorem nextPrice_eq {s : UnitClock ι K} {c : ι × Fin K} {q : ℝ} (hc : c ∈ openClaims s)
    (hq : closingPlan plan s c = q) (h : ∀ d ∈ openClaims s, q ≤ closingPlan plan s d) :
    nextPrice plan s = q := by
  obtain ⟨d, hd, hdq⟩ := exists_nextPrice plan ⟨c, hc⟩
  exact le_antisymm (hq ▸ nextPrice_le plan hc) (hdq ▸ h d hd)

/-- The price never moves back. -/
theorem price_le_nextPrice (s : UnitClock ι K) : s.price ≤ nextPrice plan s := by
  rcases (openClaims s).eq_empty_or_nonempty with h | h
  · simp [nextPrice, h]
  · obtain ⟨c, -, hc⟩ := exists_nextPrice plan h
    exact hc ▸ le_max_left _ _

theorem mem_openClaims_step {s : UnitClock ι K} {c : ι × Fin K} :
    c ∈ openClaims (clockStep plan s) ↔
      c ∈ openClaims s ∧ closingPlan plan s c ≠ nextPrice plan s := by
  classical
  by_cases h : c ∈ openClaims s ∧ closingPlan plan s c = nextPrice plan s
  · rw [mem_openClaims]
    simp [clockStep, h]
  · have : (clockStep plan s).exit c = s.exit c := by simp only [clockStep, h, ↓reduceIte]
    rw [mem_openClaims, this, ← mem_openClaims]
    tauto

theorem openClaims_step_subset (s : UnitClock ι K) :
    openClaims (clockStep plan s) ⊆ openClaims s := fun _ hc =>
  ((mem_openClaims_step plan).1 hc).1

/-- Every event closes a claim, as long as there are open claims. -/
theorem card_openClaims_step_lt {s : UnitClock ι K} (h : (openClaims s).Nonempty) :
    (openClaims (clockStep plan s)).card < (openClaims s).card := by
  obtain ⟨c, hc, hq⟩ := exists_nextPrice plan h
  exact Finset.card_lt_card ⟨openClaims_step_subset plan s, fun h' =>
    ((mem_openClaims_step plan).1 (h' hc)).2 hq.symm⟩

/-- A claim closed by an event is recorded with the price of the event. -/
theorem exit_step_of_closed {s : UnitClock ι K} {c : ι × Fin K} (h : c ∈ openClaims s)
    (h' : c ∉ openClaims (clockStep plan s)) :
    (clockStep plan s).exit c = some (nextPrice plan s) := by
  rw [mem_openClaims_step] at h'
  have : closingPlan plan s c = nextPrice plan s := by tauto
  simp [clockStep, h, this]

/-- The record of a closed claim does not change. -/
theorem exit_step_of_notMem {s : UnitClock ι K} {c : ι × Fin K} (h : c ∉ openClaims s) :
    (clockStep plan s).exit c = s.exit c := by
  simp [clockStep, h]

/-! ### The path of the clock -/

variable (s₀ : UnitClock ι K)

theorem clockPath_succ (t : ℕ) :
    clockPath plan s₀ (t + 1) = clockStep plan (clockPath plan s₀ t) := rfl

theorem clockPath_price_mono : Monotone fun t => (clockPath plan s₀ t).price :=
  monotone_nat_of_le_succ fun t => price_le_nextPrice plan (clockPath plan s₀ t)

theorem openClaims_path_anti : Antitone fun t => openClaims (clockPath plan s₀ t) :=
  antitone_nat_of_succ_le fun t => openClaims_step_subset plan (clockPath plan s₀ t)

/-- After `t` events at least `t` claims are closed, or all are. -/
theorem card_openClaims_path_le (t : ℕ) :
    (openClaims (clockPath plan s₀ t)).card ≤ Fintype.card (ι × Fin K) - t := by
  induction t with
  | zero => exact Finset.card_le_univ _
  | succ t ih =>
    rcases (openClaims (clockPath plan s₀ t)).eq_empty_or_nonempty with h | h
    · have := Finset.card_le_card (openClaims_step_subset plan (clockPath plan s₀ t))
      rw [h, Finset.card_empty] at this
      rw [clockPath_succ]
      omega
    · have := card_openClaims_step_lt plan h
      rw [clockPath_succ]
      omega

/-- The auction ends: at some point at most `m` claims are open. -/
theorem stopRound_spec (m : ℕ) :
    (openClaims (clockPath plan s₀ (stopRound plan s₀ m))).card ≤ m := by
  have hne : {t | (openClaims (clockPath plan s₀ t)).card ≤ m}.Nonempty :=
    ⟨Fintype.card (ι × Fin K), by
      have := card_openClaims_path_le plan s₀ (Fintype.card (ι × Fin K))
      rw [Nat.sub_self] at this
      exact this.trans (Nat.zero_le m)⟩
  exact Nat.sInf_mem hne

/-- Before the end more than `m` claims are open. -/
theorem lt_card_of_lt_stopRound {m t : ℕ} (h : t < stopRound plan s₀ m) :
    m < (openClaims (clockPath plan s₀ t)).card := not_le.1 fun h' => Nat.notMem_of_lt_sInf h h'

/-- If more than `m` claims are open before event `t + 1` and at most `m` after it, the auction ends
with this event. -/
theorem stopRound_eq {m t : ℕ} (h1 : m < (openClaims (clockPath plan s₀ t)).card)
    (h2 : (openClaims (clockPath plan s₀ (t + 1))).card ≤ m) : stopRound plan s₀ m = t + 1 := by
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra h
  have h3 := stopRound_spec plan s₀ m
  have h4 := Finset.card_le_card
    (openClaims_path_anti plan s₀ (show stopRound plan s₀ m ≤ t by omega))
  simp only at h4
  omega

/-- There is an event if more than `m` claims are open at the start. -/
theorem stopRound_pos {m : ℕ} (h : m < (openClaims s₀).card) : 0 < stopRound plan s₀ m := by
  by_contra h'
  have h3 := stopRound_spec plan s₀ m
  rw [show stopRound plan s₀ m = 0 by omega] at h3
  exact absurd h3 (not_le.2 h)

/-! ### Fixed plans -/

variable {plan s₀}

/-- Suppose the claims in `J` are all open at the start and their holders plan to close them at the
prices `y`, whatever happens, and `y` is not below the starting price. Then at any time, open
claims in `J` have `y` at least equal to the current price; a claim in `J` closed by event
`t + 1` is closed at the price `y`; and closed claims in `J` have `y` at most equal to the current
price. -/
theorem clockPath_const {J : Set (ι × Fin K)} {y : ι × Fin K → ℝ}
    (hplan : ∀ s, ∀ c ∈ J, plan s c = y c) (hstart : ∀ c ∈ J, s₀.price ≤ y c)
    (hopen : ∀ c ∈ J, c ∈ openClaims s₀) (t : ℕ) :
    (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) → (clockPath plan s₀ t).price ≤ y c) ∧
      (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
        c ∉ openClaims (clockPath plan s₀ (t + 1)) →
          y c = (clockPath plan s₀ (t + 1)).price) ∧
      ∀ c ∈ J, c ∉ openClaims (clockPath plan s₀ t) →
        y c ≤ (clockPath plan s₀ t).price ∧ (clockPath plan s₀ t).exit c = some (y c) := by
  have hclose : ∀ t, (∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      (clockPath plan s₀ t).price ≤ y c) → ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
        closingPlan plan (clockPath plan s₀ t) c = y c := fun t h c hc hco => by
    rw [closingPlan, hplan _ c hc, max_eq_right (h c hc hco)]
  have h1 : ∀ t, ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      (clockPath plan s₀ t).price ≤ y c := by
    intro t
    induction t with
    | zero => exact fun c hc _ => hstart c hc
    | succ t ih =>
      intro c hc hco
      rw [clockPath_succ] at hco
      have h := (mem_openClaims_step plan).1 hco
      exact (nextPrice_le plan h.1).trans_eq (hclose t ih c hc h.1)
  have h2 : ∀ t, ∀ c ∈ J, c ∈ openClaims (clockPath plan s₀ t) →
      c ∉ openClaims (clockPath plan s₀ (t + 1)) → y c = (clockPath plan s₀ (t + 1)).price := by
    intro t c hc hco hcn
    rw [clockPath_succ, mem_openClaims_step] at hcn
    rw [← hclose t (h1 t) c hc hco]
    by_contra h
    exact hcn ⟨hco, h⟩
  refine ⟨h1 t, h2 t, ?_⟩
  induction t with
  | zero => exact fun c hc h => absurd (hopen c hc) h
  | succ t ih =>
    intro c hc hcn
    by_cases hco : c ∈ openClaims (clockPath plan s₀ t)
    · have h := h2 t c hc hco hcn
      refine ⟨h.le, ?_⟩
      rw [h]
      exact exit_step_of_closed plan hco hcn
    · obtain ⟨h3, h4⟩ := ih c hc hco
      refine ⟨h3.trans (clockPath_price_mono plan s₀ (Nat.le_succ t)), ?_⟩
      rw [← h4]
      exact exit_step_of_notMem plan hco

/-- If all plans are fixed at `y`, the claims that are open before the event at the price `q` are
those with `y ≥ q`, and those open after it are the ones with `y > q`. -/
theorem clockPath_const_all {p : ℝ} {y : ι × Fin K → ℝ} (hplan : ∀ s c, plan s c = y c)
    (hstart : ∀ c, p ≤ y c) {t : ℕ}
    (hne : (openClaims (clockPath plan (clockStart ι K p) t)).Nonempty) :
    (∀ c, c ∈ openClaims (clockPath plan (clockStart ι K p) t) ↔
        (clockPath plan (clockStart ι K p) (t + 1)).price ≤ y c) ∧
      ∀ c, c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)) ↔
        (clockPath plan (clockStart ι K p) (t + 1)).price < y c := by
  have hc := fun t => clockPath_const (J := Set.univ) (s₀ := clockStart ι K p)
    (fun s c _ => hplan s c) (fun c _ => hstart c)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  -- the claims that are open after an event
  have h2 : ∀ t, ∀ c, (clockPath plan (clockStart ι K p) (t + 1)).price < y c →
      c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)) := fun t c h => by
    by_contra hcn
    exact absurd ((hc (t + 1)).2.2 c trivial hcn).1 (not_le.2 h)
  have hprice : ∀ c ∈ openClaims (clockPath plan (clockStart ι K p) t),
      closingPlan plan (clockPath plan (clockStart ι K p) t) c = y c := fun c hco => by
    rw [closingPlan, hplan, max_eq_right ((hc t).1 c trivial hco)]
  have h3 : ∀ c ∈ openClaims (clockPath plan (clockStart ι K p) (t + 1)),
      (clockPath plan (clockStart ι K p) (t + 1)).price < y c := fun c hco => by
    have h := (mem_openClaims_step plan).1 hco
    have h4 := nextPrice_le plan h.1
    have h5 := h.2
    rw [hprice c h.1] at h4 h5
    exact lt_of_le_of_ne h4 h5.symm
  refine ⟨fun c => ⟨fun hco => ?_, fun h => ?_⟩, fun c => ⟨h3 c, h2 t c⟩⟩
  · exact (nextPrice_le plan hco).trans_eq (hprice c hco)
  · by_contra hcn
    obtain ⟨d, hd, hdq⟩ := exists_nextPrice plan hne
    rw [hprice d hd] at hdq
    -- a closed claim was closed at an earlier price
    cases t with
    | zero =>
      refine hcn ?_
      change c ∈ openClaims (clockStart ι K p)
      rw [openClaims_start]
      exact Finset.mem_univ c
    | succ t =>
      have h6 := ((hc (t + 1)).2.2 c trivial hcn).1
      have h7 : (clockPath plan (clockStart ι K p) (t + 1)).price < y d := by
        have h := (mem_openClaims_step plan).1 hd
        have h8 := nextPrice_le plan h.1
        have h9 := h.2
        have h10 : closingPlan plan (clockPath plan (clockStart ι K p) t) d = y d := by
          rw [closingPlan, hplan, max_eq_right ((hc t).1 d trivial h.1)]
        rw [h10] at h8 h9
        exact lt_of_le_of_ne h8 h9.symm
      have h11 : (clockPath plan (clockStart ι K p) (t + 1 + 1)).price = y d := hdq
      linarith

end Krishna.MultiunitPrivate
