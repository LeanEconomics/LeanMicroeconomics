/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.SemiSeparating
import Mathlib.Algebra.BigOperators.Fin

/-!
# The renegotiation-proofness principle (Section 9.4, footnote 12)

Laffont and Martimort, p. 338: the principal loses nothing by offering only contracts that will not
be renegotiated. The draft states this without a model. Here is a two-period game and a proof.

**The game.** The types, the prior and the surplus are those of `BasicModel`.
1. A contract `OptionContract I` has finitely many options `i : I`. Option `i` gives the output
   `q i` and the transfer `t i` in period 1 and promises a menu for period 2, any set of pairs
   `(transfer, output)`. Each type chooses an option, possibly at random.
2. The principal observes the option, has the belief `β i`, and offers a new menu, any finite set;
   the empty set means that he does not renegotiate. Each type keeps the promised menu or accepts
   the new one, and then chooses a pair in the menu that he has.

**Equilibrium** (`OptionContract.IsEquilibrium`, a perfect Bayesian equilibrium). Beliefs follow
Bayes' rule after every option that is chosen with positive probability and are arbitrary after the
others; the principal's offer is optimal after every option; each type's reply is optimal after
every offer; each type chooses only options that are best for him; and both types participate.

**Choices that the draft leaves open.**
* Ties of the agent may be broken in any way, on and off the path, for or against the principal.
* The two types reply separately, so an offer may be accepted by one type only.
* Offers and replies in period 2 are deterministic; only the choice of the option in period 1 may
  be random.

**Results.**
* `stage_beliefProof`: the outcome of the renegotiation stage cannot be improved upon at the current
  belief, in the sense of `LongContract.BeliefProof`. This is derived from the optimality of the
  offer.
* `OptionContract.footnote_9_12`: the principle. `OptionContract.claim_9_no_loss`: the principal's
  possible payoffs with all contracts and with renegotiation-proof contracts are the same set.
* `OptionContract.proof_of_noRenegotiation`, `OptionContract.option_equilibrium`: a contract has an
  equilibrium without renegotiation only if it is renegotiation-proof; and conversely, given the
  reports.

The module `RenegotiationClasses` applies this to the contracts of Section 9.4.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-! ### The renegotiation stage -/

/-- The payoff of the type `θ` from the pair `x = (transfer, output)`. -/
def typeRent (θ : ℝ) (x : ℝ × ℝ) : ℝ := x.1 - θ * x.2

/-- The replies of the two types to an offer: whether each accepts, and the pair that he chooses. -/
structure StageReply where
  /-- Whether the efficient type accepts the offer. -/
  acceptL : Bool
  /-- Whether the inefficient type accepts the offer. -/
  acceptH : Bool
  /-- The pair chosen by the efficient type. -/
  xL : ℝ × ℝ
  /-- The pair chosen by the inefficient type. -/
  xH : ℝ × ℝ

/-- The pairs that result, written as a menu. -/
def StageReply.outcome (ρ : StageReply) : Menu ℝ := ⟨ρ.xL.1, ρ.xL.2, ρ.xH.1, ρ.xH.2⟩

/-- Possible offers: finitely many pairs with nonnegative outputs, possibly none. -/
def StageOffer (O : Set (ℝ × ℝ)) : Prop := O.Finite ∧ ∀ x ∈ O, 0 ≤ x.2

/-- A best reply of the type `θ` with the promised menu `A` and the offer `O`: the pair belongs to
the menu that he has after accepting (`a = true`) or not, and no pair in either menu is better for
him. -/
def BestReply (θ : ℝ) (A O : Set (ℝ × ℝ)) (a : Bool) (x : ℝ × ℝ) : Prop :=
  x ∈ (if a then O else A) ∧ ∀ y ∈ A ∪ O, typeRent θ y ≤ typeRent θ x

variable (M : BasicModel)

/-- **Equilibrium of the renegotiation stage** at the belief `b` and the promised menu `A`: `O` is
the offer and `ρ` the replies to every possible offer. Replies are optimal, and so is the offer. -/
structure StageEq (b : ℝ) (A O : Set (ℝ × ℝ)) (ρ : Set (ℝ × ℝ) → StageReply) : Prop where
  offer : StageOffer O
  low : ∀ O', StageOffer O' → BestReply M.θL A O' (ρ O').acceptL (ρ O').xL
  high : ∀ O', StageOffer O' → BestReply M.θH A O' (ρ O').acceptH (ρ O').xH
  best : ∀ O', StageOffer O' →
    Menu.payoff M.S M.S b (ρ O').outcome ≤ Menu.payoff M.S M.S b (ρ O).outcome

variable {M}

theorem BestReply.mem {θ : ℝ} {A O : Set (ℝ × ℝ)} {a : Bool} {x : ℝ × ℝ}
    (h : BestReply θ A O a x) : x ∈ A ∪ O := by
  have := h.1
  cases a
  · exact Or.inl this
  · exact Or.inr this

theorem stage_payoff (b : ℝ) (m : Menu ℝ) :
    Menu.payoff M.S M.S b m = b * (M.S m.qe - m.te) + (1 - b) * (M.S m.qi - m.ti) := rfl

/-- The menus over which `LongContract.BeliefProof` maximises. -/
theorem stage_feasible_iff {uL uH : ℝ} {m : Menu ℝ} :
    Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost uL uH) m ↔
      (0 ≤ m.qe ∧ 0 ≤ m.qi) ∧
        (typeRent M.θL (m.ti, m.qi) ≤ typeRent M.θL (m.te, m.qe) ∧
          typeRent M.θH (m.te, m.qe) ≤ typeRent M.θH (m.ti, m.qi)) ∧
        uL ≤ typeRent M.θL (m.te, m.qe) ∧ uH ≤ typeRent M.θH (m.ti, m.qi) := Iff.rfl

/-- Best replies to any offer form an incentive compatible menu. -/
theorem reply_feasible {A O : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) (hO : StageOffer O)
    {ρ : StageReply} (hL : BestReply M.θL A O ρ.acceptL ρ.xL)
    (hH : BestReply M.θH A O ρ.acceptH ρ.xH) {uL uH : ℝ} (h1 : uL ≤ typeRent M.θL ρ.xL)
    (h2 : uH ≤ typeRent M.θH ρ.xH) :
    Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost uL uH)
      ρ.outcome := by
  have hn : ∀ x ∈ A ∪ O, 0 ≤ x.2 := fun x hx => hx.elim (hA x) (hO.2 x)
  exact stage_feasible_iff.2 ⟨⟨hn _ hL.mem, hn _ hH.mem⟩, ⟨hL.2 _ hH.mem, hH.2 _ hL.mem⟩, h1, h2⟩

/-- **Strict incentives at a small cost.** For every incentive compatible menu `m` and all small
`ε > 0` there is an offer such that each type, if his alternatives are not better than his pair in
`m`, must take the intended pair of the offer; it costs the principal at most `2 ε` more
than `m`. -/
theorem strict_offer {m : Menu ℝ}
    (h1 : typeRent M.θL (m.ti, m.qi) ≤ typeRent M.θL (m.te, m.qe))
    (h2 : typeRent M.θH (m.te, m.qe) ≤ typeRent M.θH (m.ti, m.qi)) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε < ε0 → ∃ eL eH, (0 < eL ∧ eL ≤ 2 * ε) ∧ (0 < eH ∧ eH ≤ 2 * ε) ∧
      ((m.te + eL, m.qe) = (m.ti + eH, m.qi) ∨
        (typeRent M.θL (m.ti + eH, m.qi) < typeRent M.θL (m.te + eL, m.qe) ∧
          typeRent M.θH (m.te + eL, m.qe) < typeRent M.θH (m.ti + eH, m.qi))) := by
  unfold typeRent at h1 h2 ⊢
  simp only at h1 h2 ⊢
  rcases h2.lt_or_eq with h3 | h3
  · refine ⟨(m.ti - M.θH * m.qi) - (m.te - M.θH * m.qe), by linarith, fun ε he hlt => ?_⟩
    exact ⟨2 * ε, ε, ⟨by linarith, le_rfl⟩, ⟨he, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  · rcases h1.lt_or_eq with h4 | h4
    · refine ⟨(m.te - M.θL * m.qe) - (m.ti - M.θL * m.qi), by linarith, fun ε he hlt => ?_⟩
      exact ⟨ε, 2 * ε, ⟨he, by linarith⟩, ⟨by linarith, le_rfl⟩,
        Or.inr ⟨by linarith, by linarith⟩⟩
    · have h5 : (M.θH - M.θL) * (m.qe - m.qi) = 0 := by linarith
      have h6 : m.qe = m.qi := by
        have := (mul_eq_zero.1 h5).resolve_left (sub_pos.2 M.θ_lt).ne'
        linarith
      have h7 : m.te = m.ti := by rw [h6] at h3; linarith
      refine ⟨1, one_pos, fun ε he _ => ⟨ε, ε, ⟨he, by linarith⟩, ⟨he, by linarith⟩, Or.inl ?_⟩⟩
      rw [h6, h7]

/-- **The outcome of the renegotiation stage is renegotiation-proof.** At any belief, whatever the
promised menu and however the agent breaks ties, no incentive compatible menu that leaves both types
at least their equilibrium rents gives the principal more than the outcome of the stage. Otherwise
he could offer it with slightly higher transfers that make all choices strict. -/
theorem stage_beliefProof {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) {A O : Set (ℝ × ℝ)}
    (hA : ∀ x ∈ A, 0 ≤ x.2) {ρ : Set (ℝ × ℝ) → StageReply} (h : StageEq M b A O ρ) :
    LongContract.BeliefProof M b (ρ O).outcome := by
  have hLO := h.low O h.offer
  have hHO := h.high O h.offer
  refine ⟨reply_feasible hA h.offer hLO hHO le_rfl le_rfl, fun m hm => ?_⟩
  obtain ⟨hq, ⟨hic1, hic2⟩, hr1, hr2⟩ := stage_feasible_iff.1 hm
  change typeRent M.θL (ρ O).xL ≤ _ at hr1
  change typeRent M.θH (ρ O).xH ≤ _ at hr2
  obtain ⟨ε0, hε0, hoff⟩ := strict_offer hic1 hic2
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, he, heε, heη⟩ : ∃ ε, 0 < ε ∧ ε < ε0 ∧ 2 * ε ≤ η := by
    refine ⟨min (ε0 / 2) (η / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · linarith [min_le_right (ε0 / 2) (η / 2)]
  obtain ⟨eL, eH, ⟨hL0, hL1⟩, ⟨hH0, hH1⟩, hcase⟩ := hoff ε he heε
  set yL : ℝ × ℝ := (m.te + eL, m.qe) with hyL
  set yH : ℝ × ℝ := (m.ti + eH, m.qi) with hyH
  have hO' : StageOffer {yL, yH} := by
    refine ⟨Set.toFinite _, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact hq.1
    · exact hq.2
  have hgL : typeRent M.θL (ρ O).xL < typeRent M.θL yL := by
    refine hr1.trans_lt ?_
    simp only [typeRent, hyL]; linarith
  have hgH : typeRent M.θH (ρ O).xH < typeRent M.θH yH := by
    refine hr2.trans_lt ?_
    simp only [typeRent, hyH]; linarith
  have hL := h.low _ hO'
  have hH := h.high _ hO'
  have hxL : (ρ {yL, yH}).xL = yL := by
    have h1 := hL.2 yL (Or.inr (Or.inl rfl))
    rcases hL.mem with h2 | h2 | h2
    · linarith [hLO.2 _ (Or.inl h2)]
    · exact h2
    · rcases hcase with h3 | h3
      · exact h2.trans h3.symm
      · rw [Set.mem_singleton_iff.1 h2] at h1
        exact absurd h3.1 h1.not_gt
  have hxH : (ρ {yL, yH}).xH = yH := by
    have h1 := hH.2 yH (Or.inr (Or.inr rfl))
    rcases hH.mem with h2 | h2 | h2
    · linarith [hHO.2 _ (Or.inl h2)]
    · rcases hcase with h3 | h3
      · exact h2.trans h3
      · rw [h2] at h1
        exact absurd h3.2 h1.not_gt
    · exact h2
  have h1 := h.best _ hO'
  have ho : (ρ {yL, yH}).outcome = ⟨m.te + eL, m.qe, m.ti + eH, m.qi⟩ := by
    unfold StageReply.outcome
    rw [hxL, hxH]
  rw [ho, stage_payoff] at h1
  rw [stage_payoff]
  have h2 := mul_le_mul_of_nonneg_left hL1 hb.1
  have h3 := mul_le_mul_of_nonneg_left hH1 (sub_nonneg.2 hb.2)
  have h4 : b * (M.S m.qe - (m.te + eL)) + (1 - b) * (M.S m.qi - (m.ti + eH)) ≤
      Menu.payoff M.S M.S b (ρ O).outcome := h1
  linarith

/-- A best reply to a finite offer exists if the promised menu has a best pair. -/
theorem bestReply_exists {θ : ℝ} {A O : Set (ℝ × ℝ)} (hO : StageOffer O) {a : ℝ × ℝ} (ha : a ∈ A)
    (hmax : ∀ y ∈ A, typeRent θ y ≤ typeRent θ a) : ∃ d x, BestReply θ A O d x := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact ⟨false, a, ha, fun y hy => hy.elim (hmax y) fun h => h.elim⟩
  · obtain ⟨o, ho, homax⟩ := Set.exists_max_image O (typeRent θ) hO.1 hne
    rcases le_total (typeRent θ o) (typeRent θ a) with h | h
    · exact ⟨false, a, ha, fun y hy => hy.elim (hmax y) fun h2 => (homax y h2).trans h⟩
    · exact ⟨true, o, ho, fun y hy => hy.elim (fun h2 => (hmax y h2).trans h) (homax y)⟩

/-- **Equilibria of the stage from renegotiation-proof menus.** Let the menu `m` be
renegotiation-proof at the belief `b`, let its pairs be best replies to the offer `O`, and let the
promised menu `A` already give both types these rents. Then some equilibrium of the stage has the
offer `O` and the outcome `m`, whatever the replies to other offers are. -/
theorem stage_exists {b : ℝ} {A O : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) (hO : StageOffer O)
    {m : Menu ℝ} {aL aH : Bool} (hL : BestReply M.θL A O aL (m.te, m.qe))
    (hH : BestReply M.θH A O aH (m.ti, m.qi))
    (hAL : ∃ a ∈ A, typeRent M.θL (m.te, m.qe) ≤ typeRent M.θL a)
    (hAH : ∃ a ∈ A, typeRent M.θH (m.ti, m.qi) ≤ typeRent M.θH a)
    (hm : LongContract.BeliefProof M b m) :
    ∃ ρ, StageEq M b A O ρ ∧ ρ O = ⟨aL, aH, (m.te, m.qe), (m.ti, m.qi)⟩ := by
  classical
  obtain ⟨a, ha, ha'⟩ := hAL
  obtain ⟨c, hc, hc'⟩ := hAH
  have hr : ∀ O', StageOffer O' → ∃ ρ : StageReply, BestReply M.θL A O' ρ.acceptL ρ.xL ∧
      BestReply M.θH A O' ρ.acceptH ρ.xH := by
    intro O' hO'
    obtain ⟨d, x, h1⟩ := bestReply_exists hO' ha fun y hy => (hL.2 y (Or.inl hy)).trans ha'
    obtain ⟨d', x', h2⟩ := bestReply_exists hO' hc fun y hy => (hH.2 y (Or.inl hy)).trans hc'
    exact ⟨⟨d, d', x, x'⟩, h1, h2⟩
  let r0 : StageReply := ⟨aL, aH, (m.te, m.qe), (m.ti, m.qi)⟩
  let ρ : Set (ℝ × ℝ) → StageReply := fun O' =>
    if O' = O then r0 else if h : StageOffer O' then (hr O' h).choose else r0
  have hρO : ρ O = r0 := ite_eq_left rfl
  have hρ : ∀ O', StageOffer O' → BestReply M.θL A O' (ρ O').acceptL (ρ O').xL ∧
      BestReply M.θH A O' (ρ O').acceptH (ρ O').xH := by
    intro O' hO'
    by_cases he : O' = O
    · subst he
      rw [hρO]
      exact ⟨hL, hH⟩
    · have : ρ O' = (hr O' hO').choose := by
        simp only [ρ, he, ↓reduceIte, hO', ↓reduceDIte]
      rw [this]
      exact (hr O' hO').choose_spec
  refine ⟨ρ, ⟨hO, fun O' h => (hρ O' h).1, fun O' h => (hρ O' h).2, fun O' h => ?_⟩, hρO⟩
  rw [hρO]
  refine hm.2 _ (reply_feasible hA h (hρ O' h).1 (hρ O' h).2 ?_ ?_)
  · exact ha'.trans ((hρ O' h).1.2 a (Or.inl ha))
  · exact hc'.trans ((hρ O' h).2.2 c (Or.inl hc))

/-! ### The two-period game -/

/-- **A long-term contract** with the options `i : I` for period 1: a transfer, an output and a
promised menu for period 2. -/
structure OptionContract (I : Type*) where
  /-- The transfer of period 1. -/
  t : I → ℝ
  /-- The output of period 1. -/
  q : I → ℝ
  /-- The menu promised for period 2. -/
  menu : I → Set (ℝ × ℝ)

/-- Strategies and beliefs in the game after a contract has been signed. -/
structure Continuation (I : Type*) where
  /-- The probabilities with which the efficient type chooses the options. -/
  σL : I → ℝ
  /-- The probabilities with which the inefficient type chooses the options. -/
  σH : I → ℝ
  /-- The probability of the efficient type in the principal's belief after each option. -/
  β : I → ℝ
  /-- The principal's offer after each option. -/
  offer : I → Set (ℝ × ℝ)
  /-- The replies after each option and each offer. -/
  reply : I → Set (ℝ × ℝ) → StageReply

namespace OptionContract

variable {I : Type*} (M) (δ : ℝ) (C : OptionContract I) (E : Continuation I)

/-- Outputs are nonnegative. -/
def Valid : Prop := ∀ i, 0 ≤ C.q i ∧ ∀ x ∈ C.menu i, 0 ≤ x.2

/-- The pairs chosen in period 2 after the option `i`, on the path of `E`. -/
def final (E : Continuation I) (i : I) : Menu ℝ := (E.reply i (E.offer i)).outcome

/-- The efficient type's intertemporal rent from the option `i`, given a final menu for each option.
-/
def optionRentL (m : I → Menu ℝ) (i : I) : ℝ :=
  typeRent M.θL (C.t i, C.q i) + δ * typeRent M.θL ((m i).te, (m i).qe)

/-- The inefficient type's intertemporal rent from the option `i`. -/
def optionRentH (m : I → Menu ℝ) (i : I) : ℝ :=
  typeRent M.θH (C.t i, C.q i) + δ * typeRent M.θH ((m i).ti, (m i).qi)

variable [Fintype I]

/-- Optimal choices of the option, with participation. -/
structure ReportEq (σL σH : I → ℝ) (m : I → Menu ℝ) : Prop where
  probL : (∀ i, 0 ≤ σL i) ∧ ∑ i, σL i = 1
  probH : (∀ i, 0 ≤ σH i) ∧ ∑ i, σH i = 1
  reportL : ∀ i, 0 < σL i → ∀ j, C.optionRentL M δ m j ≤ C.optionRentL M δ m i
  reportH : ∀ i, 0 < σH i → ∀ j, C.optionRentH M δ m j ≤ C.optionRentH M δ m i
  acceptL : ∀ i, 0 < σL i → 0 ≤ C.optionRentL M δ m i
  acceptH : ∀ i, 0 < σH i → 0 ≤ C.optionRentH M δ m i

/-- Beliefs are probabilities and follow Bayes' rule; after an option that nobody chooses the
equation holds for every belief. -/
def BeliefEq (σL σH β : I → ℝ) : Prop :=
  ∀ i, (0 ≤ β i ∧ β i ≤ 1) ∧ β i * (M.ν * σL i + (1 - M.ν) * σH i) = M.ν * σL i

/-- **Equilibrium** of the game after the contract `C` has been signed. -/
structure IsEquilibrium : Prop where
  reports : C.ReportEq M δ E.σL E.σH (final E)
  beliefs : BeliefEq M E.σL E.σH E.β
  stage : ∀ i, StageEq M (E.β i) (C.menu i) (E.offer i) (E.reply i)

/-- The principal's expected intertemporal payoff for given reports and final menus. -/
def reportValue (σL σH : I → ℝ) (m : I → Menu ℝ) : ℝ :=
  ∑ i, (M.ν * σL i * (M.S (C.q i) - C.t i + δ * (M.S (m i).qe - (m i).te)) +
    (1 - M.ν) * σH i * (M.S (C.q i) - C.t i + δ * (M.S (m i).qi - (m i).ti)))

/-- The principal's payoff in the equilibrium `E`. -/
def value : ℝ := C.reportValue M δ E.σL E.σH (final E)

/-- No renegotiation takes place, after any option. -/
def NoRenegotiation (E : Continuation I) : Prop := ∀ i, E.offer i = ∅

omit [Fintype I] in
/-- **Renegotiation-proof contracts**: after every option the two types have best pairs in the
promised menu such that, at the principal's belief, no incentive compatible menu that both types
weakly accept gives him strictly more. -/
def RenegotiationProof (β : I → ℝ) : Prop :=
  ∀ i, ∃ m : Menu ℝ, BestReply M.θL (C.menu i) ∅ false (m.te, m.qe) ∧
    BestReply M.θH (C.menu i) ∅ false (m.ti, m.qi) ∧ LongContract.BeliefProof M (β i) m

variable {M δ C E}

/-- **Construction of equilibria.** Given optimal reports and correct beliefs for the final menus
`m`, where `m i` is renegotiation-proof at the belief `β i`, consists of best replies to the offer
`O i`, and gives no type more than the promised menu, there is an equilibrium with these offers,
reports, beliefs and final menus. -/
theorem option_equilibrium (hC : C.Valid) {σL σH β : I → ℝ} {m : I → Menu ℝ}
    (hr : C.ReportEq M δ σL σH m) (hβ : BeliefEq M σL σH β) {O : I → Set (ℝ × ℝ)}
    {aL aH : I → Bool} (hO : ∀ i, StageOffer (O i))
    (hL : ∀ i, BestReply M.θL (C.menu i) (O i) (aL i) ((m i).te, (m i).qe))
    (hH : ∀ i, BestReply M.θH (C.menu i) (O i) (aH i) ((m i).ti, (m i).qi))
    (hAL : ∀ i, ∃ a ∈ C.menu i, typeRent M.θL ((m i).te, (m i).qe) ≤ typeRent M.θL a)
    (hAH : ∀ i, ∃ a ∈ C.menu i, typeRent M.θH ((m i).ti, (m i).qi) ≤ typeRent M.θH a)
    (hm : ∀ i, LongContract.BeliefProof M (β i) (m i)) :
    ∃ E : Continuation I, C.IsEquilibrium M δ E ∧ E.σL = σL ∧ E.σH = σH ∧ E.β = β ∧
      E.offer = O ∧ final E = m ∧ ∀ i, (E.reply i (O i)).acceptL = aL i ∧
        (E.reply i (O i)).acceptH = aH i := by
  choose ρ h1 h2 using fun i =>
    stage_exists (hC i).2 (hO i) (hL i) (hH i) (hAL i) (hAH i) (hm i)
  have hf : final ⟨σL, σH, β, O, ρ⟩ = m := by
    funext i
    simp only [final, h2, StageReply.outcome]
  exact ⟨⟨σL, σH, β, O, ρ⟩, ⟨by rw [hf]; exact hr, hβ, h1⟩, rfl, rfl, rfl, rfl, hf,
    fun i => by simp only [h2]; exact ⟨trivial, trivial⟩⟩

/-- The same without renegotiation: the promised menus contain the final pairs. -/
theorem proof_equilibrium (hC : C.Valid) {σL σH β : I → ℝ} {m : I → Menu ℝ}
    (hr : C.ReportEq M δ σL σH m) (hβ : BeliefEq M σL σH β)
    (hL : ∀ i, BestReply M.θL (C.menu i) ∅ false ((m i).te, (m i).qe))
    (hH : ∀ i, BestReply M.θH (C.menu i) ∅ false ((m i).ti, (m i).qi))
    (hm : ∀ i, LongContract.BeliefProof M (β i) (m i)) :
    ∃ E : Continuation I, C.IsEquilibrium M δ E ∧ NoRenegotiation E ∧ E.σL = σL ∧ E.σH = σH ∧
      E.β = β ∧ final E = m := by
  obtain ⟨E, h1, h2, h3, h4, h5, h6, -⟩ := option_equilibrium (O := fun _ => ∅) hC hr hβ
    (fun _ => ⟨Set.finite_empty, fun _ h => h.elim⟩) hL hH (fun i => ⟨_, (hL i).1, le_rfl⟩)
    (fun i => ⟨_, (hH i).1, le_rfl⟩) hm
  exact ⟨E, h1, fun i => congrFun h5 i, h2, h3, h4, h6⟩

/-- **Contracts that are not renegotiated are renegotiation-proof.** If some equilibrium has no
renegotiation after any option, the contract is renegotiation-proof at its beliefs. -/
theorem proof_of_noRenegotiation (hC : C.Valid) (h : C.IsEquilibrium M δ E)
    (hE : NoRenegotiation E) : C.RenegotiationProof M E.β := by
  intro i
  have h1 := h.stage i
  have h2 := stage_beliefProof (h.beliefs i).1 (hC i).2 h1
  have h3 := h1.low _ h1.offer
  have h4 := h1.high _ h1.offer
  rw [hE i] at h2 h3 h4
  have key : ∀ {θ : ℝ} {a : Bool} {x : ℝ × ℝ}, BestReply θ (C.menu i) ∅ a x →
      BestReply θ (C.menu i) ∅ false x := by
    intro θ a x hx
    cases a
    · exact hx
    · exact hx.1.elim
  exact ⟨_, key h3, key h4, h2⟩

variable (C E)

/-- **The substituted contract**: the same options in period 1, and for period 2 the promise of the
two pairs that result from renegotiation. -/
def renegotiated : OptionContract I :=
  ⟨C.t, C.q, fun i => {((final E i).te, (final E i).qe), ((final E i).ti, (final E i).qi)}⟩

variable {C E}

/-- **The renegotiation-proofness principle** (Laffont-Martimort, footnote 12, p. 338). Take any
contract and any equilibrium of the game that follows, in which renegotiation may take place after
every option. The contract that promises from the start the pairs resulting from renegotiation is
renegotiation-proof at the same beliefs, and it has an equilibrium in which no renegotiation takes
place after any option, with the same reports, beliefs and final allocation. So both types get the
same rent from every option, and the principal gets the same payoff. -/
theorem footnote_9_12 (hC : C.Valid) (h : C.IsEquilibrium M δ E) :
    (C.renegotiated E).Valid ∧ (C.renegotiated E).RenegotiationProof M E.β ∧
      ∃ E' : Continuation I, (C.renegotiated E).IsEquilibrium M δ E' ∧ NoRenegotiation E' ∧
        E'.σL = E.σL ∧ E'.σH = E.σH ∧ E'.β = E.β ∧ final E' = final E ∧
        (C.renegotiated E).optionRentL M δ (final E') = C.optionRentL M δ (final E) ∧
        (C.renegotiated E).optionRentH M δ (final E') = C.optionRentH M δ (final E) ∧
        (C.renegotiated E).value M δ E' = C.value M δ E := by
  have hp : ∀ i, LongContract.BeliefProof M (E.β i) (final E i) := fun i =>
    stage_beliefProof (h.beliefs i).1 (hC i).2 (h.stage i)
  have hV : (C.renegotiated E).Valid := by
    intro i
    refine ⟨(hC i).1, fun x hx => ?_⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hL : ∀ i, BestReply M.θL ((C.renegotiated E).menu i) ∅ false
      ((final E i).te, (final E i).qe) := by
    intro i
    obtain ⟨-, ⟨h1, -⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    refine ⟨Or.inl rfl, fun y hy => ?_⟩
    rcases hy with (rfl | rfl) | hy
    · exact le_rfl
    · exact h1
    · exact hy.elim
  have hH : ∀ i, BestReply M.θH ((C.renegotiated E).menu i) ∅ false
      ((final E i).ti, (final E i).qi) := by
    intro i
    obtain ⟨-, ⟨-, h1⟩, -⟩ := stage_feasible_iff.1 (hp i).1
    refine ⟨Or.inr rfl, fun y hy => ?_⟩
    rcases hy with (rfl | rfl) | hy
    · exact h1
    · exact le_rfl
    · exact hy.elim
  have hr : (C.renegotiated E).ReportEq M δ E.σL E.σH (final E) :=
    ⟨h.reports.probL, h.reports.probH, h.reports.reportL, h.reports.reportH, h.reports.acceptL,
      h.reports.acceptH⟩
  obtain ⟨E', h1, h2, h3, h4, h5, h6⟩ := proof_equilibrium hV hr h.beliefs hL hH hp
  refine ⟨hV, fun i => ⟨_, hL i, hH i, hp i⟩, E', h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · rw [h6]; rfl
  · rw [h6]; rfl
  · unfold value; rw [h3, h4, h6]; rfl

/-- The principal's payoff is the expected surplus minus the expected rents, and hence at most the
first-best surplus of both periods. -/
theorem value_le_firstBest (hδ : 0 ≤ δ) (hC : C.Valid) (h : C.IsEquilibrium M δ E) :
    C.value M δ E ≤ (1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) +
      (1 - M.ν) * (M.S M.qH - M.θH * M.qH)) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hterm : ∀ i, M.ν * E.σL i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qe - (final E i).te)) +
      (1 - M.ν) * E.σH i * (M.S (C.q i) - C.t i + δ * (M.S (final E i).qi - (final E i).ti)) ≤
      E.σL i * (M.ν * ((1 + δ) * (M.S M.qL - M.θL * M.qL))) +
        E.σH i * ((1 - M.ν) * ((1 + δ) * (M.S M.qH - M.θH * M.qH))) := by
    intro i
    obtain ⟨⟨q1, q2⟩, -⟩ :=
      stage_feasible_iff.1 (stage_beliefProof (h.beliefs i).1 (hC i).2 (h.stage i)).1
    have a1 := M.qL_spec.2 _ (hC i).1
    have a2 := M.qH_spec.2 _ (hC i).1
    have a3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ q1) hδ
    have a4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ q2) hδ
    change δ * (M.S (final E i).qe - M.θL * (final E i).qe) ≤ _ at a3
    change δ * (M.S (final E i).qi - M.θH * (final E i).qi) ≤ _ at a4
    simp only at a1 a2 a3 a4
    have b1 : M.ν * E.σL i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qe - (final E i).te)) ≤
        M.ν * E.σL i * ((1 + δ) * (M.S M.qL - M.θL * M.qL)) := by
      rcases (h.reports.probL.1 i).eq_or_lt with e | e
      · rw [← e]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos hν e).le
        have := h.reports.acceptL i e
        simp only [optionRentL, typeRent] at this
        linarith
    have b2 : (1 - M.ν) * E.σH i * (M.S (C.q i) - C.t i +
        δ * (M.S (final E i).qi - (final E i).ti)) ≤
        (1 - M.ν) * E.σH i * ((1 + δ) * (M.S M.qH - M.θH * M.qH)) := by
      rcases (h.reports.probH.1 i).eq_or_lt with e | e
      · rw [← e]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos hν' e).le
        have := h.reports.acceptH i e
        simp only [optionRentH, typeRent] at this
        linarith
    linarith
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.reports.probL.2,
    h.reports.probH.2]
  ring

/-- The principal's equilibrium payoffs over all contracts with the options `I`. -/
def values (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] : Set ℝ :=
  {v | ∃ (C : OptionContract I) (E : Continuation I), C.Valid ∧ C.IsEquilibrium M δ E ∧
    C.value M δ E = v}

/-- The principal's payoffs over renegotiation-proof contracts, in equilibria without
renegotiation. -/
def proofValues (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] : Set ℝ :=
  {v | ∃ (C : OptionContract I) (E : Continuation I), C.Valid ∧ C.IsEquilibrium M δ E ∧
    C.RenegotiationProof M E.β ∧ NoRenegotiation E ∧ C.value M δ E = v}

/-- **No loss from renegotiation-proof contracts** (Laffont-Martimort, footnote 12, p. 338). For
every finite set of options, all contracts and renegotiation-proof contracts give the principal the
same set of equilibrium payoffs, and so the same supremum. The set is bounded above, and it is not
empty if there is at least one option. -/
theorem claim_9_no_loss (M : BasicModel) (δ : ℝ) (I : Type*) [Fintype I] (hδ : 0 ≤ δ) :
    proofValues M δ I = values M δ I ∧
    sSup (proofValues M δ I) = sSup (values M δ I) ∧ BddAbove (values M δ I) ∧
      (Nonempty I → (values M δ I).Nonempty) := by
  have he : proofValues M δ I = values M δ I := by
    ext v
    constructor
    · rintro ⟨C, E, h1, h2, -, -, h3⟩
      exact ⟨C, E, h1, h2, h3⟩
    · rintro ⟨C, E, h1, h2, h3⟩
      obtain ⟨a1, a2, E', b1, b2, -, -, b3, -, -, -, b4⟩ := footnote_9_12 h1 h2
      exact ⟨C.renegotiated E, E', a1, b1, b3 ▸ a2, b2, b4.trans h3⟩
  refine ⟨he, by rw [he], ⟨(1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) +
    (1 - M.ν) * (M.S M.qH - M.θH * M.qH)), ?_⟩, fun ⟨k⟩ => ?_⟩
  · rintro v ⟨C, E, h1, h2, rfl⟩
    exact value_le_firstBest hδ h1 h2
  · classical
    let C : OptionContract I :=
      ⟨fun _ => 0, fun _ => 0, fun _ => {(M.sbMenu.te, M.sbMenu.qe), (M.sbMenu.ti, M.sbMenu.qi)}⟩
    have hf := (LongContract.sbMenu_beliefProof (M := M)).1
    have hs := M.sbMenu_optimal.1.2.2
    obtain ⟨⟨q1, q2⟩, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 hf
    have hp : (∀ i, (0 : ℝ) ≤ if i = k then 1 else 0) ∧ ∑ i, (if i = k then (1 : ℝ) else 0) = 1 :=
      ⟨fun i => by split_ifs <;> norm_num, by simp⟩
    obtain ⟨E, hE, -⟩ := proof_equilibrium (C := C) (M := M) (δ := δ)
      (σL := fun i => if i = k then 1 else 0) (σH := fun i => if i = k then 1 else 0)
      (β := fun _ => M.ν) (m := fun _ => M.sbMenu)
      (fun i => ⟨le_rfl, fun x hx => by
        rcases hx with rfl | rfl
        · exact q1
        · exact q2⟩)
      ⟨hp, hp, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
        fun _ _ => by
          have := mul_nonneg hδ hs.1
          simp only [optionRentL, typeRent, C]
          simp only at this
          linarith,
        fun _ _ => by
          have := mul_nonneg hδ hs.2
          simp only [optionRentH, typeRent, C]
          simp only at this
          linarith⟩
      (fun i => ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by dsimp only; ring⟩)
      (fun i => ⟨Or.inl rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim⟩)
      (fun i => ⟨Or.inr rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim⟩)
      (fun _ => LongContract.sbMenu_beliefProof)
    exact ⟨_, C, E, fun i => ⟨le_rfl, fun x hx => by
        rcases hx with rfl | rfl
        · exact q1
        · exact q2⟩, hE, rfl⟩

end OptionContract

end Incentives.LimitsExtensions
