/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.ValueFunction
import KrishnaPrivateValues.EnglishAuction

/-!
# The English auction with interdependent values: strategies and play

Krishna, *Auction Theory*, §6.3 (pp. 91-93).

The English auction is the clock game of Chapter 2: a strategy maps every history of exits to a
planned exit price. Bidders observe who has dropped out and at what price.

* `inferredSignal M s l`: the signal that is inferred from the exit of bidder `l` in the history
  `s`, by the recursion in (6.5). It is defined for all histories, also after prices at which nobody
  should have dropped out, as the highest signal whose planned exit does not exceed the observed
  one.
* `englishBid M i x`: the strategy (6.4)-(6.5) of bidder `i` with signal `x`.
* `equation_6_4`, `equation_6_5`: the two formulas, and `inferredSignal_eq`, the condition
  `β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`.
* `OnPath`, `onPath_step`: the histories that arise when all bidders, or all but one, follow the
  strategies. Bidders with equal signals drop out simultaneously.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-! ### Symmetry -/

theorem u_comp_perm (ρ : Equiv.Perm (Fin (k + 2))) (h0 : ρ 0 = 0) (z : Fin (k + 2) → ℝ) :
    M.u (z ∘ ρ) = M.u z := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by simpa using h0
  subst hp
  have h1 : z ∘ Equiv.Perm.decomposeFin.symm (0, e) = Fin.cons (z 0) (Fin.tail z ∘ e) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [Fin.tail]
  rw [h1, M.u_symm, Fin.cons_self_tail]

/-- Two bidders with the same signal have the same value. -/
theorem val_eq_of_eq {w : Fin (k + 2) → ℝ} {l m : Fin (k + 2)} (h : w l = w m) :
    M.val l w = M.val m w := by
  have hs : w ∘ Equiv.swap l m = w := by
    funext j
    by_cases h1 : j = l
    · subst h1; simp [h]
    by_cases h2 : j = m
    · subst h2; simp [h]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h0 : ∀ i : Fin (k + 2), ownFirstPerm i 0 = i := fun i => by
    have := congrFun (ownFirst_eq_comp i (fun j => ((j : ℕ) : ℝ))) 0
    simp only [ownFirst_zero] at this
    exact (Fin.ext (by exact_mod_cast this)).symm
  set ρ : Equiv.Perm (Fin (k + 2)) :=
    (ownFirstPerm m).trans ((Equiv.swap l m).trans (ownFirstPerm l).symm)
  have hρ : ρ 0 = 0 := by
    simp only [ρ, Equiv.trans_apply, h0, Equiv.swap_apply_right]
    rw [Equiv.symm_apply_eq, h0]
  have h2 : ownFirst m w = ownFirst l w ∘ ρ := by
    funext j
    have := congrFun hs (ownFirstPerm m j)
    simp only [Function.comp_apply] at this
    simp [ownFirst_eq_comp, ρ, this]
  rw [val, val, h2, M.u_comp_perm ρ hρ]

/-- The value of bidder `l` at a profile in which he has the highest signal. -/
theorem StrictTogether.val_lt {M : SymmetricModel k} (hu : M.StrictTogether)
    {w : Fin (k + 2) → ℝ} (hw : w ∈ cube (k + 2) M.ω) (l : Fin (k + 2)) {θ θ' : ℝ}
    (hθ : θ ∈ closedSupport M.ω) (hθ' : θ' ∈ closedSupport M.ω) (h : θ < θ') (h1 : θ' ≤ w l) :
    M.val l (fun m => min (w m) θ) < M.val l fun m => min (w m) θ' := by
  have hr : (l.removeNth w) ∈ cube (k + 1) M.ω := mem_cube.2 fun j => mem_cube.1 hw _
  have e : ∀ θ, θ ≤ w l → M.val l (fun m => min (w m) θ) =
      M.u (Fin.cons θ fun j => min (l.removeNth w j) θ) := fun θ hl => by
    refine congrArg M.u (funext fun j => ?_)
    exact Fin.cases (min_eq_right hl) (fun j => rfl) j
  rw [e θ (h.le.trans h1), e θ' h1]
  exact hu _ hr hθ hθ' h

/-! ### The strategies (6.4) and (6.5) -/

/-- Bidder `m` dropped out at a lower price than bidder `l`. -/
def Earlier (s : ClockState (Fin (k + 2))) (m l : Fin (k + 2)) : Prop :=
  ∃ q p, s.exit m = some q ∧ s.exit l = some p ∧ q < p

theorem earlier_trans {s : ClockState (Fin (k + 2))} {a b c : Fin (k + 2)} (h : Earlier s a b)
    (h' : Earlier s b c) : Earlier s a c := by
  obtain ⟨q, p, h1, h2, h3⟩ := h
  obtain ⟨q', p', h1', h2', h3'⟩ := h'
  rw [h2] at h1'
  obtain rfl := Option.some.inj h1'
  exact ⟨q, p', h1, h2', h3.trans h3'⟩

theorem not_earlier_self (s : ClockState (Fin (k + 2))) (a : Fin (k + 2)) : ¬ Earlier s a a := by
  rintro ⟨q, p, h1, h2, h3⟩
  rw [h1] at h2
  exact h3.ne (Option.some.inj h2)

open Classical in
/-- The number of bidders who dropped out before `l`. -/
noncomputable def exitRank (s : ClockState (Fin (k + 2))) (l : Fin (k + 2)) : ℕ :=
  (Finset.univ.filter fun m => Earlier s m l).card

theorem exitRank_lt {s : ClockState (Fin (k + 2))} {m l : Fin (k + 2)} (h : Earlier s m l) :
    exitRank s m < exitRank s l := by
  classical
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact earlier_trans ha h
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ m, h⟩)
    exact not_earlier_self s m (Finset.mem_filter.1 this).2

open Classical in
/-- **The signal inferred from an exit** (Krishna, p. 92): `x_{k+1}` is determined by the price
`p_{k+1}` at which the bidder dropped out and the signals inferred from the earlier exits, through
`β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`. It is defined here as the supremum of the signals
`y` with `β_{k+1}(y, p_{k+2}, ..., p_N) ≤ p_{k+1}`, which makes sense for every price. -/
noncomputable def inferredSignal (s : ClockState (Fin (k + 2))) (l : Fin (k + 2)) : ℝ :=
  sSup {y | y ∈ closedSupport M.ω ∧ ∀ p, s.exit l = some p →
    M.val l (fun m => if _h : Earlier s m l then inferredSignal s m else y) ≤ p}
termination_by exitRank s l
decreasing_by exact exitRank_lt _h

open Classical in
/-- **The strategy (6.4)-(6.5)** (Krishna, p. 92) of bidder `i` with signal `x`: after the history
`s` stay in until the price `u(x, ..., x, x_{k+1}, ..., x_N)`, where `x` stands for all active
bidders and the other arguments are the signals inferred from the exits. -/
noncomputable def englishBid (i : Fin (k + 2)) (x : ℝ) : EnglishStrategy (Fin (k + 2)) :=
  fun s => M.val i fun m => if s.exit m = none then x else M.inferredSignal s m

/-- **Equation (6.4)** (Krishna, p. 92): while all bidders are active, stay in until
`β_N(x) = u(x, x, ..., x)`. -/
theorem equation_6_4 (i : Fin (k + 2)) (x : ℝ) (s : ClockState (Fin (k + 2)))
    (h : ∀ m, s.exit m = none) : M.englishBid i x s = M.u fun _ => x := by
  simp only [englishBid, h, ↓reduceIte]
  exact congrArg M.u (funext fun j => Fin.cases rfl (fun _ => rfl) j)

open Classical in
/-- **Equation (6.5)** (Krishna, p. 92): after some bidders have dropped out, an active bidder with
signal `x` stays in until `u(x, ..., x, x_{k+1}, ..., x_N)`; here the first argument is his own
signal, and among the others, in any order, the active ones are assigned `x`. -/
theorem equation_6_5 (i : Fin (k + 2)) (x : ℝ) (s : ClockState (Fin (k + 2)))
    (h : s.exit i = none) : M.englishBid i x s = M.u (Fin.cons x fun j =>
      if s.exit (i.succAbove j) = none then x else M.inferredSignal s (i.succAbove j)) := by
  refine congrArg M.u (funext fun j => ?_)
  refine Fin.cases ?_ (fun j => rfl) j
  simp [ownFirst, h]

open Classical in
/-- **The inferred signal solves `β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`** (Krishna, p. 92):
if `y` is a signal at which bidder `l` would have planned to leave at the observed price, given the
signals inferred from earlier exits, and `u` is strictly increasing in the own signal, then `y` is
the inferred signal. In particular such a signal is unique. -/
theorem inferredSignal_eq (hu : M.StrictOwn) (s : ClockState (Fin (k + 2))) (l : Fin (k + 2))
    {p y : ℝ} (hp : s.exit l = some p) (hy : y ∈ closedSupport M.ω)
    (hE : ∀ m, Earlier s m l → M.inferredSignal s m ∈ closedSupport M.ω)
    (h : M.val l (fun m => if Earlier s m l then M.inferredSignal s m else y) = p) :
    M.inferredSignal s l = y := by
  have hmem : ∀ z ∈ closedSupport M.ω, (fun m => if Earlier s m l then M.inferredSignal s m else z)
      ∈ cube (k + 2) M.ω := fun z hz => mem_cube.2 fun m => by
    by_cases hm : Earlier s m l
    · simpa only [hm, ↓reduceIte] using hE m hm
    · simpa only [hm, ↓reduceIte] using hz
  rw [inferredSignal]
  simp only [dite_eq_ite]
  refine IsGreatest.csSup_eq ⟨⟨hy, fun p' hp' => ?_⟩, fun z ⟨hz, hzp⟩ => ?_⟩
  · rw [hp] at hp'
    rw [h, Option.some.inj hp']
  · by_contra hlt
    have hlt := not_le.1 hlt
    have h1 := hzp p hp
    rw [← h] at h1
    refine absurd h1 (not_le.2 ?_)
    have m1 := (ownFirst_mem_cube l).2 (hmem y hy)
    have m2 := (ownFirst_mem_cube l).2 (hmem z hz)
    have hself : ¬ Earlier s l l := not_earlier_self s l
    have e : ∀ z, ownFirst l (fun m => if Earlier s m l then M.inferredSignal s m else z) =
        Fin.cons z (l.removeNth fun m => if Earlier s m l then M.inferredSignal s m else z) :=
      fun z => by unfold ownFirst; simp only [hself, ↓reduceIte]
    unfold val
    rw [e] at m1 m2 ⊢
    rw [e]
    have m3 := cons_mem_cube.2 ⟨hz, (cons_mem_cube.1 m1).2⟩
    refine (hu y z _ hlt m1 m3).trans_le (M.u_mono m3 m2 (Fin.cons_le_cons.2 ⟨le_rfl, fun j => ?_⟩))
    simp only [Fin.removeNth]
    split_ifs
    exacts [le_rfl, hlt.le]

/-! ### Histories on the equilibrium path -/

open Classical in
/-- The profile in which the bidders in `D` have the signal `θ` and the signals of the others are
cut off at `θ`. -/
noncomputable def cutProfile (D : Finset (Fin (k + 2))) (x : Fin (k + 2) → ℝ) (θ : ℝ) :
    Fin (k + 2) → ℝ := fun m => if m ∈ D then θ else min (x m) θ

variable (D : Finset (Fin (k + 2))) in
/-- **Histories that arise if all bidders outside `D` follow (6.4)-(6.5)** at the signals `x` and
nobody in `D` has dropped out: those who have left did so in the order of their signals, at the
prices `u(x_l, ..., x_l, x_m, ...)`. -/
structure OnPath (x : Fin (k + 2) → ℝ) (s : ClockState (Fin (k + 2))) : Prop where
  free : ∀ m ∈ D, s.exit m = none
  exited : ∀ m p, s.exit m = some p → p = M.val m (cutProfile D x (x m))
  order : ∀ m l, s.exit m ≠ none → s.exit l = none → l ∉ D → x m < x l
  price : ∀ l, s.exit l = none → l ∉ D → s.price ≤ M.val l (cutProfile D x (x l))
  last : ∀ m, s.exit m ≠ none →
    ∃ l, s.exit l = some s.price ∧ ∀ j, s.exit j ≠ none → x j ≤ x l

variable {M} {D : Finset (Fin (k + 2))} {x : Fin (k + 2) → ℝ} {s : ClockState (Fin (k + 2))}

theorem cutProfile_mem (hx : x ∈ cube (k + 2) M.ω) {θ : ℝ} (hθ : θ ∈ closedSupport M.ω) :
    cutProfile D x θ ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
  unfold cutProfile
  split_ifs
  exacts [hθ, min_mem_closedSupport (mem_cube.1 hx m) hθ]

theorem cutProfile_self (l : Fin (k + 2)) {θ : ℝ} (h : θ ≤ x l) : cutProfile D x θ l = θ := by
  unfold cutProfile
  split_ifs
  exacts [rfl, min_eq_right h]

/-- The exit prices increase with the signals. -/
theorem val_cutProfile_lt (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {m l : Fin (k + 2)} (h : x m < x l) :
    M.val m (cutProfile D x (x m)) < M.val l (cutProfile D x (x l)) := by
  classical
  rw [M.val_eq_of_eq (l := m) (m := l)
    (by rw [cutProfile_self m le_rfl, cutProfile_self l h.le])]
  have hxl := mem_cube.1 hx l
  set w : Fin (k + 2) → ℝ := fun j => if j ∈ D then x l else x j
  have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun j => by
    simp only [w]; split_ifs
    exacts [hxl, mem_cube.1 hx j]
  have e : ∀ θ ≤ x l, cutProfile D x θ = fun j => min (w j) θ := fun θ hθ => by
    funext j
    simp only [cutProfile, w]
    split_ifs
    exacts [(min_eq_right hθ).symm, rfl]
  rw [e _ h.le, e _ le_rfl]
  exact hu.val_lt hw l (mem_cube.1 hx m) hxl h (by simp only [w]; split_ifs <;> exact le_rfl)

theorem val_cutProfile_eq {m l : Fin (k + 2)} (h : x m = x l) :
    M.val m (cutProfile D x (x m)) = M.val l (cutProfile D x (x l)) := by
  rw [← h]
  exact M.val_eq_of_eq (by rw [cutProfile_self m le_rfl, cutProfile_self l h.le])

/-- Later exits belong to higher signals. -/
theorem OnPath.earlier_iff (hs : M.OnPath D x s) (hu : M.StrictTogether)
    (hx : x ∈ cube (k + 2) M.ω) {m l : Fin (k + 2)} (hl : s.exit l ≠ none) :
    Earlier s m l ↔ s.exit m ≠ none ∧ x m < x l := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hl
  constructor
  · rintro ⟨q, p', h1, h2, h3⟩
    refine ⟨by rw [h1]; exact Option.some_ne_none q, ?_⟩
    rw [hs.exited m q h1, hs.exited l p' h2] at h3
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · exact h3.ne' (val_cutProfile_eq h)
    · exact lt_asymm h3 (val_cutProfile_lt hu hx h)
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
    refine ⟨q, p, hq, hp, ?_⟩
    rw [hs.exited m q hq, hs.exited l p hp]
    exact val_cutProfile_lt hu hx h2

/-- **The strategies are revealing** (Krishna, p. 92): on the path the inferred signals are the true
ones. -/
theorem OnPath.inferredSignal_eq (hs : M.OnPath D x s) (hu : M.StrictTogether)
    (hx : x ∈ cube (k + 2) M.ω) (l : Fin (k + 2)) (hl : s.exit l ≠ none) :
    M.inferredSignal s l = x l := by
  classical
  induction h : exitRank s l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have hxl := mem_cube.1 hx l
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hl
    have hfun : ∀ y, (fun m => if _h : Earlier s m l then M.inferredSignal s m else y) =
        fun m => if s.exit m ≠ none ∧ x m < x l then x m else y := by
      intro y
      funext m
      by_cases hm : Earlier s m l
      · have hm' := (hs.earlier_iff hu hx hl).1 hm
        simp only [hm, hm', ↓reduceDIte, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact ih _ (h ▸ exitRank_lt hm) m hm'.1 rfl
      · have hm' : ¬ (s.exit m ≠ none ∧ x m < x l) := fun h' => hm ((hs.earlier_iff hu hx hl).2 h')
        simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
    -- those who have not left before `l` have at least his signal
    have hge : ∀ m, m ∉ D → ¬ (s.exit m ≠ none ∧ x m < x l) → x l ≤ x m := fun m hmD hm => by
      by_contra hlt
      by_cases hm0 : s.exit m = none
      · exact hlt (hs.order l m hl hm0 hmD).le
      · exact hm ⟨hm0, not_le.1 hlt⟩
    have hD : ∀ m, s.exit m ≠ none → m ∉ D := fun m hm hmD => hm (hs.free m hmD)
    have hcut : (fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l) =
        cutProfile D x (x l) := by
      funext m
      unfold cutProfile
      by_cases hm : s.exit m ≠ none ∧ x m < x l
      · simp only [hm, hD m hm.1, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        exact (min_eq_left hm.2.le).symm
      · by_cases hmD : m ∈ D
        · simp only [hm, hmD, ↓reduceIte]
        · simp only [hm, hmD, ↓reduceIte]
          exact (min_eq_right (hge m hmD hm)).symm
    have hval : M.val l (fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l) = p := by
      rw [hcut, ← hs.exited l p hp]
    rw [inferredSignal]
    simp only [hfun]
    refine IsGreatest.csSup_eq ⟨⟨hxl, fun p' hp' => ?_⟩, fun z ⟨hz, hzp⟩ => ?_⟩
    · rw [hp] at hp'
      rw [hval, Option.some.inj hp']
    · by_contra hlt
      have hlt := not_le.1 hlt
      refine absurd (hzp p hp) (not_le.2 ?_)
      rw [← hval]
      set w : Fin (k + 2) → ℝ := fun m => if s.exit m ≠ none ∧ x m < x l then x m else z
      have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
        simp only [w]; split_ifs
        exacts [mem_cube.1 hx m, hz]
      have hwl : w l = z := by simp [w]
      have := hu.val_lt hw l hxl hz hlt hwl.ge
      have e1 : (fun m => min (w m) (x l)) =
          fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l := by
        funext m
        simp only [w]
        split_ifs with hm
        exacts [min_eq_left hm.2.le, min_eq_right hlt.le]
      have e2 : (fun m => min (w m) z) = w := by
        funext m
        simp only [w]
        split_ifs with hm
        exacts [min_eq_left (hm.2.le.trans hlt.le), min_self z]
      rwa [e1, e2] at this

/-- The plan of an active bidder `l` with signal `y` on the path, compared with the exit price at
the lowest signal `θ` among the active bidders. -/
theorem OnPath.bid (hs : M.OnPath D x s) (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {θ y : ℝ} (hθc : θ ∈ closedSupport M.ω) (hy : y ∈ closedSupport M.ω)
    (hθ1 : ∀ m, s.exit m ≠ none → x m < θ) (hθ2 : ∀ m, s.exit m = none → m ∉ D → θ ≤ x m)
    {l : Fin (k + 2)} (hl : s.exit l = none) :
    (y = θ → M.englishBid l y s = M.val l (cutProfile D x θ)) ∧
      (θ < y → M.val l (cutProfile D x θ) < M.englishBid l y s) := by
  classical
  have hb : M.englishBid l y s = M.val l fun m => if s.exit m = none then y else x m := by
    refine congrArg (M.val l) (funext fun m => ?_)
    by_cases hm : s.exit m = none
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact hs.inferredSignal_eq hu hx m hm
  have hD : ∀ m, s.exit m ≠ none → m ∉ D := fun m hm hmD => hm (hs.free m hmD)
  have hcut : (fun m => if s.exit m = none then θ else x m) = cutProfile D x θ := by
    funext m
    unfold cutProfile
    by_cases hm : s.exit m = none
    · by_cases hmD : m ∈ D
      · simp only [hm, hmD, ↓reduceIte]
      · simp only [hm, hmD, ↓reduceIte]
        exact (min_eq_right (hθ2 m hm hmD)).symm
    · simp only [hm, hD m hm, ↓reduceIte]
      exact (min_eq_left (hθ1 m hm).le).symm
  rw [hb, ← hcut]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  set w : Fin (k + 2) → ℝ := fun m => if s.exit m = none then y else x m
  have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
    simp only [w]; split_ifs
    exacts [hy, mem_cube.1 hx m]
  have := hu.val_lt hw l hθc hy h (by simp only [w, hl, ↓reduceIte, le_refl])
  have e1 : (fun m => min (w m) θ) = fun m => if s.exit m = none then θ else x m := by
    funext m
    simp only [w]
    split_ifs with hm
    exacts [min_eq_right h.le, min_eq_left (hθ1 m hm).le]
  have e2 : (fun m => min (w m) y) = w := by
    funext m
    simp only [w]
    split_ifs with hm
    exacts [min_self y, min_eq_left ((hθ1 m hm).trans h).le]
  rwa [e1, e2] at this

/-- **One round on the path**: if `θ` is the lowest signal among the active bidders outside `D`,
then the lowest price at which one of them plans to leave is `q = u(θ, ..., θ, x_{k+1}, ..., x_N)`,
those with the signal `θ` plan to leave at `q` and the others later. If nobody in `D` leaves, the
history stays on the path. -/
theorem OnPath.step (hs : M.OnPath D x s) (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, m ∉ D → σ m = M.englishBid m (x m)) {T : Finset (Fin (k + 2))}
    (hT : ∀ m, m ∈ T ↔ s.exit m = none ∧ m ∉ D) (hne : T.Nonempty) :
    ∃ l₀ ∈ T, (∀ l ∈ T, x l₀ ≤ x l) ∧ (∀ m, s.exit m ≠ none → x m < x l₀) ∧
      lowestExit σ s T = M.val l₀ (cutProfile D x (x l₀)) ∧
      (∀ l ∈ T, planned σ s l = lowestExit σ s T ↔ x l = x l₀) ∧
      M.OnPath D x (exitAt σ s T (lowestExit σ s T)) := by
  classical
  obtain ⟨l₀, hl₀, hmin⟩ := T.exists_min_image x hne
  have h0 := (hT l₀).1 hl₀
  have hθ1 : ∀ m, s.exit m ≠ none → x m < x l₀ := fun m hm => hs.order m l₀ hm h0.1 h0.2
  have hθ2 : ∀ m, s.exit m = none → m ∉ D → x l₀ ≤ x m := fun m hm hmD =>
    hmin m ((hT m).2 ⟨hm, hmD⟩)
  have hxc := mem_cube.1 hx
  have hbid : ∀ l ∈ T, (x l = x l₀ → planned σ s l = M.val l₀ (cutProfile D x (x l₀))) ∧
      (x l₀ < x l → M.val l₀ (cutProfile D x (x l₀)) < planned σ s l) := by
    intro l hl
    have hl' := (hT l).1 hl
    obtain ⟨b1, b2⟩ := hs.bid hu hx (hxc l₀) (hxc l) hθ1 hθ2 hl'.1
    have hsym : M.val l (cutProfile D x (x l₀)) = M.val l₀ (cutProfile D x (x l₀)) :=
      M.val_eq_of_eq (by rw [cutProfile_self l (hmin l hl), cutProfile_self l₀ le_rfl])
    rw [hsym] at b1 b2
    unfold planned
    rw [hσ l hl'.2]
    refine ⟨fun h => ?_, fun h => (b2 h).trans_le (le_max_right _ _)⟩
    rw [b1 h]
    exact max_eq_right (hs.price l₀ h0.1 h0.2)
  have hlow : lowestExit σ s T = M.val l₀ (cutProfile D x (x l₀)) := by
    refine lowestExit_eq hl₀ ((hbid l₀ hl₀).1 rfl) fun j hj => ?_
    rcases (hmin j hj).eq_or_lt with h | h
    · exact ((hbid j hj).1 h.symm).ge
    · exact ((hbid j hj).2 h).le
  have hiff : ∀ l ∈ T, planned σ s l = lowestExit σ s T ↔ x l = x l₀ := fun l hl => by
    rw [hlow]
    refine ⟨fun h => ?_, (hbid l hl).1⟩
    by_contra hne'
    exact ((hbid l hl).2 (lt_of_le_of_ne (hmin l hl) (Ne.symm hne'))).ne' h
  refine ⟨l₀, hl₀, hmin, hθ1, hlow, hiff, ?_⟩
  set q := lowestExit σ s T
  have hex : ∀ m, (exitAt σ s T q).exit m = if m ∈ T ∧ planned σ s m = q then some q
      else s.exit m := fun m => by
    by_cases h : m ∈ T ∧ planned σ s m = q
    · simp only [exitAt, h, and_self, ↓reduceIte]
    · simp only [exitAt, h, ↓reduceIte]
  have hnone : ∀ m, (exitAt σ s T q).exit m = none ↔
      s.exit m = none ∧ ¬ (m ∈ T ∧ planned σ s m = q) := fun m => by
    rw [hex]; split_ifs with h
    · simp [h]
    · simp [h]
  have hsome : ∀ m, (exitAt σ s T q).exit m ≠ none → x m ≤ x l₀ := fun m hm => by
    by_cases h : s.exit m = none
    · by_cases h' : m ∈ T ∧ planned σ s m = q
      · exact ((hiff m h'.1).1 h'.2).le
      · exact absurd ((hnone m).2 ⟨h, h'⟩) hm
    · exact (hθ1 m h).le
  have hstay : ∀ l, (exitAt σ s T q).exit l = none → l ∉ D → x l₀ < x l := fun l hl hlD => by
    obtain ⟨h1, h2⟩ := (hnone l).1 hl
    have hlT := (hT l).2 ⟨h1, hlD⟩
    exact lt_of_le_of_ne (hmin l hlT) fun h => h2 ⟨hlT, (hiff l hlT).2 h.symm⟩
  refine ⟨fun m hm => ?_, fun m p hp => ?_, fun m l hm hl hlD => ?_, fun l hl hlD => ?_,
    fun m hm => ⟨l₀, ?_, hsome⟩⟩
  · exact (hnone m).2 ⟨hs.free m hm, fun h => ((hT m).1 h.1).2 hm⟩
  · rw [hex] at hp
    split_ifs at hp with h
    · rw [← Option.some.inj hp, hlow]
      exact (val_cutProfile_eq ((hiff m h.1).1 h.2)).symm
    · exact hs.exited m p hp
  · exact (hsome m hm).trans_lt (hstay l hl hlD)
  · change q ≤ _
    rw [hlow]
    exact (val_cutProfile_lt hu hx (hstay l hl hlD)).le
  · rw [hex]
    have : l₀ ∈ T ∧ planned σ s l₀ = q := ⟨hl₀, (hiff l₀ hl₀).2 rfl⟩
    simp only [this, and_self, ↓reduceIte]
    rfl

/-- The auction starts on the path. -/
theorem onPath_start (D : Finset (Fin (k + 2))) (hx : x ∈ cube (k + 2) M.ω) :
    M.OnPath D x (englishStart (Fin (k + 2))) :=
  ⟨fun _ _ => rfl, fun m p h => absurd h (by simp [englishStart]),
    fun m l h => absurd rfl h, fun l _ _ => M.u_nonneg
      ((ownFirst_mem_cube l).2 (cutProfile_mem hx (mem_cube.1 hx l))),
    fun m h => absurd rfl h⟩

end SymmetricModel

end Krishna.InterdependentValues
