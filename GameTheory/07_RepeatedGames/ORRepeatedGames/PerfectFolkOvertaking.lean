/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.PerfectFolkLimitOfMeans

/-!
# Punishing the punisher: a perfect folk theorem for the overtaking criterion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.7 "Punishing the Punisher: A
Perfect Folk Theorem for the Overtaking Criterion" (pp. 149-150). Book period `t = 1, 2, …` is
Lean index `t = 0, 1, …`.

## The machine (pp. 149-150)
* States `OTState ι = Option (ι × ℕ)`: `none` is `Norm`, `some (j, n)` is `P(j, n + 1)` (player
  `j` is to be punished for `n + 1` more periods); exactly the book's state set.
* Output `otOut` (`a*ᵢ` in `Norm`; in `P(j, t)` the profile `punProf u j` = `(p₋ⱼ, bⱼ(p₋ⱼ))`,
  book form `otOut_some`); transitions `otTrans` (common to all players), with the book's clauses
  `otTrans_norm_dev`, `otTrans_norm_stay`, `otTrans_punish_conform`, `otTrans_punish_two`,
  `otTrans_punish_one`, `otTrans_punish_update` (the corrected reading: deviations from `p₋ⱼ`
  are counted among the punishers `ℓ ≠ j` only); `otMachine`, `otProfile`, `otState`.
* `claim_8_7_b`: the numbers are well defined: the least `tⱼ` with `M + tⱼvⱼ < (tⱼ + 1)uⱼ(a*)`
  exists and is `≥ 1`, and a number `T(j, t) ≥ 1` with the property required on p. 150 exists
  (uniformly in the deviating punisher `j*`).

## Proof of Proposition 149.1 (left to the reader in the book)
There is no one-deviation principle for the overtaking criterion, so arbitrary deviations (in
finitely or infinitely many periods) are handled by a potential. For player `i`, `otPot` assigns
to each state the total shortfall, relative to `uᵢ(a*)` in every period, of `i`'s payoffs on the
path the machines prescribe from that state (`0` in `Norm`, `t (uᵢ(a*) − uᵢ(p₋ⱼ, bⱼ))` in
`P(j, t)`). Along the prescribed path the payoff equals `uᵢ(a*)` minus the decrease of the
potential (`ot_step_eq`); along any path on which only `i` deviates it is at most that
(`ot_step_le`): this is exactly where `tⱼ`, `T(j, t)` and `p₋ᵢ` enter. Hence the partial sums of
`i`'s gains are at most the difference of the potentials (`ot_sum_le`), which is `0` whenever both
paths are in `Norm`. The prescribed path is in `Norm` after the current punishment
(`ot_conform_norm`), and the deviation path returns to `Norm` after every punishment
(`ot_reach_norm`: a punishment of `i` cannot be prolonged by `i`, a punishment of `j ≠ i` either
runs out or becomes a punishment of `i`). So the partial sums are `≤ 0` infinitely often
(`claim_8_7_c`), and the deviation does not overtake (`otProfile_isSPE`).

* `proposition_149_1_machine` (the machine profile with any `tⱼ`, `T(j, t)` as on p. 150 is an
  SPE generating `a*` in every period), `proposition_149_1`.
* Claim 8.7 (a) (only constant paths, "for simplicity") is verbal; `claim_8_7_c` proves the
  precise content of the verbal claim 8.7 (c): after any history, any unilateral deviation's
  cumulative gain is `≤ 0` at infinitely many periods, namely whenever both paths are in `Norm`.

Departures (corrections file): the transitions from `P(j, t)` count deviations among the
punishers `ℓ ≠ j` only; `T(j, t)` is chosen uniformly in the deviating punisher `j*` and the
property of p. 150 is written out as an explicit inequality; `M` may be any upper bound on the
payoffs (the book's `M = maxᵢ,ₐ uᵢ(a)` is one).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Lone deviants -/

theorem aloneDeviant_spec {j : ι} {b a : Profile A} (h : aloneDeviant b a = some j) :
    a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := by
  unfold aloneDeviant at h
  split_ifs at h with hex
  rw [← Option.some_injective _ h]
  exact Classical.choose_spec hex

/-- If two players deviated from `b` in `a`, nobody deviated alone. -/
theorem aloneDeviant_eq_none_of_two {k l : ι} {b a : Profile A} (hkl : k ≠ l) (hk : a k ≠ b k)
    (hl : a l ≠ b l) : aloneDeviant b a = none := by
  cases hd : aloneDeviant b a with
  | none => rfl
  | some j =>
    obtain ⟨-, h⟩ := aloneDeviant_spec hd
    by_cases hkj : k = j
    · subst hkj
      exact absurd (h l (Ne.symm hkl)) hl
    · exact absurd (h k hkj) hk

theorem aloneDeviant_eq_none_of_not {b a : Profile A}
    (h : ¬ ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k) : aloneDeviant b a = (none : Option ι) := by
  unfold aloneDeviant
  simp [h]

/-! ## The machine of Proposition 149.1 -/

/-- The states of the machine of Proposition 149.1: `none` is `Norm` and `some (j, n)` is
`P(j, n + 1)` (player `j` deserves to be punished for `n + 1` more periods). -/
abbrev OTState (ι : Type*) := Option (ι × ℕ)

/-- The profile played in `P(j, t)`: the punishment `p₋ⱼ` by the players `i ≠ j`, and `j`'s best
response `bⱼ(p₋ⱼ)`. -/
noncomputable def punProf [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : Profile A :=
  Function.update (punish u j) j (bestResp u j (punish u j))

/-- In `P(j, t)` the punished player `j` gets exactly his minmax payoff `vⱼ`. -/
theorem u_punProf_self [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : u j (punProf u j) = minimaxValue u j := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  unfold punProf
  rw [u_update_bestResp u j (punish u j),
    bestReplyValue_eq_of_isMinmaxProfile hM (isMinmaxProfile_punish u j)]

/-- The transition function of Proposition 149.1 (common to all players; `tN j` is the book's
`tⱼ`, `T j t` its `T(j, t)`). From `Norm`, if `j` alone deviated from `a*` move to `P(j, tⱼ)`,
otherwise stay. From `P(j, t)`: if exactly one punisher `k ≠ j` failed to play `(p₋ⱼ)ₖ` move to
`P(k, T(j, t))`; otherwise (all punishers punish, or at least two do not) move to `P(j, t − 1)`,
or to `Norm` if `t = 1`. The punished player's own action is irrelevant: it is copied into the
reference profile. -/
noncomputable def otTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) :
    OTState ι → Profile A → OTState ι
  | none, b => (aloneDeviant a b).elim none fun j => some (j, tN j - 1)
  | some (j, n), b =>
    (aloneDeviant (Function.update (punish u j) j (b j)) b).elim
      (if n = 0 then none else some (j, n - 1)) fun k => some (k, T j (n + 1) - 1)

/-- The output function of player `i` in Proposition 149.1: `a*ᵢ` in `Norm`, and in `P(j, t)`
the `i`th component of `punProf u j` (book form: `otOut_some`). -/
noncomputable def otOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i : ι) : OTState ι → A i
  | none => a i
  | some (j, _) => punProf u j i

/-- **The machine of Proposition 149.1** (O&R, pp. 149-150) for player `i`. -/
noncomputable def otMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (i : ι) : RMachine A i (OTState ι) where
  init := none
  out := otOut u a i
  trans := otTrans u a tN T

/-- The strategy profile executed by the machines of Proposition 149.1. -/
noncomputable def otProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) : RProfile A :=
  execProfile (otMachine u a tN T)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def otState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (h : RHist A) : OTState ι :=
  h.foldl (otTrans u a tN T) none

/-- The output in `P(j, t)` as printed: `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
theorem otOut_some [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i j : ι) (n : ℕ) :
    otOut u a i (some (j, n)) = if i = j then bestResp u i (punish u i) else punish u j i := by
  by_cases hij : i = j
  · subst hij
    simp [otOut, punProf]
  · simp [otOut, punProf, hij]

theorem otMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    (h : RHist A) : (otMachine u a tN T i).state h = otState u a tN T h := rfl

theorem otProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    (h : RHist A) : otProfile u a tN T i h = otOut u a i (otState u a tN T h) := rfl

/-- Each machine executes its component of the profile. -/
theorem otMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι) :
    (otMachine u a tN T i).Executes (otProfile u a tN T i) := fun _ => rfl

theorem otState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (h : RHist A) (b : Profile A) :
    otState u a tN T (h ++ [b]) = otTrans u a tN T (otState u a tN T h) b := by
  simp [otState, List.foldl_append]

/-! ## The transitions as printed (with the corrected reading) -/

/-- From `Norm`: if `j` is the only deviant from `a*`, move to `P(j, tⱼ)`. -/
theorem otTrans_norm_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {b : Profile A}
    {j : ι} (hj : b j ≠ a j) (hk : ∀ k, k ≠ j → b k = a k) :
    otTrans u a tN T none b = some (j, tN j - 1) := by
  simp [otTrans, aloneDeviant_eq_some hj hk]

/-- From `Norm`: unless a single player deviated from `a*`, stay in `Norm`. -/
theorem otTrans_norm_stay [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} (h : ¬ ∃ j, b j ≠ a j ∧ ∀ k, k ≠ j → b k = a k) :
    otTrans u a tN T none b = none := by
  simp [otTrans, aloneDeviant_eq_none_of_not h]

/-- From `P(j, n + 1)`: if all punishers punish (`a₋ⱼ = p₋ⱼ`), move to `P(j, n)` (`Norm` if
`n = 0`). -/
theorem otTrans_punish_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j : ι} (n : ℕ) (hb : ∀ k, k ≠ j → b k = punish u j k) :
    otTrans u a tN T (some (j, n)) b = if n = 0 then none else some (j, n - 1) := by
  have hR : Function.update (punish u j) j (b j) = b := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · rw [Function.update_of_ne hk, hb k hk]
  simp only [otTrans, hR, aloneDeviant_self, Option.elim]

/-- From `P(j, n + 1)`: if at least two punishers `k, l ≠ j` fail to punish, move to `P(j, n)`
(`Norm` if `n = 0`). -/
theorem otTrans_punish_two [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j k l : ι} (n : ℕ) (hk : k ≠ j) (hl : l ≠ j)
    (hkl : k ≠ l) (hbk : b k ≠ punish u j k) (hbl : b l ≠ punish u j l) :
    otTrans u a tN T (some (j, n)) b = if n = 0 then none else some (j, n - 1) := by
  have h0 : aloneDeviant (Function.update (punish u j) j (b j)) b = none :=
    aloneDeviant_eq_none_of_two hkl (by rwa [Function.update_of_ne hk])
      (by rwa [Function.update_of_ne hl])
  simp only [otTrans, h0, Option.elim]

/-- From `P(j, t)`: if `k ≠ j` is the only punisher who does not punish, move to
`P(k, T(j, t))`. -/
theorem otTrans_punish_one [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {b : Profile A} {j k : ι} (n : ℕ) (hk : k ≠ j)
    (hbk : b k ≠ punish u j k) (hl : ∀ l, l ≠ j → l ≠ k → b l = punish u j l) :
    otTrans u a tN T (some (j, n)) b = some (k, T j (n + 1) - 1) := by
  have h1 : aloneDeviant (Function.update (punish u j) j (b j)) b = some k := by
    refine aloneDeviant_eq_some (by rwa [Function.update_of_ne hk]) fun l hlk => ?_
    by_cases hlj : l = j
    · subst hlj
      simp
    · rw [Function.update_of_ne hlj, hl l hlj hlk]
  simp only [otTrans, h1, Option.elim]

theorem aloneDeviant_congr {b a b' a' : Profile A} (h : ∀ k, a k = b k ↔ a' k = b' k) :
    aloneDeviant b a = (aloneDeviant b' a' : Option ι) := by
  have hp : (fun j => a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k) =
      fun j => a' j ≠ b' j ∧ ∀ k, k ≠ j → a' k = b' k :=
    funext fun j => propext (by simp only [ne_eq, h])
  unfold aloneDeviant
  exact congrArg (fun P : ι → Prop => @dite _ (∃ j, P j) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) fun _ => none) hp

/-- In `P(j, t)` the transition does not depend on the punished player's own action (the
corrected reading of p. 150: deviations from `p₋ⱼ` are counted among the punishers only). -/
theorem otTrans_punish_update [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) (j : ι) (n : ℕ) (b : Profile A) (c : A j) :
    otTrans u a tN T (some (j, n)) (Function.update b j c) = otTrans u a tN T (some (j, n)) b := by
  have hd : aloneDeviant (Function.update (punish u j) j (Function.update b j c j))
      (Function.update b j c) = aloneDeviant (Function.update (punish u j) j (b j)) b := by
    refine aloneDeviant_congr fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  simp only [otTrans, hd]

/-! ## Runs of the machines -/

/-- The transition when every player follows the machines: the punishment counter is
decremented (`Norm` stays `Norm`). -/
def otDec : OTState ι → OTState ι
  | none => none
  | some (j, n) => if n = 0 then none else some (j, n - 1)

/-- If every player follows the machines, the next state is `otDec` of the current one. -/
theorem otTrans_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {q : OTState ι}
    {x : Profile A} (hx : ∀ k, x k = otOut u a k q) : otTrans u a tN T q x = otDec q := by
  rcases q with _ | ⟨j, n⟩
  · have hxa : x = a := funext hx
    subst hxa
    simp [otTrans, otDec, aloneDeviant_self]
  · exact otTrans_punish_conform u a tN T n fun k hk => by
      rw [hx k]
      exact Function.update_of_ne hk _ _

/-- In a punishment `P(i, t)` of `i`, if the punishers punish, `i` cannot change the next state. -/
theorem otTrans_self_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ)
    (T : ι → ℕ → ℕ) {i : ι} {n : ℕ} {x : Profile A}
    (hx : ∀ k, k ≠ i → x k = otOut u a k (some (i, n))) :
    otTrans u a tN T (some (i, n)) x = otDec (some (i, n)) :=
  otTrans_punish_conform u a tN T n fun k hk => by
    rw [hx k hk]
    exact Function.update_of_ne hk _ _

/-- If every player other than `i` follows the machines, the next state is the decrement of the
current one or a punishment of `i`. -/
theorem otTrans_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) {i : ι}
    {q : OTState ι} {x : Profile A} (hx : ∀ k, k ≠ i → x k = otOut u a k q) :
    otTrans u a tN T q x = otDec q ∨ ∃ m, otTrans u a tN T q x = some (i, m) := by
  rcases q with _ | ⟨j, n⟩
  · cases hd : aloneDeviant a x with
    | none =>
      left
      simp [otTrans, hd, otDec]
    | some k =>
      right
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        exact hk (hx k hki)
      rw [hki] at hd
      exact ⟨tN i - 1, by simp [otTrans, hd]⟩
  · cases hd : aloneDeviant (Function.update (punish u j) j (x j)) x with
    | none =>
      left
      simp [otTrans, hd, otDec]
    | some k =>
      right
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        by_cases hkj : k = j
        · subst hkj
          simp at hk
        · apply hk
          rw [Function.update_of_ne hkj, hx k hki]
          exact Function.update_of_ne hkj _ _
      rw [hki] at hd
      exact ⟨T j (n + 1) - 1, by simp [otTrans, hd]⟩

/-- A run that decrements while it is in `P(j, ·)` reaches `Norm` after the `n + 1` periods of
`P(j, n + 1)`. -/
theorem otDec_run {σ : ℕ → OTState ι} {j : ι}
    (h : ∀ s n, σ s = some (j, n) → σ (s + 1) = otDec (σ s)) :
    ∀ n t, σ t = some (j, n) → σ (t + n + 1) = none := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Nat.add_zero, h t 0 ht, ht]
    rfl
  | succ n ih =>
    intro t ht
    have h1 : σ (t + 1) = some (j, n) := by
      rw [h t (n + 1) ht, ht]
      simp [otDec]
    have := ih (t + 1) h1
    rwa [show t + 1 + n + 1 = t + (n + 1) + 1 by omega] at this

/-- **Back to `Norm`.** If every player other than `i` follows the machines, then from any period
the machines return to `Norm`: a punishment of `i` runs out whatever `i` does, and a punishment of
`j ≠ i` runs out or turns into a punishment of `i`. -/
theorem ot_reach_norm [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {i : ι}
    {σ : ℕ → OTState ι} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = otTrans u a tN T (σ t) (x t))
    (hx : ∀ t k, k ≠ i → x t k = otOut u a k (σ t)) (t : ℕ) : ∃ k, σ (t + k) = none := by
  have hself : ∀ n t, σ t = some (i, n) → σ (t + n + 1) = none :=
    otDec_run fun s n hs => by
      rw [hσ, hs]
      exact otTrans_self_punish u a tN T fun k hk => by rw [hx s k hk, hs]
  have hstep : ∀ t, σ (t + 1) = otDec (σ t) ∨ ∃ m, σ (t + 1) = some (i, m) := fun t => by
    rw [hσ]
    exact otTrans_dev u a tN T (hx t)
  have hB : ∀ n t j, σ t = some (j, n) → ∃ k, σ (t + k) = none := by
    intro n
    induction n with
    | zero =>
      intro t j ht
      rcases hstep t with h1 | ⟨m, h1⟩
      · refine ⟨1, ?_⟩
        rw [h1, ht]
        rfl
      · exact ⟨1 + m + 1, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hself m _ h1⟩
    | succ n ih =>
      intro t j ht
      rcases hstep t with h1 | ⟨m, h1⟩
      · rw [ht] at h1
        simp only [otDec, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
        obtain ⟨k, hk⟩ := ih (t + 1) j h1
        exact ⟨1 + k, by rw [← Nat.add_assoc]; exact hk⟩
      · exact ⟨1 + m + 1, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hself m _ h1⟩
  cases ht : σ t with
  | none => exact ⟨0, ht⟩
  | some p => exact hB p.2 t p.1 ht

/-- Along the prescribed path, the machines are in `Norm` from some period on (after the current
punishment), and stay there. -/
theorem ot_conform_norm {σ : ℕ → OTState ι} (hσ : ∀ t, σ (t + 1) = otDec (σ t)) :
    ∃ K, ∀ t, K ≤ t → σ t = none := by
  have hnone : ∀ t, σ t = none → ∀ k, σ (t + k) = none := fun t ht k => by
    induction k with
    | zero => exact ht
    | succ k ih =>
      rw [← Nat.add_assoc, hσ, ih]
      rfl
  cases h0 : σ 0 with
  | none => exact ⟨0, fun t _ => by simpa using hnone 0 h0 t⟩
  | some p =>
    have hK := otDec_run (j := p.1) (fun s _ _ => hσ s) p.2 0 h0
    refine ⟨0 + p.2 + 1, fun t ht => ?_⟩
    have := hnone _ hK (t - (0 + p.2 + 1))
    rwa [Nat.add_sub_cancel' ht] at this

theorem otState_run [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (s : RProfile A)
    (h : RHist A) (t : ℕ) :
    otState u a tN T (histFrom s h (t + 1)) =
      otTrans u a tN T (otState u a tN T (histFrom s h t)) (pathFrom s h t) := by
  rw [histFrom_succ', otState_append_singleton]

/-- **The machines generate `a*` in every period** (O&R, p. 149). -/
theorem outcome_otProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) :
    outcome (otProfile u a tN T) = fun _ => a := by
  set s := otProfile u a tN T
  have hρ : ∀ t, otState u a tN T (histFrom s [] t) = none := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [otState_run, otTrans_conform u a tN T (q := otState u a tN T (histFrom s [] t))
        (x := pathFrom s [] t) (fun k => rfl), ih]
      rfl
  funext t k
  change otOut u a k (otState u a tN T (histFrom s [] t)) = a k
  rw [hρ]
  rfl

/-! ## The potential -/

/-- Player `i`'s potential: the total shortfall, relative to `uᵢ(a*)` per period, of `i`'s
payoffs on the path prescribed from a state (`0` in `Norm`; in `P(j, n + 1)` the `n + 1`
punishment periods, each `uᵢ(a*) − uᵢ(p₋ⱼ, bⱼ(p₋ⱼ))`). -/
noncomputable def otPot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (i : ι) : OTState ι → ℝ
  | none => 0
  | some (j, n) => ((n : ℝ) + 1) * (u i a - u i (punProf u j))

/-- **Along the prescribed path**, `i`'s payoff is `uᵢ(a*)` minus the decrease of the
potential. -/
theorem ot_step_eq [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (tN : ι → ℕ) (T : ι → ℕ → ℕ) (i : ι)
    {q : OTState ι} {x : Profile A} (hx : ∀ k, x k = otOut u a k q) :
    u i x - u i a = otPot u a i (otTrans u a tN T q x) - otPot u a i q := by
  rw [otTrans_conform u a tN T hx]
  rcases q with _ | ⟨j, n⟩
  · have hxa : x = a := funext hx
    subst hxa
    simp [otDec, otPot]
  · have hxp : x = punProf u j := funext hx
    subst hxp
    simp only [otDec, otPot]
    split_ifs with hn
    · subst hn
      simp
    · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
      dsimp only
      rw [hc]
      ring

/-- **The key inequality.** If every player other than `i` follows the machines, `i`'s payoff in
any period is at most `uᵢ(a*)` minus the decrease of the potential. A deviation from `a*` costs
`i` a punishment of `tᵢ` periods (`M + tᵢvᵢ < (tᵢ + 1)uᵢ(a*)`), a deviation from the punishment
of `j` costs him `T(j, t)` periods (the inequality of p. 150), and during his own punishment he
gets at most `vᵢ` whatever he does. -/
theorem ot_step_le [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ} {i : ι}
    (hM : ∀ b, u i b ≤ M) (hv : minimaxValue u i < u i a)
    (htN : M + tN i * minimaxValue u i < (tN i + 1) * u i a)
    (hT : ∀ j t, j ≠ i → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a)
    {q : OTState ι} {x : Profile A} (hx : ∀ k, k ≠ i → x k = otOut u a k q) :
    u i x - u i a ≤ otPot u a i (otTrans u a tN T q x) - otPot u a i q := by
  have hvi := u_punProf_self u i
  have hround : ∀ m : ℕ, (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := fun m => by
    have : m ≤ m - 1 + 1 := by omega
    exact_mod_cast this
  have hxM := hM x
  have hwv : 0 ≤ u i a - minimaxValue u i := sub_nonneg.2 hv.le
  rcases q with _ | ⟨j, n⟩
  · cases hd : aloneDeviant a x with
    | none =>
      have hxa : x = a := by
        funext k
        by_cases hk : k = i
        · subst hk
          by_contra hne
          rw [aloneDeviant_eq_some hne fun l hl => hx l hl] at hd
          cases hd
        · exact hx k hk
      subst hxa
      simp [otTrans, hd, otPot]
    | some k =>
      obtain ⟨hk, -⟩ := aloneDeviant_spec hd
      have hki : k = i := by
        by_contra hki
        exact hk (hx k hki)
      rw [hki] at hd
      simp only [otTrans, hd, Option.elim, otPot, hvi]
      have h2 := mul_le_mul_of_nonneg_right (hround (tN i)) hwv
      nlinarith
  · by_cases hji : j = i
    · rw [hji] at hx ⊢
      rw [otTrans_self_punish u a tN T hx]
      have hxu : x = Function.update (punish u i) i (x i) := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp
        · rw [Function.update_of_ne hk, hx k hk]
          exact Function.update_of_ne hk _ _
      have hle : u i x ≤ minimaxValue u i := by
        rw [hxu]
        exact u_update_punish_le u i (x i)
      simp only [otDec, otPot, hvi]
      split_ifs with hn
      · subst hn
        simp only [Nat.cast_zero, zero_add, one_mul]
        linarith
      · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
        dsimp only
        rw [hc, hvi]
        nlinarith
    · have hxj : x j = punProf u j j := hx j hji
      have hR : Function.update (punish u j) j (x j) = punProf u j := by
        rw [hxj]
        unfold punProf
        simp
      cases hd : aloneDeviant (Function.update (punish u j) j (x j)) x with
      | none =>
        have hxp : x = punProf u j := by
          funext k
          by_cases hk : k = i
          · subst hk
            by_contra hne
            rw [aloneDeviant_eq_some (by rwa [hR]) fun l hl => by rw [hR]; exact hx l hl] at hd
            cases hd
          · exact hx k hk
        simp only [otTrans, hd, Option.elim, otPot]
        rw [hxp]
        split_ifs with hn
        · subst hn
          simp
        · have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
            exact_mod_cast (by omega : n - 1 + 1 = n)
          dsimp only
          rw [hc]
          linarith
      | some k =>
        obtain ⟨hk, -⟩ := aloneDeviant_spec hd
        have hki : k = i := by
          by_contra hki
          apply hk
          rw [hR]
          exact hx k hki
        rw [hki] at hd
        simp only [otTrans, hd, Option.elim, otPot, hvi]
        have hTi := hT j (n + 1) hji (by omega)
        push_cast at hTi
        have h2 := mul_le_mul_of_nonneg_right (hround (T j (n + 1))) hwv
        nlinarith

/-- Telescoping: if each term is at most the increase of a potential, so is the partial sum. -/
theorem sum_le_of_pot {d Φ : ℕ → ℝ} (h : ∀ t, d t ≤ Φ (t + 1) - Φ t) (n : ℕ) :
    ∑ t ∈ Finset.range n, d t ≤ Φ n - Φ 0 := by
  rw [← Finset.sum_range_sub Φ n]
  exact Finset.sum_le_sum fun t _ => h t

/-- Telescoping, equality version. -/
theorem sum_eq_of_pot {d Φ : ℕ → ℝ} (h : ∀ t, d t = Φ (t + 1) - Φ t) (n : ℕ) :
    ∑ t ∈ Finset.range n, d t = Φ n - Φ 0 := by
  rw [← Finset.sum_range_sub Φ n]
  exact Finset.sum_congr rfl fun t _ => h t

/-! ## Proposition 149.1 -/

/-- **Claim** (O&R, §8.7, p. 150), verbal: "any attempt by a player to increase his payoff by a
unilateral deviation after any history, including one after which punishment is supposed to
occur, is offset by the other players' subsequent punishment". Precise content: with `tⱼ` and
`T(j, t)` as on p. 150 (`M` an upper bound on the payoffs, `a*` strictly enforceable), after
every history `h`, for every player `i` and every strategy `τ` of `i`, from any period `N` on
there is a period `n` at which the machines are in `Norm` both on the path of `(s₋ᵢ, τ)` and on
the path of `s`, and `i`'s total gain from deviating over the first `n` periods is `≤ 0`. -/
theorem claim_8_7_c [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) (ha : IsStrictlyEnforceableOutcome u a)
    (htN : ∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a)
    (hT : ∀ j t i, i ≠ j → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a)
    (h : RHist A) (i : ι) (τ : RStrategy A i) (N : ℕ) :
    ∃ n, N ≤ n ∧
      otState u a tN T (histFrom (Function.update (otProfile u a tN T) i τ) h n) = none ∧
      otState u a tN T (histFrom (otProfile u a tN T) h n) = none ∧
      ∑ t ∈ Finset.range n, (stream u (Function.update (otProfile u a tN T) i τ) h i t -
        stream u (otProfile u a tN T) h i t) ≤ 0 := by
  set s := otProfile u a tN T
  set s' := Function.update s i τ
  set σ : ℕ → OTState ι := fun t => otState u a tN T (histFrom s' h t)
  set ρ : ℕ → OTState ι := fun t => otState u a tN T (histFrom s h t)
  have hσ : ∀ t, σ (t + 1) = otTrans u a tN T (σ t) (pathFrom s' h t) :=
    otState_run u a tN T s' h
  have hρ : ∀ t, ρ (t + 1) = otTrans u a tN T (ρ t) (pathFrom s h t) :=
    otState_run u a tN T s h
  have hx : ∀ t k, k ≠ i → pathFrom s' h t k = otOut u a k (σ t) := fun t k hk => by
    simp only [s', pathFrom, play, Function.update_of_ne hk, s, otProfile_apply, σ]
  have hy : ∀ t k, pathFrom s h t k = otOut u a k (ρ t) := fun t k => rfl
  have hρd : ∀ t, ρ (t + 1) = otDec (ρ t) := fun t =>
    (hρ t).trans (otTrans_conform u a tN T (hy t))
  obtain ⟨K, hK⟩ := ot_conform_norm hρd
  obtain ⟨k, hk⟩ := ot_reach_norm hσ hx (max N K)
  refine ⟨max N K + k, by omega, hk, hK _ (by omega), ?_⟩
  set n := max N K + k
  have h1 : ∑ t ∈ Finset.range n, (u i (pathFrom s' h t) - u i a) ≤
      otPot u a i (σ n) - otPot u a i (σ 0) :=
    sum_le_of_pot (d := fun t => u i (pathFrom s' h t) - u i a)
      (Φ := fun t => otPot u a i (σ t)) (fun t => by
      rw [hσ]
      exact ot_step_le (hM i) (ha i) (htN i) (fun j t hj ht => hT j t i (Ne.symm hj) ht)
        (hx t)) n
  have h2 : ∑ t ∈ Finset.range n, (u i (pathFrom s h t) - u i a) =
      otPot u a i (ρ n) - otPot u a i (ρ 0) :=
    sum_eq_of_pot (d := fun t => u i (pathFrom s h t) - u i a)
      (Φ := fun t => otPot u a i (ρ t)) (fun t => by
      rw [hρ]
      exact ot_step_eq u a tN T i (hy t)) n
  have h0 : σ 0 = ρ 0 := rfl
  have hσn : otPot u a i (σ n) = 0 := by
    rw [hk]
    rfl
  have hρn : otPot u a i (ρ n) = 0 := by
    rw [hK n (by omega)]
    rfl
  have hsplit : ∑ t ∈ Finset.range n, (stream u s' h i t - stream u s h i t) =
      ∑ t ∈ Finset.range n, (u i (pathFrom s' h t) - u i a) -
        ∑ t ∈ Finset.range n, (u i (pathFrom s h t) - u i a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [stream]; ring
  rw [hsplit]
  rw [h0] at h1
  linarith

/-- **The machine profile of Proposition 149.1 is a subgame perfect equilibrium** of the
overtaking repeated game, for any `tⱼ` and `T(j, t)` with the properties of p. 150 (`M` an upper
bound on the payoffs), and it generates the path `aᵗ = a*` for all `t`. -/
theorem otProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a : Profile A} {tN : ι → ℕ} {T : ι → ℕ → ℕ} {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) (ha : IsStrictlyEnforceableOutcome u a)
    (htN : ∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a)
    (hT : ∀ j t i, i ≠ j → 1 ≤ t →
      M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a) :
    IsSPE overtakes u (otProfile u a tN T) ∧ outcome (otProfile u a tN T) = fun _ => a := by
  refine ⟨fun h i τ => not_overtakes_of_frequently (Filter.frequently_atTop.2 fun N => ?_),
    outcome_otProfile u a tN T⟩
  obtain ⟨n, hn, -, -, hs⟩ := claim_8_7_c hM ha htN hT h i τ N
  exact ⟨n, hn, hs⟩

/-- A uniform natural number: finitely many strict lower bounds by positive multiples. -/
theorem exists_nat_forall_lt [Finite ι] (c d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ i, c i < T * d i := by
  choose f hf using fun i => exists_nat_gt (c i / d i)
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N + 1, by omega, fun i => ?_⟩
  have h1 : f i ≤ N := hN ⟨i, rfl⟩
  have h2 : (f i : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le h1
  exact (div_lt_iff₀ (hd i)).1 ((hf i).trans h2)

/-- **Claim** (O&R, §8.7, p. 150). The numbers used by the machine are well defined: for a
strictly enforceable `a*` and an upper bound `M` on the payoffs (the book's `M` is the maximum),
(a) for every `j` there is a least integer `tⱼ` with `M + tⱼvⱼ < (tⱼ + 1)uⱼ(a*)`, and `tⱼ ≥ 1`;
(b) for every `j` and `t` there is `T(j, t) ≥ 1` such that, for every punisher `j* ≠ j`, `j*`'s
payoff in `P(j, t)` and the `T(j, t)` subsequent periods if he does not deviate
(`t uⱼ*(p₋ⱼ, bⱼ) + (T(j, t) − t + 1) uⱼ*(a*)`) exceeds the most he can get in the deviation
period plus `T(j, t)vⱼ*` ("since after `t` periods the players were supposed to go back to the
equilibrium outcome `a*` and `uⱼ*(a*) > vⱼ*`"). -/
theorem claim_8_7_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (ha : IsStrictlyEnforceableOutcome u a) {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) :
    (∀ j, ∃ t : ℕ, (M + t * minimaxValue u j < (t + 1) * u j a ∧
      ∀ t' : ℕ, t' < t → ¬ M + t' * minimaxValue u j < (t' + 1) * u j a) ∧ 1 ≤ t) ∧
    ∀ j (t : ℕ), ∃ Tjt : ℕ, 1 ≤ Tjt ∧ ∀ i, i ≠ j →
      M + Tjt * minimaxValue u i < t * u i (punProf u j) + ((Tjt : ℝ) - t + 1) * u i a := by
  refine ⟨fun j => ?_, fun j t => ?_⟩
  · classical
    have hex : ∃ t : ℕ, M + t * minimaxValue u j < (t + 1) * u j a := by
      obtain ⟨t, ht⟩ := exists_nat_gt ((M - u j a) / (u j a - minimaxValue u j))
      have hj : minimaxValue u j < u j a := ha j
      have := (div_lt_iff₀ (sub_pos.2 hj)).1 ht
      exact ⟨t, by nlinarith⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t' ht' => Nat.find_min hex ht'⟩, ?_⟩
    by_contra h0
    have h := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at h
    have := hM j a
    simp at h
    linarith
  · obtain ⟨Tjt, hT1, hT⟩ := exists_nat_forall_lt
      (fun i => M - u i a + t * (u i a - u i (punProf u j)))
      (fun i => u i a - minimaxValue u i) fun i => sub_pos.2 (ha i)
    exact ⟨Tjt, hT1, fun i _ => by have := hT i; nlinarith⟩

/-- **Proposition 149.1** (O&R, p. 149; machine form, the proof of pp. 149-150). For a strictly
enforceable outcome `a*` of a finite game, with `M` an upper bound on the payoffs, `tⱼ` the least
integers of p. 150 and `T(j, t) ≥ 1` as on p. 150 (both exist: `claim_8_7_b`), the strategy
profile in which every player uses the machine `otMachine` is a subgame perfect equilibrium of
the overtaking infinitely repeated game that generates the path `aᵗ = a*` for all `t`. -/
theorem proposition_149_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a : Profile A)
    (ha : IsStrictlyEnforceableOutcome u a) {M : ℝ} (hM : ∀ i b, u i b ≤ M) :
    ∃ (tN : ι → ℕ) (T : ι → ℕ → ℕ),
      (∀ j, M + tN j * minimaxValue u j < (tN j + 1) * u j a ∧
        ∀ t' : ℕ, t' < tN j → ¬ M + t' * minimaxValue u j < (t' + 1) * u j a) ∧
      (∀ j t, 1 ≤ T j t) ∧
      (∀ j t i, i ≠ j →
        M + T j t * minimaxValue u i < t * u i (punProf u j) + ((T j t : ℝ) - t + 1) * u i a) ∧
      (∀ i, (otMachine u a tN T i).Executes (otProfile u a tN T i)) ∧
      IsSPE overtakes u (otProfile u a tN T) ∧ outcome (otProfile u a tN T) = fun _ => a := by
  obtain ⟨hb1, hb2⟩ := claim_8_7_b u a ha hM
  choose tN htN _ using hb1
  choose T hT1 hT using hb2
  exact ⟨tN, T, htN, hT1, hT, otMachine_executes u a tN T,
    otProfile_isSPE hM ha (fun j => (htN j).1) fun j t i hij _ => hT j t i hij⟩

/-- **Proposition 149.1** (O&R, p. 149; perfect folk theorem for the overtaking criterion). For
any strictly enforceable outcome `a*` of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` there is a subgame
perfect equilibrium of the overtaking infinitely repeated game that generates the path `(aᵗ)`
with `aᵗ = a*` for all `t`. -/
theorem proposition_149_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a : Profile A) (ha : IsStrictlyEnforceableOutcome u a) :
    ∃ s : RProfile A, IsSPE overtakes u s ∧ outcome s = fun _ => a := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨tN, T, -, -, -, -, h⟩ :=
    proposition_149_1_machine u a ha (M := M) fun i b => (abs_le.1 (hM i b)).2
  exact ⟨_, h⟩

end OR.RepeatedGames
