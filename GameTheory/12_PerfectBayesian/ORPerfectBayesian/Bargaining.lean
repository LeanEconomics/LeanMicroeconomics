/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.NoReversal

/-!
# Exercise 237.1: two-period bargaining with one-sided information

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 237, Exercise 237.1.
Player 1 owns an item whose value to her is `0` or `3` (equally likely, known to her); its value
to player 2 is player 1's value plus `2`. Player 1 offers a price, player 2 accepts or rejects;
after a rejection player 1 makes a second offer, which player 2 accepts or rejects. With no
sale player 1 keeps the item (payoff its value) and player 2 gets `0`; a sale at price `p` gives
player 1 `p` and player 2 his value minus `p`. The offers form a finite set containing `2` and
`5`. Claim: there is a sequential equilibrium in pure strategies in which there is no deal when
player 1's value is `3`, and the item is sold at the price `2` in the first period when her value
is `0`.

* The game form `barForm O` (offers `O`, a finite type with prices `price : O → ℝ`; actions
  `O ⊕ Bool`, `true` = accept), the game `barGame price` (types `0` and `1` of player 1, values
  `0` and `3`), expected payoffs `tpB_*`.
* The equilibrium (`barProf price o2 o5 0 0 0`, beliefs `barμ o5`): type `0` offers `2` in both
  periods, type `3` offers `5` in both periods; player 2 accepts exactly the prices at most `2`;
  player 2 believes that player 1's value is `3` exactly when every offer so far was `5`.
  `bar_isPBE`: it is a perfect Bayesian equilibrium; `bar_isSE`: the associated assessment is a
  sequential equilibrium, along the trembles `barProf price o2 o5 εₙ εₙ³ εₙ` (type `0` trembles
  with probability `εₙ`, type `3` with `εₙ³`, player 2 with `εₙ`).
* `exercise_237_1`: the sequential equilibrium is pure, type `0` sells at `2` in the first
  period, type `3` never sells; `exercise_237_1_finset` restates it for a finite set of prices
  `P ⊆ ℝ` with `2, 5 ∈ P`.

## Departures

* The offer set is any finite type `O` with a price map (two offers may have the same price);
  `exercise_237_1_finset` is the book's "finite set of possible offers including `2` and `5`".
* No discounting (the book states none). Player 2 rejects the price `5` although he is then
  indifferent (he is sure that player 1's value is `3`); the equilibrium needs this when no
  price above `5` is available.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {O : Type*}

/-! ### The game form -/

/-- The game form of Exercise 237.1: histories `∅`, `(o)`, `(o, b)`, `(o, false, o')`,
`(o, false, o', b)` (offers `o`, `o'`, answers `b`, `true` = accept); player 1 (`0`) offers at
`∅` and `(o, false)`, player 2 (`1`) answers at `(o)` and `(o, false, o')`. -/
def barForm (O : Type*) : ExtensiveGameForm (Fin 2) (O ⊕ Bool) where
  H := {h | h = [] ∨ (∃ o, h = [Sum.inl o]) ∨ (∃ o b, h = [Sum.inl o, Sum.inr b]) ∨
    (∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o']) ∨
    ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    have hp : h ∈ (h ++ h').inits := (List.mem_inits _ _).mpr (List.prefix_append h h')
    rcases hm with hm | ⟨o, hm⟩ | ⟨o, b, hm⟩ | ⟨o, o', hm⟩ | ⟨o, o', b, hm⟩ <;>
      rw [hm] at hp <;>
      simp only [List.inits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp
    all_goals rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
  player h := match h with
    | [_] => 1
    | [_, _, _] => 1
    | _ => 0

theorem mem_bar {h : List (O ⊕ Bool)} :
    h ∈ (barForm O).H ↔ h = [] ∨ (∃ o, h = [Sum.inl o]) ∨ (∃ o b, h = [Sum.inl o, Sum.inr b]) ∨
      (∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o']) ∨
      ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b] :=
  Iff.rfl

theorem bar_finite [Finite O] : (barForm O).H.Finite := by
  refine ((Set.finite_singleton ([] : List (O ⊕ Bool))).union
    ((Set.finite_range fun o : O => [Sum.inl o]).union
      ((Set.finite_range fun p : O × Bool => [Sum.inl p.1, Sum.inr p.2]).union
        ((Set.finite_range fun p : O × O => [Sum.inl p.1, Sum.inr false, Sum.inl p.2]).union
          (Set.finite_range fun p : O × O × Bool =>
            [Sum.inl p.1, Sum.inr false, Sum.inl p.2.1, Sum.inr p.2.2]))))).subset ?_
  rintro h (rfl | ⟨o, rfl⟩ | ⟨o, b, rfl⟩ | ⟨o, o', rfl⟩ | ⟨o, o', b, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨o, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(o, b), rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(o, o'), rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(o, o', b), rfl⟩)))

theorem bp0 : (barForm O).player [] = 0 := rfl

theorem bp1 (x : O ⊕ Bool) : (barForm O).player [x] = 1 := rfl

theorem bp2 (x y : O ⊕ Bool) : (barForm O).player [x, y] = 0 := rfl

theorem bp3 (x y z : O ⊕ Bool) : (barForm O).player [x, y, z] = 1 := rfl

theorem bnt0 (o : O) : (barForm O).IsNonterminal [] :=
  ⟨Or.inl rfl, Sum.inl o, Or.inr (Or.inl ⟨o, rfl⟩)⟩

theorem bnt1 (o : O) : (barForm O).IsNonterminal [Sum.inl o] :=
  ⟨Or.inr (Or.inl ⟨o, rfl⟩), Sum.inr true, Or.inr (Or.inr (Or.inl ⟨o, true, rfl⟩))⟩

theorem bnt2 (o o' : O) : (barForm O).IsNonterminal [Sum.inl o, Sum.inr false] :=
  ⟨Or.inr (Or.inr (Or.inl ⟨o, false, rfl⟩)), Sum.inl o',
    Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩)))⟩

theorem bnt3 (o o' : O) : (barForm O).IsNonterminal [Sum.inl o, Sum.inr false, Sum.inl o'] :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩))), Sum.inr true,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', true, rfl⟩)))⟩

theorem bterm2 (o : O) : (barForm O).IsFiniteTerminal [Sum.inl o, Sum.inr true] :=
  ⟨Or.inr (Or.inr (Or.inl ⟨o, true, rfl⟩)), fun a ha => by simp [mem_bar] at ha⟩

theorem bterm4 (o o' : O) (b : Bool) :
    (barForm O).IsFiniteTerminal [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b] :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', b, rfl⟩))), fun a ha => by simp [mem_bar] at ha⟩

theorem bnot0 (b : Bool) : [Sum.inr b] ∉ (barForm O).H := by simp [mem_bar]

theorem bnot1 (o o' : O) : [Sum.inl o, Sum.inl o'] ∉ (barForm O).H := by simp [mem_bar]

theorem bnot2 (o : O) (b : Bool) : [Sum.inl o, Sum.inr false, Sum.inr b] ∉ (barForm O).H := by
  simp [mem_bar]

theorem bnot3 (o o' o'' : O) :
    [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inl o''] ∉ (barForm O).H := by
  simp [mem_bar]

/-- The nonterminal histories. -/
theorem nonterminal_bar [Nonempty O] {h : List (O ⊕ Bool)} :
    (barForm O).IsNonterminal h ↔ h = [] ∨ (∃ o, h = [Sum.inl o]) ∨
      (∃ o, h = [Sum.inl o, Sum.inr false]) ∨
        ∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o'] := by
  obtain ⟨o0⟩ := ‹Nonempty O›
  constructor
  · rintro ⟨hh, a, ha⟩
    rcases hh with rfl | ⟨o, rfl⟩ | ⟨o, b, rfl⟩ | ⟨o, o', rfl⟩ | ⟨o, o', b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨o, rfl⟩)
    · cases b
      · exact Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))
      · simp [mem_bar] at ha
    · exact Or.inr (Or.inr (Or.inr ⟨o, o', rfl⟩))
    · simp [mem_bar] at ha
  · rintro (rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩)
    · exact bnt0 o0
    · exact bnt1 o
    · exact bnt2 o o0
    · exact bnt3 o o'

/-- One more move in the bargaining game. -/
theorem bar_append {h : List (O ⊕ Bool)} {a : O ⊕ Bool} (ha : h ++ [a] ∈ (barForm O).H) :
    (h = [] ∧ ∃ o, a = Sum.inl o) ∨ (∃ o b, h = [Sum.inl o] ∧ a = Sum.inr b) ∨
      (∃ o o', h = [Sum.inl o, Sum.inr false] ∧ a = Sum.inl o') ∨
      ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o'] ∧ a = Sum.inr b := by
  have hd : ∀ L : List (O ⊕ Bool), h ++ [a] = L → h = L.dropLast ∧ some a = L.getLast? := by
    rintro L rfl
    simp
  rcases ha with e | ⟨o, e⟩ | ⟨o, b, e⟩ | ⟨o, o', e⟩ | ⟨o, o', b, e⟩
  · simp at e
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_singleton, List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inl ⟨h1, o, h2⟩
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inl ⟨o, b, h1, h2⟩)
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inr (Or.inl ⟨o, o', h1, h2⟩))
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inr (Or.inr ⟨o, o', b, h1, h2⟩))

/-! ### Expected values -/

variable [Fintype O] [DecidableEq O]

omit [Fintype O] [DecidableEq O] in
theorem expB3 [Finite O] (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) (o o' : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false, Sum.inl o'] g =
      s 1 [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr true) *
          g [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] +
        s 1 [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr false) *
          g [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] := by
  have := Fintype.ofFinite O
  rw [expectFrom_of_nonterminal _ _ _ (bnt3 o o'), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp3, List.cons_append, List.nil_append]
  rw [Finset.sum_eq_zero fun o'' _ => by
      rw [expectFrom_of_not_mem _ _ _ (bnot3 o o' o''), mul_zero], zero_add,
    expectFrom_of_terminal _ _ _ (bterm4 o o' true),
    expectFrom_of_terminal _ _ _ (bterm4 o o' false)]

omit [DecidableEq O] in
theorem expB2 (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ) (g : List (O ⊕ Bool) → ℝ)
    (o : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false] g =
      ∑ o', s 0 [Sum.inl o, Sum.inr false] (Sum.inl o') *
        expectFrom (barForm O).toSimultaneous bar_finite s
          [Sum.inl o, Sum.inr false, Sum.inl o'] g := by
  rw [expectFrom_of_nonterminal _ _ _ (bnt2 o o), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp2, List.cons_append, List.nil_append]
  rw [expectFrom_of_not_mem _ _ _ (bnot2 o true), expectFrom_of_not_mem _ _ _ (bnot2 o false)]
  simp only [mul_zero, add_zero]

omit [Fintype O] [DecidableEq O] in
theorem expB1 [Finite O] (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) (o : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o] g =
      s 1 [Sum.inl o] (Sum.inr true) * g [Sum.inl o, Sum.inr true] +
        s 1 [Sum.inl o] (Sum.inr false) *
          expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false] g := by
  have := Fintype.ofFinite O
  rw [expectFrom_of_nonterminal _ _ _ (bnt1 o), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp1, List.cons_append, List.nil_append]
  rw [Finset.sum_eq_zero fun o' _ => by rw [expectFrom_of_not_mem _ _ _ (bnot1 o o'), mul_zero],
    zero_add, expectFrom_of_terminal _ _ _ (bterm2 o)]

omit [DecidableEq O] in
theorem expB0 (o0 : O) (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) :
    expectFrom (barForm O).toSimultaneous bar_finite s [] g =
      ∑ o, s 0 [] (Sum.inl o) *
        expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o] g := by
  rw [expectFrom_of_nonterminal _ _ _ (bnt0 o0), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp0, List.nil_append]
  rw [expectFrom_of_not_mem _ _ _ (bnot0 true), expectFrom_of_not_mem _ _ _ (bnot0 false)]
  simp only [mul_zero, add_zero]

/-! ### The game, the equilibrium and the trembles -/

/-- The payoffs of Exercise 237.1 when player 1's value is `v`: a sale at price `p` gives
player 1 `p` and player 2 `v + 2 - p`; no sale gives player 1 `v` and player 2 `0`. -/
def barPay (price : O → ℝ) (i : Fin 2) (v : ℝ) : List (O ⊕ Bool) → ℝ
  | [Sum.inl o, Sum.inr true] => if i = 0 then price o else v + 2 - price o
  | [Sum.inl _, Sum.inr false, Sum.inl o', Sum.inr true] =>
    if i = 0 then price o' else v + 2 - price o'
  | [Sum.inl _, Sum.inr false, Sum.inl _, Sum.inr false] => if i = 0 then v else 0
  | _ => 0

/-- **Exercise 237.1** (O&R, p. 237): the bargaining game as a Bayesian extensive game with
observable actions. Player 1's types `0` and `1` (values `0` and `3`) are equally likely; player
2 has one type. -/
noncomputable def barGame (price : O → ℝ) : BEGOA (barForm O).toSimultaneous exTypes where
  prior := exPrior
  prior_pos := exPrior_pos
  prior_sum := exPrior_sum
  payoff i θ z := barPay price i (3 * ((θ 0 : ℕ) : ℝ)) z

omit [Fintype O] [DecidableEq O] in
theorem barGame_payoff (price : O → ℝ) (i : Fin 2) (θ : (j : Fin 2) → exTypes j)
    (z : List (O ⊕ Bool)) : (barGame price).payoff i θ z = barPay price i (3 * ((θ 0 : ℕ) : ℝ)) z :=
  rfl

/-- Player 2's acceptance rule: accept exactly the prices at most `2`. -/
noncomputable def accOf (p : ℝ) : ℝ := if p ≤ 2 then 1 else 0

/-- The probability that player 2 accepts the last offer of `h`. -/
noncomputable def barAcc (price : O → ℝ) : List (O ⊕ Bool) → ℝ
  | [Sum.inl o] => accOf (price o)
  | [_, _, Sum.inl o] => accOf (price o)
  | _ => 0

/-- The offer of type `t`: `o2` (price `2`) for value `0`, `o5` (price `5`) for value `3`. -/
def barOffer (o2 o5 : O) (t : ℕ) : O := if t = 0 then o2 else o5

/-- Player 1's (trembling) offers: type `t` offers `barOffer t` except with probability
`e_t`, spread uniformly over all offers (`e₀ = e0`, `e₃ = e1`). -/
noncomputable def barSellerP (o2 o5 : O) (e0 e1 : ℝ) (t : ℕ) : O ⊕ Bool → ℝ
  | Sum.inl o => (1 - (if t = 0 then e0 else e1)) * (if o = barOffer o2 o5 t then 1 else 0) +
      (if t = 0 then e0 else e1) / Fintype.card O
  | Sum.inr _ => 0

/-- Player 2's (trembling) answers: accept with probability `(1 - ε) · acc + ε / 2`. -/
noncomputable def barBuyerP (price : O → ℝ) (ε : ℝ) (h : List (O ⊕ Bool)) : O ⊕ Bool → ℝ
  | Sum.inl _ => 0
  | Sum.inr true => (1 - ε) * barAcc price h + ε / 2
  | Sum.inr false => (1 - ε) * (1 - barAcc price h) + ε / 2

/-- The profiles of Exercise 237.1: `barProf price o2 o5 0 0 0` is the equilibrium, the other
parameters give trembles. -/
noncomputable def barProf (price : O → ℝ) (o2 o5 : O) (e0 e1 ε : ℝ) :
    (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ :=
  fun j t h => if j = 0 then barSellerP o2 o5 e0 e1 t else barBuyerP price ε h

/-- `isFive o5 a`: `a` is not an offer other than `o5`. -/
def isFive (o5 : O) : O ⊕ Bool → Bool
  | Sum.inl o => decide (o = o5)
  | Sum.inr _ => true

/-- Player 2's belief that player 1's value is `3` (type `1`): `1/2` at the start, then `1` if
every offer so far was `o5` and `0` otherwise (as a function of the type `t ∈ {0, 1}`). -/
noncomputable def barBel (o5 : O) (h : List (O ⊕ Bool)) (t : ℕ) : ℝ :=
  if h = [] then 1 / 2 else if h.all (isFive o5) then (t : ℝ) else 1 - (t : ℝ)

/-- The beliefs of the equilibrium. -/
noncomputable def barμ (o5 : O) : (j : Fin 2) → List (O ⊕ Bool) → exTypes j → ℝ :=
  fun j h t => if j = 0 then barBel o5 h t else 1

variable (price : O → ℝ) (o2 o5 : O)

theorem prof_zero (e0 e1 ε : ℝ) (t : exTypes 0) (h : List (O ⊕ Bool)) :
    barProf price o2 o5 e0 e1 ε 0 t h = barSellerP o2 o5 e0 e1 t := rfl

theorem prof_one (e0 e1 ε : ℝ) (w : exTypes 1) (h : List (O ⊕ Bool)) :
    barProf price o2 o5 e0 e1 ε 1 w h = barBuyerP price ε h := rfl

omit [Fintype O] in
theorem barμ_one (h : List (O ⊕ Bool)) (w : exTypes 1) : barμ o5 1 h w = 1 := rfl

omit [Fintype O] in
theorem barμ_zero (h : List (O ⊕ Bool)) (t : exTypes 0) : barμ o5 0 h t = barBel o5 h t := rfl

omit [Fintype O] [DecidableEq O] in
theorem barAcc_one (o : O) : barAcc price [Sum.inl o] = accOf (price o) := rfl

omit [Fintype O] [DecidableEq O] in
theorem barAcc_three (o o' : O) :
    barAcc price [Sum.inl o, Sum.inr false, Sum.inl o'] = accOf (price o') := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_true (ε : ℝ) (h : List (O ⊕ Bool)) :
    barBuyerP price ε h (Sum.inr true) = (1 - ε) * barAcc price h + ε / 2 := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_false (ε : ℝ) (h : List (O ⊕ Bool)) :
    barBuyerP price ε h (Sum.inr false) = (1 - ε) * (1 - barAcc price h) + ε / 2 := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_inl (ε : ℝ) (h : List (O ⊕ Bool)) (o : O) :
    barBuyerP price ε h (Sum.inl o) = 0 := rfl

theorem seller_inr (e0 e1 : ℝ) (t : ℕ) (b : Bool) : barSellerP o2 o5 e0 e1 t (Sum.inr b) = 0 :=
  rfl

theorem seller_inl (e0 e1 : ℝ) (t : ℕ) (o : O) :
    barSellerP o2 o5 e0 e1 t (Sum.inl o) =
      (1 - (if t = 0 then e0 else e1)) * (if o = barOffer o2 o5 t then 1 else 0) +
        (if t = 0 then e0 else e1) / Fintype.card O := rfl

/-- The equilibrium offers. -/
theorem seller_inl_zero (t : ℕ) (o : O) :
    barSellerP o2 o5 0 0 t (Sum.inl o) = if o = barOffer o2 o5 t then 1 else 0 := by
  rw [seller_inl]
  split_ifs <;> simp

omit [Fintype O] [DecidableEq O] in
theorem bpay0_one (v : ℝ) (o : O) : barPay price 0 v [Sum.inl o, Sum.inr true] = price o := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay0_two (v : ℝ) (o o' : O) :
    barPay price 0 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] = price o' := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay0_none (v : ℝ) (o o' : O) :
    barPay price 0 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] = v := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_one (v : ℝ) (o : O) :
    barPay price 1 v [Sum.inl o, Sum.inr true] = v + 2 - price o := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_two (v : ℝ) (o o' : O) :
    barPay price 1 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] = v + 2 - price o' :=
  rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_none (v : ℝ) (o o' : O) :
    barPay price 1 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] = 0 := rfl

/-! ### Expected payoffs against the equilibrium -/

/-- Player 1's payoff at the start against player 2's acceptance rule. -/
theorem tpB_nil (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (t : exTypes 0) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0 s t [] =
      ∑ o, s [] (Sum.inl o) * (accOf (price o) * price o + (1 - accOf (price o)) *
        ∑ o', s [Sum.inl o, Sum.inr false] (Sum.inl o') * (accOf (price o') * price o' +
          (1 - accOf (price o')) * (3 * ((t : ℕ) : ℝ)))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, expB0 o2]
  simp only [expB1, expB2, expB3, dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, prof_one,
    buyer_true, buyer_false, barAcc_one, barAcc_three, barGame_payoff, bpay0_one, bpay0_two,
    bpay0_none, barμ_one, one_mul, sub_zero, zero_div, add_zero]

/-- Player 1's payoff in the second period against player 2's acceptance rule. -/
theorem tpB_two (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (t : exTypes 0) (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0 s t
        [Sum.inl o, Sum.inr false] =
      ∑ o', s [Sum.inl o, Sum.inr false] (Sum.inl o') * (accOf (price o') * price o' +
          (1 - accOf (price o')) * (3 * ((t : ℕ) : ℝ))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, expB2]
  simp only [expB3, dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, prof_one,
    buyer_true, buyer_false, barAcc_three, barGame_payoff, bpay0_two, bpay0_none, barμ_one,
    one_mul, sub_zero, zero_div, add_zero]

/-- Against the equilibrium offers, player 2's second-period answer never matters: type `t`'s
equilibrium price is `3t + 2`. -/
theorem barCont (h2 : price o2 = 2) (h5 : price o5 = 5) (a : exTypes 0) (f : O → ℝ) :
    ∑ o', barSellerP o2 o5 0 0 a (Sum.inl o') * (f o' * (3 * ((a : ℕ) : ℝ) + 2 - price o')) =
      0 := by
  simp only [seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases a with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5]

/-- Player 2's payoff after the first offer `o`. -/
theorem tpB_one (h2 : price o2 = 2) (h5 : price o5 = 5) (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 1 s wu
        [Sum.inl o] =
      ∑ a : exTypes 0, barBel o5 [Sum.inl o] a *
        (s [Sum.inl o] (Sum.inr true) * (3 * ((a : ℕ) : ℝ) + 2 - price o)) := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expB1, expB2]
  simp only [expB3, dev_one_one, dev_one_zero, prof2_zero, prof_zero, barGame_payoff,
    bpay1_one, bpay1_two, bpay1_none, barμ_zero, mul_zero, add_zero]
  rw [barCont price o2 o5 h2 h5 a fun o' => s [Sum.inl o, Sum.inr false, Sum.inl o']
    (Sum.inr true), mul_zero, add_zero]

/-- Player 2's payoff after the second offer `o'`. -/
theorem tpB_three (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (o o' : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 1 s wu
        [Sum.inl o, Sum.inr false, Sum.inl o'] =
      ∑ a : exTypes 0, barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] a *
        (s [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr true) *
          (3 * ((a : ℕ) : ℝ) + 2 - price o')) := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expB3]
  simp only [dev_one_one, prof2_zero, barGame_payoff, bpay1_two, bpay1_none, barμ_zero,
    mul_zero, add_zero]

/-! ### The perfect Bayesian equilibrium -/

/-- A convex combination of numbers at most `M` is at most `M`. -/
theorem sum_mul_le_of_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (M : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hf : ∀ i, f i ≤ M) : ∑ i, w i * f i ≤ M :=
  calc ∑ i, w i * f i ≤ ∑ i, w i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

/-- Against the acceptance rule, an offer gives at most `M ≥ 2` if rejection gives at most
`M`. -/
theorem accOf_le (p y M : ℝ) (hM : 2 ≤ M) (hy : y ≤ M) : accOf p * p + (1 - accOf p) * y ≤ M := by
  unfold accOf
  split_ifs with hp <;> linarith

/-- The acceptance rule is optimal for player 2 when he is sure of the value `0`. -/
theorem accOf_opt (p x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x * (2 - p) ≤ accOf p * (2 - p) := by
  unfold accOf
  split_ifs with hp
  · nlinarith
  · nlinarith

omit [DecidableEq O] in
/-- Player 1's offers in a behavioral strategy: probabilities summing to `1` over the offers
(she cannot answer). -/
theorem seller_weights {s : List (O ⊕ Bool) → O ⊕ Bool → ℝ}
    (hs : IsBehavStrategy (barForm O).toSimultaneous 0 s) {h : List (O ⊕ Bool)}
    (hn : (barForm O).IsNonterminal h) (hp : (barForm O).player h = 0)
    (hinr : ∀ b, h ++ [Sum.inr b] ∉ (barForm O).H) :
    (∀ o, 0 ≤ s h (Sum.inl o)) ∧ ∑ o, s h (Sum.inl o) = 1 := by
  obtain ⟨h0, hz, h1⟩ := hs h hn hp.symm
  rw [Fintype.sum_sum_type] at h1
  have hb : ∑ b : Bool, s h (Sum.inr b) = 0 := Finset.sum_eq_zero fun b _ =>
    hz _ fun hb => hinr b ((mem_actionSetOf_toSimultaneous _).mp hb)
  exact ⟨fun o => h0 _, by linarith⟩

omit [DecidableEq O] in
/-- Player 2's answers in a behavioral strategy. -/
theorem buyer_weights {s : List (O ⊕ Bool) → O ⊕ Bool → ℝ}
    (hs : IsBehavStrategy (barForm O).toSimultaneous 1 s) {h : List (O ⊕ Bool)}
    (hn : (barForm O).IsNonterminal h) (hp : (barForm O).player h = 1)
    (hinl : ∀ o, h ++ [Sum.inl o] ∉ (barForm O).H) :
    0 ≤ s h (Sum.inr true) ∧ s h (Sum.inr true) ≤ 1 := by
  obtain ⟨h0, hz, h1⟩ := hs h hn hp.symm
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h1
  have ha : ∑ o, s h (Sum.inl o) = 0 := Finset.sum_eq_zero fun o _ =>
    hz _ fun hb => hinl o ((mem_actionSetOf_toSimultaneous _).mp hb)
  exact ⟨h0 _, by linarith [h0 (Sum.inr false)]⟩

theorem accOf_nonneg (p : ℝ) : 0 ≤ accOf p := by
  unfold accOf
  split_ifs <;> norm_num

theorem accOf_le_one (p : ℝ) : accOf p ≤ 1 := by
  unfold accOf
  split_ifs <;> norm_num

omit [Fintype O] [DecidableEq O] in
theorem barAcc_mem (h : List (O ⊕ Bool)) : 0 ≤ barAcc price h ∧ barAcc price h ≤ 1 := by
  unfold barAcc
  split
  · exact ⟨accOf_nonneg _, accOf_le_one _⟩
  · exact ⟨accOf_nonneg _, accOf_le_one _⟩
  · norm_num

omit [Fintype O] [DecidableEq O] in
theorem bar_ne (h2 : price o2 = 2) (h5 : price o5 = 5) : o2 ≠ o5 := by
  intro e
  rw [e, h5] at h2
  norm_num at h2

omit [Fintype O] in
theorem barBel_nonneg (h : List (O ⊕ Bool)) (t : exTypes 0) : 0 ≤ barBel o5 h t := by
  rcases ex0_cases t with rfl | rfl <;> unfold barBel <;> split_ifs <;> norm_num [tl_val, tr_val]

omit [Fintype O] in
theorem barBel_sum (h : List (O ⊕ Bool)) : barBel o5 h tl + barBel o5 h tr = 1 := by
  unfold barBel
  split_ifs <;> norm_num [tl_val, tr_val]

/-- The equilibrium value of type `t` at the start: `2` for value `0`, `3` for value `3`. -/
theorem tpB_nil_eq (h2 : price o2 = 2) (h5 : price o5 = 5) (t : exTypes 0) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0
        (barProf price o2 o5 0 0 0 0 t) t [] = if (t : ℕ) = 0 then 2 else 3 := by
  rw [tpB_nil]
  simp only [prof_zero, seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases t with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5, accOf]

/-- The equilibrium value of type `t` in the second period. -/
theorem tpB_two_eq (h2 : price o2 = 2) (h5 : price o5 = 5) (t : exTypes 0) (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0
        (barProf price o2 o5 0 0 0 0 t) t [Sum.inl o, Sum.inr false] =
      if (t : ℕ) = 0 then 2 else 3 := by
  rw [tpB_two]
  simp only [prof_zero, seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases t with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5, accOf]

omit [DecidableEq O] in
/-- The bound for player 1: against the acceptance rule, type `t` gets at most `2` (value `0`)
or `3` (value `3`) from every strategy. -/
theorem seller_bound (t : exTypes 0) (w : O → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) :
    ∑ o, w o * (accOf (price o) * price o + (1 - accOf (price o)) * (3 * ((t : ℕ) : ℝ))) ≤
      if (t : ℕ) = 0 then 2 else 3 := by
  refine sum_mul_le_of_le w _ _ hw hw1 fun o => accOf_le _ _ _ ?_ ?_
  · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]
  · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]

/-- Sequential rationality of the equilibrium. -/
theorem bar_sr (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ h, (barForm O).toSimultaneous.form.IsNonterminal h →
      ∀ i ∈ (barForm O).toSimultaneous.players h, ∀ (t : exTypes i)
        (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ), IsBehavStrategy (barForm O).toSimultaneous i s →
          typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) i s t h ≤
            typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) i
              (barProf price o2 o5 0 0 0 i t) t h := by
  have : Nonempty O := ⟨o2⟩
  have h25 := bar_ne price o2 o5 h2 h5
  intro h hn i hi t s hs
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    rw [tpB_nil_eq price o2 o5 h2 h5, tpB_nil]
    obtain ⟨hw, hw1⟩ := seller_weights hs (bnt0 o2) rfl fun b => bnot0 b
    refine sum_mul_le_of_le _ _ _ hw hw1 fun o => accOf_le _ _ _ ?_ ?_
    · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]
    · obtain ⟨hw', hw1'⟩ := seller_weights hs (bnt2 o o2) rfl fun b => bnot2 o b
      exact seller_bound price t _ hw' hw1'
  · have hi1 : i = 1 := hi
    subst hi1
    rw [ex1_eq t, tpB_one price o2 o5 h2 h5, tpB_one price o2 o5 h2 h5, sum_ex0, sum_ex0]
    obtain ⟨hs0, hs1⟩ := buyer_weights hs (bnt1 o) rfl fun o' => bnot1 o o'
    simp only [prof_one, buyer_true, barAcc_one, sub_zero, one_mul, zero_div, add_zero]
    by_cases ho : o = o5
    · subst o
      norm_num [barBel, isFive, tl_val, tr_val, h5]
    · have e1 : barBel o5 [Sum.inl o] tl = 1 := by simp [barBel, isFive, ho, tl_val]
      have e2 : barBel o5 [Sum.inl o] tr = 0 := by simp [barBel, isFive, ho, tr_val]
      rw [e1, e2]
      simp only [tl_val, Nat.cast_zero, mul_zero, zero_add, one_mul, zero_mul, add_zero]
      exact accOf_opt _ _ hs0 hs1
  · have hi0 : i = 0 := hi
    subst hi0
    rw [tpB_two_eq price o2 o5 h2 h5, tpB_two]
    obtain ⟨hw, hw1⟩ := seller_weights hs (bnt2 o o2) rfl fun b => bnot2 o b
    exact seller_bound price t _ hw hw1
  · have hi1 : i = 1 := hi
    subst hi1
    rw [ex1_eq t, tpB_three, tpB_three, sum_ex0, sum_ex0]
    obtain ⟨hs0, hs1⟩ := buyer_weights hs (bnt3 o o') rfl fun o'' => bnot3 o o' o''
    simp only [prof_one, buyer_true, barAcc_three, sub_zero, one_mul, zero_div, add_zero]
    by_cases ho : o = o5 ∧ o' = o5
    · obtain ⟨ho1, ho2⟩ := ho
      subst o o'
      norm_num [barBel, isFive, tl_val, tr_val, h5]
    · have e1 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] tl = 1 := by
        simp only [barBel, tl_val]
        simp_all [isFive]
      have e2 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] tr = 0 := by
        simp only [barBel, tr_val]
        simp_all [isFive]
      rw [e1, e2]
      simp only [tl_val, Nat.cast_zero, mul_zero, zero_add, one_mul, zero_mul, add_zero]
      exact accOf_opt _ _ hs0 hs1

/-- The profiles `barProf` are behavioral strategies (for tremble sizes in `[0, 1]`). -/
theorem barProf_behav (e0 e1 ε : ℝ) (he0 : 0 ≤ e0 ∧ e0 ≤ 1) (he1 : 0 ≤ e1 ∧ e1 ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) :
    ∀ i t, IsBehavStrategy (barForm O).toSimultaneous i (barProf price o2 o5 e0 e1 ε i t) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  have hseller : ∀ t : exTypes 0, (∀ b, 0 ≤ barSellerP o2 o5 e0 e1 t b) ∧
      ∑ b, barSellerP o2 o5 e0 e1 t b = 1 := by
    intro t
    have he : 0 ≤ (if (t : ℕ) = 0 then e0 else e1) ∧ (if (t : ℕ) = 0 then e0 else e1) ≤ 1 := by
      rcases ex0_cases t with rfl | rfl
      · simpa [tl_val] using he0
      · simpa [tr_val] using he1
    refine ⟨fun b => ?_, ?_⟩
    · rcases b with o | b
      · rw [seller_inl]
        refine add_nonneg (mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl))
          (div_nonneg he.1 hk.le)
      · rw [seller_inr]
    · rw [Fintype.sum_sum_type]
      simp only [seller_inl, seller_inr, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have : (Fintype.card O : ℝ) * ((if (t : ℕ) = 0 then e0 else e1) / Fintype.card O) =
          if (t : ℕ) = 0 then e0 else e1 := by
        field_simp
      rw [this]
      ring
  have hbuyer : ∀ h, (∀ b, 0 ≤ barBuyerP price ε h b) ∧ ∑ b, barBuyerP price ε h b = 1 := by
    intro h
    obtain ⟨ha0, ha1⟩ := barAcc_mem price h
    refine ⟨fun b => ?_, ?_⟩
    · rcases b with o | b
      · rw [buyer_inl]
      · cases b
        · rw [buyer_false]
          exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        · rw [buyer_true]
          exact add_nonneg (mul_nonneg (by linarith) ha0) (by linarith)
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [buyer_inl, buyer_true, buyer_false, Finset.sum_const_zero, zero_add]
      ring
  rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨h0, h1⟩ := hseller t
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O) (h := []) (i := 0)).mpr
        (Or.inr (Or.inl ⟨o', rfl⟩))) hb
    · exact seller_inr o2 o5 e0 e1 t b
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨h0, h1⟩ := hbuyer [Sum.inl o]
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact buyer_inl price ε [Sum.inl o] o'
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O) (h := [Sum.inl o]) (i := 1)).mpr
        (Or.inr (Or.inr (Or.inl ⟨o, b, rfl⟩)))) hb
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨h0, h1⟩ := hseller t
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O)
        (h := [Sum.inl o, Sum.inr false]) (i := 0)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩))))) hb
    · exact seller_inr o2 o5 e0 e1 t b
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨h0, h1⟩ := hbuyer [Sum.inl o, Sum.inr false, Sum.inl o']
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o'' | b
    · exact buyer_inl price ε [Sum.inl o, Sum.inr false, Sum.inl o'] o''
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O)
        (h := [Sum.inl o, Sum.inr false, Sum.inl o']) (i := 1)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', b, rfl⟩))))) hb

omit [Fintype O] in
/-- The beliefs of the equilibrium are probabilities. -/
theorem bar_beliefs : ∀ i h, (barForm O).toSimultaneous.form.IsNonterminal h →
    (∀ t, 0 ≤ barμ o5 i h t) ∧ ∑ t, barμ o5 i h t = 1 := by
  intro i h _
  rcases fin_two_cases i with rfl | rfl
  · exact ⟨fun t => barBel_nonneg o5 h t, by rw [sum_ex0]; exact barBel_sum o5 h⟩
  · exact ⟨fun t => by rw [barμ_one]; norm_num, by rw [sum_ex1, barμ_one]⟩

omit [Fintype O] in
/-- Action-determined beliefs: player 2's answers do not change the beliefs about player 1. -/
theorem bar_adb : ∀ (h : List (O ⊕ Bool)) (a : O ⊕ Bool),
    h ++ [a] ∈ (barForm O).toSimultaneous.form.H →
    (∀ i, i ∉ (barForm O).toSimultaneous.players h → barμ o5 i (h ++ [a]) = barμ o5 i h) ∧
    ∀ i ∈ (barForm O).toSimultaneous.players h, ∀ a',
      h ++ [a'] ∈ (barForm O).toSimultaneous.form.H →
      (barForm O).toSimultaneous.comp i a = (barForm O).toSimultaneous.comp i a' →
        barμ o5 i (h ++ [a]) = barμ o5 i (h ++ [a']) := by
  intro h a ha
  refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
  · rw [mem_players_toSimultaneous] at hi
    rcases bar_append ha with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
        ⟨o, o', b, rfl, rfl⟩ <;> rcases fin_two_cases i with rfl | rfl
    all_goals first
      | exact absurd rfl hi
      | (funext t; simp [barμ, barBel, isFive])
  · have e' : a = a' := e
    rw [e']

/-- Bayesian updating. -/
theorem bar_bu (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ (h : List (O ⊕ Bool)) (a : O ⊕ Bool), h ++ [a] ∈ (barForm O).toSimultaneous.form.H →
      ∀ i ∈ (barForm O).toSimultaneous.players h,
        (∃ t, 0 < barμ o5 i h t ∧
          0 < barProf price o2 o5 0 0 0 i t h ((barForm O).toSimultaneous.comp i a)) → ∀ t',
          barμ o5 i (h ++ [a]) t' =
            barProf price o2 o5 0 0 0 i t' h ((barForm O).toSimultaneous.comp i a) *
                barμ o5 i h t' /
              ∑ t, barProf price o2 o5 0 0 0 i t h ((barForm O).toSimultaneous.comp i a) *
                barμ o5 i h t := by
  have h25 := bar_ne price o2 o5 h2 h5
  intro h a ha i hi hex t'
  rw [mem_players_toSimultaneous] at hi
  simp only at hex ⊢
  rcases bar_append ha with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
      ⟨o, o', b, rfl, rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex0]
    simp only [prof_zero, seller_inl_zero, barμ_zero] at ht0 ⊢
    have ho : o = o2 ∨ o = o5 := by
      rcases ex0_cases t0 with rfl | rfl <;> simp only [barOffer, tl_val, tr_val] at ht0 <;>
        split_ifs at ht0 with hc <;> simp_all
    rcases ho with rfl | rfl <;> rcases ex0_cases t' with rfl | rfl <;>
      simp [barBel, isFive, barOffer, tl_val, tr_val, h25, h25.symm]
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex1, ex1_eq t', barμ_one, barμ_one, mul_one]
    rw [ex1_eq t0] at ht0
    exact (div_self ht0.ne').symm
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, ht0μ, ht0⟩ := hex
    rw [sum_ex0]
    simp only [prof_zero, seller_inl_zero, barμ_zero] at ht0μ ht0 ⊢
    by_cases ho : o = o5
    · subst o
      have ht0r : t0 = tr := by
        rcases ex0_cases t0 with rfl | rfl
        · simp [barBel, isFive, tl_val] at ht0μ
        · rfl
      subst ht0r
      have ho' : o' = o5 := by
        by_contra hc
        simp [barOffer, tr_val, hc] at ht0
      subst o'
      rcases ex0_cases t' with rfl | rfl <;>
        simp [barBel, isFive, barOffer, tl_val, tr_val, h25.symm]
    · have ht0l : t0 = tl := by
        rcases ex0_cases t0 with rfl | rfl
        · rfl
        · simp [barBel, isFive, tr_val, ho] at ht0μ
      subst ht0l
      have ho' : o' = o2 := by
        by_contra hc
        simp [barOffer, tl_val, hc] at ht0
      subst o'
      rcases ex0_cases t' with rfl | rfl <;>
        simp [barBel, isFive, barOffer, tl_val, tr_val, h25, ho]
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex1, ex1_eq t', barμ_one, barμ_one, mul_one]
    rw [ex1_eq t0] at ht0
    exact (div_self ht0.ne').symm

/-- **Exercise 237.1** (O&R, p. 237): the profile and beliefs form a perfect Bayesian
equilibrium (Definition 232.1). -/
theorem bar_isPBE (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsPBE (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) :=
  { behav := barProf_behav price o2 o5 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    beliefs := bar_beliefs o5
    seqRational := bar_sr price o2 o5 h2 h5
    correctInitial := fun i => by
      funext t
      rcases fin_two_cases i with rfl | rfl
      · simp [barμ, barBel, barGame, exPrior]
      · simp [barμ, barGame, exPrior]
    actionDetermined := bar_adb o5
    bayes := bar_bu price o2 o5 h2 h5 }

/-! ### Consistency -/

/-- The tremble sizes `εₙ = 1 / (2(n + 1))`. -/
noncomputable def barEps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

theorem barEps_pos (n : ℕ) : 0 < barEps n := by
  unfold barEps
  positivity

theorem barEps_le (n : ℕ) : barEps n ≤ 1 / 2 := by
  unfold barEps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

theorem barEps_tendsto : Tendsto barEps atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this
  exact this

/-- A ratio `a / (a + b)` tends to `1` and `b / (a + b)` to `0` when `b ≤ cₙ a` with `cₙ → 0`. -/
theorem tendsto_ratio {a b c : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n)
    (hbc : ∀ n, b n ≤ c n * a n) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => a n / (a n + b n)) atTop (𝓝 1) ∧
      Tendsto (fun n => b n / (a n + b n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => b n / (a n + b n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => div_nonneg (hb n) (add_pos_of_pos_of_nonneg (ha n) (hb n)).le) fun n => ?_
    calc b n / (a n + b n) ≤ b n / a n :=
          div_le_div_of_nonneg_left (hb n) (ha n) (le_add_of_nonneg_right (hb n))
      _ ≤ c n := (div_le_iff₀ (ha n)).mpr (hbc n)
  refine ⟨?_, h0⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  have hpos : 0 < a n + b n := add_pos_of_pos_of_nonneg (ha n) (hb n)
  field_simp
  ring

/-- The trembles. -/
noncomputable def barTr (n : ℕ) : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ :=
  barProf price o2 o5 (barEps n) (barEps n ^ 3) (barEps n)

omit [Fintype O] [DecidableEq O] in
/-- The posterior about player 1 in the bargaining game: `L(t) / (L(0) + L(3))`. -/
theorem post_bar (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    {h : List (O ⊕ Bool)} (hh : h ∈ (barForm O).H) (t : exTypes 0) :
    typePosterior (barGame price) σ' 0 h t =
      typeLikelihood (barForm O).toSimultaneous σ' 0 t h /
        (typeLikelihood (barForm O).toSimultaneous σ' 0 tl h +
          typeLikelihood (barForm O).toSimultaneous σ' 0 tr h) := by
  rw [typePosterior_of_mem _ _ hh, sum_ex0]
  simp only [typeWeight]
  have hp : ∀ t, (barGame price).prior 0 t = 1 / 2 := fun t => by simp [barGame, exPrior]
  rw [hp, hp, hp, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

omit [Fintype O] [DecidableEq O] in
theorem like_bar1 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o] = σ' 0 t [] (Sum.inl o) := by
  simp [typeLikelihood, likeFrom, bp0]

omit [Fintype O] [DecidableEq O] in
theorem like_bar2 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o, Sum.inr false] =
      σ' 0 t [] (Sum.inl o) := by
  simp [typeLikelihood, likeFrom, bp0, bp1]

omit [Fintype O] [DecidableEq O] in
theorem like_bar3 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o o' : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o, Sum.inr false, Sum.inl o'] =
      σ' 0 t [] (Sum.inl o) * σ' 0 t [Sum.inl o, Sum.inr false] (Sum.inl o') := by
  simp [typeLikelihood, likeFrom, bp0, bp1, bp2]

theorem seller_pos (e0 e1 : ℝ) (he0 : 0 < e0 ∧ e0 ≤ 1) (he1 : 0 < e1 ∧ e1 ≤ 1) (t : ℕ) (o : O) :
    0 < barSellerP o2 o5 e0 e1 t (Sum.inl o) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < (if t = 0 then e0 else e1) ∧ (if t = 0 then e0 else e1) ≤ 1 := by
    split_ifs
    exacts [he0, he1]
  rw [seller_inl]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl))
    (div_pos he.1 hk)

omit [Fintype O] [DecidableEq O] in
theorem buyer_pos (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (h : List (O ⊕ Bool)) (b : Bool) :
    0 < barBuyerP price ε h (Sum.inr b) := by
  obtain ⟨ha0, ha1⟩ := barAcc_mem price h
  cases b
  · rw [buyer_false]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [buyer_true]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha0) (by linarith)

theorem barEps_cube (n : ℕ) : 0 < barEps n ^ 3 ∧ barEps n ^ 3 ≤ 1 := by
  have h0 := barEps_pos n
  have h1 := barEps_le n
  refine ⟨pow_pos h0 3, ?_⟩
  calc barEps n ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0.le (by linarith) 3
    _ = 1 := one_pow 3

/-- The trembles give every available action positive probability. -/
theorem bar_pos (n : ℕ) : ∀ (j : Fin 2) (t : exTypes j) (h : List (O ⊕ Bool)) (x : O ⊕ Bool),
    (barForm O).IsNonterminal h → (barForm O).player h = j → h ++ [x] ∈ (barForm O).H →
      0 < barTr price o2 o5 n j t h x := by
  intro j t h x _ hp hx
  have hε : 0 < barEps n ∧ barEps n ≤ 1 := ⟨barEps_pos n, by linarith [barEps_le n]⟩
  rcases bar_append hx with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
      ⟨o, o', b, rfl, rfl⟩
  · have hj : j = 0 := hp.symm
    subst hj
    exact seller_pos o2 o5 _ _ hε (barEps_cube n) t o
  · have hj : j = 1 := hp.symm
    subst hj
    exact buyer_pos price _ hε _ b
  · have hj : j = 0 := hp.symm
    subst hj
    exact seller_pos o2 o5 _ _ hε (barEps_cube n) t o'
  · have hj : j = 1 := hp.symm
    subst hj
    exact buyer_pos price _ hε _ b

/-- The trembles converge to the equilibrium. -/
theorem bar_conv : ∀ (j : Fin 2) (t : exTypes j) (h : List (O ⊕ Bool)) (x : O ⊕ Bool),
    Tendsto (fun n => barTr price o2 o5 n j t h x) atTop
      (𝓝 (barProf price o2 o5 0 0 0 j t h x)) := by
  intro j t h x
  rcases fin_two_cases j with rfl | rfl
  · simp only [barTr, prof_zero]
    rcases x with o | b
    · simp only [seller_inl]
      have he : Tendsto (fun n => if (t : ℕ) = 0 then barEps n else barEps n ^ 3) atTop
          (𝓝 (if (t : ℕ) = 0 then 0 else 0)) := by
        rcases ex0_cases t with rfl | rfl
        · simpa [tl_val] using barEps_tendsto
        · simpa [tr_val] using barEps_tendsto.pow 3
      exact ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.div_const _)
    · simp only [seller_inr]
      exact tendsto_const_nhds
  · simp only [barTr, prof_one]
    rcases x with o | b
    · simp only [buyer_inl]
      exact tendsto_const_nhds
    · cases b
      · simp only [buyer_false]
        exact ((tendsto_const_nhds.sub barEps_tendsto).mul tendsto_const_nhds).add
          (barEps_tendsto.div_const 2)
      · simp only [buyer_true]
        exact ((tendsto_const_nhds.sub barEps_tendsto).mul tendsto_const_nhds).add
          (barEps_tendsto.div_const 2)

theorem barS0 (n : ℕ) (o : O) :
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) =
      (1 - barEps n) * (if o = o2 then 1 else 0) + barEps n / Fintype.card O := by
  simp [seller_inl, barOffer]

theorem barS1 (n : ℕ) (o : O) :
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) =
      (1 - barEps n ^ 3) * (if o = o5 then 1 else 0) + barEps n ^ 3 / Fintype.card O := by
  simp [seller_inl, barOffer]

/-- The bounds on the trembling offers used for the limits of the posteriors. -/
theorem barS_bounds (h2 : price o2 = 2) (h5 : price o5 = 5) (n : ℕ) :
    (∀ o, barEps n / Fintype.card O ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) ∧
    (∀ o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o)) ∧
    (∀ o, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) ≤ 1) ∧
    (∀ o, o ≠ o5 → barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) =
      barEps n ^ 3 / Fintype.card O) ∧
    1 / 2 ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) ∧
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5) = barEps n / Fintype.card O := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have h0 := barEps_pos n
  have h1 := barEps_le n
  have hc : barEps n ^ 3 ≤ 1 / 8 := by
    calc barEps n ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ h0.le h1 3
      _ = 1 / 8 := by norm_num
  have hc0 : 0 < barEps n ^ 3 := pow_pos h0 3
  have hdiv : barEps n ^ 3 / Fintype.card O ≤ barEps n ^ 3 := div_le_self hc0.le hk
  have h25 := bar_ne price o2 o5 h2 h5
  refine ⟨fun o => ?_, fun o => seller_pos o2 o5 _ _ ⟨h0, by linarith⟩ (barEps_cube n) 1 o,
    fun o => ?_, fun o ho => ?_, ?_, ?_⟩
  · rw [barS0]
    have : 0 ≤ (1 - barEps n) * (if o = o2 then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl)
    linarith
  · rw [barS1]
    split_ifs <;> nlinarith
  · rw [barS1]
    simp [ho]
  · rw [barS1]
    simp only [↓reduceIte, mul_one]
    have : 0 ≤ barEps n ^ 3 / Fintype.card O := div_nonneg hc0.le (Nat.cast_nonneg _)
    linarith
  · rw [barS0]
    simp [h25.symm]

theorem tendsto_pow_barEps (m : ℕ) (c : ℝ) (hm : 0 < m) :
    Tendsto (fun n => c * barEps n ^ m) atTop (𝓝 0) := by
  have := (barEps_tendsto.pow m).const_mul c
  rwa [zero_pow hm.ne', mul_zero] at this

/-- The limits of the posteriors after one offer. -/
theorem lim_one (h2 : price o2 = 2) (h5 : price o5 = 5) (o : O) :
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o))) atTop
      (𝓝 (barBel o5 [Sum.inl o] 0)) ∧
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o))) atTop
      (𝓝 (barBel o5 [Sum.inl o] 1)) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have hB := barS_bounds price o2 o5 h2 h5
  have hL0 : ∀ n o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
    fun n o => lt_of_lt_of_le (div_pos (barEps_pos n) (by linarith)) ((hB n).1 o)
  by_cases ho : o = o5
  · subst ho
    have e0 : barBel o [Sum.inl o] 0 = 0 := by simp [barBel, isFive]
    have e1 : barBel o [Sum.inl o] 1 = 1 := by simp [barBel, isFive]
    rw [e0, e1]
    obtain ⟨t1, t0⟩ := tendsto_ratio (a := fun n => barSellerP o2 o (barEps n) (barEps n ^ 3) 1
      (Sum.inl o)) (b := fun n => barSellerP o2 o (barEps n) (barEps n ^ 3) 0 (Sum.inl o))
      (c := fun n => 2 * barEps n ^ 1) (fun n => (hB n).2.1 o) (fun n => (hL0 n o).le)
      (fun n => by
        rw [(hB n).2.2.2.2.2, pow_one]
        have h1 := (hB n).2.2.2.2.1
        have hdiv : barEps n / Fintype.card O ≤ barEps n := div_le_self (barEps_pos n).le hk
        nlinarith [barEps_pos n]) (tendsto_pow_barEps 1 2 one_pos)
    exact ⟨t0.congr fun n => by rw [add_comm], t1.congr fun n => by rw [add_comm]⟩
  · have e0 : barBel o5 [Sum.inl o] 0 = 1 := by simp [barBel, isFive, ho]
    have e1 : barBel o5 [Sum.inl o] 1 = 0 := by simp [barBel, isFive, ho]
    rw [e0, e1]
    exact tendsto_ratio (fun n => hL0 n o) (fun n => ((hB n).2.1 o).le)
      (c := fun n => 1 * barEps n ^ 2) (fun n => by
        rw [(hB n).2.2.2.1 o ho]
        have := (hB n).1 o
        calc barEps n ^ 3 / Fintype.card O = 1 * barEps n ^ 2 * (barEps n / Fintype.card O) := by
              ring
          _ ≤ 1 * barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
              mul_le_mul_of_nonneg_left this (by positivity))
      (tendsto_pow_barEps 2 1 two_pos)

/-- The limits of the posteriors after two offers. -/
theorem lim_three (h2 : price o2 = 2) (h5 : price o5 = 5) (o o' : O) :
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o'))) atTop
      (𝓝 (barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 0)) ∧
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o') /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o'))) atTop
      (𝓝 (barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 1)) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have hB := barS_bounds price o2 o5 h2 h5
  have hL0 : ∀ n o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
    fun n o => lt_of_lt_of_le (div_pos (barEps_pos n) (by linarith)) ((hB n).1 o)
  by_cases hb : o = o5 ∧ o' = o5
  · obtain ⟨hb1, hb2⟩ := hb
    subst o o'
    have e0 : barBel o5 [Sum.inl o5, Sum.inr false, Sum.inl o5] 0 = 0 := by simp [barBel, isFive]
    have e1 : barBel o5 [Sum.inl o5, Sum.inr false, Sum.inl o5] 1 = 1 := by simp [barBel, isFive]
    rw [e0, e1]
    obtain ⟨t1, t0⟩ := tendsto_ratio
      (a := fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5))
      (b := fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5))
      (c := fun n => 4 * barEps n ^ 2)
      (fun n => mul_pos ((hB n).2.1 o5) ((hB n).2.1 o5))
      (fun n => (mul_pos (hL0 n o5) (hL0 n o5)).le)
      (fun n => by
        rw [(hB n).2.2.2.2.2]
        have h1 := (hB n).2.2.2.2.1
        have hdiv : barEps n / Fintype.card O ≤ barEps n := div_le_self (barEps_pos n).le hk
        have hq : (1 / 4 : ℝ) ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) := by nlinarith
        have hd0 : 0 ≤ barEps n / Fintype.card O := div_nonneg (barEps_pos n).le (Nat.cast_nonneg _)
        nlinarith [barEps_pos n, mul_le_mul hdiv hdiv hd0 (barEps_pos n).le])
      (tendsto_pow_barEps 2 4 two_pos)
    exact ⟨t0.congr fun n => by rw [add_comm], t1.congr fun n => by rw [add_comm]⟩
  · have e0 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 0 = 1 := by
      simp only [barBel]
      simp_all [isFive]
    have e1 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 1 = 0 := by
      simp only [barBel]
      simp_all [isFive]
    rw [e0, e1]
    have key : ∀ n, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o') ≤
        (Fintype.card O * barEps n ^ 1) *
          (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) := by
      intro n
      have hε := barEps_pos n
      have hk0 : (0 : ℝ) < Fintype.card O := by linarith
      have hsmall : ∀ x, x ≠ o5 → barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤
          barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl x) := by
        intro x hx
        rw [(hB n).2.2.2.1 x hx]
        calc barEps n ^ 3 / Fintype.card O = barEps n ^ 2 * (barEps n / Fintype.card O) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hB n).1 x) (by positivity)
      have hbig : ∀ x, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤
          Fintype.card O / barEps n * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl x) := by
        intro x
        calc barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤ 1 := (hB n).2.2.1 x
          _ = Fintype.card O / barEps n * (barEps n / Fintype.card O) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hB n).1 x) (div_nonneg (Nat.cast_nonneg _) hε.le)
      have hid : ∀ u v : ℝ, barEps n ^ 2 * u * (Fintype.card O / barEps n * v) =
          Fintype.card O * barEps n ^ 1 * (u * v) := by
        intro u v
        field_simp
      by_cases hx : o = o5
      · have hy : o' ≠ o5 := fun hy => hb ⟨hx, hy⟩
        calc _ ≤ (Fintype.card O / barEps n *
              barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) *
              (barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) :=
              mul_le_mul (hbig o) (hsmall o' hy) ((hB n).2.1 o').le 
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hε.le) (hL0 n o).le)
          _ = _ := by rw [← hid]; ring
      · calc _ ≤ (barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) *
              (Fintype.card O / barEps n *
                barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) :=
              mul_le_mul (hsmall o hx) (hbig o') ((hB n).2.1 o').le 
                (mul_nonneg (by positivity) (hL0 n o).le)
          _ = _ := hid _ _
    exact tendsto_ratio (fun n => mul_pos (hL0 n o) (hL0 n o'))
      (fun n => (mul_pos ((hB n).2.1 o) ((hB n).2.1 o')).le) key
      (tendsto_pow_barEps 1 _ one_pos)

/-- The posteriors of the trembles converge to the equilibrium beliefs. -/
theorem bar_post (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ (j : Fin 2) (h : List (O ⊕ Bool)) (t : exTypes j), (barForm O).IsNonterminal h →
      Tendsto (fun n => typePosterior (barGame price) (barTr price o2 o5 n) j h t) atTop
        (𝓝 (barμ o5 j h t)) := by
  have : Nonempty O := ⟨o2⟩
  intro j h t hn
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
    · simp only [typePosterior_nil]
      have e : (barGame price).prior 0 t = barμ o5 0 [] t := by
        simp [barGame, exPrior, barμ, barBel]
      rw [e]
      exact tendsto_const_nhds
    · have hmem : [Sum.inl o] ∈ (barForm O).H := Or.inr (Or.inl ⟨o, rfl⟩)
      simp only [post_bar price _ hmem, like_bar1, barTr, prof_zero, barμ_zero]
      obtain ⟨l0, l1⟩ := lim_one price o2 o5 h2 h5 o
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
    · have hmem : [Sum.inl o, Sum.inr false] ∈ (barForm O).H :=
        Or.inr (Or.inr (Or.inl ⟨o, false, rfl⟩))
      have hb : ∀ t, barBel o5 [Sum.inl o, Sum.inr false] t = barBel o5 [Sum.inl o] t := by
        intro t
        simp [barBel, isFive]
      simp only [post_bar price _ hmem, like_bar2, barTr, prof_zero, barμ_zero, hb]
      obtain ⟨l0, l1⟩ := lim_one price o2 o5 h2 h5 o
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
    · have hmem : [Sum.inl o, Sum.inr false, Sum.inl o'] ∈ (barForm O).H :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩)))
      simp only [post_bar price _ hmem, like_bar3, barTr, prof_zero, barμ_zero]
      obtain ⟨l0, l1⟩ := lim_three price o2 o5 h2 h5 o o'
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
  · have hh : h ∈ (barForm O).H := hn.1
    have hone : ∀ n, typePosterior (barGame price) (barTr price o2 o5 n) 1 h t = 1 := by
      intro n
      have hL : ∀ t', 0 < typeLikelihood (barForm O).toSimultaneous (barTr price o2 o5 n) 1 t' h :=
        fun t' => typeLikelihood_pos (barTr price o2 o5 n) 1 t'
          (fun h' x hn' hp hx => bar_pos price o2 o5 n 1 t' h' x hn' hp hx) h hh
      have hs := sum_typePosterior (barGame price) (barTr price o2 o5 n) hh
        (sum_typeWeight_pos (barGame price) _ hL)
      rw [sum_ex1, ← ex1_eq t] at hs
      exact hs
    simp only [hone, barμ_one]
    exact tendsto_const_nhds

/-- **Exercise 237.1** (O&R, p. 237): the associated assessment of the equilibrium is a
sequential equilibrium (Definition 225.1) of the extensive game associated with the bargaining
game. -/
theorem bar_isSE (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsSeqEquilibrium (assocForm (barGame price)) (assoc_finite (barGame price) bar_finite)
      (assoc_h0 (barGame price)) (assocPayoff (barGame price))
      (assocProfile (barGame price) (barProf price o2 o5 0 0 0))
      (prodBelief (barGame price) (barμ o5)) :=
  isSeqEquilibrium_of_isPBE (barGame price) bar_finite (bar_isPBE price o2 o5 h2 h5)
    (barTr price o2 o5)
    (fun n => barProf_behav price o2 o5 _ _ _ ⟨(barEps_pos n).le, by linarith [barEps_le n]⟩
      ⟨(barEps_cube n).1.le, (barEps_cube n).2⟩ ⟨(barEps_pos n).le, by linarith [barEps_le n]⟩)
    (bar_pos price o2 o5) (bar_conv price o2 o5) (bar_post price o2 o5 h2 h5)

omit [Fintype O] [DecidableEq O] in
theorem barAcc_01 (h : List (O ⊕ Bool)) : barAcc price h = 0 ∨ barAcc price h = 1 := by
  unfold barAcc accOf
  split
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

/-- **Exercise 237.1** (O&R, p. 237). For every finite set of offers containing the prices `2`
(offer `o2`) and `5` (offer `o5`): the profile `barProf price o2 o5 0 0 0` with the beliefs
`barμ o5` gives a sequential equilibrium of the associated game (and is a perfect Bayesian
equilibrium); it is in pure strategies; when player 1's value is `0` the item is sold at the
price `2` in the first period (the terminal history `(o2, accept)` has probability `1`); when
her value is `3` there is no deal (the terminal history `(o5, reject, o5, reject)` has
probability `1`). -/
theorem exercise_237_1 (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsSeqEquilibrium (assocForm (barGame price)) (assoc_finite (barGame price) bar_finite)
      (assoc_h0 (barGame price)) (assocPayoff (barGame price))
      (assocProfile (barGame price) (barProf price o2 o5 0 0 0))
      (prodBelief (barGame price) (barμ o5)) ∧
    IsPBE (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) ∧
    (∀ j t h a, barProf price o2 o5 0 0 0 j t h a = 0 ∨ barProf price o2 o5 0 0 0 j t h a = 1) ∧
    outcomeAt (barForm O).toSimultaneous (fun j => barProf price o2 o5 0 0 0 j (prof2 tl wu j))
      [] [Sum.inl o2, Sum.inr true] = 1 ∧
    outcomeAt (barForm O).toSimultaneous (fun j => barProf price o2 o5 0 0 0 j (prof2 tr wu j))
      [] [Sum.inl o5, Sum.inr false, Sum.inl o5, Sum.inr false] = 1 := by
  have h25 := bar_ne price o2 o5 h2 h5
  refine ⟨bar_isSE price o2 o5 h2 h5, bar_isPBE price o2 o5 h2 h5, fun j t h a => ?_, ?_, ?_⟩
  · rcases fin_two_cases j with rfl | rfl
    · rw [prof_zero]
      rcases a with o | b
      · rw [seller_inl_zero]
        by_cases hc : o = barOffer o2 o5 t <;> simp [hc]
      · rw [seller_inr]
        simp
    · rw [prof_one]
      rcases a with o | b
      · rw [buyer_inl]
        simp
      · rcases barAcc_01 price h with e | e <;> cases b <;>
          simp [buyer_true, buyer_false, e]
  · have e := outcomeAt_append (barForm O).toSimultaneous
      (fun j => barProf price o2 o5 0 0 0 j (prof2 tl wu j)) [] [Sum.inl o2, Sum.inr true]
    rw [List.nil_append] at e
    rw [e]
    simp only [stepsProb_cons, stepsProb_nil, moveProb_toSimultaneous, bp0, bp1,
      List.nil_append, prof2_zero, prof2_one, prof_zero, prof_one, seller_inl_zero, buyer_true,
      barAcc_one]
    norm_num [barOffer, tl_val, h2, accOf]
  · have e := outcomeAt_append (barForm O).toSimultaneous
      (fun j => barProf price o2 o5 0 0 0 j (prof2 tr wu j)) []
      [Sum.inl o5, Sum.inr false, Sum.inl o5, Sum.inr false]
    rw [List.nil_append] at e
    rw [e]
    simp only [stepsProb_cons, stepsProb_nil, moveProb_toSimultaneous, bp0, bp1, bp2, bp3,
      List.nil_append, List.cons_append, prof2_zero, prof2_one, prof_zero, prof_one,
      seller_inl_zero, buyer_false, barAcc_one, barAcc_three]
    norm_num [barOffer, tr_val, h5, accOf]

/-- **Exercise 237.1** (O&R, p. 237), for a finite set `P` of prices containing `2` and `5`:
there is a sequential equilibrium in pure strategies in which there is no deal when player 1's
value is `3` and the item is sold at the price `2` in the first period when her value is `0`. -/
theorem exercise_237_1_finset (P : Finset ℝ) (h2 : (2 : ℝ) ∈ P)
    (h5 : (5 : ℝ) ∈ P) :
    ∃ (σ : (j : Fin 2) → exTypes j → List (P ⊕ Bool) → P ⊕ Bool → ℝ)
      (μ : (j : Fin 2) → List (P ⊕ Bool) → exTypes j → ℝ),
      IsSeqEquilibrium
        (assocForm (barGame (fun p : P => (p : ℝ))))
        (assoc_finite _ bar_finite)
        (assoc_h0 _) (assocPayoff _)
        (assocProfile _ σ) (prodBelief _ μ) ∧
      (∀ j t h a, σ j t h a = 0 ∨ σ j t h a = 1) ∧
      outcomeAt (barForm P).toSimultaneous
        (fun j => σ j (prof2 tl wu j))
        [] [Sum.inl ⟨2, h2⟩, Sum.inr true] = 1 ∧
      outcomeAt (barForm P).toSimultaneous
        (fun j => σ j (prof2 tr wu j))
        [] [Sum.inl ⟨5, h5⟩, Sum.inr false, Sum.inl ⟨5, h5⟩, Sum.inr false] = 1 := by
  obtain ⟨hSE, -, hpure, hl, hr⟩ :=
    exercise_237_1 (fun p : P => (p : ℝ)) ⟨2, h2⟩ ⟨5, h5⟩ rfl rfl
  exact ⟨_, _, hSE, hpure, hl, hr⟩

end OR.PerfectBayesian
