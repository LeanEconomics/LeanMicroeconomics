/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.Dominance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Correlated versus independent beliefs with three players

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 57-58), Figure 58.1.

With two players rationalizability with correlated beliefs (Definition 55.1) and with
independent beliefs coincide (`claim_4_1_o`, `claim_4_1_o_two_players`). With three players
they differ (`claim_4_1_o_three_players_differ`): in the game of Figure 58.1 (`fig58Game`;
players 1, 2, 3 are `0`, `1`, `2`; player 1 chooses `U`/`D` = `0`/`1`, player 2 `L`/`R` = `0`/`1`,
player 3 the table `M1`, …, `M4` = `0`, …, `3`; all players get the same payoff) the action `M2` of
player 3 is a best response to the correlated belief that players 1 and 2 play `(U, L)` and
`(D, R)` with probability `1/2` each (`fig58_isBRToBelief_corr`), and it is rationalizable
(`fig58_isRationalizable_M2`, with `Z = ({U, D}, {L, R}, {M2})`), but it is a best response to
no product belief (`fig58_not_isBRToBelief_of_isProductBelief`), so it is not rationalizable with
independent beliefs (`fig58_not_isRationalizableIndep_M2`).

The game and these facts are the material of claims 4.1 (q)-(s) and 4.2 (i), (j), which a later
module states in the book's words.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

/-! ### The game of Figure 58.1 -/

/-- The action sets of Figure 58.1: `{U, D}`, `{L, R}` and `{M1, M2, M3, M4}`. -/
abbrev fig58Actions : Fin 3 → Type := fun i => Fin (![2, 2, 4] i)

/-- The common payoff of Figure 58.1, `fig58Table m u l` for player 3's table `m`, player 1's row
`u` and player 2's column `l`: `M1` pays `8` at `(U, L)`, `M2` pays `4` at `(U, L)` and `(D, R)`,
`M3` pays `8` at `(D, R)`, `M4` pays `3` everywhere, and all other entries are `0`. -/
def fig58Table : Fin 4 → Fin 2 → Fin 2 → ℝ :=
  ![![![8, 0], ![0, 0]], ![![4, 0], ![0, 4]], ![![0, 0], ![0, 8]], ![![3, 3], ![3, 3]]]

/-- **Figure 58.1** (O&R, p. 58): the three-player game in which every player's payoff is
`fig58Table`. -/
def fig58Game : NormalForm (Fin 3) fig58Actions := ⟨fun _ s => fig58Table (s 2) (s 0) (s 1)⟩

/-- The profile `(u, l, m)` of Figure 58.1. -/
def fig58Prof (u l : Fin 2) (m : Fin 4) : Profile fig58Actions :=
  Fin.cons u (Fin.cons l (Fin.cons m finZeroElim))

/-- The profile `(u, l)` of the actions of players 1 and 2. -/
def fig58Others (u l : Fin 2) : OthersProfile fig58Actions 2 := others (fig58Prof u l 0) 2

/-- Player 1's entry of `fig58Others u l`. -/
@[simp] theorem fig58Others_zero (u l : Fin 2) (h : (0 : Fin 3) ≠ 2) :
    fig58Others u l ⟨0, h⟩ = u := rfl

/-- Player 2's entry of `fig58Others u l`. -/
@[simp] theorem fig58Others_one (u l : Fin 2) (h : (1 : Fin 3) ≠ 2) :
    fig58Others u l ⟨1, h⟩ = l := rfl

/-- The profiles of players 1 and 2 are the pairs `(u, l)`. -/
def fig58OthersEquiv : OthersProfile fig58Actions 2 ≃ Fin 2 × Fin 2 where
  toFun b := (b ⟨0, by decide⟩, b ⟨1, by decide⟩)
  invFun p := fig58Others p.1 p.2
  left_inv b := by
    funext k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk
  right_inv _ := rfl

/-- The inverse of `fig58OthersEquiv`. -/
@[simp] theorem fig58OthersEquiv_symm_apply (p : Fin 2 × Fin 2) :
    fig58OthersEquiv.symm p = fig58Others p.1 p.2 := rfl

/-- The payoff at the profile `(u, l, m)`. -/
theorem fig58Game_payoff_prof (i : Fin 3) (u l : Fin 2) (m : Fin 4) :
    fig58Game.payoff i (fig58Prof u l m) = fig58Table m u l := rfl

/-- Player 1 deviates. -/
theorem update_fig58Prof_zero (u l : Fin 2) (m : Fin 4) (y : fig58Actions 0) :
    update (fig58Prof u l m) 0 y = fig58Prof y l m := by
  funext k
  fin_cases k <;> rfl

/-- Player 2 deviates. -/
theorem update_fig58Prof_one (u l : Fin 2) (m : Fin 4) (y : fig58Actions 1) :
    update (fig58Prof u l m) 1 y = fig58Prof u y m := by
  funext k
  fin_cases k <;> rfl

/-- Player 3's payoff in the `(a₋₃, a₃)` notation. -/
theorem fig58Game_payoff_two (b : OthersProfile fig58Actions 2) (y : fig58Actions 2) :
    fig58Game.payoff 2 (combine b y) = fig58Table y (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) := by
  change fig58Table (combine b y 2) (combine b y 0) (combine b y 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
    combine_of_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]

/-- Player 3's expected payoff against any belief: `∑_{(u, l)} μ(u, l) u(u, l, y)`. -/
theorem fig58_beliefValue (μ : Belief fig58Actions 2) (y : fig58Actions 2) :
    beliefValue fig58Game 2 μ y =
      ∑ u : Fin 2, ∑ l : Fin 2, (μ (fig58Others u l)).toReal * fig58Table y u l := by
  rw [beliefValue_eq_sum, ← fig58OthersEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [fig58OthersEquiv_symm_apply, fig58Game_payoff_two, fig58Others_zero,
    fig58Others_one]

/-- A belief of player 3 gives total probability `1` to the four pairs `(u, l)`. -/
theorem fig58_sum_belief (μ : Belief fig58Actions 2) :
    ∑ u : Fin 2, ∑ l : Fin 2, (μ (fig58Others u l)).toReal = 1 := by
  have h1 : ∑' b, (μ b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun b => μ.apply_ne_top b, μ.tsum_coe, ENNReal.toReal_one]
  rw [tsum_fintype, ← fig58OthersEquiv.symm.sum_comp, Fintype.sum_prod_type] at h1
  simpa only [fig58OthersEquiv_symm_apply] using h1

/-! ### `M2` is rationalizable with correlated beliefs -/

/-- The sets `Z = ({U, D}, {L, R}, {M2})`. -/
def fig58Z : (j : Fin 3) → Set (fig58Actions j) :=
  Fin.cons Set.univ (Fin.cons Set.univ (Fin.cons ({1} : Set (Fin 4)) finZeroElim))

/-- `(U, L)` and `(D, R)`, as a function of the common index `c`. -/
def fig58Diag (c : Fin 2) : OthersProfile fig58Actions 2 := fig58Others c c

/-- `fig58Diag` is injective. -/
theorem fig58Diag_injective : Injective fig58Diag := fun c c' h =>
  congrFun h ⟨0, by decide⟩

/-- The correlated belief of player 3: players 1 and 2 play `(U, L)` and `(D, R)` with
probability `1/2` each. -/
noncomputable def fig58CorrBelief : Belief fig58Actions 2 :=
  (PMF.uniformOfFintype (Fin 2)).map fig58Diag

/-- Player 3's expected payoff against the correlated belief. -/
theorem fig58_beliefValue_corr (y : fig58Actions 2) :
    beliefValue fig58Game 2 fig58CorrBelief y = (fig58Table y 0 0 + fig58Table y 1 1) / 2 := by
  refine (tsum_map_toReal_mul fig58Diag_injective _ _).trans ?_
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [fig58Diag, fig58Game_payoff_two, fig58Others_zero, fig58Others_one,
    PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

/-- **Claim** (O&R, §4.1, p. 58). `M2` is a best response of player 3 to the correlated belief
`½(U, L) + ½(D, R)`: it yields `4`, as do `M1` and `M3`, and `M4` yields `3`. -/
theorem fig58_isBRToBelief_corr : IsBRToBelief fig58Game 2 fig58CorrBelief (1 : Fin 4) := by
  intro y
  have key : ∀ y : Fin 4,
      (fig58Table y 0 0 + fig58Table y 1 1) / 2 ≤ (fig58Table 1 0 0 + fig58Table 1 1 1) / 2 := by
    intro y
    fin_cases y <;> norm_num [fig58Table]
  exact (fig58_beliefValue_corr y).trans_le ((key y).trans_eq (fig58_beliefValue_corr _).symm)

/-- In Figure 58.1, `U` and `D` are best responses of player 1 to the beliefs `(L, M2)` and
`(R, M2)`, which are supported on `Z₋₁`. -/
theorem fig58_br_zero : ∀ x ∈ fig58Z 0, ∃ μ : Belief fig58Actions 0,
    μ.support ⊆ othersSet fig58Z 0 ∧ IsBRToBelief fig58Game 0 μ x := by
  have hrow : ∀ x y : Fin 2, fig58Table 1 y x ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro x _
  refine ⟨PMF.pure (others (fig58Prof x x 1) 0), ?_, fun y => ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact absurd rfl hk
    · trivial
    · rfl
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hrow x y

/-- In Figure 58.1, `L` and `R` are best responses of player 2 to the beliefs `(U, M2)` and
`(D, M2)`, which are supported on `Z₋₂`. -/
theorem fig58_br_one : ∀ x ∈ fig58Z 1, ∃ μ : Belief fig58Actions 1,
    μ.support ⊆ othersSet fig58Z 1 ∧ IsBRToBelief fig58Game 1 μ x := by
  have hcol : ∀ x y : Fin 2, fig58Table 1 x y ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro x _
  refine ⟨PMF.pure (others (fig58Prof x x 1) 1), ?_, fun y => ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · trivial
    · exact absurd rfl hk
    · rfl
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hcol x y

/-- In Figure 58.1, `M2` is a best response of player 3 to the correlated belief, which is
supported on `Z₋₃`. -/
theorem fig58_br_two : ∀ x ∈ fig58Z 2, ∃ μ : Belief fig58Actions 2,
    μ.support ⊆ othersSet fig58Z 2 ∧ IsBRToBelief fig58Game 2 μ x := by
  intro x hx
  obtain rfl : x = (1 : Fin 4) := hx
  refine ⟨fig58CorrBelief, fun b _ k => ?_, fig58_isBRToBelief_corr⟩
  obtain ⟨k, hk⟩ := k
  fin_cases k
  · trivial
  · trivial
  · exact absurd rfl hk

/-- **Claim** (O&R, §4.1, p. 58). In the game of Figure 58.1, `M2` is rationalizable (Definition
55.1 with correlated beliefs): with `Z = ({U, D}, {L, R}, {M2})`, `U` and `D` are best responses
to `(L, M2)` and `(R, M2)`, `L` and `R` to `(U, M2)` and `(D, M2)`, and `M2` to the correlated
belief `½(U, L) + ½(D, R)`. -/
theorem fig58_isRationalizable_M2 : IsRationalizable fig58Game 2 (1 : Fin 4) := by
  refine ⟨fig58Z, fun j => ?_, rfl⟩
  fin_cases j
  · exact fig58_br_zero
  · exact fig58_br_one
  · exact fig58_br_two

/-! ### `M2` is not rationalizable with independent beliefs -/

/-- **Claim** (O&R, §4.1, p. 58). `M2` is not a best response to any product belief
`(p, 1 - p) ⊗ (q, 1 - q)` of player 3: it would need
`4pq + 4(1 - p)(1 - q) ≥ max {8pq, 8(1 - p)(1 - q), 3}`. Here, with `a, b, c, d` the probabilities
of `(U, L)`, `(U, R)`, `(D, L)`, `(D, R)`, a best response `M2` forces `a = d ≥ 3/8`, while a
product belief has `ad = bc` and `b + c = 1 - 2a ≤ 1/4`, so `bc ≤ 1/64 < 9/64 ≤ ad`. -/
theorem fig58_not_isBRToBelief_of_isProductBelief (μ : Belief fig58Actions 2)
    (hμ : IsProductBelief μ) : ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) := by
  intro hbr
  obtain ⟨ν, hν⟩ := hμ
  have hprod : μ (fig58Others 0 0) * μ (fig58Others 1 1) =
      μ (fig58Others 0 1) * μ (fig58Others 1 0) := by
    simp only [hν, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · exact mul_comm _ _
    · exact absurd rfl hk
  have hr := congrArg ENNReal.toReal hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
  have e0 := fig58_beliefValue μ (0 : Fin 4)
  have e1 := fig58_beliefValue μ (1 : Fin 4)
  have e2 := fig58_beliefValue μ (2 : Fin 4)
  have e3 := fig58_beliefValue μ (3 : Fin 4)
  have hs := fig58_sum_belief μ
  simp only [Fin.sum_univ_two] at e0 e1 e2 e3 hs
  norm_num [fig58Table] at e0 e1 e2 e3
  have h0 := hbr (0 : Fin 4)
  have h2 := hbr (2 : Fin 4)
  have h3 := hbr (3 : Fin 4)
  have hb : 0 ≤ (μ (fig58Others 0 1)).toReal := ENNReal.toReal_nonneg
  have hc : 0 ≤ (μ (fig58Others 1 0)).toReal := ENNReal.toReal_nonneg
  rw [e0, e1] at h0
  rw [e2, e1] at h2
  rw [e3, e1] at h3
  nlinarith [sq_nonneg ((μ (fig58Others 0 1)).toReal - (μ (fig58Others 1 0)).toReal)]

/-- **Claim** (O&R, §4.1, p. 58). Hence `M2` is not rationalizable when beliefs are required to
be products of independent distributions. -/
theorem fig58_not_isRationalizableIndep_M2 : ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) := by
  rintro ⟨Z, hZ, hM⟩
  obtain ⟨μ, hprod, -, hbr⟩ := hZ 2 _ hM
  exact fig58_not_isBRToBelief_of_isProductBelief μ hprod hbr

/-- **Claim** (O&R, §4.1, p. 57). Restricting beliefs to products of independent distributions
matters with three players: in the three-player game of Figure 58.1 the action `M2` of player 3
is rationalizable with correlated beliefs (Definition 55.1) but not with independent beliefs.
(With two players the notions coincide: `claim_4_1_o`.) -/
theorem claim_4_1_o_three_players_differ :
    IsRationalizable fig58Game 2 (1 : Fin 4) ∧ ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) :=
  ⟨fig58_isRationalizable_M2, fig58_not_isRationalizableIndep_M2⟩

/-- **Claim** (O&R, §4.1, p. 57), existential form: there is a finite three-player game and an
action that is rationalizable with correlated beliefs but not with independent beliefs. -/
theorem claim_4_1_o_three_players_exists :
    ∃ (A : Fin 3 → Type) (_ : ∀ j, Fintype (A j)) (N : NormalForm (Fin 3) A) (a : A 2),
      IsRationalizable N 2 a ∧ ¬IsRationalizableIndep N 2 a :=
  ⟨fig58Actions, inferInstance, fig58Game, (1 : Fin 4), claim_4_1_o_three_players_differ⟩

end OR.Rationalizability
