/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.Examples

/-!
# Strictly competitive games: maxminimization and Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.5 (pp. 21-24): Lemma 22.1,
Proposition 22.2, the claims of pp. 21-23 and Exercise 24.1. The definitions (Definition 21.1,
strictly competitive games; Definition 21.2, maxminimizers via the security levels
`securityLevel₁`, `securityLevel₂` in `EReal`) are in `ORStrategicGames.NashEquilibrium`.

* **Payoff form.** As the book does from p. 22 on, the results are stated for a payoff game
  `N : NormalForm (Fin 2) B` with `u₂ = -u₁` (MWG's `IsZeroSum2`). Claim 2.5 (a)
  (`claim_2_5_a`) is the reduction: in a strictly competitive game with a representation `u₁` of
  `≿₁`, `-u₁` represents `≿₂`, and the game is `ofPayoff (zeroSumOf u₁)`. Maxminimizers are
  ordinal only when the minima are attained (`claim_2_5_e`, `claim_2_5_e_wlog`); without
  attainment a strictly increasing transformation can change them
  (`claim_2_5_e_needs_attainment`).
* **Sup and inf.** The book writes `max`/`min` as if attained. We work in `EReal` with
  `⨆`/`⨅`, unconditionally: player 1's security level `inf_y u₁(x, y)` and the level
  `ceilingLevel₁ N y = sup_x u₁(x, y)` to which player 2 holds player 1 by playing `y`.
  Lemma 22.1 holds unconditionally (`lemma_22_1`; attained form `lemma_22_1_attained`).
  Proposition 22.2 (`proposition_22_2_a`, `proposition_22_2_b`, `proposition_22_2_c`) holds with
  `sup`/`inf`; in (b) the outer maximum and minimum are attained (at `x*` and `y*`), and (c)
  needs no attainment besides the maxminimizers themselves. Preference forms:
  `proposition_22_2_a_pref`, `proposition_22_2_b_pref`, `proposition_22_2_c_pref`. Instances of
  the hypotheses: the `2 × 2` zero-sum game `saddlePayoff` (`saddlePayoff_instance`,
  `saddlePayoff_pref_instance`).
* **Claims.** Equilibria are the pairs of maxminimizers (`claim_2_5_c`, `claim_2_5_g`);
  interchangeability (`claim_2_5_h`); `sup inf ≤ inf sup` in every game (`claim_2_5_i`, with the
  real bounded form through MWG's `iSup_iInf_le_iInf_iSup_of_bdd`); the value
  (`IsValue`, `claim_2_5_k`) and the guarantee property of equilibrium strategies
  (`claim_2_5_l`).
* **Exercise 24.1.** (a) raising player 1's payoffs cannot make her worse off in equilibrium
  (`exercise_24_1_a`; strict competitiveness of the new game is not needed); (b) removing actions
  of player 1 cannot make her better off (`exercise_24_1_b` for any subset `S ⊆ A₁`, the book's
  case `exercise_24_1_b_remove`); (c) both fail outside strictly competitive games
  (`exercise_24_1_c_a`, `exercise_24_1_c_b`).
* **Bridge to MWG Exercise 8.D.7.** For a finite game, the mixed extension
  `mixedExt N` (actions `Δ₁`, `Δ₂`, payoffs `pay2`) is a two-player payoff game; its Nash
  equilibria are MWG's mixed Nash equilibria (`isMixedNash_iff_mixedExt`), and MWG's
  interchangeability (`exercise_8_D_7c`) is recovered from `claim_2_5_h`
  (`claim_2_5_h_mixed`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

universe u

/-! ### Two-player payoff games with arbitrary action sets -/

/-- The two-player payoff game with action sets `X` (player 1) and `Y` (player 2) and payoff
functions `u₁, u₂ : X → Y → ℝ`. -/
def game2 {X Y : Type u} (u₁ u₂ : X → Y → ℝ) : NormalForm (Fin 2) ![X, Y] where
  payoff i a := if i = 0 then u₁ (a 0) (a 1) else u₂ (a 0) (a 1)

@[simp] theorem game2_payoff_zero {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (game2 u₁ u₂).payoff 0 (prof2 (B := ![X, Y]) x y) = u₁ x y := rfl

@[simp] theorem game2_payoff_one {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (game2 u₁ u₂).payoff 1 (prof2 (B := ![X, Y]) x y) = u₂ x y := rfl

/-- Nash equilibrium of `game2 u₁ u₂`: `x` maximises `u₁(·, y)` and `y` maximises `u₂(x, ·)`. -/
theorem isNashEquilibrium_game2_iff {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (StrategicGame.ofPayoff (game2 u₁ u₂)).IsNashEquilibrium (prof2 (B := ![X, Y]) x y) ↔
      (∀ x', u₁ x' y ≤ u₁ x y) ∧ ∀ y', u₂ x y' ≤ u₂ x y :=
  StrategicGame.isNashEquilibrium_prof2_iff (B := ![X, Y]) _ x y

variable {B : Fin 2 → Type u}

/-! ### Extended-real suprema and Claim 2.5 (f) -/

/-- The supremum `sup_x f(x)` of a real function in the extended reals: always defined (`⊤` if
`f` is unbounded above, `⊥` on an empty domain), and equal to `max_x f(x)` when the maximum
exists (`eSup_eq_of_isGreatest`). -/
noncomputable def eSup {β : Type*} (f : β → ℝ) : EReal := ⨆ y, (f y : EReal)

/-- `f(y) ≤ sup_x f(x)`. -/
theorem le_eSup {β : Type*} (f : β → ℝ) (y : β) : (f y : EReal) ≤ eSup f :=
  le_iSup (fun y => (f y : EReal)) y

/-- `sup_x f(x) ≤ c` iff `f(y) ≤ c` for all `y`. -/
theorem eSup_le_iff {β : Type*} (f : β → ℝ) (c : EReal) : eSup f ≤ c ↔ ∀ y, (f y : EReal) ≤ c :=
  iSup_le_iff

/-- When the maximum `m = max_y f(y)` exists, `sup_y f(y) = m`. -/
theorem eSup_eq_of_isGreatest {β : Type*} {f : β → ℝ} {m : ℝ}
    (h : IsGreatest (Set.range f) m) : eSup f = m := by
  obtain ⟨⟨y₀, hy₀⟩, hm⟩ := h
  refine le_antisymm ((eSup_le_iff f _).mpr fun y => ?_) (hy₀ ▸ le_eSup f y₀)
  exact EReal.coe_le_coe_iff.mpr (hm ⟨y, rfl⟩)

/-- In `EReal`, `-(sup_i gᵢ) = inf_i (-gᵢ)`. -/
theorem ereal_neg_iSup {β : Type*} (g : β → EReal) : -(⨆ i, g i) = ⨅ i, -g i := by
  refine le_antisymm (le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup g i)) ?_
  rw [EReal.le_neg]
  exact iSup_le fun i => EReal.le_neg.mp (iInf_le (fun i => -g i) i)

/-- In `EReal`, `-(inf_i gᵢ) = sup_i (-gᵢ)`. -/
theorem ereal_neg_iInf {β : Type*} (g : β → EReal) : -(⨅ i, g i) = ⨆ i, -g i := by
  rw [← neg_neg (⨆ i, -g i), ereal_neg_iSup]
  simp only [neg_neg]

/-- **Claim** (O&R, §2.5, proof of Lemma 22.1, p. 22). For any function `f`,
`min_z (-f(z)) = -max_z f(z)` and `argmin_z (-f(z)) = argmax_z f(z)`: unconditionally as
`inf (-f) = -sup f` in `EReal`, for attained extrema as `IsLeast`/`IsGreatest`, and for the
solution sets. -/
theorem claim_2_5_f {β : Type*} (f : β → ℝ) :
    eInf (fun z => -f z) = -eSup f ∧
    (∀ m : ℝ, IsLeast (Set.range fun z => -f z) (-m) ↔ IsGreatest (Set.range f) m) ∧
    ∀ z, (∀ z', -f z ≤ -f z') ↔ ∀ z', f z' ≤ f z := by
  refine ⟨?_, fun m => ⟨?_, ?_⟩, fun z => forall_congr' fun z' => neg_le_neg_iff⟩
  · simp only [eInf, eSup, EReal.coe_neg]
    exact (ereal_neg_iSup _).symm
  · rintro ⟨⟨z, hz⟩, h⟩
    refine ⟨⟨z, neg_inj.mp hz⟩, ?_⟩
    rintro _ ⟨z', rfl⟩
    exact neg_le_neg_iff.mp (h ⟨z', rfl⟩)
  · rintro ⟨⟨z, hz⟩, h⟩
    refine ⟨⟨z, by simp only [hz]⟩, ?_⟩
    rintro _ ⟨z', rfl⟩
    exact neg_le_neg_iff.mpr (h ⟨z', rfl⟩)

/-! ### Minmaximization by player 2 -/

/-- The level `sup_{x ∈ A₁} u₁(x, y)` to which player 2 holds player 1 by playing `y`. -/
noncomputable def ceilingLevel₁ (N : NormalForm (Fin 2) B) (y : B 1) : EReal :=
  eSup fun x => N.payoff 0 (prof2 x y)

/-- `y*` solves `min_y max_x u₁(x, y)` (with `sup`): its level `sup_x u₁(x, y*)` is minimal. -/
def IsMinmaximizer₁ (N : NormalForm (Fin 2) B) (ys : B 1) : Prop :=
  ∀ y, ceilingLevel₁ N ys ≤ ceilingLevel₁ N y

/-- With `u₂ = -u₁`, player 2's security level of `y` is `-sup_x u₁(x, y)`. -/
theorem securityLevel₂_eq_neg_ceilingLevel₁ {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (y : B 1) :
    securityLevel₂ N y = -ceilingLevel₁ N y := by
  have h : (fun x => N.payoff 1 (prof2 x y)) = fun x => -N.payoff 0 (prof2 x y) :=
    funext fun x => hz _
  rw [securityLevel₂, h, (claim_2_5_f _).1, ceilingLevel₁]

/-- **Lemma 22.1** (O&R, p. 22). Let `u₂ = -u₁`. Then
`sup_y inf_x u₂(x, y) = -inf_y sup_x u₁(x, y)`, and `y` solves `max_y min_x u₂(x, y)` (is a
maxminimizer for player 2) iff it solves `min_y max_x u₁(x, y)`. No attainment is needed. -/
theorem lemma_22_1 {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) :
    (⨆ y, securityLevel₂ N y) = -⨅ y, ceilingLevel₁ N y ∧
      ∀ y, IsMaxminimizer₂ N y ↔ IsMinmaximizer₁ N y := by
  refine ⟨?_, fun y => forall_congr' fun y' => ?_⟩
  · simp only [securityLevel₂_eq_neg_ceilingLevel₁ hz]
    exact (ereal_neg_iInf _).symm
  · rw [securityLevel₂_eq_neg_ceilingLevel₁ hz, securityLevel₂_eq_neg_ceilingLevel₁ hz,
      EReal.neg_le_neg_iff]

/-- **Lemma 22.1** (O&R, p. 22), with attained extrema. Let `u₂ = -u₁` and let
`M(y) = max_x u₁(x, y)` exist for every `y`. Then `min_x u₂(x, y) = -M(y)`;
`max_y (-M(y)) = w` iff `min_y M(y) = -w`; and `y` maximises `-M` iff it minimises `M`. -/
theorem lemma_22_1_attained {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (M : B 1 → ℝ)
    (hM : ∀ y, IsGreatest (Set.range fun x => N.payoff 0 (prof2 x y)) (M y)) :
    (∀ y, IsLeast (Set.range fun x => N.payoff 1 (prof2 x y)) (-M y)) ∧
    (∀ w : ℝ, IsGreatest (Set.range fun y => -M y) w ↔ IsLeast (Set.range M) (-w)) ∧
    ∀ y, (∀ y', -M y' ≤ -M y) ↔ ∀ y', M y ≤ M y' := by
  refine ⟨fun y => ?_, fun w => ?_, fun y => forall_congr' fun y' => neg_le_neg_iff⟩
  · have h : (fun x => N.payoff 1 (prof2 x y)) = fun x => -N.payoff 0 (prof2 x y) :=
      funext fun x => hz _
    rw [h]
    exact ((claim_2_5_f _).2.1 (M y)).mpr (hM y)
  · have := (claim_2_5_f fun y => -M y).2.1 w
    simp only [neg_neg] at this
    exact this.symm

/-! ### Proposition 22.2 -/

/-- Nash equilibrium of a payoff game with `u₂ = -u₁`: `(x*, y*)` is a Nash equilibrium iff it
is a saddle point of `u₁`, `u₁(x, y*) ≤ u₁(x*, y*) ≤ u₁(x*, y)` for all `x, y`. -/
theorem isNashEquilibrium_zeroSum_iff {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (xs : B 0) (ys : B 1) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys) ↔
      (∀ x, N.payoff 0 (prof2 x ys) ≤ N.payoff 0 (prof2 xs ys)) ∧
        ∀ y, N.payoff 0 (prof2 xs ys) ≤ N.payoff 0 (prof2 xs y) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  change N.payoff 1 (prof2 xs y) ≤ N.payoff 1 (prof2 xs ys) ↔ _
  rw [hz, hz, neg_le_neg_iff]

/-- **Proposition 22.2 (b)** (O&R, p. 22). Let `u₂ = -u₁` and let `(x*, y*)` be a Nash
equilibrium. Then `max_x min_y u₁(x, y) = min_y max_x u₁(x, y) = u₁(x*, y*)`: player 1's security
level of `x*` is `u₁(x*, y*)` (a minimum attained at `y*`), it is the greatest security level
(attained at `x*`), the level `sup_x u₁(x, y*)` is `u₁(x*, y*)` (a maximum attained at `x*`), and
it is the least such level (attained at `y*`). -/
theorem proposition_22_2_b {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsLeast (Set.range fun y => N.payoff 0 (prof2 xs y)) (N.payoff 0 (prof2 xs ys)) ∧
    IsGreatest (Set.range fun x => N.payoff 0 (prof2 x ys)) (N.payoff 0 (prof2 xs ys)) ∧
    IsGreatest (Set.range (securityLevel₁ N)) (N.payoff 0 (prof2 xs ys)) ∧
    IsLeast (Set.range (ceilingLevel₁ N)) (N.payoff 0 (prof2 xs ys)) ∧
    (⨆ x, securityLevel₁ N x) = N.payoff 0 (prof2 xs ys) ∧
    (⨅ y, ceilingLevel₁ N y) = N.payoff 0 (prof2 xs ys) := by
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have hL : IsLeast (Set.range fun y => N.payoff 0 (prof2 xs y)) (N.payoff 0 (prof2 xs ys)) :=
    ⟨⟨ys, rfl⟩, by rintro _ ⟨y, rfl⟩; exact h2 y⟩
  have hG : IsGreatest (Set.range fun x => N.payoff 0 (prof2 x ys)) (N.payoff 0 (prof2 xs ys)) :=
    ⟨⟨xs, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  have hs : securityLevel₁ N xs = N.payoff 0 (prof2 xs ys) := eInf_eq_of_isLeast hL
  have hc : ceilingLevel₁ N ys = N.payoff 0 (prof2 xs ys) := eSup_eq_of_isGreatest hG
  have hsx : ∀ x, securityLevel₁ N x ≤ N.payoff 0 (prof2 xs ys) := fun x =>
    (eInf_le _ ys).trans (EReal.coe_le_coe_iff.mpr (h1 x))
  have hcy : ∀ y, (N.payoff 0 (prof2 xs ys) : EReal) ≤ ceilingLevel₁ N y := fun y =>
    (EReal.coe_le_coe_iff.mpr (h2 y)).trans (le_eSup (fun x => N.payoff 0 (prof2 x y)) xs)
  refine ⟨hL, hG, ⟨⟨xs, hs⟩, ?_⟩, ⟨⟨ys, hc⟩, ?_⟩, le_antisymm (iSup_le hsx) (hs ▸ le_iSup _ xs),
    le_antisymm (hc ▸ iInf_le _ ys) (le_iInf hcy)⟩
  · rintro _ ⟨x, rfl⟩
    exact hsx x
  · rintro _ ⟨y, rfl⟩
    exact hcy y

/-- **Proposition 22.2 (b)** (O&R, p. 22), second part: all Nash equilibria of a game with
`u₂ = -u₁` yield the same payoffs. -/
theorem proposition_22_2_b_payoffs {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs x' : B 0} {ys y' : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    (h' : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y')) :
    ∀ i, N.payoff i (prof2 xs ys) = N.payoff i (prof2 x' y') := by
  have e : N.payoff 0 (prof2 xs ys) = N.payoff 0 (prof2 x' y') := by
    have := (proposition_22_2_b hz h).2.2.2.2.1
    rw [(proposition_22_2_b hz h').2.2.2.2.1] at this
    exact (EReal.coe_eq_coe_iff.mp this).symm
  rw [Fin.forall_fin_two, hz, hz, e]
  exact ⟨rfl, rfl⟩

/-- **Proposition 22.2 (a)** (O&R, p. 22). Let `u₂ = -u₁`. If `(x*, y*)` is a Nash equilibrium
then `x*` is a maxminimizer for player 1 and `y*` is a maxminimizer for player 2. -/
theorem proposition_22_2_a {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsMaxminimizer₁ N xs ∧ IsMaxminimizer₂ N ys := by
  obtain ⟨-, -, ⟨⟨x₀, hx₀⟩, hs⟩, ⟨⟨y₀, hy₀⟩, hc⟩, -, -⟩ := proposition_22_2_b hz h
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have hsx : securityLevel₁ N xs = N.payoff 0 (prof2 xs ys) :=
    eInf_eq_of_isLeast ⟨⟨ys, rfl⟩, by rintro _ ⟨y, rfl⟩; exact h2 y⟩
  have hcy : ceilingLevel₁ N ys = N.payoff 0 (prof2 xs ys) :=
    eSup_eq_of_isGreatest ⟨⟨xs, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  refine ⟨fun x => hsx ▸ hs ⟨x, rfl⟩, ((lemma_22_1 hz).2 ys).mpr fun y => hcy ▸ hc ⟨y, rfl⟩⟩

/-- **Proposition 22.2 (c)** (O&R, p. 22). Let `u₂ = -u₁`. If
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y)`, `x*` is a maxminimizer for player 1 and `y*` is a
maxminimizer for player 2, then `(x*, y*)` is a Nash equilibrium. (The book assumes that both
sides exist as a maximum and a minimum; that is not needed.) -/
theorem proposition_22_2_c {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hv : (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y) {xs : B 0} {ys : B 1}
    (hx : IsMaxminimizer₁ N xs) (hy : IsMaxminimizer₂ N ys) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys) := by
  have hy' := ((lemma_22_1 hz).2 ys).mp hy
  have hsx : securityLevel₁ N xs = ⨆ x, securityLevel₁ N x :=
    le_antisymm (le_iSup _ xs) (iSup_le hx)
  have hcy : ceilingLevel₁ N ys = ⨅ y, ceilingLevel₁ N y :=
    le_antisymm (le_iInf hy') (iInf_le _ ys)
  have key : ceilingLevel₁ N ys = securityLevel₁ N xs := by rw [hsx, hcy, hv]
  rw [isNashEquilibrium_zeroSum_iff hz]
  refine ⟨fun x => EReal.coe_le_coe_iff.mp ?_, fun y => EReal.coe_le_coe_iff.mp ?_⟩
  · exact (le_eSup (fun x => N.payoff 0 (prof2 x ys)) x).trans
      (key.le.trans (eInf_le (fun y => N.payoff 0 (prof2 xs y)) ys))
  · exact (le_eSup (fun x => N.payoff 0 (prof2 x ys)) xs).trans
      (key.le.trans (eInf_le (fun y => N.payoff 0 (prof2 xs y)) y))

/-! ### The claims of pp. 21-23 -/

/-- The zero-sum two-player payoff game with payoffs `(u₁, -u₁)` (O&R, §2.5, p. 21). -/
def zeroSumOf (v : Profile B → ℝ) : NormalForm (Fin 2) B where
  payoff i a := if i = 0 then v a else -v a

/-- `zeroSumOf u₁` satisfies `u₂ = -u₁`. -/
theorem isZeroSum2_zeroSumOf (v : Profile B → ℝ) :
    MWG.SimultaneousMoveGames.IsZeroSum2 (zeroSumOf v) :=
  fun _ => rfl

/-- **Claim** (O&R, §2.5, p. 21). In a strictly competitive game, if `u₁` represents `≿₁` then
`-u₁` represents `≿₂`; so the game is the payoff game with payoffs `(u₁, -u₁)`, which is
zero-sum. (The converse is `StrategicGame.isStrictlyCompetitive_iff_represents_neg`.) -/
theorem claim_2_5_a {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0)) :
    Represents (fun a => -v a) (G.pref 1) ∧ G = StrategicGame.ofPayoff (zeroSumOf v) ∧
      MWG.SimultaneousMoveGames.IsZeroSum2 (zeroSumOf v) := by
  have h1 := (G.isStrictlyCompetitive_iff_represents_neg hv).mp hG
  refine ⟨h1, ?_, isZeroSum2_zeroSumOf v⟩
  ext i a b
  fin_cases i
  · exact hv a b
  · exact h1 a b

/-- An instance of the hypotheses of `claim_2_5_a`: Matching Pennies is strictly competitive and
its payoff `u₁` represents `≿₁`. -/
theorem claim_2_5_a_instance :
    matchingPenniesGame.IsStrictlyCompetitive ∧
      Represents (matchingPenniesPayoff.payoff 0) (matchingPenniesGame.pref 0) :=
  ⟨claim_2_3_a, StrategicGame.ofPayoff_isPayoffRep _ 0⟩

/-- **Claim** (O&R, §2.5, p. 22). In words: a maxminimizer for player `i` maximizes the payoff
that player `i` can guarantee. The security level `inf_y u₁(x, y)` is the greatest payoff `c`
that player 1 guarantees with `x` (`c ≤ u₁(x, y)` for every `y`); `x*` is a maxminimizer iff it
solves `max_x inf_y u₁(x, y)`; similarly for player 2. -/
theorem claim_2_5_d (N : NormalForm (Fin 2) B) (xs : B 0) (ys : B 1) :
    (∀ x, IsGreatest {c : EReal | ∀ y, c ≤ N.payoff 0 (prof2 x y)} (securityLevel₁ N x)) ∧
    (∀ y, IsGreatest {c : EReal | ∀ x, c ≤ N.payoff 1 (prof2 x y)} (securityLevel₂ N y)) ∧
    (IsMaxminimizer₁ N xs ↔ securityLevel₁ N xs = ⨆ x, securityLevel₁ N x) ∧
    (IsMaxminimizer₂ N ys ↔ securityLevel₂ N ys = ⨆ y, securityLevel₂ N y) := by
  refine ⟨fun x => ⟨eInf_le _, fun c hc => (le_eInf_iff _ c).mpr hc⟩,
    fun y => ⟨eInf_le _, fun c hc => (le_eInf_iff _ c).mpr hc⟩, ⟨fun h => ?_, fun h x => ?_⟩,
    ⟨fun h => ?_, fun h y => ?_⟩⟩
  · exact le_antisymm (le_iSup _ xs) (iSup_le h)
  · exact h ▸ le_iSup _ x
  · exact le_antisymm (le_iSup _ ys) (iSup_le h)
  · exact h ▸ le_iSup _ y

/-- When every `min_x u₂(x, y)` is attained, `y*` is a maxminimizer for player 2 iff for every
`y` and `x'` there is `x` with `u₂(x, y) ≤ u₂(x', y*)` (the mirror image of
`isMaxminimizer₁_iff_forall_exists_le`). -/
theorem isMaxminimizer₂_iff_forall_exists_le (N : NormalForm (Fin 2) B) (ys : B 1)
    (hmin : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    IsMaxminimizer₂ N ys ↔ ∀ y x', ∃ x, N.payoff 1 (prof2 x y) ≤ N.payoff 1 (prof2 x' ys) := by
  constructor
  · intro h y x'
    obtain ⟨x₀, hx₀⟩ := hmin y
    refine ⟨x₀, EReal.coe_le_coe_iff.mp ?_⟩
    have hy : securityLevel₂ N y = N.payoff 1 (prof2 x₀ y) :=
      eInf_eq_of_isLeast ⟨⟨x₀, rfl⟩, fun _ ⟨x, hx⟩ => hx ▸ hx₀ x⟩
    rw [← hy]
    exact (h y).trans (eInf_le _ x')
  · intro h y
    refine (le_eInf_iff _ _).mpr fun x' => ?_
    obtain ⟨x, hx⟩ := h y x'
    exact (eInf_le _ x).trans (EReal.coe_le_coe_iff.mpr hx)

/-- **Claim** (O&R, §2.5, p. 22, implicit in "without loss of generality `u₂ = -u₁`").
Maxminimizers are ordinal when the minima are attained: if `u₁` and `u₁'` order the outcomes in
the same way and every `min_y u₁(x, y)` exists, the maxminimizers for player 1 under `u₁` and
`u₁'` coincide; likewise for player 2. -/
theorem claim_2_5_e {N N' : NormalForm (Fin 2) B}
    (h0 : ∀ a b, N.payoff 0 a ≤ N.payoff 0 b ↔ N'.payoff 0 a ≤ N'.payoff 0 b)
    (h1 : ∀ a b, N.payoff 1 a ≤ N.payoff 1 b ↔ N'.payoff 1 a ≤ N'.payoff 1 b)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, N.payoff 0 (prof2 x y₀) ≤ N.payoff 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ N xs ↔ IsMaxminimizer₁ N' xs) ∧
      ∀ ys, IsMaxminimizer₂ N ys ↔ IsMaxminimizer₂ N' ys := by
  have hmin₁' : ∀ x, ∃ y₀, ∀ y, N'.payoff 0 (prof2 x y₀) ≤ N'.payoff 0 (prof2 x y) :=
    fun x => (hmin₁ x).imp fun _ h y => (h0 _ _).mp (h y)
  have hmin₂' : ∀ y, ∃ x₀, ∀ x, N'.payoff 1 (prof2 x₀ y) ≤ N'.payoff 1 (prof2 x y) :=
    fun y => (hmin₂ y).imp fun _ h x => (h1 _ _).mp (h x)
  refine ⟨fun xs => ?_, fun ys => ?_⟩
  · rw [isMaxminimizer₁_iff_forall_exists_le N xs hmin₁,
      isMaxminimizer₁_iff_forall_exists_le N' xs hmin₁']
    exact forall_congr' fun x => forall_congr' fun y' => exists_congr fun y => h0 _ _
  · rw [isMaxminimizer₂_iff_forall_exists_le N ys hmin₂,
      isMaxminimizer₂_iff_forall_exists_le N' ys hmin₂']
    exact forall_congr' fun y => forall_congr' fun x' => exists_congr fun x => h1 _ _

/-- **Claim** (O&R, §2.5, p. 22). Maxminimizers are invariant under strictly increasing
transformations `fᵢ ∘ uᵢ` of the payoffs, when the minima are attained ("minima commute with
`f`"). -/
theorem claim_2_5_e_strictMono (N : NormalForm (Fin 2) B) (f : Fin 2 → ℝ → ℝ)
    (hf : ∀ i, StrictMono (f i))
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, N.payoff 0 (prof2 x y₀) ≤ N.payoff 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ N xs ↔ IsMaxminimizer₁ ⟨fun i a => f i (N.payoff i a)⟩ xs) ∧
      ∀ ys, IsMaxminimizer₂ N ys ↔ IsMaxminimizer₂ ⟨fun i a => f i (N.payoff i a)⟩ ys :=
  claim_2_5_e (fun _ _ => (hf 0).le_iff_le.symm) (fun _ _ => (hf 1).le_iff_le.symm) hmin₁ hmin₂

/-- **Claim** (O&R, §2.5, p. 22). The "without loss of generality `u₂ = -u₁`": let `G` be
strictly competitive with a payoff representation `u` whose minima `min_y u₁(x, y)` and
`min_x u₂(x, y)` are attained. Then the maxminimizers computed from `u` are those computed from
`(u₁, -u₁)`, and the Nash equilibria of `G` are those of the payoff game `(u₁, -u₁)`. -/
theorem claim_2_5_e_wlog {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Fin 2 → Profile B → ℝ} (hv : G.IsPayoffRep v)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, v 0 (prof2 x y₀) ≤ v 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, v 1 (prof2 x₀ y) ≤ v 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ ⟨v⟩ xs ↔ IsMaxminimizer₁ (zeroSumOf (v 0)) xs) ∧
    (∀ ys, IsMaxminimizer₂ ⟨v⟩ ys ↔ IsMaxminimizer₂ (zeroSumOf (v 0)) ys) ∧
    ∀ a, G.IsNashEquilibrium a ↔
      (StrategicGame.ofPayoff (zeroSumOf (v 0))).IsNashEquilibrium a := by
  obtain ⟨hneg, hGeq, -⟩ := claim_2_5_a hG (hv 0)
  have h1 : ∀ a b, v 1 a ≤ v 1 b ↔ (zeroSumOf (v 0)).payoff 1 a ≤ (zeroSumOf (v 0)).payoff 1 b :=
    fun a b => ((hv 1 b a).symm.trans (hneg b a) :)
  have h := claim_2_5_e (N := ⟨v⟩) (N' := zeroSumOf (v 0)) (fun _ _ => Iff.rfl) h1 hmin₁ hmin₂
  exact ⟨h.1, h.2, fun a => by rw [← hGeq]⟩

/-- The strictly increasing map `t ↦ t` for `t ≤ 0`, `t ↦ t + 1` for `t > 0` (it jumps at `0`). -/
noncomputable def jumpAtZero (t : ℝ) : ℝ := if t ≤ 0 then t else t + 1

/-- A payoff game in which an infimum is not attained: player 1's action `0` gives `0`, every
other action `x` gives `1/(n+1)` against player 2's action `n` (infimum `0`, not attained). -/
noncomputable def unattainedPayoff : NormalForm (Fin 2) fun _ => ℕ where
  payoff i a := if i = 0 then (if a 0 = 0 then 0 else 1 / ((a 1 : ℝ) + 1)) else 0

/-- **Claim** (O&R, §2.5, p. 22): attainment cannot be dropped from `claim_2_5_e`. In
`unattainedPayoff` the action `0` is a maxminimizer for player 1 (every security level is `0`);
after the strictly increasing transformation `jumpAtZero` of the payoffs it is not (the other
actions now guarantee `1`). -/
theorem claim_2_5_e_needs_attainment :
    StrictMono jumpAtZero ∧ IsMaxminimizer₁ unattainedPayoff 0 ∧
      ¬IsMaxminimizer₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 0 := by
  have hp : ∀ x n : ℕ, unattainedPayoff.payoff 0 (prof2 x n) =
      if x = 0 then 0 else 1 / ((n : ℝ) + 1) := fun _ _ => rfl
  refine ⟨fun s t hst => ?_, fun x => ?_, fun h => ?_⟩
  · simp only [jumpAtZero]
    split_ifs <;> linarith
  · have h0 : securityLevel₁ unattainedPayoff 0 = ((0 : ℝ) : EReal) :=
      eInf_eq_of_isLeast ⟨⟨0, by simp [hp]⟩, by rintro _ ⟨n, rfl⟩; simp [hp]⟩
    rw [h0]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact h0.le
    by_contra hlt
    rw [not_le] at hlt
    set m := securityLevel₁ unattainedPayoff x with hm
    have hle : ∀ n : ℕ, m ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have := eInf_le (fun n => unattainedPayoff.payoff 0 (prof2 x n)) n
      change m ≤ _ at this
      rw [hp] at this
      simpa only [hx.ne', ↓reduceIte] using this
    have hne_top : m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle 0)
    have hne_bot : m ≠ ⊥ := ne_bot_of_gt hlt
    obtain ⟨r, hr⟩ : ∃ r : ℝ, m = r := ⟨m.toReal, (EReal.coe_toReal hne_top hne_bot).symm⟩
    rw [hr, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
    have := hle n
    rw [hr, EReal.coe_le_coe_iff] at this
    linarith
  · have h0 := h 1
    have hF : securityLevel₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 0 =
        ((0 : ℝ) : EReal) :=
      eInf_eq_of_isLeast ⟨⟨0, by simp [hp, jumpAtZero]⟩, by
        rintro _ ⟨n, rfl⟩; simp [hp, jumpAtZero]⟩
    have hT : ((1 : ℝ) : EReal) ≤
        securityLevel₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 1 := by
      refine (le_eInf_iff _ _).mpr fun n => EReal.coe_le_coe_iff.mpr ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change 1 ≤ jumpAtZero (unattainedPayoff.payoff 0 (prof2 1 n))
      rw [hp, jumpAtZero]
      simp only [one_ne_zero, ite_false, not_le.mpr hpos]
      linarith
    rw [hF] at h0
    have := hT.trans h0
    rw [EReal.coe_le_coe_iff] at this
    norm_num at this

/-! ### Equilibria are pairs of maxminimizers (pp. 21-23) -/

/-- **Claim** (O&R, §2.5, pp. 21-22). For a game with `u₂ = -u₁` that possesses a Nash
equilibrium, a pair of actions is a Nash equilibrium iff the action of each player is a
maxminimizer (Proposition 22.2 (a), (c)); and all Nash equilibria yield the same payoffs
(Proposition 22.2 (b)). -/
theorem claim_2_5_c {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hne : ∃ x₀ y₀, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x₀ y₀)) :
    (∀ x y, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y) ↔
      IsMaxminimizer₁ N x ∧ IsMaxminimizer₂ N y) ∧
    ∀ x y x' y', (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y) →
      (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y') →
      ∀ i, N.payoff i (prof2 x y) = N.payoff i (prof2 x' y') := by
  obtain ⟨x₀, y₀, h₀⟩ := hne
  have hv : (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y := by
    rw [(proposition_22_2_b hz h₀).2.2.2.2.1, (proposition_22_2_b hz h₀).2.2.2.2.2]
  exact ⟨fun x y => ⟨proposition_22_2_a hz, fun h => proposition_22_2_c hz hv h.1 h.2⟩,
    fun _ _ _ _ h h' => proposition_22_2_b_payoffs hz h h'⟩

/-- **Claim** (O&R, §2.5, p. 23). By Proposition 22.2 (c) (and Lemma 22.1) the Nash equilibria
are found by solving `max_x min_y u₁(x, y)` and `max_y min_x u₂(x, y)` (equivalently
`min_y max_x u₁(x, y)`): for a game with `u₂ = -u₁` that has a Nash equilibrium, the set of
Nash equilibria is the set of pairs of solutions. -/
theorem claim_2_5_g {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hne : ∃ x₀ y₀, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x₀ y₀)) :
    {a | (StrategicGame.ofPayoff N).IsNashEquilibrium a} =
      {a | IsMaxminimizer₁ N (a 0) ∧ IsMaxminimizer₂ N (a 1)} ∧
    {a | (StrategicGame.ofPayoff N).IsNashEquilibrium a} =
      {a | IsMaxminimizer₁ N (a 0) ∧ IsMinmaximizer₁ N (a 1)} := by
  have hc := (claim_2_5_c hz hne).1
  refine ⟨Set.ext fun a => ?_, Set.ext fun a => ?_⟩
  · have := hc (a 0) (a 1)
    rwa [← eq_prof2 a] at this
  · have := (hc (a 0) (a 1)).trans (and_congr Iff.rfl ((lemma_22_1 hz).2 (a 1)))
    rwa [← eq_prof2 a] at this

/-- **Claim** (O&R, §2.5, p. 23). By Proposition 22.2 (a) and (c), the Nash equilibria of a
game with `u₂ = -u₁` are interchangeable: if `(x, y)` and `(x', y')` are equilibria then so are
`(x, y')` and `(x', y)`. -/
theorem claim_2_5_h {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {x x' : B 0} {y y' : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y))
    (h' : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y')) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y') ∧
      (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y) := by
  have hc := (claim_2_5_c hz ⟨x, y, h⟩).1
  obtain ⟨hx, hy⟩ := (hc x y).mp h
  obtain ⟨hx', hy'⟩ := (hc x' y').mp h'
  exact ⟨(hc x y').mpr ⟨hx, hy'⟩, (hc x' y).mpr ⟨hx', hy⟩⟩

/-- **Claim** (O&R, §2.5, p. 23). In any two-player game (strictly competitive or not)
`sup_x inf_y u₁(x, y) ≤ inf_y sup_x u₁(x, y)`: for every `x₀`, `inf_y u₁(x₀, y)` is at most
`inf_y sup_x u₁(x, y)`. The payoff player 1 can guarantee is at most the amount to which
player 2 can hold her down. -/
theorem claim_2_5_i (N : NormalForm (Fin 2) B) :
    (∀ x₀, securityLevel₁ N x₀ ≤ ⨅ y, ceilingLevel₁ N y) ∧
      (⨆ x, securityLevel₁ N x) ≤ ⨅ y, ceilingLevel₁ N y := by
  have h : ∀ x₀, securityLevel₁ N x₀ ≤ ⨅ y, ceilingLevel₁ N y := fun x₀ =>
    le_iInf fun y => (eInf_le (fun y => N.payoff 0 (prof2 x₀ y)) y).trans
      (le_eSup (fun x => N.payoff 0 (prof2 x y)) x₀)
  exact ⟨h, iSup_le h⟩

/-- **Claim** (O&R, §2.5, p. 23), real form for bounded payoffs (`sup`/`inf` in `ℝ`), through
MWG's `iSup_iInf_le_iInf_iSup_of_bdd` (used there for Exercise 8.D.7 (a)). -/
theorem claim_2_5_i_real [Nonempty (B 0)] [Nonempty (B 1)] (N : NormalForm (Fin 2) B) {C : ℝ}
    (hC : ∀ x y, |N.payoff 0 (prof2 x y)| ≤ C) :
    ⨆ x, ⨅ y, N.payoff 0 (prof2 x y) ≤ ⨅ y, ⨆ x, N.payoff 0 (prof2 x y) :=
  MWG.SimultaneousMoveGames.iSup_iInf_le_iInf_iSup_of_bdd (fun x y => N.payoff 0 (prof2 x y)) hC

/-- **Claim** (O&R, §2.5, p. 23). `v` is the *value* of the game if
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y) = v`. -/
def IsValue (N : NormalForm (Fin 2) B) (v : EReal) : Prop :=
  (⨆ x, securityLevel₁ N x) = v ∧ (⨅ y, ceilingLevel₁ N y) = v

/-- **Claim** (O&R, §2.5, p. 23). The game has a value iff
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y)`, and the value is then unique. -/
theorem claim_2_5_k (N : NormalForm (Fin 2) B) :
    ((∃ v, IsValue N v) ↔ (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y) ∧
      ∀ v w, IsValue N v → IsValue N w → v = w :=
  ⟨⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, rfl, h.symm⟩⟩,
    fun _ _ hv hw => hv.1.symm.trans hw.1⟩

/-- **Claim** (O&R, §2.5, p. 23). With `u₂ = -u₁`, if `(x*, y*)` is a Nash equilibrium then the
value of the game exists and is player 1's equilibrium payoff `u₁(x*, y*)`. -/
theorem claim_2_5_k_eqm {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsValue N (N.payoff 0 (prof2 xs ys)) :=
  ⟨(proposition_22_2_b hz h).2.2.2.2.1, (proposition_22_2_b hz h).2.2.2.2.2⟩

/-- **Claim** (O&R, §2.5, pp. 23-24). If `v*` is the value of a game with `u₂ = -u₁`, then every
equilibrium strategy `x*` of player 1 guarantees her at least `v*`, every equilibrium strategy
`y*` of player 2 guarantees him at least `-v*`, so that `y*` holds player 1 to at most `v*`. -/
theorem claim_2_5_l {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {v : EReal} (hv : IsValue N v) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    (∀ y, v ≤ N.payoff 0 (prof2 xs y)) ∧ (∀ x, -v ≤ N.payoff 1 (prof2 x ys)) ∧
      ∀ x, (N.payoff 0 (prof2 x ys) : EReal) ≤ v := by
  have hv' : v = N.payoff 0 (prof2 xs ys) := hv.1.symm.trans (claim_2_5_k_eqm hz h).1
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  subst hv'
  refine ⟨fun y => EReal.coe_le_coe_iff.mpr (h2 y), fun x => ?_,
    fun x => EReal.coe_le_coe_iff.mpr (h1 x)⟩
  rw [hz, EReal.coe_neg, EReal.neg_le_neg_iff, EReal.coe_le_coe_iff]
  exact h1 x

/-! ### Preference forms of Proposition 22.2 -/

/-- **Proposition 22.2 (a)** (O&R, p. 22), preference form. Let `G` be strictly competitive with
a payoff representation `u` whose minima `min_y u₁(x, y)`, `min_x u₂(x, y)` are attained. If
`(x*, y*)` is a Nash equilibrium of `G` then `x*` and `y*` are maxminimizers for `u`. -/
theorem proposition_22_2_a_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Fin 2 → Profile B → ℝ} (hv : G.IsPayoffRep v)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, v 0 (prof2 x y₀) ≤ v 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, v 1 (prof2 x₀ y) ≤ v 1 (prof2 x y)) {xs : B 0} {ys : B 1}
    (h : G.IsNashEquilibrium (prof2 xs ys)) :
    IsMaxminimizer₁ ⟨v⟩ xs ∧ IsMaxminimizer₂ ⟨v⟩ ys := by
  obtain ⟨e1, e2, e3⟩ := claim_2_5_e_wlog hG hv hmin₁ hmin₂
  have h' := proposition_22_2_a (isZeroSum2_zeroSumOf (v 0)) ((e3 _).mp h)
  exact ⟨(e1 xs).mpr h'.1, (e2 ys).mpr h'.2⟩

/-- **Proposition 22.2 (b)** (O&R, p. 22), preference form: in a strictly competitive game
(with a representation of `≿₁`) any two Nash equilibria are indifferent for both players. -/
theorem proposition_22_2_b_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0)) {xs x' : B 0} {ys y' : B 1}
    (h : G.IsNashEquilibrium (prof2 xs ys)) (h' : G.IsNashEquilibrium (prof2 x' y')) :
    ∀ i, G.pref i (prof2 xs ys) (prof2 x' y') ∧ G.pref i (prof2 x' y') (prof2 xs ys) := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq] at h h' ⊢
  intro i
  have e := proposition_22_2_b_payoffs hz h h' i
  exact ⟨e.symm.le, e.le⟩

/-- **Proposition 22.2 (c)** (O&R, p. 22), preference form: in a strictly competitive game with a
representation `u₁` of `≿₁`, if `sup_x inf_y u₁ = inf_y sup_x u₁` then any pair of
maxminimizers (for the payoffs `(u₁, -u₁)`) is a Nash equilibrium of `G`. -/
theorem proposition_22_2_c_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0))
    (hval : (⨆ x, securityLevel₁ (zeroSumOf v) x) = ⨅ y, ceilingLevel₁ (zeroSumOf v) y)
    {xs : B 0} {ys : B 1} (hx : IsMaxminimizer₁ (zeroSumOf v) xs)
    (hy : IsMaxminimizer₂ (zeroSumOf v) ys) : G.IsNashEquilibrium (prof2 xs ys) := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq]
  exact proposition_22_2_c hz hval hx hy

/-! ### A concrete zero-sum game with a saddle point -/

/-- Player 1's payoffs in a `2 × 2` zero-sum game with a saddle point at `(0, 0)`:
rows `(2, 3)` and `(1, 0)`. -/
def saddleU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 0]]

/-- The zero-sum payoff game `(u₁, -u₁)` with `u₁ = saddleU₁`. -/
def saddlePayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable saddleU₁ fun x y => -saddleU₁ x y

/-- The same game after raising player 1's payoff at `(1, 1)` from `0` to `5` (and lowering
player 2's accordingly), for Exercise 24.1 (a). -/
def saddleU₁' : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 5]]

/-- The zero-sum payoff game `(u₁', -u₁')` with `u₁' = saddleU₁'`. -/
def saddlePayoff' : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable saddleU₁' fun x y => -saddleU₁' x y

/-- Instances of the hypotheses of Lemma 22.1, Proposition 22.2 and the claims of §2.5:
`saddlePayoff` has `u₂ = -u₁`, its unique Nash equilibrium is `(0, 0)`, its value is `2`,
`sup inf = inf sup`, and `0` is a maxminimizer for both players. -/
theorem saddlePayoff_instance :
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff ∧
    (∀ x y, (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 x y) ↔
      x = 0 ∧ y = 0) ∧
    IsValue saddlePayoff ((2 : ℝ) : EReal) ∧
    (⨆ x, securityLevel₁ saddlePayoff x) = ⨅ y, ceilingLevel₁ saddlePayoff y ∧
    IsMaxminimizer₁ saddlePayoff 0 ∧ IsMaxminimizer₂ saddlePayoff 0 := by
  have hz : MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff := fun _ => rfl
  have hNE : ∀ x y, (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 x y) ↔
      x = 0 ∧ y = 0 := by
    intro x y
    simp only [saddlePayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [saddleU₁]
  have h00 := (hNE 0 0).mpr ⟨rfl, rfl⟩
  have hval := claim_2_5_k_eqm hz h00
  have h2 : saddlePayoff.payoff 0 (prof2 0 0) = 2 := rfl
  rw [h2] at hval
  exact ⟨hz, hNE, hval, hval.1.trans hval.2.symm, proposition_22_2_a hz h00⟩

/-- Instances of the hypotheses of `claim_2_5_e`, `claim_2_5_e_wlog` and the preference forms
of Proposition 22.2: the game `ofPayoff saddlePayoff` is strictly competitive, represented by
its payoffs, and every minimum is attained (the action sets are finite). -/
theorem saddlePayoff_pref_instance :
    (StrategicGame.ofPayoff saddlePayoff).IsStrictlyCompetitive ∧
    (StrategicGame.ofPayoff saddlePayoff).IsPayoffRep saddlePayoff.payoff ∧
    (∀ x, ∃ y₀, ∀ y, saddlePayoff.payoff 0 (prof2 x y₀) ≤ saddlePayoff.payoff 0 (prof2 x y)) ∧
    ∀ y, ∃ x₀, ∀ x, saddlePayoff.payoff 1 (prof2 x₀ y) ≤ saddlePayoff.payoff 1 (prof2 x y) :=
  ⟨ofPayoff_isStrictlyCompetitive _ saddlePayoff_instance.1,
    StrategicGame.ofPayoff_isPayoffRep _, fun _ => Finite.exists_min _,
    fun _ => Finite.exists_min _⟩

/-! ### Exercise 24.1 -/

/-- **Exercise 24.1 (a)** (O&R, p. 24). Let `G` have `u₂ = -u₁` and a Nash equilibrium
`(x*, y*)`, and let `G'` have the same action sets and player 1's payoffs `u₁' ≥ u₁`. Then in
every Nash equilibrium `(x', y')` of `G'` player 1 is at least as well off as in `(x*, y*)`:
`u₁'(x', y') ≥ u₁(x*, y*)`. (The book also requires `G'` to be strictly competitive; this is not
needed. `G'` may have no equilibrium.) -/
theorem exercise_24_1_a {N N' : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (hle : ∀ a, N.payoff 0 a ≤ N'.payoff 0 a)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    {x' : B 0} {y' : B 1} (h' : (StrategicGame.ofPayoff N').IsNashEquilibrium (prof2 x' y')) :
    N.payoff 0 (prof2 xs ys) ≤ N'.payoff 0 (prof2 x' y') := by
  obtain ⟨-, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h1' : N'.payoff 0 (prof2 xs y') ≤ N'.payoff 0 (prof2 x' y') :=
    ((StrategicGame.isNashEquilibrium_prof2_iff _ x' y').mp h').1 xs
  linarith [h2 y', hle (prof2 xs y')]

/-- **Exercise 24.1 (a)** (O&R, p. 24), preference form. Let `G` be strictly competitive with a
Nash equilibrium `(x*, y*)` and `u₁` a representation of `≿₁`, and let `G'` (same action sets)
have player 1's preference represented by `u₁' ≥ u₁`. Then every Nash equilibrium `(x', y')`
of `G'` has `u₁'(x', y') ≥ u₁(x*, y*)`. -/
theorem exercise_24_1_a_pref {G G' : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v v' : Profile B → ℝ} (hv : Represents v (G.pref 0)) (hv' : Represents v' (G'.pref 0))
    (hle : ∀ a, v a ≤ v' a) {xs : B 0} {ys : B 1} (h : G.IsNashEquilibrium (prof2 xs ys))
    {x' : B 0} {y' : B 1} (h' : G'.IsNashEquilibrium (prof2 x' y')) :
    v (prof2 xs ys) ≤ v' (prof2 x' y') := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq] at h
  obtain ⟨-, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h1' : v' (prof2 xs y') ≤ v' (prof2 x' y') :=
    (hv' _ _).mp (((StrategicGame.isNashEquilibrium_prof2_iff _ x' y').mp h').1 xs)
  have h2' : v (prof2 xs ys) ≤ v (prof2 xs y') := h2 y'
  linarith [hle (prof2 xs y')]

/-- An instance of the hypotheses of Exercise 24.1 (a): raising player 1's payoff in
`saddlePayoff` at `(1, 1)` gives `saddlePayoff'`, which is zero-sum and still has the Nash
equilibrium `(0, 0)`. -/
theorem exercise_24_1_a_instance :
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff ∧
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff' ∧
    (∀ a, saddlePayoff.payoff 0 a ≤ saddlePayoff'.payoff 0 a) ∧
    (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 0 0) ∧
    (StrategicGame.ofPayoff saddlePayoff').IsNashEquilibrium (prof2 0 0) := by
  refine ⟨saddlePayoff_instance.1, fun _ => rfl, fun a => ?_,
    (saddlePayoff_instance.2.1 0 0).mpr ⟨rfl, rfl⟩, ?_⟩
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    simp only [saddlePayoff, saddlePayoff', payoffTable_payoff_zero]
    fin_cases x <;> fin_cases y <;> norm_num [saddleU₁, saddleU₁']
  · simp only [saddlePayoff', isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    norm_num [saddleU₁']

/-- The game in which player 1 may use only the actions in `S ⊆ A₁` (O&R, Exercise 24.1 (b)). -/
def restrict₁ (N : NormalForm (Fin 2) B) (S : Set (B 0)) : NormalForm (Fin 2) ![↥S, B 1] :=
  game2 (fun x y => N.payoff 0 (prof2 x.1 y)) (fun x y => N.payoff 1 (prof2 x.1 y))

/-- **Exercise 24.1 (b)** (O&R, p. 24), for any set `S` of permitted actions of player 1. Let `G`
have `u₂ = -u₁` and a Nash equilibrium `(x*, y*)`. If player 1 may use only the actions in `S`,
the resulting game has no equilibrium in which player 1's payoff exceeds `u₁(x*, y*)`. -/
theorem exercise_24_1_b {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    (S : Set (B 0)) {x'' : S} {y'' : B 1}
    (h'' : (StrategicGame.ofPayoff (restrict₁ N S)).IsNashEquilibrium
      (prof2 (B := ![↥S, B 1]) x'' y'')) :
    N.payoff 0 (prof2 x''.1 y'') ≤ N.payoff 0 (prof2 xs ys) := by
  obtain ⟨h1, -⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h2 : N.payoff 1 (prof2 x''.1 ys) ≤ N.payoff 1 (prof2 x''.1 y'') :=
    ((isNashEquilibrium_game2_iff (fun (x : S) y => N.payoff 0 (prof2 x.1 y))
      (fun (x : S) y => N.payoff 1 (prof2 x.1 y)) x'' y'').mp h'').2 ys
  rw [hz, hz, neg_le_neg_iff] at h2
  linarith [h1 x''.1]

/-- **Exercise 24.1 (b)** (O&R, p. 24), as printed: player 1 is prohibited from using one action
`x₀` (the book needs `|A₁| ≥ 2` for the new game to have a nonempty action set; the inequality
holds regardless). -/
theorem exercise_24_1_b_remove {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) (x₀ : B 0)
    {x'' : {x // x ≠ x₀}} {y'' : B 1}
    (h'' : (StrategicGame.ofPayoff (restrict₁ N {x | x ≠ x₀})).IsNashEquilibrium
      (prof2 (B := ![↥{x | x ≠ x₀}, B 1]) x'' y'')) :
    N.payoff 0 (prof2 x''.1 y'') ≤ N.payoff 0 (prof2 xs ys) :=
  exercise_24_1_b hz h {x | x ≠ x₀} h''

/-- An instance of the hypotheses of Exercise 24.1 (b): removing player 1's action `1` from
`saddlePayoff` leaves a game with the Nash equilibrium `(0, 0)`. -/
theorem exercise_24_1_b_instance :
    (StrategicGame.ofPayoff (restrict₁ saddlePayoff {x | x ≠ 1})).IsNashEquilibrium
      (prof2 (B := ![↥{x : Fin 2 | x ≠ 1}, Fin 2]) ⟨0, by simp⟩ (0 : Fin 2)) := by
  refine (isNashEquilibrium_game2_iff _ _ _ _).mpr ⟨fun ⟨x, hx⟩ => ?_, fun y => ?_⟩
  · fin_cases x
    · exact le_rfl
    · exact absurd rfl hx
  · fin_cases y <;> norm_num [saddlePayoff, saddleU₁]

/-- Player 2's payoffs in the examples of Exercise 24.1 (c): player 2 wants to match player 1
(`1` on the diagonal, `0` off it). -/
def matchU₂ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Player 1's payoffs before the increase in the example for Exercise 24.1 (c), part (a):
rows `(3, 1)` and `(0, 0)` (row `0` dominant). -/
def raiseU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![0, 0]]

/-- Player 1's payoffs after the increase: rows `(3, 1)` and `(4, 2)` (row `1` dominant). -/
def raiseU₁' : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![4, 2]]

/-- **Exercise 24.1 (c)** (O&R, p. 24), property (a) fails outside strictly competitive games.
`G = (raiseU₁, matchU₂)` and `G' = (raiseU₁', matchU₂)` are not strictly competitive,
`u₁' ≥ u₁` and `u₂' = u₂`; `G` has the unique Nash equilibrium `(0, 0)` with `u₁ = 3`, `G'` the
unique Nash equilibrium `(1, 1)` with `u₁' = 2 < 3`. -/
theorem exercise_24_1_c_a :
    ¬(StrategicGame.ofPayoff (payoffTable raiseU₁ matchU₂)).IsStrictlyCompetitive ∧
    ¬(StrategicGame.ofPayoff (payoffTable raiseU₁' matchU₂)).IsStrictlyCompetitive ∧
    (∀ a, (payoffTable raiseU₁ matchU₂).payoff 0 a ≤ (payoffTable raiseU₁' matchU₂).payoff 0 a) ∧
    (∀ a, (payoffTable raiseU₁ matchU₂).payoff 1 a = (payoffTable raiseU₁' matchU₂).payoff 1 a) ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable raiseU₁ matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 0 ∧ y = 0) ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable raiseU₁' matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 1 ∧ y = 1) ∧
    raiseU₁' 1 1 < raiseU₁ 0 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun a => ?_, fun _ => rfl, fun x y => ?_, fun x y => ?_,
    by norm_num [raiseU₁, raiseU₁']⟩
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, raiseU₁])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, raiseU₁'])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    simp only [payoffTable_payoff_zero]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁, raiseU₁']
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁, matchU₂]
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁', matchU₂]

/-- Player 1's payoffs in the example for Exercise 24.1 (c), part (b): rows `(2, 0)` and
`(3, 1)` (row `1` dominant). -/
def commitU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![3, 1]]

/-- **Exercise 24.1 (c)** (O&R, p. 24), property (b) fails outside strictly competitive games.
`G = (commitU₁, matchU₂)` is not strictly competitive and has the unique Nash equilibrium
`(1, 1)`, with `u₁ = 1`. If player 1 may not use action `1`, the game has the Nash equilibrium
`(0, 0)`, with `u₁ = 2 > 1`. -/
theorem exercise_24_1_c_b :
    ¬(StrategicGame.ofPayoff (payoffTable commitU₁ matchU₂)).IsStrictlyCompetitive ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable commitU₁ matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 1 ∧ y = 1) ∧
    (StrategicGame.ofPayoff
      (restrict₁ (payoffTable commitU₁ matchU₂) {x | x ≠ 1})).IsNashEquilibrium
      (prof2 (B := ![↥{x : Fin 2 | x ≠ 1}, Fin 2]) ⟨0, by simp⟩ (0 : Fin 2)) ∧
    (payoffTable commitU₁ matchU₂).payoff 0 (prof2 1 1) <
      (payoffTable commitU₁ matchU₂).payoff 0 (prof2 0 0) := by
  refine ⟨fun h => ?_, fun x y => ?_, ?_, by norm_num [commitU₁]⟩
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, commitU₁])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [commitU₁, matchU₂]
  · refine (isNashEquilibrium_game2_iff _ _ _ _).mpr ⟨fun ⟨x, hx⟩ => ?_, fun y => ?_⟩
    · fin_cases x
      · exact le_rfl
      · exact absurd rfl hx
    · fin_cases y <;> norm_num [matchU₂]

/-! ### Bridge to MWG Exercise 8.D.7 (finite games in mixed strategies) -/

variable {T : Fin 2 → Type u} [∀ i, Fintype (T i)]

/-- The mixed extension of a finite two-player game (MWG Section 7.E) as a two-player payoff
game: player 1 chooses `σ₁ ∈ Δ₁`, player 2 chooses `σ₂ ∈ Δ₂`, payoffs are expected payoffs. -/
noncomputable def mixedExt (N : NormalForm (Fin 2) T) :
    NormalForm (Fin 2) ![MWG.SimultaneousMoveGames.Δ₁ T, MWG.SimultaneousMoveGames.Δ₂ T] :=
  game2 (MWG.SimultaneousMoveGames.pay2 N 0) (MWG.SimultaneousMoveGames.pay2 N 1)

/-- MWG's mixed Nash equilibria (Definition 8.D.2) are the Nash equilibria (Definition 14.1) of
the mixed extension. -/
theorem isMixedNash_iff_mixedExt (N : NormalForm (Fin 2) T)
    (x : MWG.SimultaneousMoveGames.Δ₁ T) (y : MWG.SimultaneousMoveGames.Δ₂ T) :
    MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1) ↔
      (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
        (prof2 (B := ![MWG.SimultaneousMoveGames.Δ₁ T, MWG.SimultaneousMoveGames.Δ₂ T]) x y) :=
  by
    classical
    exact (MWG.SimultaneousMoveGames.isMixedNash_mprof_iff N x y).trans
      (isNashEquilibrium_game2_iff _ _ x y).symm

/-- The mixed extension of a zero-sum game is zero-sum. -/
theorem isZeroSum2_mixedExt {N : NormalForm (Fin 2) T}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) :
    MWG.SimultaneousMoveGames.IsZeroSum2 (mixedExt N) :=
  fun s => MWG.SimultaneousMoveGames.pay2_zeroSum hz (s 0) (s 1)

/-- **Claim** (O&R, §2.5, p. 23), interchangeability for mixed strategies: MWG Exercise 8.D.7 (c)
(`exercise_8_D_7c`) obtained from `claim_2_5_h` through the mixed extension. -/
theorem claim_2_5_h_mixed {N : NormalForm (Fin 2) T} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {x x' : MWG.SimultaneousMoveGames.Δ₁ T} {y y' : MWG.SimultaneousMoveGames.Δ₂ T}
    (h : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1))
    (h' : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x'.1 y'.1)) :
    MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y'.1) ∧
      MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x'.1 y.1) := by
  have e := claim_2_5_h (isZeroSum2_mixedExt hz) ((isMixedNash_iff_mixedExt N x y).mp h)
    ((isMixedNash_iff_mixedExt N x' y').mp h')
  exact ⟨(isMixedNash_iff_mixedExt N x y').mpr e.1, (isMixedNash_iff_mixedExt N x' y).mpr e.2⟩

/-- **Proposition 22.2 (b)** (O&R, p. 22) for mixed strategies, and MWG Exercise 8.D.7 (b): in a
finite zero-sum game with a mixed equilibrium, MWG's maximin and minimax levels
(`maximin₁`, `minimax₁`, real `⨆`/`⨅` over the simplices) are the `EReal` levels of
Proposition 22.2 for the mixed extension. -/
theorem proposition_22_2_b_mixed [∀ i, Nonempty (T i)] {N : NormalForm (Fin 2) T}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {x : MWG.SimultaneousMoveGames.Δ₁ T}
    {y : MWG.SimultaneousMoveGames.Δ₂ T}
    (h : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1)) :
    ((MWG.SimultaneousMoveGames.maximin₁ N : ℝ) : EReal) = ⨆ σ, securityLevel₁ (mixedExt N) σ ∧
      ((MWG.SimultaneousMoveGames.minimax₁ N : ℝ) : EReal) =
        ⨅ τ, ceilingLevel₁ (mixedExt N) τ := by
  classical
  obtain ⟨e1, e2, -, -⟩ := MWG.SimultaneousMoveGames.exercise_8_D_7b hz x y h
  have hb := proposition_22_2_b (isZeroSum2_mixedExt hz) ((isMixedNash_iff_mixedExt N x y).mp h)
  rw [← e1, ← e2]
  exact ⟨hb.2.2.2.2.1.symm, hb.2.2.2.2.2.symm⟩

end OR.StrategicGames
