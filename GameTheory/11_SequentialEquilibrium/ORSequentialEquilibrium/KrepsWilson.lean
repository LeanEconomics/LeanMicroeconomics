/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.TremblingExtensive2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.GDelta.Basic

/-!
# The Kreps-Wilson genericity claim (O&R, §12.5.2, p. 252)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2, p. 252: after the
example showing that the converse of Proposition 251.2 fails (claim 12.5.p), the book says that
the converse is "almost" true: for almost every game the strategy profile of almost every
sequential equilibrium is a trembling hand perfect equilibrium (Kreps and Wilson 1982b,
Theorems 1 and 3).

* **The claim, stated** (`KrepsWilsonGenericity`): for a finite game form with perfect recall and
  chance moves of full support, for Lebesgue-almost every payoff vector `w ∈ ℝ^{N × Z}` (`Z` the
  terminal histories, `payOfVec`) the set of profiles of sequential equilibria that are not
  trembling hand perfect is nowhere dense in the set of profiles of sequential equilibria
  (`AlmostEverySeqIsTHP`; for the semialgebraic sets in question, nowhere dense is the same as
  of lower dimension). The general statement is OPEN here: its proof needs semialgebraic
  dimension theory (generic finiteness of equilibrium outcomes), which is not formalised.
* **The genericity qualifier is needed** (`claim_12_5_q_not_every_game`): for the
  simultaneous-move game of Figure 248.1 the profiles of sequential equilibria that are not
  trembling hand perfect form a nonempty relatively open set, so the conclusion fails at that
  payoff vector.
* **A generic perturbation restores it** (`claim_12_5_q_perturbed`): adding any bonus `ε > 0` to
  each player's payoff from `B` makes `B` strictly dominant; then the only profile of a
  sequential equilibrium is `(B, B)`, it is trembling hand perfect, and the conclusion holds.
  So on the line `ε ↦ payoffs(ε)` through Figure 248.1 the conclusion fails at `ε = 0` and holds
  for every `ε > 0` (`claim_12_5_q`).
* Tool: `isBehavNE_of_isSeqEquilibrium` (the profile of a sequential equilibrium is a Nash
  equilibrium; perfect recall, chance with full support; MWG's `isWeakPBE_of_isSequentialEq`
  and `isNashB_of_isWeakPBE` through the bridges).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.SimultaneousMoveGames OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The statement of the claim -/

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])

/-- The strategy profiles of sequential equilibria of the game `F` with payoffs `u`. -/
def seqEqProfiles (u : N → F.base.form.Terminal → ℝ) : Set ((j : N) → F.InfoSet j → A → ℝ) :=
  {β | ∃ μ, IsSeqEquilibrium F hfin h0 u β μ}

/-- The profiles of sequential equilibria that are not trembling hand perfect, as a subset of
the space of profiles of sequential equilibria (with the subspace topology). -/
def nonTHPSeqProfiles (u : N → F.base.form.Terminal → ℝ) :
    Set (seqEqProfiles F hfin h0 u) :=
  {β | ¬IsTHPExt F hfin h0 u β.1}

/-- "Almost every sequential equilibrium is trembling hand perfect" for the payoffs `u`: the
profiles of sequential equilibria that are not trembling hand perfect are nowhere dense among the
profiles of sequential equilibria. -/
def AlmostEverySeqIsTHP (u : N → F.base.form.Terminal → ℝ) : Prop :=
  IsNowhereDense (nonTHPSeqProfiles F hfin h0 u)

/-- The payoff functions of a payoff vector `w ∈ ℝ^{N × Z}` (`Z` the finite set of terminal
histories; infinite terminal histories, which a finite game does not have, get `0`). -/
noncomputable def payOfVec (w : N → F.termSet hfin → ℝ) : N → F.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => if hl : l ∈ F.termSet hfin then w i ⟨l, hl⟩ else 0)
    (fun _ => 0) z.1

open MeasureTheory in
/-- **Claim** (O&R, §12.5.2, p. 252), stated (OPEN). Kreps and Wilson (1982b, Theorems 1 and 3):
for a finite game form with perfect recall (and chance moves of full support), for Lebesgue-almost
every payoff vector `w ∈ ℝ^{N × Z}` the profiles of sequential equilibria that are not trembling
hand perfect are nowhere dense among the profiles of sequential equilibria. Not proved here (see
docs/source-map.md); `claim_12_5_q` proves what is in reach. -/
def KrepsWilsonGenericity [Fintype N] : Prop :=
  F.HasPerfectRecall → ChanceFullSupport F →
    ∀ᵐ w ∂(volume : Measure (N → F.termSet hfin → ℝ)),
      AlmostEverySeqIsTHP F hfin h0 (payOfVec F hfin w)

/-- The profile of a sequential equilibrium is a Nash equilibrium (perfect recall, chance moves
of full support). -/
theorem isBehavNE_of_isSeqEquilibrium (u : N → F.base.form.Terminal → ℝ)
    (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F) {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ : (j : N) → F.InfoSet j → List A → ℝ} (h : IsSeqEquilibrium F hfin h0 u β μ) :
    F.IsBehavNE hfin h0 u β :=
  (isBehavNE_iff_isNashB F hfin h0 u β).2 (MWG.DynamicGames.isNashB_of_isWeakPBE _
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR)
    (MWG.DynamicGames.isWeakPBE_of_isSequentialEq _ ((definition_225_1 F hfin h0 u hN β μ).mp h)))

/-- If the set of profiles of sequential equilibria that are not trembling hand perfect contains
a nonempty set that is open in the space of profiles of sequential equilibria, the conclusion of
the claim fails. -/
theorem not_almostEverySeqIsTHP_of_open (u : N → F.base.form.Terminal → ℝ)
    {U : Set (seqEqProfiles F hfin h0 u)} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ nonTHPSeqProfiles F hfin h0 u) : ¬AlmostEverySeqIsTHP F hfin h0 u := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have h1 : U ⊆ interior (closure (nonTHPSeqProfiles F hfin h0 u)) :=
    interior_maximal (hsub.trans subset_closure) hU
  have h2 := h1 hx
  rw [AlmostEverySeqIsTHP, IsNowhereDense] at h
  rw [h] at h2
  exact h2

/-- If every profile of a sequential equilibrium is trembling hand perfect, the conclusion of the
claim holds. -/
theorem almostEverySeqIsTHP_of_forall (u : N → F.base.form.Terminal → ℝ)
    (h : ∀ β μ, IsSeqEquilibrium F hfin h0 u β μ → IsTHPExt F hfin h0 u β) :
    AlmostEverySeqIsTHP F hfin h0 u := by
  have e : nonTHPSeqProfiles F hfin h0 u = ∅ := by
    ext ⟨β, μ, hμ⟩
    simp only [nonTHPSeqProfiles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact h β μ hμ
  rw [AlmostEverySeqIsTHP, e]
  exact isNowhereDense_empty

/-! ### Figure 248.1: the conclusion fails -/

/-- **Claim** (O&R, §12.5.2, p. 252): the qualifier "for almost every game" cannot be dropped. In
the simultaneous-move game of Figure 248.1 (claim 12.5.p) the profiles of sequential equilibria
that are not trembling hand perfect (all but `(B, B)`; among them `(A, A)` and `(C, C)`) form a
nonempty open subset of the space of profiles of sequential equilibria, so they are not nowhere
dense there. -/
theorem claim_12_5_q_not_every_game :
    ¬AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 fig248sPay := by
  obtain ⟨⟨μ, hμ⟩, -, -, -, hiff⟩ := claim_12_5_p
  refine not_almostEverySeqIsTHP_of_open _ _ _ _
    (U := {x | x.1 ≠ fig248sPure 1}) ?_ ⟨⟨fig248sPure 0, μ, hμ⟩, ?_⟩ ?_
  · exact isOpen_ne.preimage continuous_subtype_val
  · intro he
    have := congrFun (congrFun (congrFun he 0) fig248sS0) 0
    simp [fig248sPure] at this
  · intro x hx h
    exact hx ((hiff x.1).1 h)

/-! ### A perturbation of Figure 248.1: the conclusion holds -/

/-- Figure 248.1 perturbed, the bonus for choosing `B`: player `i` gets `1` when her own action
is `B` (`1`). -/
def fig248sBonus : List (Fin 3) → Fin 2 → ℝ
  | [a, b] => fun i => if i = 0 then (if a = 1 then 1 else 0) else (if b = 1 then 1 else 0)
  | _ => fun _ => 0

/-- The payoffs of Figure 248.1 with the bonus `ε` added to each player's payoff from `B`. -/
def fig248sPayε (ε : ℝ) : Fin 2 → fig248sForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => fig248sW l i + ε * fig248sBonus l i) (fun _ => 0) z.1

theorem fig248sPayε_zero : fig248sPayε 0 = fig248sPay := by
  funext i z
  simp [fig248sPayε, fig248sPay]

theorem fig248sε_behavPayoff (ε : ℝ) (β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ)
    (i : Fin 2) :
    fig248sForm.behavPayoff fig248s_finite fig248s_h0 (fig248sPayε ε) β i =
      ∑ a, ∑ b, β 0 fig248sS0 a * β 1 fig248sS1 b *
        (fig248sW [a, b] i + ε * fig248sBonus [a, b] i) := by
  unfold ImperfectGameForm.behavPayoff
  rw [fig248s_termSet, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hz : fig248sForm.base.form.IsFiniteTerminal [a, b] := fig248s_terminal_iff.mpr ⟨a, b, rfl⟩
  have e : fig248sForm.behavOutcome fig248s_finite fig248s_h0 (fig248sPayε ε) β [a, b] =
      β 0 fig248sS0 a * β 1 fig248sS1 b := (fig248s_bo β a b).2
  rw [e]
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, fig248sPayε, Sum.elim_inl]


/-- **Claim** (O&R, §12.5.2, p. 252), perturbed game: with the bonus `ε > 0`, `B` is strictly
dominant for both players. -/
theorem fig248sε_dominant {ε : ℝ} (hε : 0 < ε) (a b : Fin 3) (ha : a ≠ 1) :
    fig248sW [a, b] 0 + ε * fig248sBonus [a, b] 0 <
      fig248sW [1, b] 0 + ε * fig248sBonus [1, b] 0 ∧
    fig248sW [b, a] 1 + ε * fig248sBonus [b, a] 1 <
      fig248sW [b, 1] 1 + ε * fig248sBonus [b, 1] 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [fig248sW, fig248sBonus, fig248U₁, fig248U₂] <;> linarith

/-- The arithmetic behind `fig248sε_eq_of_isBehavNE`: if neither player gains by switching to
`B` in the perturbed game, both put probability `0` on `A` and on `C`. -/
theorem fig248sε_aux {ε x0 x1 x2 y0 y1 y2 : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (sx : x0 + x1 + x2 = 1)
    (sy : y0 + y1 + y2 = 1)
    (d0 : y1 + 2 * y2 + ε * (y0 + y1 + y2) ≤
      x1 * y1 + 2 * x1 * y2 + 2 * x2 * y2 + ε * x1 * (y0 + y1 + y2))
    (d1 : x1 + 2 * x2 + ε * (x0 + x1 + x2) ≤
      y1 * x1 + 2 * x2 * y1 + 2 * x2 * y2 + ε * y1 * (x0 + x1 + x2)) :
    x0 = 0 ∧ x2 = 0 ∧ y0 = 0 ∧ y2 = 0 := by
  have e1 : ε * (y0 + y1 + y2) = ε := by rw [sy, mul_one]
  have e2 : ε * x1 * (y0 + y1 + y2) = ε * x1 := by rw [sy, mul_one]
  have e3 : ε * (x0 + x1 + x2) = ε := by rw [sx, mul_one]
  have e4 : ε * y1 * (x0 + x1 + x2) = ε * y1 := by rw [sx, mul_one]
  have e5 : (x0 + x1 + x2) * (y1 + 2 * y2) = y1 + 2 * y2 := by rw [sx, one_mul]
  have e6 : (y0 + y1 + y2) * (x1 + 2 * x2) = x1 + 2 * x2 := by rw [sy, one_mul]
  have k0 : ε * x0 + ε * x2 ≤ 0 := by
    nlinarith [mul_nonneg hx0 hy1, mul_nonneg hx0 hy2, mul_nonneg hx2 hy1]
  have k1 : ε * y0 + ε * y2 ≤ 0 := by
    nlinarith [mul_nonneg hy0 hx1, mul_nonneg hy0 hx2, mul_nonneg hy2 hx1]
  have p0 := mul_nonneg hε.le hx0
  have p2 := mul_nonneg hε.le hx2
  have q0 := mul_nonneg hε.le hy0
  have q2 := mul_nonneg hε.le hy2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hx0
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hx2
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hy0
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) hy2

/-- In the perturbed game (`ε > 0`) the only Nash equilibrium is `(B, B)`: a player who puts
positive probability on `A` or `C` gains by switching to `B`. -/
theorem fig248sε_eq_of_isBehavNE {ε : ℝ} (hε : 0 < ε)
    {β : (j : Fin 2) → fig248sForm.InfoSet j → Fin 3 → ℝ}
    (h : fig248sForm.IsBehavNE fig248s_finite fig248s_h0 (fig248sPayε ε) β) :
    β = fig248sPure 1 := by
  obtain ⟨hβ, hne⟩ := h
  have d0 := hne 0 (fig248sPure 1 0) (fig248sPure_isBehavioral 0 1)
  have d1 := hne 1 (fig248sPure 1 1) (fig248sPure_isBehavioral 1 1)
  rw [fig248sε_behavPayoff, fig248sε_behavPayoff] at d0 d1
  simp only [update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at d0 d1
  simp [Fin.sum_univ_three, fig248sPure, fig248sW, fig248U₁, fig248U₂, fig248sBonus] at d0 d1
  have hx := (hβ 0 fig248sS0).1
  have hy := (hβ 1 fig248sS1).1
  have sx := (hβ 0 fig248sS0).2.2
  have sy := (hβ 1 fig248sS1).2.2
  rw [Fin.sum_univ_three] at sx sy
  obtain ⟨z0, z2, w0, w2⟩ := fig248sε_aux hε (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) sx sy
    (by linarith) (by linarith)
  funext j S a
  fin_cases j
  · obtain rfl := fig248s_infoSet0 S
    fin_cases a <;> simp [fig248sPure] <;> linarith
  · obtain rfl := fig248s_infoSet1 S
    fin_cases a <;> simp [fig248sPure] <;> linarith

/-- **Claim** (O&R, §12.5.2, p. 252), a generic perturbation restores the conclusion. Adding a
bonus `ε > 0` to each player's payoff from `B` in the game of Figure 248.1, the only profile of a
sequential equilibrium is `(B, B)`; it is the profile of a sequential equilibrium and trembling
hand perfect; so almost every (indeed every) sequential equilibrium profile is trembling hand
perfect. -/
theorem claim_12_5_q_perturbed {ε : ℝ} (hε : 0 < ε) :
    (∀ β μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) β μ →
      β = fig248sPure 1) ∧
    (∃ μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
      (fig248sPure 1) μ) ∧
    IsTHPExt fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) (fig248sPure 1) ∧
    AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) := by
  have hN : ChanceFullSupport fig248sForm := chanceFullSupport_of_noChance _ fig248s_noChance
  have hse : ∀ β μ, IsSeqEquilibrium fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) β μ →
      β = fig248sPure 1 := fun β μ h => fig248sε_eq_of_isBehavNE hε
    (isBehavNE_of_isSeqEquilibrium _ _ _ _ fig248s_hasPerfectRecall hN h)
  obtain ⟨β, hβ⟩ := corollary_253_2_thp fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
  obtain ⟨μ, hμ⟩ := proposition_251_2 fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε)
    fig248s_hasPerfectRecall hN hβ
  obtain rfl := hse β μ hμ
  refine ⟨hse, ⟨μ, hμ⟩, hβ, almostEverySeqIsTHP_of_forall _ _ _ _ fun β' μ' h => ?_⟩
  rw [hse β' μ' h]
  exact hβ

/-- **Claim** (O&R, §12.5.2, p. 252), on the line `ε ↦ fig248sPayε ε` through Figure 248.1:
the conclusion of the Kreps-Wilson claim fails at `ε = 0` (the printed game) and holds for every
`ε > 0`. -/
theorem claim_12_5_q :
    ¬AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε 0) ∧
    ∀ ε, 0 < ε → AlmostEverySeqIsTHP fig248sForm fig248s_finite fig248s_h0 (fig248sPayε ε) :=
  ⟨by rw [fig248sPayε_zero]; exact claim_12_5_q_not_every_game,
    fun _ hε => (claim_12_5_q_perturbed hε).2.2.2⟩

end OR.SequentialEquilibrium
