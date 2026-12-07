/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.PayoffGeneral

/-!
# Perfect Bayesian equilibrium versus MWG's weak PBE and Tirole's PBE (general form)

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, Definition 232.1 (pp. 232-233), for a
finite Bayesian extensive game with observable actions whose game form `Γ = F` may have several
movers after a history (O&R's general `SimultaneousGameForm`), compared with MWG's weak perfect
Bayesian equilibrium (Definition 9.C.3, `IsWeakPBE`, project MWG 9) and Tirole's perfect Bayesian
equilibrium ((11.1)-(11.2), `IsTPBE`, Tirole 11) of the sequentialised associated game `sqForm G`
of `ORPerfectBayesian.AssociatedGeneral` (through project 10's MWG tree `toMWG`).

* `isWeakPBE_of_conditions_general`: behavioral strategies `σ` and beliefs `µ` that are
  probability measures, sequentially rational in the sense of Definition 232.1 and Bayes
  posteriors of the types (`sqTypeWeight`) at every history reached with positive probability
  give the weak PBE `(sqProfile G σ, sqBelief G σ µ)` of `sqForm G`. Sequential rationality: a
  deviation of `i` in the associated game is `sqProfile G σ' i` for some type-indexed `σ'ᵢ`
  (`exists_sqProfile`), and at `I(θᵢ, h, r)` both conditional expected payoffs are type `θᵢ`'s
  payoffs `typePayoff` (`condExpPayoff_sq_dev`, `condExpPayoff_sq`). Bayes' rule on information
  sets reached with positive probability: `sqBelief_eq_bayes_of_mem`.
* `isWeakPBE_of_isPBE_general`: O&R's PBE `((σᵢ), (µᵢ))` gives the weak PBE
  `(sqProfile G σ, sqBelief G σ µ)` (the beliefs are Bayes posteriors by claim 12.3.h,
  `claim_12_3_h`).
* `isTPBE_of_isPBE_general`: the same assessment is a Tirole PBE (`isTPBE_iff_isWeakPBE`).

## Assumptions

As in `ORPerfectBayesian.PayoffGeneral`: `N`, `X`, the component sets `B k` and the type sets are
finite with decidable equality and `Γ` is finite (`hfin : F.form.H.Finite`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}
  [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B}
  (G : BEGOA F Θ)
  [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] (hfin : F.form.H.Finite)

set_option synthInstance.maxSize 256 in
/-- **Weak PBE from the PBE conditions** (O&R §12.3, Definition 232.1, versus MWG
Definition 9.C.3). In a finite Bayesian extensive game with observable actions (several movers
after a history allowed), a profile of behavioral strategies `σ` with beliefs `µ` that are
probability measures, sequentially rational in the sense of Definition 232.1 and Bayes
posteriors `pⱼ(t) Lⱼ(t, h) / ∑ pⱼ Lⱼ` at every history reached with positive probability, gives
the weak perfect Bayesian equilibrium `(sqProfile G σ, sqBelief G σ µ)` of the associated game. -/
theorem isWeakPBE_of_conditions_general (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (hμ : ∀ j h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1)
    (hSR : ∀ h, F.form.IsNonterminal h → ∀ i ∈ F.players h, ∀ (t : Θ i)
      (s : List X → B i → ℝ), IsBehavStrategy F i s →
        typePayoff G hfin σ μ i s t h ≤ typePayoff G hfin σ μ i (σ i t) t h)
    (hB : ∀ h ∈ F.form.H, (∀ j, 0 < ∑ t, sqTypeWeight G σ j h t) →
      ∀ j t, μ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t') :
    MWG.DynamicGames.IsWeakPBE
      ((sqForm G).toMWG (sq_finite G hfin) (sq_h0 G) (sqPayoff G))
      (fun j => (sqForm G).toMWGBeh (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G σ j))
      (toMWGBelief (sqForm G) (sqBelief G σ μ)) := by
  set Fs := sqForm G with hFs
  set hfA := sq_finite G hfin
  set h0A := sq_h0 G
  set uA := sqPayoff G
  have hAss : IsAssessment Fs hfA (sqProfile G σ) (sqBelief G σ μ) :=
    ⟨fun j => (isBehavioral_sqProfile G σ j).mpr (hσ j), isBeliefs_sqBelief G hfin σ hσ μ hμ⟩
  obtain ⟨hBP, hBS⟩ := (definition_222_1 Fs hfA h0A uA _ _).mp hAss
  refine ⟨hBP, hBS, (definition_224_1 Fs hfA h0A uA _ _).mp ?_, ?_⟩
  · intro i S β' hβ'
    obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨σ', rfl⟩ := exists_sqProfile G β' hβ'
    rw [condExpPayoff_sq_dev G hfin σ σ' μ hi hm, condExpPayoff_sq G hfin σ μ hi hm]
    have hs : IsBehavStrategy F i (σ' i (θ i)) :=
      (isBehavioral_sqProfile G σ' i).mp hβ' (θ i)
    have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨x, hx⟩
    have hp : i ∈ F.players h := (mem_sqMovers F).mp (List.mem_of_getElem? hi)
    exact hSR h hn i hp (θ i) _ hs
  · intro k hk x hx
    obtain ⟨g, hg, rfl⟩ := exists_info_eq Fs hfA h0A uA k
    rcases Fs.nonterminal_cases hg with ⟨j, hmj⟩ | hc
    · set S := Fs.infoOf hmj
      have hk' : (Fs.toMWG hfA h0A uA).info g.reverse =
          (Fs.toMWGInfoSet hfA h0A uA j S).1 :=
        (Fs.toMWGInfoSet_infoOf hfA h0A uA hmj).symm
      rw [hk'] at hx hk ⊢
      have hxS : x.reverse ∈ S.1 := (mem_toMWG_infoSet Fs hfA h0A uA S).mp hx
      have hprob : MWG.DynamicGames.probInfo (Fs.toMWG hfA h0A uA)
          ((Fs.toMWG hfA h0A uA).assemble fun j => Fs.toMWGBeh hfA h0A uA (sqProfile G σ j))
          (Fs.toMWGInfoSet hfA h0A uA j S).1 =
          ∑ l ∈ infoFinset Fs hfA S.1, Fs.behavOutcome hfA h0A uA (sqProfile G σ) l := by
        rw [MWG.DynamicGames.probInfo, sum_toMWG_infoSet]
        rfl
      rw [hprob] at hk ⊢
      obtain ⟨l, rfl⟩ : ∃ l, x = l.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
      rw [List.reverse_reverse] at hxS
      rw [toMWGBelief_of_mem Fs (sqBelief G σ μ) S hxS]
      exact sqBelief_eq_bayes_of_mem G hfin σ hσ μ hB hmj hk hxS
    · have hx' : x = g.reverse := by
        rw [toMWG_infoSet_of_chance Fs hfA h0A uA hc, Finset.mem_singleton] at hx
        exact hx
      subst hx'
      rw [toMWGBelief_of_chance Fs _ hc]
      rw [MWG.DynamicGames.probInfo, toMWG_infoSet_of_chance Fs hfA h0A uA hc,
        Finset.sum_singleton] at hk ⊢
      exact (div_self hk.ne').symm

set_option synthInstance.maxSize 256 in
/-- **O&R's perfect Bayesian equilibrium is a weak PBE** (O&R §12.3, Definition 232.1, versus
MWG Definition 9.C.3), for a finite Bayesian extensive game with observable actions with several
movers after a history allowed: if `((σᵢ), (µᵢ))` is a perfect Bayesian equilibrium, the profile
`sqProfile G σ` with the beliefs `sqBelief G σ µ` (`∏_{j ≠ i} µⱼ(h)(θⱼ)` times the earlier
movers' probabilities of their components) is a weak perfect Bayesian equilibrium of the
associated game (on project 10's MWG tree). -/
theorem isWeakPBE_of_isPBE_general {σ : (k : N) → Θ k → List X → B k → ℝ}
    {μ : (k : N) → List X → Θ k → ℝ} (hP : IsPBE G hfin σ μ) :
    MWG.DynamicGames.IsWeakPBE
      ((sqForm G).toMWG (sq_finite G hfin) (sq_h0 G) (sqPayoff G))
      (fun j => (sqForm G).toMWGBeh (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G σ j))
      (toMWGBelief (sqForm G) (sqBelief G σ μ)) :=
  isWeakPBE_of_conditions_general G hfin σ μ hP.behav hP.beliefs hP.seqRational
    fun h hh hW j t => claim_12_3_h hP j h hh (hW j) t

set_option synthInstance.maxSize 256 in
/-- **O&R's perfect Bayesian equilibrium is a Tirole PBE** (O&R §12.3, Definition 232.1, versus
Tirole (11.1)-(11.2), p. 438) of the associated game with several movers after a history
allowed, through `isTPBE_iff_isWeakPBE`. -/
theorem isTPBE_of_isPBE_general {σ : (k : N) → Θ k → List X → B k → ℝ}
    {μ : (k : N) → List X → Θ k → ℝ} (hP : IsPBE G hfin σ μ) :
    TIO.GameTheoryManual.IsTPBE
      ((sqForm G).toMWG (sq_finite G hfin) (sq_h0 G) (sqPayoff G))
      (fun j => (sqForm G).toMWGBeh (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G σ j))
      (toMWGBelief (sqForm G) (sqBelief G σ μ)) :=
  (TIO.GameTheoryManual.isTPBE_iff_isWeakPBE _ _ _).mpr (isWeakPBE_of_isPBE_general G hfin hP)

end OR.PerfectBayesian
