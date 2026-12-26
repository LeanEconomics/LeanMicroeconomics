/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceBets
import BorgersVotingInterdependence.ExPostWithoutMoney

/-!
# A vote that dominates a constant mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem 10.13 (c) (p. 203), in the
setting of Problem 9.6 (c) (p. 163): two alternatives `a` and `b`, two agents with types
`(θₐ, θ_b) ∈ [0, 1]²`. The utility from `a` is the sum of the types `θₐ` of both agents, and the
utility of agent `i` from `b` is his own type `θ_b`. There is no money.

* `unanimityVote`: both agents vote; `b` is chosen if both vote for `b`, and `a` otherwise.
* `problem_10_c_weak`: on every type space every type has in every Bayesian equilibrium of the vote
  at least the interim utility from the constant mechanism which chooses `a`, since each agent can
  enforce `a`.
* `problem_10_c`: on the space of all finite types the vote has a Bayesian equilibrium which interim
  Pareto dominates the constant mechanism, and does not ex post Pareto dominate it: the answer to
  the question of the problem is no. An agent who votes for `b` because he believes that the other
  agent's `θₐ` is zero may be wrong.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-- The payoff types in Problem 9.6 (c). -/
abbrev SquareTypes : Fin 2 → Type := fun _ => VotingInterdependence.ExPostSquare

/-- The utilities in Problem 9.6 (c); `true` is the alternative `a` and `false` is `b`. The other
agent is `i + 1`. -/
def squareUtility (i : Fin 2) (o : Bool) (θ : (i : Fin 2) → SquareTypes i) : ℝ :=
  VotingInterdependence.expostSquareUtility o (θ i) (θ (i + 1))

theorem squareTypes_nonempty : ∀ i, Nonempty (SquareTypes i) :=
  fun _ => ⟨⟨(0, 0), by norm_num, by norm_num⟩⟩

/-- The mechanism which chooses `a` regardless of the types. -/
noncomputable def constantMechanism : ReducedMechanism SquareTypes Bool :=
  ⟨squareTypes_nonempty, fun _ => dirac true⟩

/-- The vote: the strategy `true` is a vote for `b`. The alternative `b` is chosen if nobody votes
for `a`. -/
noncomputable def unanimityVote : Mechanism (fun _ : Fin 2 => Bool) Bool :=
  ⟨fun _ => ⟨true⟩, fun s => dirac (decide (∃ j, s j = false))⟩

variable {T : Fin 2 → Type*} {𝒯 : TypeSpace SquareTypes T}

/-- An agent who votes for `a` enforces `a`. -/
theorem unanimityVote_veto (i : Fin 2) (m : Others (fun _ : Fin 2 => Lottery Bool) i)
    (f : Bool → ℝ) :
    expect (unanimityVote.mixedOutcome (combine i (dirac false) m)) f = f true := by
  rw [Mechanism.mixedOutcome, expect_bind, expect_independent_combine, expect_dirac,
    ← expect_const (independent m) (f true)]
  refine congrArg _ (funext fun η => ?_)
  have h : ∃ j, combine (T := fun _ : Fin 2 => Bool) i false η j = false :=
    ⟨i, combine_same _ _ _⟩
  simp only [unanimityVote, expect_dirac, h, decide_true]

/-- If the other agent votes for `b`, an agent decides alone. -/
theorem unanimityVote_pivotal (i : Fin 2) (ν : Lottery Bool) (f : Bool → ℝ) :
    expect (unanimityVote.mixedOutcome (combine i ν fun _ => dirac true)) f =
      expect ν fun s => f (!s) := by
  rw [expect_mixedOutcome_combine]
  refine congrArg _ (funext fun s => ?_)
  rw [mixedOutcome_combine_dirac unanimityVote i s fun _ => true]
  have h : (∃ j, combine (T := fun _ : Fin 2 => Bool) i s (fun _ => true) j = false) ↔
      s = false := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; rwa [combine_same] at hj
      · rw [combine_ne _ _ _ hji] at hj; exact absurd hj (by decide)
    · exact fun hs => ⟨i, by rw [combine_same, hs]⟩
  simp only [unanimityVote, expect_dirac, h]
  cases s <;> rfl

theorem fin_two_succ_ne (i : Fin 2) : i + 1 ≠ i := by revert i; decide

/-- Interim utility in the constant mechanism. -/
theorem constant_interim (τ : (i : Fin 2) → T i) (i : Fin 2) :
    interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ i =
      expect (𝒯.belief i (τ i)) fun η =>
        squareUtility i true (𝒯.payoffTypes (combine i (τ i) η)) := by
  refine congrArg _ (funext fun η => ?_)
  change expect (constantMechanism.outcomeAt _ _) _ = _
  rw [show constantMechanism.outcomeAt (truthfulReduced 𝒯) (combine i (τ i) η) = dirac true from
    mixedOutcome_dirac constantMechanism (𝒯.payoffTypes (combine i (τ i) η)), expect_dirac]

/-- **Problem 10.13 (c)** (Börgers, p. 203), first part: on every type space, also on every finite
one, every Bayesian equilibrium of the vote gives every type of every agent at least the expected
utility from the constant mechanism. -/
theorem problem_10_c_weak {σ : StrategyProfile T fun _ => Bool}
    (hσ : IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ) (τ : (i : Fin 2) → T i) :
    interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ ≤
      interimParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 unanimityVote σ) τ := by
  intro i
  rw [constant_interim, interimParetoWelfare_directOf]
  refine le_of_eq_of_le ?_ (hσ i (τ i) (dirac false))
  refine congrArg _ (funext fun η => ?_)
  rw [unanimityVote_veto]

/-- The type `(0, 1)`: `b` is as good as possible, and there is nothing in favour of `a`. -/
def squareExtreme : VotingInterdependence.ExPostSquare := ⟨(0, 1), by norm_num, by norm_num⟩

/-- The utility of a type who is certain that the other agent has the type `z` and votes for `b`. -/
theorem vote_interim {σ : StrategyProfile T fun _ => Bool} {i : Fin 2} {x : T i}
    {z : (i : Fin 2) → T i} (hz : ∀ i, 𝒯.payoffType i (z i) = squareExtreme)
    (hσ : ∀ i, σ i (z i) = dirac true)
    (hx : ∀ η ∈ (𝒯.belief i x).weights.support, η = others i z) (ν : Lottery Bool) :
    interimUtility squareUtility 𝒯 unanimityVote σ i x ν =
      expect ν fun s => if s = true then (𝒯.payoffType i x).1.2 else (𝒯.payoffType i x).1.1 := by
  rw [interimUtility, ← expect_const (𝒯.belief i x) (expect ν fun s =>
    if s = true then (𝒯.payoffType i x).1.2 else (𝒯.payoffType i x).1.1)]
  refine expect_congr fun η hη => ?_
  have h1 : σ.atOthers i η = fun _ => dirac true := by
    rw [hx η hη]
    exact funext fun j => hσ j
  rw [h1, unanimityVote_pivotal]
  refine congrArg _ (funext fun s => ?_)
  have h2 : 𝒯.payoffTypes (combine i x η) i = 𝒯.payoffType i x := by
    rw [TypeSpace.payoffTypes_apply, combine_same]
  have h3 : 𝒯.payoffTypes (combine i x η) (i + 1) = squareExtreme := by
    rw [TypeSpace.payoffTypes_apply, combine_ne _ _ _ (fin_two_succ_ne i), hx η hη]
    exact hz (i + 1)
  rw [squareUtility, h2, h3]
  cases s <;> simp [VotingInterdependence.expostSquareUtility, squareExtreme]

/-- **Problem 10.13 (c)** (Börgers, p. 203) for every type space in which each type vector lies in a
finite belief-closed subset, every belief of finite support is held with every payoff type, and two
types with the payoff type `(0, 1)` are certain of each other. -/
theorem problem_10_c_general (h𝒯 : 𝒯.IsLocallyFinite) (hc : 𝒯.IsBeliefComplete)
    {z : (i : Fin 2) → T i} (hz : ∀ i, 𝒯.payoffType i (z i) = squareExtreme)
    (hb : ∀ i, ∀ η ∈ (𝒯.belief i (z i)).weights.support, η = others i z) :
    ∃ σ : StrategyProfile T fun _ => Bool, IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ ∧
      RanksAbove (interimParetoWelfare squareUtility) 𝒯 unanimityVote σ constantMechanism
        (truthfulReduced 𝒯) ∧
      ¬ RanksAbove (exPostParetoWelfare squareUtility) 𝒯 unanimityVote σ constantMechanism
        (truthfulReduced 𝒯) := by
  obtain ⟨σ, hD, hopt⟩ := exists_equilibrium_prescribed h𝒯 squareUtility unanimityVote
    (fun i => {z i}) fun _ _ => true
  have hvote : ∀ i, σ i (z i) = dirac true := fun i => hD i (z i) rfl
  have hσ : IsBayesianEquilibrium squareUtility 𝒯 unanimityVote σ := by
    intro i x ν
    by_cases hx : x = z i
    · subst hx
      rw [vote_interim hz hvote (hb i), vote_interim hz hvote (hb i), hvote, expect_dirac, hz]
      refine (expect_mono (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans_eq ?_
      · cases s <;> simp [squareExtreme]
      · rw [expect_const]; simp [squareExtreme]
    · exact hopt i x hx ν
  refine ⟨σ, hσ, ⟨problem_10_c_weak hσ, z, Pi.lt_def.2 ⟨problem_10_c_weak hσ z, 0, ?_⟩⟩, ?_⟩
  · rw [constant_interim, interimParetoWelfare_directOf, vote_interim hz hvote (hb 0), hvote,
      expect_dirac, expect_congr (g := fun _ => 0) fun η hη => ?_, expect_const, hz]
    · simp [squareExtreme]
    · rw [hb 0 η hη, combine_self]
      simp [squareUtility, TypeSpace.payoffTypes_apply, hz, squareExtreme,
        VotingInterdependence.expostSquareUtility]
  · -- types who vote for `b` because they are certain that the other agent has the type `z`
    intro h
    have key : ∀ (i : Fin 2) (y : VotingInterdependence.ExPostSquare), y.1.1 < y.1.2 →
        ∃ x : T i, 𝒯.payoffType i x = y ∧ σ i x = dirac true := by
      intro i y hy
      obtain ⟨x, hx, hbx⟩ := hc i y (dirac (others i z))
      refine ⟨x, hx, ?_⟩
      have hb' : ∀ η ∈ (𝒯.belief i x).weights.support, η = others i z := by
        rw [hbx]; exact fun η hη => mem_support_dirac.1 hη
      have h1 := hσ i x (dirac true)
      rw [vote_interim hz hvote hb', vote_interim hz hvote hb', expect_dirac, hx] at h1
      refine eq_dirac_of_support fun s hs => ?_
      by_contra hne
      have h2 := expect_lt (μ := σ i x) (f := fun s => if s = true then y.1.2 else y.1.1)
        (g := fun _ => y.1.2) (fun s _ => by cases s <;> simp [hy.le]) hs (by simp [hne, hy])
      rw [expect_const] at h2
      simp only [↓reduceIte] at h1
      exact absurd h1 (not_le.2 h2)
    obtain ⟨x, hx, hσx⟩ := key 0 ⟨(1 / 2, 9 / 10), by norm_num, by norm_num⟩ (by norm_num)
    obtain ⟨y, hy, hσy⟩ := key 1 ⟨(1 / 2, 1), by norm_num, by norm_num⟩ (by norm_num)
    let τ : (i : Fin 2) → T i := fun i => match i with
      | 0 => x
      | 1 => y
    have hτ : σ.at τ = fun _ => dirac true := by
      funext i
      fin_cases i
      exacts [hσx, hσy]
    have h1 := h.1 τ 0
    have h2 : exPostParetoWelfare squareUtility _ 𝒯 (directOf 𝒯 unanimityVote σ) τ 0 = 9 / 10 := by
      change expect (unanimityVote.mixedOutcome (σ.at τ)) _ = _
      rw [hτ, mixedOutcome_dirac unanimityVote fun _ => true]
      simp only [unanimityVote, expect_dirac]
      change ((𝒯.payoffType 0 x).1.2 : ℝ) = _
      rw [hx]
    have h3 : exPostParetoWelfare squareUtility _ 𝒯
        (directOf 𝒯 constantMechanism (truthfulReduced 𝒯)) τ 0 = 1 := by
      change expect (constantMechanism.outcomeAt _ τ) _ = _
      rw [show constantMechanism.outcomeAt (truthfulReduced 𝒯) τ = dirac true from
        mixedOutcome_dirac constantMechanism (𝒯.payoffTypes τ), expect_dirac]
      change (𝒯.payoffType 0 x).1.1 + (𝒯.payoffType 1 y).1.1 = (1 : ℝ)
      rw [hx, hy]
      norm_num
    rw [h2, h3] at h1
    norm_num at h1

/-- **Problem 10.13 (c)** (Börgers, p. 203). In the setting of Problem 9.6 (c), on the space of all
finite types, the vote in which `b` needs unanimity has a Bayesian equilibrium which interim Pareto
dominates the mechanism that chooses `a` regardless of the types. The answer to the second question
is no: the vote with this equilibrium does not ex post Pareto dominate the constant mechanism. -/
theorem problem_10_c :
    ∃ σ : StrategyProfile (FiniteType SquareTypes) fun _ => Bool,
      IsBayesianEquilibrium squareUtility (finiteTypes squareTypes_nonempty) unanimityVote σ ∧
      RanksAbove (interimParetoWelfare squareUtility) (finiteTypes squareTypes_nonempty)
        unanimityVote σ constantMechanism (truthfulReduced (finiteTypes squareTypes_nonempty)) ∧
      ¬ RanksAbove (exPostParetoWelfare squareUtility) (finiteTypes squareTypes_nonempty)
        unanimityVote σ constantMechanism (truthfulReduced (finiteTypes squareTypes_nonempty)) := by
  refine problem_10_c_general finiteTypes_isLocallyFinite finiteTypes_isBeliefComplete
    (z := fun i => toFiniteType (singletonSpace fun _ => squareExtreme) i 0) (fun i => rfl) ?_
  intro i η hη
  rw [finiteTypes_belief, mem_support_map] at hη
  obtain ⟨ζ, -, rfl⟩ := hη
  exact funext fun j => congrArg _ (Subsingleton.elim _ _)

end Borgers.RobustDesign
