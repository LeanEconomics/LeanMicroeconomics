/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.Machines
import ORMixedCorrelatedEvolutionary.MixedExtension
import MWGMarketPower.FolkTheorem
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Trigger strategies: Nash folk theorems (O&R §8.5, pp. 143-146)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.5 "Trigger Strategies: Nash
Folk Theorems" (pp. 143-146). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Minmax payoffs and punishments
* `def_8_5_b`: player `i`'s minmax payoff `vᵢ = min_{a₋ᵢ} max_{aᵢ} uᵢ(a₋ᵢ, aᵢ)` (143.2) is MWG's
  `minimaxValue u i` (the infimum over full profiles of the best-reply value
  `bestReplyValue u i x`, which ignores `xᵢ`: `bestReplyValue_update_self`); for finite games the
  minimum and maximum are attained (`exists_isMinmaxProfile`, `exists_isBestResp`).
* `IsEnforceable`, `IsStrictlyEnforceable` and the outcome versions (`def_8_5_c`); `punish u j`
  (a profile whose `-j` part is a minmaximiser `p₋ⱼ`) and `bestResp u i x` (`bᵢ(x₋ᵢ)`,
  `def_8_5_d`), with the bridge `isBestResp_iff_mem_bestResponse` to project 01's `Bᵢ`.
* `claim_8_5_e`: minmaximisers and best responses depend only on the preferences.
* `claim_8_5_f`: with mixed punishments (project 02) the minmax payoff can only fall
  (`mixedMinmax_le_minimaxValue`), strictly in Matching Pennies (pure `1`, mixed `≤ 0`).

## Feasible payoffs and cycles
* `isFeasible_iff_nat`: rational weights `αₐ = βₐ/γ` with integers `βₐ`; `claim_8_5_a`: the
  path repeating a cycle with `βₐ` copies of every `a` has limit of means payoff profile
  `w = ∑ₐ (βₐ/γ)u(a)` (`hasLoMPayoff_periodic`).

## Nash folk theorems
* Proposition 144.1 (`proposition_144_1_lom`, `proposition_144_1_disc`): Nash equilibrium payoff
  profiles are enforceable; the subgame perfect version at every history (`minimax_le_discPayoff`)
  is derived from MWG's `minimax_le_spne_value` through the bridge `isSPE_disc_iff_isRepeatedSPNE`.
* Exercise 144.2 (`exercise_144_2`): against any machine of player 2, the machine that copies
  player 2's machine and best-responds to its output gives player 1 at least `v₁` every period.
* The trigger profile `trigger u p` supporting a target path `p` (first single deviant `j ≠ i`
  punished by `p₋ⱼ` forever); `trigger_isNE_lom` (for any target path with limit of means
  payoffs `w ≥ v`), Proposition 144.3 (`proposition_144_3`), Exercise 145.1 (`triggerMachine`,
  `exercise_145_1`), Proposition 145.2 (`proposition_145_2`, with the uniform Abelian limit
  `periodic_disc_uniform`).
* `claim_8_5_g_printed_false` and the corrected inclusions `claim_8_5_g`.
* Claims 8.5 (i)-(k) on `G₁` (the Prisoner's Dilemma) and `G₂` (Figure 146.1): `claim_8_5_i`,
  `claim_8_5_j`, `claim_8_5_k` (the trigger profile `gTwoTrigger` is a Nash equilibrium but not
  subgame perfect), and Exercise 146.1 (`exercise_146_1`, via `minimax_le_discPayoff` at the
  history after player 2's deviation).
* Cross-check with MWG's two-player `folk_theorem`: `proposition_145_2_mwg` (an SPE, hence a Nash
  equilibrium, with payoff profile exactly `w`, for positive real weights).
* Claim 8.5 (h) (other strategies, e.g. those of Proposition 146.2, also prove Proposition 144.3)
  is in the next module.

Departures: the trigger strategy measures deviations against the target path also during a
punishment, and "a single player other than `i` deviated" is read as "exactly one player
deviated, and he is not `i`" (corrections file).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Minmax payoffs (143.2) -/

/-- The best-reply value `max_{aᵢ} uᵢ(x₋ᵢ, aᵢ)` does not depend on `xᵢ`. -/
theorem bestReplyValue_update_self [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι)
    (x : Profile A) (b : A i) :
    bestReplyValue u i (Function.update x i b) = bestReplyValue u i x := by
  simp only [bestReplyValue, Function.update_idem]

/-- `a` is a best response of player `i` to `x₋ᵢ` (payoff form). -/
def IsBestResp [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) (a : A i) : Prop :=
  ∀ b, u i (Function.update x i b) ≤ u i (Function.update x i a)

/-- A best response attains the best-reply value. -/
theorem bestReplyValue_eq_of_isBestResp [DecidableEq ι] {u : ι → Profile A → ℝ} {i : ι}
    {x : Profile A} {a : A i} (ha : IsBestResp u i x a) :
    bestReplyValue u i x = u i (Function.update x i a) :=
  have : Nonempty (A i) := ⟨a⟩
  le_antisymm (ciSup_le ha) (le_ciSup (f := fun b => u i (Function.update x i b))
    ⟨u i (Function.update x i a), by rintro _ ⟨b, rfl⟩; exact ha b⟩ a)

/-- In a finite game every `x₋ᵢ` has a best response. -/
theorem exists_isBestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : ∃ a, IsBestResp u i x a := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun b => u i (Function.update x i b)
  exact ⟨a, ha⟩

/-- **Definition** (O&R, §8.5, p. 144). `bᵢ(x₋ᵢ)`: a chosen best response of player `i`. -/
noncomputable def bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : A i :=
  Classical.choose (exists_isBestResp u i x)

theorem isBestResp_bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) : IsBestResp u i x (bestResp u i x) :=
  Classical.choose_spec (exists_isBestResp u i x)

/-- Playing `bᵢ(x₋ᵢ)` against `x₋ᵢ` yields the best-reply value. -/
theorem u_update_bestResp [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) (x : Profile A) :
    u i (Function.update x i (bestResp u i x)) = bestReplyValue u i x :=
  (bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i x)).symm

/-- Bridge to project 01: `a` is a best response in the payoff sense iff `a ∈ Bᵢ(x₋ᵢ)` in the
strategic game `⟨N, (Aᵢ), (≿ᵢ)⟩` represented by `u`. -/
theorem isBestResp_iff_mem_bestResponse [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι)
    (x : Profile A) (a : A i) :
    IsBestResp u i x a ↔ a ∈ (StrategicGame.ofPayoff ⟨u⟩).bestResponse i (others x i) := by
  rw [StrategicGame.mem_bestResponse_iff_update]
  rfl

/-- With payoffs bounded by `M`, the minmax payoff is at most every best-reply value. -/
theorem minimaxValue_le_bestReplyValue [DecidableEq ι] {u : ι → Profile A → ℝ} {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (i : ι) (x : Profile A) :
    minimaxValue u i ≤ bestReplyValue u i x :=
  ciInf_le ⟨-M, fun _ ⟨y, hy⟩ => hy ▸ bestReplyValue_ge hu i y⟩ x

/-- `p` attains the minimum in (143.2) (its `-i` part is a minmaximiser `p₋ᵢ`). -/
def IsMinmaxProfile [DecidableEq ι] (u : ι → Profile A → ℝ) (i : ι) (p : Profile A) : Prop :=
  ∀ x, bestReplyValue u i p ≤ bestReplyValue u i x

/-- In a finite game the minimum in (143.2) is attained. -/
theorem exists_isMinmaxProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι) : ∃ p, IsMinmaxProfile u i p :=
  Finite.exists_min (bestReplyValue u i)

/-- A minmax profile attains the minmax payoff (bounded payoffs). -/
theorem bestReplyValue_eq_of_isMinmaxProfile [DecidableEq ι] {u : ι → Profile A → ℝ} {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) {i : ι} {p : Profile A} (hp : IsMinmaxProfile u i p) :
    bestReplyValue u i p = minimaxValue u i :=
  le_antisymm (by have : Nonempty (Profile A) := ⟨p⟩; exact le_ciInf hp)
    (minimaxValue_le_bestReplyValue hu i p)

/-- **Definition** (O&R, §8.5, p. 143, (143.2)). Player `i`'s minmax payoff
`vᵢ = min_{a₋ᵢ ∈ A₋ᵢ} max_{aᵢ ∈ Aᵢ} uᵢ(a₋ᵢ, aᵢ)` is MWG's (pure) `minimaxValue u i`; in a finite
game the minimum is attained at some `p` and the maximum against `p₋ᵢ` at some `aᵢ`. The
minimisation over full profiles is a minimisation over `A₋ᵢ` (`bestReplyValue_update_self`). -/
theorem def_8_5_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (i : ι) :
    minimaxValue u i = (⨅ x : Profile A, ⨆ a : A i, u i (Function.update x i a)) ∧
      ∃ p a, (∀ x b, u i (Function.update p i b) ≤ bestReplyValue u i x) ∧
        u i (Function.update p i a) = minimaxValue u i := by
  refine ⟨rfl, ?_⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
  obtain ⟨a, ha⟩ := exists_isBestResp u i p
  refine ⟨p, a, fun x b => (ha b).trans ?_, ?_⟩
  · rw [← bestReplyValue_eq_of_isBestResp ha]
    exact hp x
  · rw [← bestReplyValue_eq_of_isBestResp ha, bestReplyValue_eq_of_isMinmaxProfile hM hp]

/-- **Definition** (O&R, §8.5, p. 143). `w` is *enforceable* if `wᵢ ≥ vᵢ` for all `i`. -/
def IsEnforceable [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, minimaxValue u i ≤ w i

/-- **Definition** (O&R, §8.5, p. 143). `w` is *strictly enforceable* if `wᵢ > vᵢ` for all
`i`. -/
def IsStrictlyEnforceable [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, minimaxValue u i < w i

/-- **Definition** (O&R, §8.5, p. 143). An outcome `a` is (strictly) enforceable if `u(a)` is. -/
def IsEnforceableOutcome [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) : Prop :=
  IsEnforceable u (payoffVec u a)

/-- **Definition** (O&R, §8.5, p. 143). A strictly enforceable outcome. -/
def IsStrictlyEnforceableOutcome [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) :
    Prop :=
  IsStrictlyEnforceable u (payoffVec u a)

/-- **Definition** (O&R, §8.5, p. 143; footnote 1: "individually rational" in much of the
literature). Strict enforceability implies enforceability, and an outcome is (strictly)
enforceable iff `uᵢ(a) ≥ vᵢ` (`> vᵢ`) for all `i`. -/
theorem def_8_5_c [DecidableEq ι] (u : ι → Profile A → ℝ) (w : ι → ℝ) (a : Profile A) :
    (IsStrictlyEnforceable u w → IsEnforceable u w) ∧
      (IsEnforceableOutcome u a ↔ ∀ i, minimaxValue u i ≤ u i a) ∧
      (IsStrictlyEnforceableOutcome u a ↔ ∀ i, minimaxValue u i < u i a) :=
  ⟨fun h i => (h i).le, Iff.rfl, Iff.rfl⟩

/-- `punish u j`: a profile whose `-j` part is the punishment `p₋ⱼ` of player `j` (a solution of
(143.2) for `j`); its `j` component is irrelevant. -/
noncomputable def punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) : Profile A :=
  Classical.choose (exists_isMinmaxProfile u j)

theorem isMinmaxProfile_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (j : ι) : IsMinmaxProfile u j (punish u j) :=
  Classical.choose_spec (exists_isMinmaxProfile u j)

/-- Against the punishment `p₋ⱼ`, every action of `j` yields at most `vⱼ`. -/
theorem u_update_punish_le [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) (b : A j) :
    u j (Function.update (punish u j) j b) ≤ minimaxValue u j := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [← bestReplyValue_eq_of_isMinmaxProfile hM (isMinmaxProfile_punish u j)]
  exact le_bestReplyValue hM j _ b

/-- **Definition** (O&R, §8.5, pp. 143-144). `p₋ⱼ` holds player `j` down to `vⱼ` whatever he
does, and no other punishment does better: `p₋ⱼ` is the most severe punishment; `bᵢ(x₋ᵢ)` is a
best response, which attains `max_{aᵢ} uᵢ(x₋ᵢ, aᵢ)`. -/
theorem def_8_5_d [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (j : ι) (x : Profile A) :
    (∀ b, u j (Function.update (punish u j) j b) ≤ minimaxValue u j) ∧
      minimaxValue u j ≤ u j (Function.update x j (bestResp u j x)) ∧
      bestResp u j x ∈ (StrategicGame.ofPayoff ⟨u⟩).bestResponse j (others x j) := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  refine ⟨u_update_punish_le u j, ?_, (isBestResp_iff_mem_bestResponse u j x _).1
    (isBestResp_bestResp u j x)⟩
  rw [u_update_bestResp u j x]
  exact minimaxValue_le_bestReplyValue hM j x

/-- **Claim** (O&R, §8.5, p. 144). `p₋ᵢ` and `bᵢ` depend only on the players' preferences over
`A`, not on the payoff representations: if `uᵢ` and `u'ᵢ` represent the same ordering, they
have the same best responses and the same solutions of (143.2). (The value `vᵢ` itself depends
on the representation.) -/
theorem claim_8_5_e [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u u' : ι → Profile A → ℝ} {i : ι} (hrep : ∀ a b, u i a ≤ u i b ↔ u' i a ≤ u' i b) :
    (∀ x a, IsBestResp u i x a ↔ IsBestResp u' i x a) ∧
      ∀ p, IsMinmaxProfile u i p ↔ IsMinmaxProfile u' i p := by
  have hb : ∀ x a, IsBestResp u i x a ↔ IsBestResp u' i x a :=
    fun x a => forall_congr' fun b => hrep _ _
  refine ⟨hb, fun p => forall_congr' fun x => ?_⟩
  rw [bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i x),
    bestReplyValue_eq_of_isBestResp (isBestResp_bestResp u i p),
    bestReplyValue_eq_of_isBestResp ((hb x _).1 (isBestResp_bestResp u i x)),
    bestReplyValue_eq_of_isBestResp ((hb p _).1 (isBestResp_bestResp u i p))]
  exact hrep _ _

/-! ## Mixed punishments (claim 8.5 (f)) -/

open OR.MixedCorrelatedEvolutionary in
/-- The mixed minmax payoff `min_{α₋ᵢ} max_{aᵢ} Uᵢ(α₋ᵢ, aᵢ)` (punishers randomise
independently; project 02's mixed profiles and expected payoffs). -/
noncomputable def mixedMinmax [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → Profile A → ℝ) (i : ι) : ℝ :=
  ⨅ α : MixedProfile A, ⨆ a : A i, expectedPayoff ⟨u⟩ (Function.update α i (degenerate a)) i

open OR.MixedCorrelatedEvolutionary in
/-- The mixed minmax payoff is at most the value of any mixed punishment. -/
theorem mixedMinmax_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι)
    (α : MixedProfile A) :
    mixedMinmax u i ≤ ⨆ a : A i, expectedPayoff ⟨u⟩ (Function.update α i (degenerate a)) i := by
  have hK : ∀ β : MixedProfile A, |expectedPayoff ⟨u⟩ β i| ≤ ∑ s, |u i s| := fun β =>
    MWG.SimultaneousMoveGames.abs_mixedPayoff_le _ (isMixedProfile_mixedVals β) i
  refine ciInf_le ⟨-∑ s, |u i s|, ?_⟩ α
  rintro _ ⟨β, rfl⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (A i))
  refine (neg_le_of_abs_le (hK _)).trans (le_ciSup (f := fun a =>
    expectedPayoff ⟨u⟩ (Function.update β i (degenerate a)) i) ⟨∑ s, |u i s|, ?_⟩ a₀)
  rintro _ ⟨a, rfl⟩
  exact (le_abs_self _).trans (hK _)

open OR.MixedCorrelatedEvolutionary in
/-- With randomised punishments the minmax payoff can only fall: `mixed vᵢ ≤ vᵢ` (a pure
punishment is a degenerate mixed one). -/
theorem mixedMinmax_le_minimaxValue [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (i : ι) :
    mixedMinmax u i ≤ minimaxValue u i := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
  refine (mixedMinmax_le u i (fun j => degenerate (p j))).trans (le_of_eq ?_)
  rw [← bestReplyValue_eq_of_isMinmaxProfile hM hp]
  unfold bestReplyValue
  congr 1
  funext a
  exact expectedPayoff_degenerate_update ⟨u⟩ p i a i

/-- Matching Pennies payoffs (project 01, Figure 17.3). -/
def mpU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ := matchingPenniesPayoff.payoff

/-- The uniform mixed strategy on `Fin 2`. -/
noncomputable def halfMixed : OR.MixedCorrelatedEvolutionary.MixedStrategy (Fin 2) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

open OR.MixedCorrelatedEvolutionary in
/-- **Claim** (O&R, §8.5, p. 144). Punishments are restricted to be deterministic; allowing the
punishers to randomise changes the enforceable payoffs. In general the mixed minmax payoff is
at most the pure one (`mixedMinmax_le_minimaxValue`); in Matching Pennies player 1's pure minmax
payoff is `1` but player 2's uniform randomisation holds him to `0`, so the mixed minmax payoff
is `≤ 0 < 1`. (The remark that randomisation does not change "the structure of the set of
equilibria" is verbal.) -/
theorem claim_8_5_f :
    minimaxValue mpU 0 = 1 ∧ mixedMinmax mpU 0 ≤ 0 ∧ mixedMinmax mpU 0 < minimaxValue mpU 0 := by
  have hbr : ∀ x, bestReplyValue mpU 0 x = 1 := by
    intro x
    have hx : ∀ b, Function.update x 0 b = prof2 b (x 1) := fun b => by
      rw [eq_prof2 x, update_prof2_zero]; rfl
    have hbest : IsBestResp mpU 0 x (x 1) := fun b => by
      simp only [mpU, hx, (matchingPenniesPayoff_apply _ _).1]
      split_ifs <;> norm_num
    rw [bestReplyValue_eq_of_isBestResp hbest, mpU, hx, (matchingPenniesPayoff_apply _ _).1]
    simp
  have h1 : minimaxValue mpU 0 = 1 := by
    simp only [minimaxValue, hbr, ciInf_const]
  have h2 : mixedMinmax mpU 0 ≤ 0 := by
    refine (mixedMinmax_le mpU 0 (fun _ => halfMixed)).trans (le_of_eq ?_)
    have hE : ∀ a : Fin 2, expectedPayoff ⟨mpU⟩
        (Function.update (fun _ => halfMixed) 0 (degenerate a)) 0 = 0 := by
      intro a
      have he : Function.update (fun _ : Fin 2 => halfMixed) 0 (degenerate a) =
          Function.update (fun j => degenerate
            ((prof2 a 0 : Profile (fun _ : Fin 2 => Fin 2)) j)) 1 halfMixed := by
        funext j
        fin_cases j <;> rfl
      rw [he, expectedPayoff_update_eq_sum]
      simp only [expectedPayoff_degenerate_update, Fin.sum_univ_two, update_prof2_one, mpU,
        (matchingPenniesPayoff_apply _ _).1, halfMixed]
      fin_cases a <;> norm_num
    simp only [hE, ciSup_const]
  exact ⟨h1, h2, by linarith⟩

/-! ## Feasible payoff profiles as cycle averages (claim 8.5 (a)) -/

/-- **Definition** (O&R, §8.5, p. 143). A feasible payoff profile has integer weights: `w` is
feasible iff `w = ∑ₐ (βₐ/γ) u(a)` for some natural numbers `βₐ` with `γ = ∑ₐ βₐ > 0`. -/
theorem isFeasible_iff_nat [Fintype (Profile A)] (u : ι → Profile A → ℝ) (w : ι → ℝ) :
    IsFeasible u w ↔ ∃ β : Profile A → ℕ, 0 < ∑ a, β a ∧
      ∀ i, w i = ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a := by
  constructor
  · rintro ⟨α, hα0, hα1, hw⟩
    set D : ℕ := ∏ a, (α a).den with hD
    have hDpos : 0 < D := Finset.prod_pos fun a _ => (α a).den_pos
    set β : Profile A → ℕ := fun a => (α a).num.toNat * (D / (α a).den) with hβ
    have hβq : ∀ a, (β a : ℚ) = α a * D := by
      intro a
      have hdvd : (α a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
      have hnum : (((α a).num.toNat : ℤ) : ℚ) = (α a).num := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hα0 a))]
      have hcancel : ((D / (α a).den : ℕ) : ℚ) * (α a).den = D := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden : ((α a).den : ℚ) ≠ 0 := by exact_mod_cast (α a).den_ne_zero
      simp only [hβ, Nat.cast_mul]
      rw [← Int.cast_natCast, hnum]
      conv_rhs => rw [← Rat.num_div_den (α a)]
      field_simp
      linear_combination ((α a).num : ℚ) * hcancel
    have hsum : ((∑ b, β b : ℕ) : ℚ) = D := by
      push_cast
      simp only [hβq, ← Finset.sum_mul, hα1, one_mul]
    have hsumN : ∑ b, β b = D := by exact_mod_cast hsum
    refine ⟨β, hsumN ▸ hDpos, fun i => ?_⟩
    rw [hw i]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hq : α a = (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ) := by
      rw [hsum, hβq, mul_div_assoc, div_self (by exact_mod_cast hDpos.ne'), mul_one]
    rw [hq]
    push_cast
    ring
  · rintro ⟨β, hpos, hw⟩
    refine ⟨fun a => (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ), fun a => by positivity, ?_, fun i => ?_⟩
    · have hne : ((∑ b, β b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      change ∑ a, (β a : ℚ) / ((∑ b, β b : ℕ) : ℚ) = 1
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self hne]
    · rw [hw i]
      push_cast
      rfl

/-- The path repeating the cycle `c` of length `γ`: `cyclePath hγ c t = c (t mod γ)`. -/
def cyclePath {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (t : ℕ) : Profile A :=
  c ⟨t % γ, Nat.mod_lt t hγ⟩

theorem cyclePath_add {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (t : ℕ) :
    cyclePath hγ c (t + γ) = cyclePath hγ c t := by
  simp [cyclePath]

/-- Sums over a period of the cycle path are sums over the cycle. -/
theorem sum_range_cyclePath {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (f : Profile A → ℝ) :
    ∑ t ∈ Finset.range γ, f (cyclePath hγ c t) = ∑ k, f (c k) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [cyclePath, Nat.mod_eq_of_lt k.2]

/-- Partial sums of a periodic sequence over whole periods. -/
theorem sum_range_mul_periodic {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (q : ℕ) :
    ∑ t ∈ Finset.range (q * γ), e t = q * ∑ t ∈ Finset.range γ, e t := by
  have hshift : ∀ q x, e (q * γ + x) = e x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => intro x; rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [hshift]
    push_cast
    ring

/-- **Cesàro limit of a periodic stream**: a bounded stream with period `γ > 0` has limit of
means payoff equal to its average over one period. -/
theorem hasLoMPayoff_periodic {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t)
    {B : ℝ} (hB : ∀ t, |e t| ≤ B) :
    HasLoMPayoff e ((∑ t ∈ Finset.range γ, e t) / γ) := by
  set S := ∑ t ∈ Finset.range γ, e t with hS
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hSB : |S| ≤ γ * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hB t).trans ?_
    simp
  have hRB : ∀ r, |∑ t ∈ Finset.range r, e t| ≤ r * B := by
    intro r
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hB t).trans ?_
    simp
  unfold HasLoMPayoff
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * γ * B))
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hdecomp : ∑ t ∈ Finset.range T, e t =
      (T / γ : ℕ) * S + ∑ t ∈ Finset.range (T % γ), e t := by
    conv_lhs => rw [← Nat.div_add_mod T γ, mul_comm, Finset.sum_range_add]
    rw [sum_range_mul_periodic he]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hshift : ∀ q x, e (q * γ + x) = e x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => intro x; rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]
    exact hshift _ x
  have hTeq : (T : ℝ) = (T / γ : ℕ) * γ + (T % γ : ℕ) := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod T γ).symm)
  have hr : ((T % γ : ℕ) : ℝ) ≤ γ := by exact_mod_cast (Nat.mod_lt T hγ).le
  set R := ∑ t ∈ Finset.range (T % γ), e t
  have hkey : (∑ t ∈ Finset.range T, e t) / T - S / γ =
      (R * γ - S * (T % γ : ℕ)) / (T * γ) := by
    rw [hdecomp]
    field_simp
    rw [hTeq]
    ring
  rw [Real.norm_eq_abs, hkey, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T * γ),
    div_le_div_iff₀ (by positivity) hTR]
  have h1 : |R * γ - S * (T % γ : ℕ)| ≤ |R| * γ + |S| * γ := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hγR]
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (T % γ))]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have h2 : |R| ≤ γ * B := (hRB _).trans (mul_le_mul_of_nonneg_right hr hB0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hTR.le, mul_le_mul_of_nonneg_right h2 hγR.le,
    mul_le_mul_of_nonneg_right hSB hγR.le]

/-- A cycle containing `βₐ` copies of every outcome `a`, of length `γ = ∑ₐ βₐ`: sums over the
cycle are `∑ₐ βₐ f(a)`. -/
theorem exists_cycle [Fintype (Profile A)] (β : Profile A → ℕ) :
    ∃ c : Fin (∑ a, β a) → Profile A, ∀ f : Profile A → ℝ, ∑ k, f (c k) = ∑ a, (β a : ℝ) * f a := by
  have hcard : Fintype.card (Sigma fun a => Fin (β a)) = ∑ a, β a := by simp
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun k => (e.symm k).1, fun f => ?_⟩
  rw [Equiv.sum_comp e.symm (fun p => f p.1), Fintype.sum_sigma]
  simp

open Classical in
/-- **Claim** (O&R, §8.5, p. 143). Let `w = ∑ₐ (βₐ/γ) u(a)` with integers `βₐ ≥ 0` and
`γ = ∑ₐ βₐ > 0`. The cycle of length `γ` containing `βₐ` repetitions of each `a` has average
payoff profile `w`, and the outcome path repeating it indefinitely has limit of means payoff
profile `w`. -/
theorem claim_8_5_a [Fintype (Profile A)] (u : ι → Profile A → ℝ) (β : Profile A → ℕ)
    (hγ : 0 < ∑ a, β a) :
    ∃ c : Fin (∑ a, β a) → Profile A,
      (∀ a, ∑ k, (if c k = a then (1 : ℝ) else 0) = β a) ∧
      (∀ i, (∑ k, u i (c k)) / ((∑ a, β a : ℕ) : ℝ) =
        ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) ∧
      IsLoMPayoffProfile (fun t i => u i (cyclePath hγ c t))
        (fun i => ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) := by
  classical
  obtain ⟨c, hc⟩ := exists_cycle β
  have havg : ∀ i, (∑ k, u i (c k)) / ((∑ a, β a : ℕ) : ℝ) =
      ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a := by
    intro i
    rw [hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  refine ⟨c, fun a => ?_, havg, fun i => ?_⟩
  · rw [hc (fun b => if b = a then (1 : ℝ) else 0)]
    simp
  · obtain ⟨M, hM⟩ : ∃ M, ∀ a, |u i a| ≤ M :=
      ⟨∑ a, |u i a|, fun a => Finset.single_le_sum (f := fun a => |u i a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)⟩
    have h := hasLoMPayoff_periodic hγ (e := fun t => u i (cyclePath hγ c t))
      (fun t => by simp only [cyclePath_add]) (fun t => hM _)
    rw [sum_range_cyclePath hγ c (u i), havg] at h
    exact h

/-! ## Proposition 144.1: Nash equilibrium payoffs are enforceable -/

/-- A unilateral deviation changes only the deviant's action. -/
theorem play_update [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i) (h : RHist A) :
    play (Function.update s i τ) h = Function.update (play s h) i (τ h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [play]
  · simp [play, Function.update_of_ne hj]

/-- A stream bounded below by `c` has discounted payoff at least `c`. -/
theorem le_discPayoff {δ c : ℝ} {d : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hd : BoundedStream d)
    (hc : ∀ t, c ≤ d t) : c ≤ discPayoff δ d := by
  conv_lhs => rw [← discPayoff_const h0 h1 c]
  unfold discPayoff
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hc t) (pow_nonneg h0 t))
    (summable_disc (boundedStream_const c) h0 h1) (summable_disc hd h0 h1)

/-- The deviation `s'ᵢ(h) = bᵢ(s₋ᵢ(h))` of the proof of Proposition 144.1 gives player `i` at
least `vᵢ` in every period. -/
theorem minimaxValue_le_stream_bestResp [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) (h : RHist A)
    (t : ℕ) :
    minimaxValue u i ≤
      stream u (Function.update s i (fun g => bestResp u i (play s g))) h i t := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  simp only [stream, pathFrom, play_update]
  rw [u_update_bestResp u i]
  exact minimaxValue_le_bestReplyValue hM i _

/-- A stream bounded below by `c` has all its averages (from `T = 1` on) at least `c`. -/
theorem le_avg_of_forall_le {d : ℕ → ℝ} {c : ℝ} (hc : ∀ t, c ≤ d t) {T : ℕ} (hT : 1 ≤ T) :
    c ≤ (∑ t ∈ Finset.range T, d t) / T := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hTR]
  calc c * T = ∑ _t ∈ Finset.range T, c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun t _ => hc t

/-- **Proposition 144.1** (O&R, p. 144), limit of means. Every Nash equilibrium payoff profile
`w` of the limit of means infinitely repeated game of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is
enforceable: `wᵢ ≥ vᵢ` for all `i` (the deviation `s'ᵢ(h) = bᵢ(s₋ᵢ(h))` gives `≥ vᵢ` in every
period). -/
theorem proposition_144_1_lom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {s : RProfile A} {w : ι → ℝ}
    (hs : IsNE lomPrefers u s) (hw : HasLoMValue u s w) : IsEnforceable u w := by
  intro i
  by_contra hlt
  rw [not_le] at hlt
  apply hs i (fun g => bestResp u i (play s g))
  have hge := minimaxValue_le_stream_bestResp u s i []
  set v := minimaxValue u i
  have he : HasLoMPayoff (stream u s [] i) (w i) := hw i
  refine ⟨(v - w i) / 2, by linarith, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    (tendsto_order.1 he).2 (w i + (v - w i) / 2) (by linarith)] with T hT hTe
  rw [avg_sub]
  have := le_avg_of_forall_le hge hT
  linarith

/-- **Proposition 144.1** (O&R, p. 144), discounting. For every `δ` (the book: `δ ∈ (0, 1)`;
here `0 ≤ δ < 1`), the payoff profile of every Nash equilibrium of the δ-discounted infinitely
repeated game of a finite game is enforceable. -/
theorem proposition_144_1_disc [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {s : RProfile A} (hs : IsNE (discPrefers δ) u s) :
    IsEnforceable u (fun i => discValue δ u s i) := by
  intro i
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  refine le_trans ?_
    ((isNE_disc_iff_discValue hM h0 h1 s).1 hs i (fun g => bestResp u i (play s g)))
  exact le_discPayoff h0 h1 (boundedStream_stream hM _ _ _)
    (minimaxValue_le_stream_bestResp u s i [])

/-- Proposition 144.1 for subgame perfect equilibria at every history (used in Exercise 146.1),
from MWG's `minimax_le_spne_value` through the bridge `isSPE_disc_iff_isRepeatedSPNE`: after
every history `h` the normalised discounted payoff of every player is at least `vᵢ`. Only
bounded payoffs are needed (MWG uses ε-best responses). -/
theorem minimax_le_discPayoff [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {s : RProfile A}
    (hs : IsSPE (discPrefers δ) u s) (h : RHist A) (i : ι) :
    minimaxValue u i ≤ discPayoff δ (stream u s h i) := by
  have := minimax_le_spne_value h0 h1 hu ((isSPE_disc_iff_isRepeatedSPNE hu h0 h1 s).1 hs) i
    h.reverse
  rwa [osValue_toOS] at this

/-! ## Exercise 144.2 -/

/-- **Exercise 144.2** (O&R, p. 144). In a two-player infinitely repeated game, for every machine
`M₂` of player 2 there is a machine `M₁` of player 1 (with the same states: it tracks `M₂`'s
state and plays a best response `b₁` to `M₂`'s output) that gives player 1 at least `v₁` in
every period of the play of `(M₁, M₂)`; hence also a discounted payoff `≥ v₁` for every
`δ ∈ [0, 1)`, and a limit of means payoff `≥ v₁` whenever it exists. -/
theorem exercise_144_2 {A : Fin 2 → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {Q : Type*} (M₂ : RMachine A 1 Q) :
    ∃ M₁ : RMachine A 0 Q,
      (∀ t, minimaxValue u 0 ≤ u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t)) ∧
      (∀ δ, 0 ≤ δ → δ < 1 → minimaxValue u 0 ≤
        discPayoff δ (fun t => u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t))) ∧
      ∀ x, HasLoMPayoff (fun t => u 0 (runPath (prof2 (B := fun i => RMachine A i Q) M₁ M₂) t))
        x → minimaxValue u 0 ≤ x := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  let x₀ : Profile A := Classical.arbitrary _
  let M₁ : RMachine A 0 Q :=
    ⟨M₂.init, fun q => bestResp u 0 (Function.update x₀ 1 (M₂.out q)), M₂.trans⟩
  set MM := prof2 (B := fun i => RMachine A i Q) M₁ M₂ with hMM
  have hsame : ∀ t, runState MM t 0 = runState MM t 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [runState_succ]
      simp only [jointStep]
      rw [ih]
      rfl
  have hper : ∀ t, minimaxValue u 0 ≤ u 0 (runPath MM t) := by
    intro t
    set y := Function.update x₀ 1 (M₂.out (runState MM t 1))
    have hpath : runPath MM t = Function.update y 0 (bestResp u 0 y) := by
      funext j
      fin_cases j
      · change M₁.out (runState MM t 0) = Function.update y 0 (bestResp u 0 y) 0
        rw [hsame t]
        simp [M₁, y]
      · simp [runPath, jointOut, MM, y]
    rw [hpath, u_update_bestResp u 0 y]
    exact minimaxValue_le_bestReplyValue hM 0 _
  refine ⟨M₁, hper, fun δ h0 h1 => le_discPayoff h0 h1 ⟨M, fun t => hM _ _⟩ hper,
    fun x hx => ge_of_tendsto hx ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  exact le_avg_of_forall_le hper hT

/-! ## Trigger strategies (proof of Proposition 144.3) -/

open Classical in
/-- `soleDeviant i b a = some j` iff, measured against the target profile `b`, exactly one player
deviated in `a`, namely `j`, and `j ≠ i` ("a single player other than `i` deviated", O&R,
p. 145, in the reading fixed in the corrections). -/
noncomputable def soleDeviant (i : ι) (b a : Profile A) : Option ι :=
  if h : ∃ j, j ≠ i ∧ a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k then some (Classical.choose h) else none

theorem soleDeviant_self (i : ι) (b : Profile A) : soleDeviant i b b = none := by
  unfold soleDeviant
  split_ifs with h
  · obtain ⟨j, -, hj, -⟩ := h
    exact absurd rfl hj
  · rfl

theorem soleDeviant_eq_some {i j : ι} {b a : Profile A} (hji : j ≠ i) (hj : a j ≠ b j)
    (hk : ∀ k, k ≠ j → a k = b k) : soleDeviant i b a = some j := by
  have hex : ∃ j, j ≠ i ∧ a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := ⟨j, hji, hj, hk⟩
  unfold soleDeviant
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, -, hk'⟩ := Classical.choose_spec hex
  congr 1
  by_contra hne
  exact hj (hk' j (Ne.symm hne))

/-- The deviant of the first period `t' < |h|` of the history `h` in which a single player other
than `i` deviated from the target path `p` (`none` if there is no such period). -/
noncomputable def firstDev (p : ℕ → Profile A) (i : ι) (h : RHist A) : Option ι :=
  h.zipIdx.findSome? fun x => soleDeviant i (p x.2) x.1

theorem firstDev_nil (p : ℕ → Profile A) (i : ι) : firstDev p i [] = none := rfl

theorem firstDev_append (p : ℕ → Profile A) (i : ι) (h g : RHist A) :
    firstDev p i (h ++ g) =
      (firstDev p i h).or ((g.zipIdx h.length).findSome? fun x => soleDeviant i (p x.2) x.1) := by
  simp [firstDev, List.zipIdx_append]

theorem firstDev_append_singleton (p : ℕ → Profile A) (i : ι) (h : RHist A) (a : Profile A) :
    firstDev p i (h ++ [a]) = (firstDev p i h).or (soleDeviant i (p h.length) a) := by
  rw [firstDev_append]
  simp

theorem firstDev_append_of_eq_some {p : ℕ → Profile A} {i j : ι} {h : RHist A}
    (hj : firstDev p i h = some j) (g : RHist A) : firstDev p i (h ++ g) = some j := by
  rw [firstDev_append, hj]
  rfl

/-- Along the target path nobody deviates. -/
theorem firstDev_seqPrefix (p : ℕ → Profile A) (i : ι) (t : ℕ) :
    firstDev p i (seqPrefix p t) = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [seqPrefix_succ, firstDev_append_singleton, ih, length_seqPrefix, soleDeviant_self]
    rfl

/-- **The trigger strategy profile** of the proof of Proposition 144.3 (O&R, p. 145), for a target
outcome path `p`: player `i` plays `pᵗᵢ` in period `t` unless in some earlier period a single
player `j` other than `i` deviated from the target, in which case he plays `(p₋ⱼ)ᵢ` for `j` the
deviant of the first such period. -/
noncomputable def trigger [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) : RProfile A :=
  fun i h => (firstDev p i h).elim (p h.length i) fun j => punish u j i

/-- The trigger profile follows its target path. -/
theorem outcome_trigger [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) : outcome (trigger u p) = p := by
  have key : ∀ t, histFrom (trigger u p) [] t = seqPrefix p t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [histFrom_succ', ih, seqPrefix_succ]
      congr 2
      funext i
      change trigger u p i (histFrom (trigger u p) [] t) = p t i
      rw [ih]
      simp [trigger, firstDev_seqPrefix]
  funext t
  funext i
  change trigger u p i (histFrom (trigger u p) [] t) = p t i
  rw [key]
  simp [trigger, firstDev_seqPrefix]

/-- **Deviations from the trigger profile.** If player `j` deviates (strategy `τ`), then either
the outcome path is still the target path, or there is a first period `t₀` before which the path
is the target path, and from period `t₀ + 1` on every other player punishes `j`, so that `j`
receives at most `vⱼ` in every period after `t₀`. -/
theorem trigger_deviation [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (j : ι) (τ : RStrategy A j) :
    (∀ t, outcome (Function.update (trigger u p) j τ) t = p t) ∨
      ∃ t₀, (∀ k, k < t₀ → outcome (Function.update (trigger u p) j τ) k = p k) ∧
        ∀ t, t₀ < t → u j (outcome (Function.update (trigger u p) j τ) t) ≤ minimaxValue u j := by
  set s' := Function.update (trigger u p) j τ with hs'
  set x := outcome s' with hx
  have hhist : ∀ t, histFrom s' [] t = seqPrefix x t := fun t => by
    rw [histFrom_eq]
    rfl
  have hother : ∀ t i, i ≠ j → x t i = trigger u p i (seqPrefix x t) := by
    intro t i hij
    change s' i (histFrom s' [] t) = _
    rw [hhist, hs', Function.update_of_ne hij]
  -- before the first deviation the others follow the target
  have hclean : ∀ t, (∀ k, k < t → x k = p k) → ∀ i, i ≠ j → x t i = p t i := by
    intro t ht i hij
    have hpre : seqPrefix x t = seqPrefix p t := by
      unfold seqPrefix
      refine List.map_congr_left fun k hk => ht k (List.mem_range.1 hk)
    rw [hother t i hij, hpre]
    simp [trigger, firstDev_seqPrefix]
  by_cases hall : ∀ t, x t = p t
  · exact Or.inl hall
  · right
    simp only [not_forall] at hall
    classical
    let t₀ := Nat.find hall
    have ht₀ : x t₀ ≠ p t₀ := Nat.find_spec hall
    have hbefore : ∀ k, k < t₀ → x k = p k := fun k hk => by
      by_contra hne
      exact Nat.find_min hall hk hne
    refine ⟨t₀, hbefore, fun t ht => ?_⟩
    have hjdev : x t₀ j ≠ p t₀ j := by
      intro heq
      apply ht₀
      funext i
      by_cases hij : i = j
      · subst hij
        exact heq
      · exact hclean t₀ hbefore i hij
    -- every other player has `j` as the first single deviant from period `t₀ + 1` on
    have hfd : ∀ i, i ≠ j → firstDev p i (seqPrefix x t) = some j := by
      intro i hij
      obtain ⟨g, hg⟩ := seqPrefix_prefix x (Nat.succ_le_of_lt ht)
      rw [← hg, seqPrefix_succ]
      refine firstDev_append_of_eq_some ?_ g
      have hpre : seqPrefix x t₀ = seqPrefix p t₀ := by
        unfold seqPrefix
        refine List.map_congr_left fun k hk => hbefore k (List.mem_range.1 hk)
      rw [firstDev_append_singleton, hpre, firstDev_seqPrefix, length_seqPrefix,
        soleDeviant_eq_some (Ne.symm hij) hjdev (fun k hk => hclean t₀ hbefore k hk)]
      rfl
    have hxt : x t = Function.update (punish u j) j (x t j) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · rw [Function.update_of_ne hij, hother t i hij]
        simp [trigger, hfd i hij]
    rw [hxt]
    exact u_update_punish_le u j _

/-- A stream that is eventually at most `v` is not LoM-preferred to a stream with limit of means
payoff `w ≥ v`. -/
theorem not_lomPrefers_of_eventually_le {d e : ℕ → ℝ} {v w : ℝ} {N : ℕ}
    (hd : ∀ t, N ≤ t → d t ≤ v) (he : HasLoMPayoff e w) (hvw : v ≤ w) : ¬ lomPrefers d e := by
  rintro ⟨ε, hε, hev⟩
  set K := ∑ t ∈ Finset.range N, d t - N * v
  have hK := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat K)).2 (ε / 2) (by linarith)
  have he' := (tendsto_order.1 he).1 (w - ε / 2) (by linarith)
  obtain ⟨T, h1, h2, h3, hT⟩ :=
    (hev.and (hK.and (he'.and (Filter.eventually_ge_atTop (N + 1))))).exists
  have hTR : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hNT : N ≤ T := by omega
  have hsum : ∑ t ∈ Finset.range T, d t ≤ K + T * v := by
    rw [← Finset.sum_range_add_sum_Ico _ hNT]
    have : ∑ t ∈ Finset.Ico N T, d t ≤ ((T - N : ℕ) : ℝ) * v := by
      have := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico N T) => hd t (Finset.mem_Ico.1 ht).1
      simpa using this
    rw [Nat.cast_sub hNT] at this
    simp only [K]
    linarith
  rw [avg_sub] at h1
  have h4 : (∑ t ∈ Finset.range T, d t) / T ≤ K / T + v := by
    rw [div_add' _ _ _ hTR.ne', div_le_div_iff_of_pos_right hTR]
    linarith
  linarith

/-- The trigger profile supporting any target path `p` whose limit of means payoff profile `w`
exists and is enforceable is a Nash equilibrium of the limit of means repeated game with payoff
profile `w`. -/
theorem trigger_isNE_lom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p : ℕ → Profile A) {w : ι → ℝ}
    (hw : IsLoMPayoffProfile (fun t i => u i (p t)) w) (hwv : IsEnforceable u w) :
    IsNE lomPrefers u (trigger u p) ∧ HasLoMValue u (trigger u p) w := by
  have hout := outcome_trigger u p
  refine ⟨fun j τ => ?_, by unfold HasLoMValue; rw [hout]; exact hw⟩
  have hon : stream u (trigger u p) [] j = fun t => u j (p t) := by
    funext t
    change u j (outcome (trigger u p) t) = _
    rw [hout]
  rcases trigger_deviation u p j τ with hall | ⟨t₀, -, hafter⟩
  · have : stream u (Function.update (trigger u p) j τ) [] j = stream u (trigger u p) [] j := by
      rw [hon]
      funext t
      exact congrArg (u j) (hall t)
    rw [this]
    exact lomPrefers_irrefl _
  · rw [hon]
    exact not_lomPrefers_of_eventually_le (N := t₀ + 1) (fun t ht => hafter t (by omega))
      (hw j) (hwv j)

/-- **Proposition 144.3** (Nash folk theorem for the limit of means criterion; O&R, p. 144).
Every feasible enforceable payoff profile of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is a Nash
equilibrium payoff profile of the limit of means infinitely repeated game: it is supported by
the trigger profile whose target path cycles through `βₐ` copies of each `a`
(`w = ∑ₐ (βₐ/γ)u(a)`). -/
theorem proposition_144_3 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsEnforceable u w) : ∃ s : RProfile A, IsNE lomPrefers u s ∧ HasLoMValue u s w := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, -, -, hlom⟩ := claim_8_5_a u β hγ
  have hw' : (fun i => ∑ a, ((β a : ℝ) / ((∑ b, β b : ℕ) : ℝ)) * u i a) = w := by
    funext i
    rw [hw i]
  rw [hw'] at hlom
  exact ⟨_, trigger_isNE_lom u _ hlom he⟩

/-! ## Exercise 145.1: a machine executing the trigger strategy -/

/-- **Exercise 145.1** (O&R, p. 145), the machine. States `Norm_k` (`Sum.inl k`, `k < γ`) and
`P(j)` (`Sum.inr j`); initial state `Norm_1`; output `aᵏᵢ` in `Norm_k` and `(p₋ⱼ)ᵢ` in `P(j)`;
from `Norm_k` move to `P(j)` if a single player `j ≠ i` deviated from `aᵏ`, otherwise to
`Norm_{k+1 (mod γ)}`; `P(j)` is absorbing. (The state `P(i)` is unreachable; the book omits it.) -/
noncomputable def triggerMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A)
    (i : ι) : RMachine A i (Fin γ ⊕ ι) where
  init := Sum.inl ⟨0, hγ⟩
  out := Sum.elim (fun k => c k i) fun j => punish u j i
  trans q a := Sum.elim
    (fun k => (soleDeviant i (c k) a).elim (Sum.inl ⟨(k.1 + 1) % γ, Nat.mod_lt _ hγ⟩) Sum.inr)
    Sum.inr q

/-- The state of the trigger machine after `h`: `P(j)` if `j` is the first single deviant other
than `i`, otherwise `Norm_k` with `k = |h| mod γ`. -/
theorem triggerMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A)
    (i : ι) (h : RHist A) :
    (triggerMachine u hγ c i).state h =
      (firstDev (cyclePath hγ c) i h).elim (Sum.inl ⟨h.length % γ, Nat.mod_lt _ hγ⟩) Sum.inr := by
  induction h using List.reverseRecOn with
  | nil =>
    rw [Machine.state_nil, firstDev_nil]
    simp [triggerMachine, Nat.zero_mod]
  | append_singleton h a ih =>
    rw [Machine.state_append_singleton, ih, firstDev_append_singleton]
    cases hfd : firstDev (cyclePath hγ c) i h with
    | some j => rfl
    | none =>
      simp only [Option.elim, Option.none_or, triggerMachine, Sum.elim_inl]
      cases hsd : soleDeviant i (cyclePath hγ c h.length) a with
      | some j =>
        rw [cyclePath] at hsd
        simp [hsd]
      | none =>
        rw [cyclePath] at hsd
        simp only [hsd, List.length_append, List.length_singleton, Sum.inl.injEq, Fin.mk.injEq]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Exercise 145.1** (O&R, p. 145). The finite machine `triggerMachine` (with `γ + |N|`
states) executes player `i`'s trigger strategy `sᵢ` of the proof of Proposition 144.3 for the
cycle `c`. -/
theorem exercise_145_1 [Fintype ι] [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : ι) :
    (triggerMachine u hγ c i).Executes (trigger u (cyclePath hγ c) i) ∧
      (triggerMachine u hγ c i).numStates = γ + Fintype.card ι := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold Machine.act
    rw [triggerMachine_state]
    cases hfd : firstDev (cyclePath hγ c) i h <;> simp [trigger, hfd, triggerMachine, cyclePath]
  · simp [Machine.numStates]

/-! ## Proposition 145.2: the Nash folk theorem for discounting -/

/-- Shifting a periodic sequence by whole periods. -/
theorem periodic_shift {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (q x : ℕ) :
    e (q * γ + x) = e x := by
  induction q generalizing x with
  | zero => simp
  | succ q ih => rw [show (q + 1) * γ + x = (q * γ + x) + γ by ring, he, ih]

/-- Every window of one period of a periodic sequence has the same sum. -/
theorem sum_range_periodic_window {e : ℕ → ℝ} {γ : ℕ} (he : ∀ t, e (t + γ) = e t) (m : ℕ) :
    ∑ k ∈ Finset.range γ, e (m + k) = ∑ k ∈ Finset.range γ, e k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => e (m + k)) γ
    have h2 := Finset.sum_range_succ' (fun k => e (m + k)) γ
    have h3 : e (m + γ) = e (m + 0) := by rw [he, add_zero]
    have h4 : ∑ k ∈ Finset.range γ, e (m + 1 + k) = ∑ k ∈ Finset.range γ, e (m + (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by rw [add_assoc, add_comm 1 k]
    rw [h4, ← ih]
    linarith

/-- The normalised discounted value of a periodic stream from period `m` on:
`(1 − δ) ∑ₖ δᵏ e(m + k) = (∑_{k < γ} δᵏ e(m + k)) / (∑_{k < γ} δᵏ)`. -/
theorem disc_periodic {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t) {B : ℝ}
    (hB : ∀ t, |e t| ≤ B) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (m : ℕ) :
    (1 - δ) * ∑' k, δ ^ k * e (m + k) =
      (∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) / (∑ k ∈ Finset.range γ, δ ^ k) := by
  have hs : Summable fun k => δ ^ k * e (m + k) :=
    summable_disc ⟨B, fun k => hB (m + k)⟩ h0 h1
  have hsplit := (hs.sum_add_tsum_nat_add γ).symm
  have htail : ∑' k, δ ^ (k + γ) * e (m + (k + γ)) = δ ^ γ * ∑' k, δ ^ k * e (m + k) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show m + (k + γ) = (m + k) + γ by ring, he, pow_add]
    ring
  rw [htail] at hsplit
  set X := ∑' k, δ ^ k * e (m + k)
  set P := ∑ k ∈ Finset.range γ, δ ^ k * e (m + k)
  set G := ∑ k ∈ Finset.range γ, δ ^ k
  have hX : X = P + δ ^ γ * X := hsplit
  have hg : G * (δ - 1) = δ ^ γ - 1 := geom_sum_mul δ γ
  have hG : 0 < G := by
    have : (1 : ℝ) ≤ G := by
      rw [show G = ∑ k ∈ Finset.range γ, δ ^ k from rfl, ← Nat.succ_pred_eq_of_pos hγ,
        Finset.sum_range_succ']
      simp only [pow_zero]
      have : 0 ≤ ∑ k ∈ Finset.range γ.pred, δ ^ (k + 1) :=
        Finset.sum_nonneg fun k _ => pow_nonneg h0 _
      linarith
    linarith
  rw [eq_div_iff hG.ne']
  linear_combination (-X) * hg + hX

/-- **Uniform Abelian limit for periodic streams**: as `δ → 1`, the normalised discounted value
of a bounded periodic stream from any period `m` on converges to its average over one period,
uniformly in `m`. -/
theorem periodic_disc_uniform {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t)
    {B : ℝ} (hB : ∀ t, |e t| ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∀ m,
      |(1 - δ) * ∑' k, δ ^ k * e (m + k) - (∑ t ∈ Finset.range γ, e t) / γ| < η := by
  set S := ∑ t ∈ Finset.range γ, e t
  set g : ℕ → ℝ → ℝ := fun m δ =>
    (∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) / (∑ k ∈ Finset.range γ, δ ^ k)
  have hlim : ∀ m, Filter.Tendsto (g m) (nhds 1) (nhds (S / γ)) := by
    intro m
    have hnum : Filter.Tendsto (fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k * e (m + k)) (nhds 1)
        (nhds S) := by
      have hc : Continuous fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k * e (m + k) := by
        fun_prop
      have := hc.tendsto 1
      simpa [sum_range_periodic_window he m] using this
    have hden : Filter.Tendsto (fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k) (nhds 1)
        (nhds (γ : ℝ)) := by
      have hc : Continuous fun δ : ℝ => ∑ k ∈ Finset.range γ, δ ^ k := by fun_prop
      simpa using hc.tendsto 1
    exact hnum.div hden (by exact_mod_cast hγ.ne')
  have hev : ∀ᶠ δ in nhds (1 : ℝ), ∀ m ∈ Finset.range γ, |g m δ - S / γ| < η := by
    rw [Filter.eventually_all_finset]
    intro m _
    filter_upwards [(hlim m).eventually (Metric.ball_mem_nhds _ hη)] with δ hδ
    rwa [Real.dist_eq] at hδ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨max 0 (1 - r), max_lt (by norm_num) (by linarith), fun δ hδ0 hδ1 m => ?_⟩
  have h0 : 0 ≤ δ := (le_max_left _ _).trans hδ0.le
  have hdist : dist δ 1 < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have := (le_max_right 0 (1 - r)).trans_lt hδ0
    linarith
  have hm := hball hdist (m % γ) (Finset.mem_range.2 (Nat.mod_lt m hγ))
  have hshift : ∀ k, e (m + k) = e (m % γ + k) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod m γ, mul_comm, add_assoc, periodic_shift he]
  rw [disc_periodic hγ he hB h0 hδ1 m]
  simp only [hshift]
  exact hm

/-- The discounted comparison behind the Nash folk theorem with discounting: if the deviation
stream `d` agrees with the equilibrium stream `e` before period `t₀`, is at most `v` after `t₀`,
gains at most `2B` in period `t₀`, and the normalised continuation value of `e` after `t₀` is at
least `v + η`, then the deviation does not pay once `2B(1 − δ) ≤ δη`. -/
theorem disc_deviation_nonpos {d e : ℕ → ℝ} {δ v B η : ℝ} {t₀ : ℕ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hd : ∀ t, |d t| ≤ B) (he : ∀ t, |e t| ≤ B) (hbefore : ∀ k, k < t₀ → d k = e k)
    (hafter : ∀ t, t₀ < t → d t ≤ v)
    (htail : v + η ≤ (1 - δ) * ∑' k, δ ^ k * e (t₀ + 1 + k)) (hδ : 2 * B * (1 - δ) ≤ δ * η) :
    ∑' t, δ ^ t * (d t - e t) ≤ 0 := by
  have hD : ∀ t, |d t - e t| ≤ 2 * B := fun t => (abs_sub _ _).trans (by linarith [hd t, he t])
  have hsD : ∀ m, Summable fun k => δ ^ k * (d (m + k) - e (m + k)) :=
    fun m => summable_disc ⟨2 * B, fun k => hD (m + k)⟩ h0 h1
  have hs0 : Summable fun t => δ ^ t * (d t - e t) := summable_disc ⟨2 * B, hD⟩ h0 h1
  -- split off the periods before `t₀`
  have hsplit : ∑' t, δ ^ t * (d t - e t) =
      δ ^ t₀ * ∑' k, δ ^ k * (d (t₀ + k) - e (t₀ + k)) := by
    rw [← hs0.sum_add_tsum_nat_add t₀, Finset.sum_eq_zero fun k hk => by
      rw [hbefore k (Finset.mem_range.1 hk), sub_self, mul_zero], zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [add_comm k t₀, pow_add]
    ring
  have hY0' := (hsD t₀).tsum_eq_zero_add
  have hYt : ∑' k, δ ^ (k + 1) * (d (t₀ + (k + 1)) - e (t₀ + (k + 1))) =
      δ * ∑' k, δ ^ k * (d (t₀ + 1 + k) - e (t₀ + 1 + k)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show t₀ + (k + 1) = t₀ + 1 + k by ring, pow_succ]
    ring
  rw [hYt] at hY0'
  simp only [pow_zero, one_mul, add_zero] at hY0'
  set Y := ∑' k, δ ^ k * (d (t₀ + k) - e (t₀ + k))
  set W := ∑' k, δ ^ k * (d (t₀ + 1 + k) - e (t₀ + 1 + k))
  have hY : Y = (d t₀ - e t₀) + δ * W := hY0'
  -- the continuation after `t₀` loses at least `η` (normalised)
  have hW : (1 - δ) * W ≤ -η := by
    have hse : Summable fun k => δ ^ k * e (t₀ + 1 + k) :=
      summable_disc ⟨B, fun k => he _⟩ h0 h1
    have hsv : Summable fun k => δ ^ k * (v - e (t₀ + 1 + k)) :=
      summable_disc (boundedStream_sub (boundedStream_const v) ⟨B, fun k => he _⟩) h0 h1
    have hle : W ≤ ∑' k, δ ^ k * (v - e (t₀ + 1 + k)) :=
      Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
        (by linarith [hafter (t₀ + 1 + k) (by omega)]) (pow_nonneg h0 k)) (hsD (t₀ + 1)) hsv
    have hsplitv : ∑' k, δ ^ k * (v - e (t₀ + 1 + k)) =
        ∑' k, δ ^ k * v - ∑' k, δ ^ k * e (t₀ + 1 + k) :=
      disc_tsum_sub (boundedStream_const v) ⟨B, fun k => he _⟩ h0 h1
    have hv : (1 - δ) * ∑' k, δ ^ k * v = v := discPayoff_const h0 h1 v
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 - δ)
    rw [hsplitv, mul_sub, hv] at this
    linarith
  have hd0 : d t₀ - e t₀ ≤ 2 * B := (le_abs_self _).trans (hD t₀)
  have hY0 : Y ≤ 0 := by
    have h1δ : 0 < 1 - δ := by linarith
    have : (1 - δ) * Y ≤ 0 := by
      rw [hY, mul_add, show (1 - δ) * (δ * W) = δ * ((1 - δ) * W) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hW h0, mul_le_mul_of_nonneg_left hd0 h1δ.le]
    by_contra hpos
    rw [not_le] at hpos
    linarith [mul_pos h1δ hpos]
  rw [hsplit]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 _) hY0

/-- **Proposition 145.2** (Nash folk theorem for the discounting criterion; O&R, p. 145; proof
left to the reader). Let `w` be a strictly enforceable feasible payoff profile of a finite game.
For every `ε > 0` there is `δ̲ < 1` such that for every `δ ∈ (δ̲, 1)` the δ-discounted
infinitely repeated game has a Nash equilibrium (the trigger profile of the cycle of
Proposition 144.3) whose payoff profile `w'` satisfies `|w'ᵢ − wᵢ| < ε` for all `i`. -/
theorem proposition_145_2 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ s : RProfile A,
      IsNE (discPrefers δ) u s ∧ ∀ i, |discValue δ u s i - w i| < ε := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, -, havg, -⟩ := claim_8_5_a u β hγ
  obtain ⟨M₁, hM₁⟩ := def_8_3_a_finite u
  set M := max M₁ 0
  have hM : ∀ i a, |u i a| ≤ M := fun i a => (hM₁ i a).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set p := cyclePath hγ c with hp
  have hper : ∀ i t, u i (p (t + ∑ a, β a)) = u i (p t) := fun i t => by
    rw [hp, cyclePath_add]
  have hS : ∀ i, (∑ t ∈ Finset.range (∑ a, β a), u i (p t)) / ((∑ a, β a : ℕ) : ℝ) = w i :=
    fun i => by rw [hp, sum_range_cyclePath hγ c (u i), havg i, hw i]
  set η : ι → ℝ := fun i => min ε ((w i - minimaxValue u i) / 2)
  have hη : ∀ i, 0 < η i := fun i => lt_min hε (by linarith [he i])
  have hδex : ∀ i, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      (∀ m, |(1 - δ) * ∑' k, δ ^ k * u i (p (m + k)) - w i| < η i) ∧
        2 * M * (1 - δ) ≤ δ * η i := by
    intro i
    obtain ⟨δ₁, hδ₁, h⟩ := periodic_disc_uniform hγ (hper i) (fun t => hM i (p t)) (hη i)
    refine ⟨max δ₁ (2 * M / (2 * M + η i)), max_lt hδ₁ ?_, fun δ hδ0 hδ1 => ⟨fun m => ?_, ?_⟩⟩
    · rw [div_lt_one (by linarith [hη i])]
      linarith [hη i]
    · rw [← hS i]
      exact h δ ((le_max_left _ _).trans_lt hδ0) hδ1 m
    · have hκ := (le_max_right δ₁ _).trans_lt hδ0
      rw [div_lt_iff₀ (by linarith [hη i])] at hκ
      nlinarith
  choose δf hδf1 hδf using hδex
  obtain ⟨δ₀, hδ₀1, hδ₀0, hδ₀⟩ : ∃ δ₀ < 1, 0 ≤ δ₀ ∧ ∀ i, δf i ≤ δ₀ := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max δf
      exact ⟨max (δf i₀) 0, max_lt (hδf1 i₀) (by norm_num), le_max_right _ _,
        fun i => (hi₀ i).trans (le_max_left _ _)⟩
    · exact ⟨0, by norm_num, le_rfl, fun i => absurd ⟨i⟩ hne⟩
  refine ⟨δ₀, hδ₀1, fun δ hδ0 hδ1 => ⟨trigger u p, fun j τ => ?_, fun i => ?_⟩⟩
  · have h0 : 0 ≤ δ := hδ₀0.trans hδ0.le
    have hδj := hδf j δ ((hδ₀ j).trans_lt hδ0) hδ1
    have hon : stream u (trigger u p) [] j = fun t => u j (p t) := by
      funext t
      change u j (outcome (trigger u p) t) = _
      rw [outcome_trigger]
    rcases trigger_deviation u p j τ with hall | ⟨t₀, hbef, haft⟩
    · have : stream u (Function.update (trigger u p) j τ) [] j = stream u (trigger u p) [] j := by
        rw [hon]
        funext t
        exact congrArg (u j) (hall t)
      rw [this]
      exact discPrefers_irrefl _ _
    · unfold discPrefers
      rw [not_lt, hon]
      have htl := hδj.1 (t₀ + 1)
      rw [abs_lt] at htl
      have hηw : η j ≤ (w j - minimaxValue u j) / 2 := min_le_right _ _
      refine disc_deviation_nonpos (e := fun t => u j (p t)) (v := minimaxValue u j)
        (B := M) (η := η j) (t₀ := t₀) h0 hδ1 (fun t => hM j _) (fun t => hM j _)
        (fun k hk => ?_) haft (by linarith [htl.1]) hδj.2
      change u j (outcome _ k) = u j (p k)
      rw [hbef k hk]
  · have hδi := hδf i δ ((hδ₀ i).trans_lt hδ0) hδ1
    have h := hδi.1 0
    simp only [zero_add] at h
    have hval : discValue δ u (trigger u p) i = (1 - δ) * ∑' k, δ ^ k * u i (p k) := by
      change (1 - δ) * ∑' t, δ ^ t * u i (outcome (trigger u p) t) = _
      rw [outcome_trigger]
    rw [hval]
    exact h.trans_le (min_le_left _ _)

/-! ## The games `G₁` (Prisoner's Dilemma) and `G₂` (Figure 146.1) -/

/-- In a two-player game in which each player has two actions, the best-reply value is the
larger of the two payoffs. -/
theorem bestReplyValue_fin2 (u : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ) (i : Fin 2)
    (x : Profile (fun _ : Fin 2 => Fin 2)) :
    bestReplyValue u i x = max (u i (Function.update x i 0)) (u i (Function.update x i 1)) := by
  have hb : BddAbove (Set.range fun a : Fin 2 => u i (Function.update x i a)) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun a => ?_) (max_le (le_ciSup hb 0) (le_ciSup hb 1))
  fin_cases a <;> simp

/-- **Claim** (O&R, §8.5, p. 145). In both `G₁` (the Prisoner's Dilemma) and `G₂` each player's
minmax payoff is `1`, and by playing `D` each player holds the other to this level
(`p₋₁ = p₋₂ = D`: the profile `(D, D)` solves (143.2) for both players). -/
theorem claim_8_5_i :
    ∀ i, (minimaxValue pdU i = 1 ∧ IsMinmaxProfile pdU i (prof2 1 1)) ∧
      (minimaxValue gTwoU i = 1 ∧ IsMinmaxProfile gTwoU i (prof2 1 1)) := by
  obtain ⟨M₁, hM₁⟩ := def_8_3_a_finite pdU
  obtain ⟨M₂, hM₂⟩ := def_8_3_a_finite gTwoU
  have hpd : ∀ i, IsMinmaxProfile pdU i (prof2 1 1) := by
    intro i x
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    rw [bestReplyValue_fin2, bestReplyValue_fin2]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  have hg : ∀ i, IsMinmaxProfile gTwoU i (prof2 1 1) := by
    intro i x
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    rw [bestReplyValue_fin2, bestReplyValue_fin2]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [gTwoU]
  intro i
  refine ⟨⟨?_, hpd i⟩, ⟨?_, hg i⟩⟩
  · rw [← bestReplyValue_eq_of_isMinmaxProfile hM₁ (hpd i), bestReplyValue_fin2]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rw [← bestReplyValue_eq_of_isMinmaxProfile hM₂ (hg i), bestReplyValue_fin2]
    fin_cases i <;> norm_num [gTwoU]

/-- **Claim** (O&R, §8.5, pp. 145-146). In `G₁` the action `D` strictly dominates `C` for each
player, so that `(D, D)` is a Nash equilibrium of `G₁` (choosing `D` is a "stable order"); in
`G₂` the action `A` strictly dominates `D` for player 1, so that `(D, D)` is not a Nash
equilibrium of `G₂` (player 1 suffers from the punishment he inflicts). -/
theorem claim_8_5_j :
    (∀ i (x : Profile (fun _ : Fin 2 => Fin 2)),
      pdU i (Function.update x i 0) < pdU i (Function.update x i 1)) ∧
    (StrategicGame.ofPayoff ⟨pdU⟩).IsNashEquilibrium (prof2 1 1) ∧
    (∀ x : Profile (fun _ : Fin 2 => Fin 2),
      gTwoU 0 (Function.update x 0 1) < gTwoU 0 (Function.update x 0 0)) ∧
    ¬ (StrategicGame.ofPayoff ⟨gTwoU⟩).IsNashEquilibrium (prof2 1 1) := by
  refine ⟨fun i x => ?_, ?_, fun x => ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rw [StrategicGame.isNashEquilibrium_iff_update]
    intro i x
    change pdU i (Function.update (prof2 1 1) i x) ≤ pdU i (prof2 1 1)
    fin_cases i <;> fin_cases x <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    fin_cases a <;> fin_cases b <;> norm_num [gTwoU]
  · rw [StrategicGame.isNashEquilibrium_iff_update]
    intro h
    have h0 : gTwoU 0 (Function.update (prof2 1 1) 0 0) ≤ gTwoU 0 (prof2 1 1) := h 0 0
    norm_num [gTwoU] at h0

/-- In `G₂` the punishment of player 2 has player 1 play `D`. -/
theorem punish_gTwoU_one : punish gTwoU 1 0 = 1 := by
  have h := isMinmaxProfile_punish gTwoU 1 (prof2 1 1)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, punish gTwoU 1 = prof2 a b := ⟨_, _, eq_prof2 _⟩
  rw [hab, bestReplyValue_fin2, bestReplyValue_fin2] at h
  rw [hab, prof2_zero]
  fin_cases a
  · fin_cases b <;> norm_num [gTwoU] at h
  · rfl

/-- If player `i` himself deviated, `i` sees no single deviant other than himself. -/
theorem soleDeviant_eq_none_of_ne {i : ι} {b a : Profile A} (h : a i ≠ b i) :
    soleDeviant i b a = none := by
  unfold soleDeviant
  split_ifs with hex
  · obtain ⟨j, hji, -, hk⟩ := hex
    exact absurd (hk i (Ne.symm hji)) h
  · rfl

/-- The outcome `(A, A)` of `G₂`. -/
abbrev gAA : Profile (fun _ : Fin 2 => Fin 2) := prof2 0 0

/-- The outcome `(A, D)` of `G₂`. -/
abbrev gAD : Profile (fun _ : Fin 2 => Fin 2) := prof2 0 1

/-- The trigger profile of `G₂` supporting `(A, A)` forever (O&R, p. 146). -/
noncomputable def gTwoTrigger : RProfile (fun _ : Fin 2 => Fin 2) :=
  trigger gTwoU fun _ => gAA

/-- After player 2's deviation `(A, D)` in period 1, player 1 punishes (plays `D`) forever and
receives `0` in every period. -/
theorem stream_gTwoTrigger_after :
    stream gTwoU gTwoTrigger [gAD] 0 = fun _ => 0 := by
  have hfd : firstDev (fun _ => gAA) (0 : Fin 2) [gAD] = some 1 := by
    rw [show [gAD] = ([] : RHist (fun _ : Fin 2 => Fin 2)) ++ [gAD] from rfl,
      firstDev_append_singleton, firstDev_nil,
      soleDeviant_eq_some (j := 1) (by decide) (by simp) (fun k hk => by fin_cases k <;> simp_all)]
    rfl
  funext t
  have hpl : pathFrom gTwoTrigger [gAD] t 0 = 1 := by
    change gTwoTrigger 0 (histFrom gTwoTrigger [gAD] t) = 1
    rw [histFrom_eq]
    simp only [gTwoTrigger, trigger]
    rw [firstDev_append_of_eq_some hfd]
    exact punish_gTwoU_one
  change gTwoU 0 (pathFrom gTwoTrigger [gAD] t) = 0
  rw [eq_prof2 (pathFrom gTwoTrigger [gAD] t), hpl]
  generalize pathFrom gTwoTrigger [gAD] t 1 = b
  fin_cases b <;> norm_num [gTwoU]

/-- If after `(A, D)` player 1 does not punish but plays `A` forever, player 2 (who ignores his
own deviation) keeps playing `A`, and player 1 receives `2` in every period. -/
theorem stream_gTwoTrigger_after_dev :
    stream gTwoU (Function.update gTwoTrigger 0 fun _ => 0) [gAD] 0 = fun _ => 2 := by
  set s' := Function.update gTwoTrigger 0 fun _ => (0 : Fin 2)
  have hfd : ∀ t, firstDev (fun _ => gAA) (1 : Fin 2)
      ([gAD] ++ seqPrefix (fun _ => gAA) t) = none := by
    intro t
    induction t with
    | zero =>
      rw [seqPrefix_zero, List.append_nil,
        show [gAD] = ([] : RHist (fun _ : Fin 2 => Fin 2)) ++ [gAD] from rfl,
        firstDev_append_singleton, firstDev_nil, soleDeviant_eq_none_of_ne (by simp)]
      rfl
    | succ t ih =>
      rw [seqPrefix_succ, ← List.append_assoc, firstDev_append_singleton, ih, soleDeviant_self]
      rfl
  have hplay : ∀ t, play s' ([gAD] ++ seqPrefix (fun _ => gAA) t) = gAA := by
    intro t
    funext k
    fin_cases k
    · simp [s', play]
    · change gTwoTrigger 1 ([gAD] ++ seqPrefix (fun _ => gAA) t) = gAA 1
      simp only [gTwoTrigger, trigger]
      rw [hfd t]
      rfl
  have hhist : ∀ t, histFrom s' [gAD] t =
      [gAD] ++ seqPrefix (fun _ => gAA) t := by
    intro t
    induction t with
    | zero => simp [histFrom_zero]
    | succ t ih =>
      rw [histFrom_succ', ih, seqPrefix_succ, ← List.append_assoc]
      congr 2
      change play s' (histFrom s' [gAD] t) = gAA
      rw [ih, hplay]
  funext t
  change gTwoU 0 (play s' (histFrom s' [gAD] t)) = 2
  rw [hhist, hplay]
  norm_num [gTwoU]

/-- **Claim** (O&R, §8.5, p. 146). In `G₂` the trigger profile of Proposition 144.3 supporting
`(A, A)` in every period is a Nash equilibrium of the limit of means repeated game (with payoff
profile `(2, 3)`), but its threat is incredible: after player 2 deviates, punishing gives player 1
`0` per period while playing `A` gives him `2`, so the profile is not a subgame perfect
equilibrium, neither under the limit of means nor under discounting with any `δ ∈ [0, 1)`. -/
theorem claim_8_5_k :
    (IsNE lomPrefers gTwoU gTwoTrigger ∧ HasLoMValue gTwoU gTwoTrigger ![2, 3]) ∧
      ¬ IsSPE lomPrefers gTwoU gTwoTrigger ∧
      ∀ δ, 0 ≤ δ → δ < 1 → ¬ IsSPE (discPrefers δ) gTwoU gTwoTrigger := by
  refine ⟨trigger_isNE_lom gTwoU _ (fun i => ?_) (fun i => ?_), fun hs => ?_,
    fun δ h0 h1 hs => ?_⟩
  · fin_cases i
    · simpa [gTwoU] using hasLoMPayoff_const 2
    · simpa [gTwoU] using hasLoMPayoff_const 3
  · rw [(claim_8_5_i i).2.1]
    fin_cases i <;> norm_num
  · apply hs [gAD] 0 fun _ => 0
    rw [stream_gTwoTrigger_after, stream_gTwoTrigger_after_dev]
    exact lomPrefers_of_hasLoMPayoff (hasLoMPayoff_const 2) (hasLoMPayoff_const 0) (by norm_num)
  · apply hs [gAD] 0 fun _ => 0
    rw [stream_gTwoTrigger_after, stream_gTwoTrigger_after_dev,
      discPrefers_iff_discPayoff_lt (boundedStream_const _) (boundedStream_const _) h0 h1,
      discPayoff_const h0 h1, discPayoff_const h0 h1]
    norm_num

/-! ## Exercise 146.1 -/

/-- The discounted payoff is monotone in the stream. -/
theorem discPayoff_mono {δ : ℝ} {v w : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v)
    (hw : BoundedStream w) (h : ∀ t, v t ≤ w t) : discPayoff δ v ≤ discPayoff δ w := by
  unfold discPayoff
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (h t) (pow_nonneg h0 t)) (summable_disc hv h0 h1)
    (summable_disc hw h0 h1)) (by linarith)

/-- Adding a constant to a stream adds it to the discounted payoff. -/
theorem discPayoff_add_const {δ : ℝ} {v : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v)
    (c : ℝ) : discPayoff δ (fun t => c + v t) = c + discPayoff δ v := by
  have hc := discPayoff_const h0 h1 c
  unfold discPayoff at hc ⊢
  rw [show (fun t => δ ^ t * (c + v t)) = fun t => δ ^ t * c + δ ^ t * v t from
    funext fun t => mul_add _ _ _, (summable_disc (boundedStream_const c) h0 h1).tsum_add
    (summable_disc hv h0 h1), mul_add, hc]

/-- The discounted payoff is a weighted average of the first payoff and the discounted payoff of
the rest of the stream. -/
theorem discPayoff_head {δ : ℝ} {v : ℕ → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : BoundedStream v) :
    discPayoff δ v = (1 - δ) * v 0 + δ * discPayoff δ (fun t => v (t + 1)) := by
  unfold discPayoff
  rw [(summable_disc hv h0 h1).tsum_eq_zero_add]
  have : ∑' t, δ ^ (t + 1) * v (t + 1) = δ * ∑' t, δ ^ t * v (t + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by rw [pow_succ]; ring
  rw [this]
  ring

/-- **Exercise 146.1** (O&R, p. 146). In the infinitely repeated game of `G₂` with the
discounting criterion and `δ = 1/2`, the path `((A, A), (A, A), …)` is not a subgame perfect
equilibrium outcome path. (In every SPE, after player 2 deviates to `D` player 1's payoff is at
least his minmax payoff `1` (Proposition 144.1 at every history), hence player 2's is at least
`2` since `u₂ ≥ 1 + u₁` in `G₂`; so the deviation yields player 2 at least
`(1 − δ)·5 + δ·2 = 3.5 > 3`.) -/
theorem exercise_146_1 :
    ¬ ∃ s : RProfile (fun _ : Fin 2 => Fin 2),
      IsSPE (discPrefers (1 / 2)) gTwoU s ∧ outcome s = fun _ => gAA := by
  rintro ⟨s, hs, hout⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite gTwoU
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hv1 : 1 ≤ discPayoff (1 / 2) (stream gTwoU s [gAD] 0) := by
    have := minimax_le_discPayoff hM h0 h1 hs [gAD] 0
    rwa [(claim_8_5_i 0).2.1] at this
  have hu : ∀ a, 1 + gTwoU 0 a ≤ gTwoU 1 a := by
    intro a
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    fin_cases x <;> fin_cases y <;> norm_num [gTwoU]
  have hv2 : 2 ≤ discPayoff (1 / 2) (stream gTwoU s [gAD] 1) := by
    have := discPayoff_mono (v := fun t => 1 + stream gTwoU s [gAD] 0 t) h0 h1
      ⟨1 + M, fun t => (abs_add_le _ _).trans (by
        rw [abs_one]; linarith [show |stream gTwoU s [gAD] 0 t| ≤ M from hM 0 _])⟩
      (boundedStream_stream hM s [gAD] 1) (fun t => hu (pathFrom s [gAD] t))
    rw [discPayoff_add_const h0 h1 (boundedStream_stream hM s [gAD] 0)] at this
    linarith
  set τ : RStrategy (fun _ : Fin 2 => Fin 2) 1 := fun g => if g = [] then 1 else s 1 g
  apply hs [] 1 τ
  rw [discPrefers_iff_discPayoff_lt (boundedStream_stream hM _ _ _) (boundedStream_stream hM _ _ _)
    h0 h1]
  have hon : stream gTwoU s [] 1 = fun _ => 3 := funext fun t => by
    change gTwoU 1 (outcome s t) = 3
    rw [hout]
    norm_num [gTwoU]
  have hplay0 : play (Function.update s 1 τ) [] = gAD := by
    rw [play_update, show play s [] = gAA from congrFun hout 0]
    simp [τ]
  have hd0 : stream gTwoU (Function.update s 1 τ) [] 1 0 = 5 := by
    change gTwoU 1 (play (Function.update s 1 τ) []) = 5
    rw [hplay0]
    norm_num [gTwoU]
  have hdt : (fun t => stream gTwoU (Function.update s 1 τ) [] 1 (t + 1)) =
      stream gTwoU s [gAD] 1 := by
    funext t
    change gTwoU 1 (pathFrom (Function.update s 1 τ) [] (t + 1)) = gTwoU 1 (pathFrom s [gAD] t)
    rw [pathFrom_succ, hplay0, List.nil_append]
    congr 1
    refine congrFun (pathFrom_congr fun g => ?_) t
    rw [play_update]
    simp only [τ, List.cons_append, reduceCtorEq, ↓reduceIte]
    exact Function.update_eq_self 1 (play s (gAD :: g))
  rw [hon, discPayoff_const h0 h1, discPayoff_head h0 h1 (boundedStream_stream hM _ _ _), hd0,
    hdt]
  linarith

/-! ## Claim 8.5 (g): the set of Nash equilibrium payoff profiles under the limit of means -/

/-- `⌊t f⌋`, the number of `(C, C)` periods among the first `t` on the path `fracPath f`. -/
noncomputable def fracCount (f : ℝ) (t : ℕ) : ℤ := ⌊(t : ℝ) * f⌋

theorem fracCount_step {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (t : ℕ) :
    0 ≤ fracCount f (t + 1) - fracCount f t ∧ fracCount f (t + 1) - fracCount f t ≤ 1 := by
  unfold fracCount
  push_cast
  rw [add_mul, one_mul]
  constructor
  · have := Int.floor_mono (show (t : ℝ) * f ≤ t * f + f by linarith)
    omega
  · have h1 := Int.floor_mono (show (t : ℝ) * f + f ≤ t * f + 1 by linarith)
    rw [Int.floor_add_one] at h1
    omega

/-- The outcome path of the Prisoner's Dilemma playing `(C, C)` in period `t` iff
`⌊(t+1)f⌋ > ⌊tf⌋` and `(D, D)` otherwise: its frequency of `(C, C)` is `f`. -/
noncomputable def fracPath (f : ℝ) (t : ℕ) : Profile (fun _ : Fin 2 => Fin 2) :=
  if fracCount f (t + 1) = fracCount f t then prof2 1 1 else prof2 0 0

theorem pdU_fracPath {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (i : Fin 2) (t : ℕ) :
    pdU i (fracPath f t) = 1 + 2 * ((fracCount f (t + 1) - fracCount f t : ℤ) : ℝ) := by
  obtain ⟨h0, h1⟩ := fracCount_step hf0 hf1 t
  unfold fracPath
  split_ifs with h
  · rw [h, sub_self]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · have : fracCount f (t + 1) - fracCount f t = 1 := by omega
    rw [this]
    fin_cases i <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- The limit of means payoff of `fracPath f` is `1 + 2f` for both players. -/
theorem hasLoMPayoff_fracPath {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (i : Fin 2) :
    HasLoMPayoff (fun t => pdU i (fracPath f t)) (1 + 2 * f) := by
  have hsum : ∀ T, ∑ t ∈ Finset.range T, pdU i (fracPath f t) = T + 2 * (fracCount f T : ℝ) := by
    intro T
    simp only [pdU_fracPath hf0 hf1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have := Finset.sum_range_sub (fun t => (fracCount f t : ℝ)) T
    push_cast
    rw [this]
    simp [fracCount]
  have hfl : Filter.Tendsto (fun T : ℕ => (fracCount f T : ℝ) / T) Filter.atTop (nhds f) := by
    have hlow : Filter.Tendsto (fun T : ℕ => f - 1 / (T : ℝ)) Filter.atTop (nhds f) := by
      simpa using (tendsto_const_nhds (x := f)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      have h1 : ((T : ℝ) * f - 1) / T ≤ (⌊(T : ℝ) * f⌋ : ℝ) / T :=
        div_le_div_of_nonneg_right (by linarith [Int.sub_one_lt_floor ((T : ℝ) * f)]) hTR.le
      have h2 : ((T : ℝ) * f - 1) / T = f - 1 / T := by field_simp
      unfold fracCount
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      rw [div_le_iff₀ hTR]
      unfold fracCount
      linarith [Int.floor_le ((T : ℝ) * f)]
  unfold HasLoMPayoff
  refine ((tendsto_const_nhds (x := (1 : ℝ))).add (hfl.const_mul 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [hsum]
  field_simp

/-- Feasible payoff profiles of the Prisoner's Dilemma are rational. -/
theorem isFeasible_pdU_rat {w : Fin 2 → ℝ} (hf : IsFeasible pdU w) : ∃ q : ℚ, w 0 = q := by
  obtain ⟨α, -, -, hw⟩ := hf
  have hz : ∀ a, ∃ z : ℚ, pdU 0 a = z := by
    intro a
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    refine ⟨((⌊pdU 0 (prof2 x y)⌋ : ℤ) : ℚ), ?_⟩
    fin_cases x <;> fin_cases y <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  choose z hz using hz
  refine ⟨∑ a, α a * z a, ?_⟩
  rw [hw 0]
  push_cast
  simp only [hz]

/-- **Claim** (O&R, §8.5, p. 144), as printed: "the set of Nash equilibrium payoff profiles of
[the limit of means repeated game] is the set of all feasible enforceable payoff profiles" is
FALSE with O&R's rational feasibility. In the Prisoner's Dilemma the trigger profile supporting
a path whose frequency of `(C, C)` is `1/√2` (the rest `(D, D)`) is a Nash equilibrium with
payoff profile `(1 + √2, 1 + √2)`, which is enforceable but not feasible (it is irrational). -/
theorem claim_8_5_g_printed_false :
    ¬ ∀ w : Fin 2 → ℝ, (∃ s, IsNE lomPrefers pdU s ∧ HasLoMValue pdU s w) ↔
      (IsFeasible pdU w ∧ IsEnforceable pdU w) := by
  intro h
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hf0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hf1 : Real.sqrt 2 / 2 < 1 := by linarith
  have hw : IsLoMPayoffProfile (fun t i => pdU i (fracPath (Real.sqrt 2 / 2) t))
      (fun _ => 1 + Real.sqrt 2) := fun i => by
    have := hasLoMPayoff_fracPath hf0 hf1 i
    rwa [show 1 + 2 * (Real.sqrt 2 / 2) = 1 + Real.sqrt 2 by ring] at this
  have he : IsEnforceable pdU (fun _ => 1 + Real.sqrt 2) := fun i => by
    rw [(claim_8_5_i i).1.1]
    linarith [Real.sqrt_nonneg 2]
  obtain ⟨hfeas, -⟩ := (h _).1 ⟨_, trigger_isNE_lom pdU _ hw he⟩
  obtain ⟨q, hq⟩ := isFeasible_pdU_rat hfeas
  exact irrational_sqrt_two ⟨q - 1, by push_cast; linarith⟩

/-- **Claim** (O&R, §8.5, p. 144), corrected. For a finite game, every feasible enforceable
payoff profile is a Nash equilibrium payoff profile of the limit of means repeated game
(Proposition 144.3), and every Nash equilibrium payoff profile is enforceable (Proposition
144.1) and lies in the closed convex hull of the payoff profiles `u(A)` (a limit of averages of
payoff profiles); by `claim_8_5_g_printed_false` the second inclusion cannot be sharpened to
"feasible" with rational weights. -/
theorem claim_8_5_g [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (w : ι → ℝ) :
    (IsFeasible u w ∧ IsEnforceable u w → ∃ s, IsNE lomPrefers u s ∧ HasLoMValue u s w) ∧
      ((∃ s, IsNE lomPrefers u s ∧ HasLoMValue u s w) →
        IsEnforceable u w ∧ w ∈ closure (convexHull ℝ (Set.range (payoffVec u)))) := by
  refine ⟨fun h => proposition_144_3 u h.1 h.2, ?_⟩
  rintro ⟨s, hs, hw⟩
  refine ⟨proposition_144_1_lom hs hw, ?_⟩
  refine mem_closure_of_tendsto ((def_8_3_j _ _).1 hw) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : (fun i => (∑ t ∈ Finset.range T, u i (outcome s t)) / (T : ℝ)) =
      ∑ t ∈ Finset.range T, (1 / (T : ℝ)) • payoffVec u (outcome s t) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, payoffVec, smul_eq_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_
    fun t _ => subset_convexHull ℝ _ ⟨outcome s t, rfl⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! ## Cross-check with MWG's folk theorem (two players) -/

/-- Cross-check of Proposition 145.2 with MWG's `folk_theorem` (Proposition 12.AA.5, two players):
for a two-player finite game and a strictly enforceable `w = ∑ₗ wtₗ u(aₗ)` with positive real
weights, for all `δ` close to `1` some subgame perfect equilibrium (hence Nash equilibrium) of
the δ-discounted game has payoff profile EXACTLY `w` (MWG's sustaining profile, transported by
`ofOS` and the bridge `isSPE_disc_iff_isRepeatedSPNE`). -/
theorem proposition_145_2_mwg {A : Fin 2 → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {n : ℕ} (a : Fin (n + 1) → Profile A) (wt : Fin (n + 1) → ℝ)
    (hwt : ∀ l, 0 < wt l) (hsum : ∑ l, wt l = 1) (w : Fin 2 → ℝ)
    (hw : ∀ i, w i = ∑ l, wt l * u i (a l)) (hIR : IsStrictlyEnforceable u w) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ s : RProfile A,
      IsSPE (discPrefers δ) u s ∧ IsNE (discPrefers δ) u s ∧ ∀ i, discValue δ u s i = w i := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  have hxs : ∀ i, ∃ p, bestReplyValue u i p = minimaxValue u i := fun i => by
    obtain ⟨p, hp⟩ := exists_isMinmaxProfile u i
    exact ⟨p, bestReplyValue_eq_of_isMinmaxProfile hM hp⟩
  choose xs hxs using hxs
  obtain ⟨δ₀, hδ₀, h⟩ := folk_theorem hM xs hxs a wt hwt hsum w hw hIR
  refine ⟨max δ₀ 0, max_lt hδ₀ (by norm_num), fun δ hδ0 hδ1 => ?_⟩
  have h0 : 0 ≤ δ := (le_max_right _ _).trans hδ0.le
  obtain ⟨σ, hσ, hv⟩ := h δ ((le_max_left _ _).trans_lt hδ0) hδ1
  have hS : IsSPE (discPrefers δ) u (ofOS σ) :=
    (isSPE_disc_iff_isRepeatedSPNE hM h0 hδ1 _).2 (by rwa [toOS_ofOS])
  refine ⟨ofOS σ, hS, hS.isNE, fun i => ?_⟩
  rw [discValue_eq_osValue, toOS_ofOS, hv]

end OR.RepeatedGames
