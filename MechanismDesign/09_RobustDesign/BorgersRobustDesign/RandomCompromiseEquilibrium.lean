/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.EquilibriumExistence
import BorgersRobustDesign.RandomCompromise

/-!
# Equilibria of random dictatorship with compromise

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 198-201).

* `exists_equilibrium_restricted`: on a type space in which every type vector lies in a finite
  belief-closed subset, a finite mechanism has an equilibrium of the game in which type `x` may use
  only strategies of the form `r i x s`.
* `exists_truthful_equilibrium`: random dictatorship with compromise has a Bayesian equilibrium in
  truthful strategies in which nobody lists his worst candidate as acceptable. The strategies of
  some types can be prescribed if they are optimal. The proofs of Propositions 10.13 and 10.15 need
  these equilibria; an arbitrary equilibrium in truthful strategies is not enough, see
  `proposition_10_13_proof_printed_false`.
* `claim_10_11_truthful_interim`, `claim_10_11_singleton_equilibrium`: the two claims of p. 198.
* `truthful_positiveUnanimity`, `truthful_negativeUnanimity`, `truthful_equity`: properties of the
  outcomes.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate)

variable {ι : Type*} {Θ T S : ι → Type*} {A C : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Equilibria with type-dependent restrictions of the strategies -/

/-- Independent draws which are transformed coordinate by coordinate. -/
theorem independent_map {S' : ι → Type*} (r : (i : ι) → S' i → S i) (m : (i : ι) → Lottery (S' i)) :
    independent (fun i => (m i).map (r i)) = (independent m).map fun s i => r i (s i) := by
  classical
  refine Convexity.StdSimplex.ext (Finsupp.ext fun t => ?_)
  rw [← expect_single ((independent m).map _), expect_map, expect_independent, independent_weights]
  have h1 : ∀ i, ((m i).map (r i)).weights (t i) =
      ∑ x ∈ (m i).weights.support, (m i).weights x * if r i x = t i then 1 else 0 := by
    intro i
    rw [← expect_single, expect_map, expect_eq_support]
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : (fun i => r i (s i)) = t
  · simp [← h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

theorem map_dirac {X Y : Type*} (g : X → Y) (x : X) : (dirac x).map g = dirac (g x) :=
  lottery_ext_expect fun f => by rw [expect_map, expect_dirac, expect_dirac]

/-- Let `r i x` be a map of the strategies of agent `i` into themselves, which may depend on the
type `x`. If every type vector lies in a finite belief-closed subset, there are strategies `σ`
such that type `x` uses only strategies of the form `r i x t`, and `σ i x` is optimal among those.
This is Proposition 10.5 for the mechanism whose outcome is the vector of strategies. -/
theorem exists_equilibrium_restricted [∀ i, Finite (S i)] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A)
    (r : (i : ι) → T i → S i → S i) :
    ∃ σ : StrategyProfile T S,
      (∀ i x, ∀ s ∈ (σ i x).weights.support, ∃ t, r i x t = s) ∧
      ∀ i x t, interimUtility u 𝒯 M σ i x (dirac (r i x t)) ≤
        interimUtility u 𝒯 M σ i x (σ i x) := by
  let 𝒯' : TypeSpace T T := ⟨𝒯.nonempty, fun _ x => x, 𝒯.belief⟩
  let M' : Mechanism S ((i : ι) → S i) := ⟨M.nonempty, dirac⟩
  let u' : ι → ((i : ι) → S i) → ((i : ι) → T i) → ℝ := fun i s τ =>
    expect (M.outcome fun j => r j (τ j) (s j)) fun a => u i a (𝒯.payoffTypes τ)
  obtain ⟨σ', hσ'⟩ := proposition_10_5_general (𝒯 := 𝒯') (fun τ => h𝒯 τ) u' M'
  let σ : StrategyProfile T S := fun i x => (σ' i x).map (r i x)
  have key : ∀ i x ν, interimUtility u' 𝒯' M' σ' i x ν =
      interimUtility u 𝒯 M σ i x (ν.map (r i x)) := by
    intro i x ν
    unfold interimUtility
    refine congrArg (expect (𝒯.belief i x)) (funext fun η => ?_)
    have h1 : combine i (ν.map (r i x)) (σ.atOthers i η) =
        fun j => (combine i ν (σ'.atOthers i η) j).map (r j (combine i x η j)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [combine_same]
      · rw [combine_ne _ _ _ hj, combine_ne _ _ _ hj, combine_ne _ _ _ hj]
        rfl
    rw [h1, Mechanism.mixedOutcome, Mechanism.mixedOutcome, expect_bind, expect_bind,
      independent_map, expect_map]
    refine congrArg _ (funext fun s => ?_)
    rw [expect_dirac]
    rfl
  refine ⟨σ, fun i x s hs => ?_, fun i x t => ?_⟩
  · obtain ⟨t, -, ht⟩ := mem_support_map.1 hs
    exact ⟨t, ht⟩
  · have h1 := hσ' i x (dirac t)
    rwa [key, key, map_dirac] at h1

/-! ## Truthful equilibria -/

variable [Fintype C] [Nonempty C] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {P : Lottery ι} {σ : StrategyProfile T fun _ => CompromiseStrategy C}

omit [Fintype ι] [DecidableEq ι] in
/-- All types use truthful strategies (Börgers, p. 198). -/
def IsTruthfulProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (σ : StrategyProfile T fun _ => CompromiseStrategy C) : Prop :=
  ∀ i x, ∀ s ∈ (σ i x).weights.support, IsTruthful (typeUtility_injective U 𝒯 i x) s

omit [Fintype ι] [DecidableEq ι] in
/-- No type lists the own worst candidate as acceptable. -/
def AvoidsWorstProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (σ : StrategyProfile T fun _ => CompromiseStrategy C) : Prop :=
  ∀ i x, ∀ s ∈ (σ i x).weights.support, AvoidsWorst (typeUtility U 𝒯 i x) s

/-- Expected utility from a pure strategy in random dictatorship with compromise. -/
theorem interimUtility_compromise (i : ι) (x : T i) (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) =
      expect (𝒯.belief i x) fun η => expect (independent (σ.atOthers i η)) fun t =>
        expect P fun j => typeUtility U 𝒯 i x
          (pick (combine (T := fun _ => CompromiseStrategy C) i s t) j) := by
  rw [interimUtility_voting]
  simp only [expect_compromise]

omit [Fintype C] in
/-- Expected utility from random dictatorship. -/
theorem interimUtility_dictatorship [Finite C] (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
        (dictatorStrategy U 𝒯 i x) = expect (𝒯.belief i x) fun η => expect P fun j =>
          typeUtility U 𝒯 i x (bestOf (typeUtility U 𝒯 j (combine i x η j))) := by
  rw [interimUtility_voting_self]
  simp only [expect_dictatorship]

/-- Every strategy can be replaced by the corresponding truthful strategy without the worst
candidate, whatever the others do. -/
theorem interimUtility_improve_le (i : ι) (x : T i) (s : CompromiseStrategy C) :
    interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s) ≤
      interimUtility (votingUtility U) 𝒯 (compromise P) σ i x
        (dirac (improve (typeUtility_injective U 𝒯 i x) s)) := by
  rw [interimUtility_compromise, interimUtility_compromise]
  refine expect_mono fun η _ => expect_mono fun t _ => expect_mono fun j _ => ?_
  have h := improve_le (typeUtility_injective U 𝒯 i x)
    (combine (T := fun _ => CompromiseStrategy C) i s t) i s j
  rwa [update_combine, update_combine] at h

/-- **Existence of the equilibria** which Propositions 10.13 and 10.15 need. The type space has the
property of the space of finite types that every type vector lies in a finite belief-closed subset.
The strategies `pre` of some types are prescribed; they have to be optimal whenever all prescribed
strategies are played. Then there is a Bayesian equilibrium in which the other types use truthful
strategies and do not list their worst candidate. -/
theorem exists_truthful_equilibrium [Nontrivial C] (h𝒯 : 𝒯.IsLocallyFinite)
    (U : (i : ι) → Θ i → StrictUtility C) (P : Lottery ι)
    (pre : (i : ι) → T i → Option (CompromiseStrategy C))
    (hpre : ∀ i x s, pre i x = some s → ∀ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      (∀ j y t, pre j y = some t → σ j y = dirac t) → ∀ s',
        interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s') ≤
          interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (dirac s)) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      (∀ i x s, pre i x = some s → σ i x = dirac s) ∧
      ∀ i x, pre i x = none → ∀ s ∈ (σ i x).weights.support,
        IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
  have := fun _ : ι => compromiseStrategy_finite (C := C)
  obtain ⟨σ, h1, h2⟩ := exists_equilibrium_restricted h𝒯 (votingUtility U) (compromise P)
    fun i x s => (pre i x).elim (improve (typeUtility_injective U 𝒯 i x) s) id
  have h3 : ∀ i x s, pre i x = some s → σ i x = dirac s := by
    intro i x s hs
    refine eq_dirac_of_support fun s' hs' => ?_
    obtain ⟨t, ht⟩ := h1 i x s' hs'
    rw [hs] at ht
    exact ht.symm
  refine ⟨σ, isBayesianEquilibrium_iff_pure.2 fun i x s => ?_, h3, fun i x hx s hs => ?_⟩
  · cases hx : pre i x with
    | none =>
      have h4 := h2 i x s
      rw [hx] at h4
      exact (interimUtility_improve_le i x s).trans h4
    | some s₀ =>
      rw [h3 i x s₀ hx]
      exact hpre i x s₀ hx σ h3 s
  · obtain ⟨t, ht⟩ := h1 i x s hs
    rw [hx] at ht
    rw [← ht]
    exact improve_truthful _ _

/-! ## The claims of p. 198 -/

/-- The truthful strategy with the most preferred candidate as the only acceptable one. -/
noncomputable def singletonStrategy {u : C → ℝ} (hu : Function.Injective u) :
    CompromiseStrategy C := (⟨{bestOf u}, Finset.singleton_nonempty _⟩, rankingOf u hu)

theorem singletonStrategy_truthful {u : C → ℝ} (hu : Function.Injective u) :
    IsTruthful hu (singletonStrategy hu) := ⟨Finset.mem_singleton_self _, rfl⟩

theorem singletonStrategy_avoids [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) :
    AvoidsWorst u (singletonStrategy hu) :=
  fun h => worstOf_ne_bestOf hu (Finset.mem_singleton.1 h)

omit [Fintype ι] [DecidableEq ι] in
/-- Without an agreement the dictator gets his best candidate, if he reports his true ranking. -/
theorem pick_of_empty {s : ι → CompromiseStrategy C} {j : ι} {v : C → ℝ}
    (hv : Function.Injective v) (hR : (s j).2 = rankingOf v hv) (h : ¬ (agreed s).Nonempty) :
    pick s j = bestOf v := by
  refine pick_eq (by rw [choiceSet_of_empty h]; exact Finset.mem_univ _) fun y _ => ?_
  rw [hR]
  exact bestOf_spec v y

omit [Fintype ι] [DecidableEq ι] in
/-- Agent `i` accepts only the own best candidate, and all rankings are true: for `i` no possible
dictator chooses a worse candidate than in random dictatorship. -/
theorem pick_singleton_ge {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hR : ∀ j, (s j).2 = rankingOf (v j) (hv j)) {i : ι}
    (hi : (s i).1.1 = {bestOf (v i)}) (j : ι) : v i (bestOf (v j)) ≤ v i (pick s j) := by
  by_cases h : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed h j) i
    rw [hi, Finset.mem_singleton] at h1
    rw [h1]
    exact bestOf_spec _ _
  · rw [pick_of_empty (hv j) (hR j) h]

omit [Fintype ι] [DecidableEq ι] in
/-- The others accept only their own best candidates and report true rankings: whatever `i` does,
for him no possible dictator chooses a better candidate than in random dictatorship. -/
theorem pick_le_of_singletons {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) {i : ι}
    (h : ∀ j, j ≠ i → s j = singletonStrategy (hv j)) (j : ι) :
    v i (pick s j) ≤ v i (bestOf (v j)) := by
  by_cases hj : j = i
  · subst hj; exact bestOf_spec _ _
  by_cases hne : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed hne j) j
    rw [h j hj] at h1
    rw [Finset.mem_singleton.1 h1]
  · rw [pick_of_empty (hv j) (by rw [h j hj]; rfl) hne]

/-- In a truthful equilibrium every type expects at least the utility of random dictatorship, on
every type space (Börgers, p. 198): he can accept only his best candidate. -/
theorem claim_10_11_truthful_interim
    (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ)
    (ht : IsTruthfulProfile U 𝒯 σ) (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
        (dictatorStrategy U 𝒯 i x) ≤
      interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (σ i x) := by
  refine le_trans ?_ (hσ i x (dirac (singletonStrategy (typeUtility_injective U 𝒯 i x))))
  rw [interimUtility_dictatorship, interimUtility_compromise]
  refine expect_mono fun η _ => ?_
  refine (expect_const (independent (σ.atOthers i η)) _).symm.trans_le (expect_mono fun t hts => ?_)
  refine expect_mono fun j _ => ?_
  have h := pick_singleton_ge
    (s := combine (T := fun _ => CompromiseStrategy C) i
      (singletonStrategy (typeUtility_injective U 𝒯 i x)) t)
    (v := fun j => typeUtility U 𝒯 j (combine i x η j)) (fun j => typeUtility_injective U 𝒯 j _)
    (fun j => ?_) (i := i) ?_ j
  · simpa only [combine_same] using h
  · by_cases hj : j = i
    · subst hj; simp only [combine_same]; rfl
    · rw [combine_ne _ _ _ hj]
      have h1 := (ht j _ _ (mem_support_independent.1 hts ⟨j, hj⟩)).2
      rw [h1]
      simp only [combine_ne i x η hj]
  · simp only [combine_same]; rfl

/-- The strategies in which every type accepts only the own best candidate. -/
noncomputable def singletonProfile (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) :
    StrategyProfile T fun _ => CompromiseStrategy C :=
  fun i x => dirac (singletonStrategy (typeUtility_injective U 𝒯 i x))

/-- On every type space it is a Bayesian equilibrium in truthful strategies that all types accept
only their best candidates (Börgers, p. 198). Its outcomes are those of random dictatorship. -/
theorem claim_10_11_singleton_equilibrium (U : (i : ι) → Θ i → StrictUtility C)
    (𝒯 : TypeSpace Θ T) (P : Lottery ι) :
    IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) (singletonProfile U 𝒯) ∧
      IsTruthfulProfile U 𝒯 (singletonProfile U 𝒯) ∧
      ∀ τ, (compromise P).outcomeAt (singletonProfile U 𝒯) τ =
        (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
  have h1 : ∀ (τ : (i : ι) → T i) j,
      pick (fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))) j =
        bestOf (typeUtility U 𝒯 j (τ j)) := by
    intro τ j
    by_cases h : (agreed fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))).Nonempty
    · exact Finset.mem_singleton.1 (mem_agreed.1 (pick_mem_agreed h j) j)
    · exact pick_of_empty (typeUtility_injective U 𝒯 j (τ j)) rfl h
  have h2 : ∀ τ, (compromise P).outcomeAt (singletonProfile U 𝒯) τ =
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
    intro τ
    rw [dictatorship_outcomeAt, outcomeAt_of_dirac (σ := singletonProfile U 𝒯)
      (s := fun i => singletonStrategy (typeUtility_injective U 𝒯 i (τ i))) fun _ => rfl]
    exact congrArg P.map (funext (h1 τ))
  refine ⟨isBayesianEquilibrium_iff_pure.2 fun i x s => ?_, fun i x s hs => ?_, h2⟩
  · rw [interimUtility_voting_self, interimUtility_compromise]
    simp only [h2, expect_dictatorship]
    refine expect_mono fun η _ => ?_
    have h3 : independent ((singletonProfile U 𝒯).atOthers i η) =
        dirac fun j : {j // j ≠ i} => singletonStrategy (typeUtility_injective U 𝒯 j (η j)) :=
      independent_dirac (S := fun _ : {j // j ≠ i} => CompromiseStrategy C)
        fun j => singletonStrategy (typeUtility_injective U 𝒯 j (η j))
    rw [h3, expect_dirac]
    refine expect_mono fun j _ => ?_
    have h := pick_le_of_singletons (i := i)
      (s := combine (T := fun _ => CompromiseStrategy C) i s
        fun j : {j // j ≠ i} => singletonStrategy (typeUtility_injective U 𝒯 j (η j)))
      (v := fun j => typeUtility U 𝒯 j (combine i x η j)) (fun j => typeUtility_injective U 𝒯 j _)
      (fun j hj => ?_) j
    · simpa only [combine_same] using h
    · rw [combine_ne _ _ _ hj]
      simp only [combine_ne i x η hj]
  · rw [mem_support_dirac.1 hs]
    exact singletonStrategy_truthful _

/-! ## Outcomes of truthful strategies -/

theorem expect_outcomeAt_compromise (τ : (i : ι) → T i) (f : C → ℝ) :
    expect ((compromise P).outcomeAt σ τ) f =
      expect (independent (σ.at τ)) fun s => expect P fun j => f (pick s j) := by
  rw [expect_outcomeAt]
  simp only [expect_compromise]

theorem weights_outcomeAt_compromise (τ : (i : ι) → T i) (x : C) [DecidableEq C] :
    ((compromise P).outcomeAt σ τ).weights x =
      expect (independent (σ.at τ)) fun s => expect P fun j => if pick s j = x then 1 else 0 := by
  rw [← expect_single, expect_outcomeAt_compromise]

/-- Truthful strategies in random dictatorship with compromise satisfy positive unanimity. -/
theorem truthful_positiveUnanimity (ht : IsTruthfulProfile U 𝒯 σ) :
    PositiveUnanimity U 𝒯 (compromise P) σ := by
  classical
  intro τ x hx
  rw [weights_outcomeAt_compromise, expect_congr (g := fun _ => 1) fun s hs => ?_, expect_const]
  rw [expect_congr (g := fun _ => 1) fun j _ => ?_, expect_const]
  have hs' : ∀ i, IsTruthful (typeUtility_injective U 𝒯 i (τ i)) (s i) := fun i =>
    ht i _ _ (mem_support_independent.1 hs i)
  have h1 : x ∈ agreed s := mem_agreed.2 fun i => by
    rw [eq_bestOf (typeUtility_injective U 𝒯 i (τ i)) (hx i)]
    exact (hs' i).1
  have h2 : pick s j = x := by
    refine pick_eq (by rwa [choiceSet_of_nonempty ⟨x, h1⟩]) fun y _ => ?_
    rw [(hs' j).2]
    exact hx j y
  simp only [h2, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
/-- If nobody accepts his worst candidate, a common worst candidate is not chosen. -/
theorem pick_ne_worst [Nontrivial C] {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hs : ∀ j, IsTruthful (hv j) (s j))
    (hw : ∀ j, AvoidsWorst (v j) (s j)) {x : C} (hx : ∀ j, IsWorstCandidate (v j) x) (j : ι) :
    pick s j ≠ x := by
  intro h
  by_cases hne : (agreed s).Nonempty
  · have h1 := mem_agreed.1 (pick_mem_agreed hne j) j
    rw [h, eq_worstOf (hv j) (hx j)] at h1
    exact hw j h1
  · rw [pick_of_empty (hv j) (hs j).2 hne] at h
    exact worst_ne_best (hv j) (hx j) (bestOf_spec _) h.symm

/-- Truthful strategies in random dictatorship with compromise satisfy negative unanimity if nobody
lists his worst candidate as acceptable. -/
theorem truthful_negativeUnanimity [Nontrivial C] (ht : IsTruthfulProfile U 𝒯 σ)
    (hw : AvoidsWorstProfile U 𝒯 σ) : NegativeUnanimity U 𝒯 (compromise P) σ := by
  classical
  intro τ x hx
  rw [weights_outcomeAt_compromise, expect_congr (g := fun _ => 0) fun s hs => ?_, expect_const]
  rw [expect_congr (g := fun _ => 0) fun j _ => ?_, expect_const]
  have h1 := pick_ne_worst (fun i => typeUtility_injective U 𝒯 i (τ i))
    (fun i => ht i _ _ (mem_support_independent.1 hs i))
    (fun i => hw i _ _ (mem_support_independent.1 hs i)) hx j
  simp only [h1, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
/-- Ex post equity of the choice of every possible dictator is at least as large as in random
dictatorship if the strategies are truthful and nobody lists his worst candidate. For any numbers of
agents and candidates. -/
theorem equityOf_pick_ge [Nontrivial C] {s : ι → CompromiseStrategy C} {v : ι → C → ℝ}
    (hv : ∀ j, Function.Injective (v j)) (hs : ∀ j, IsTruthful (hv j) (s j))
    (hw : ∀ j, AvoidsWorst (v j) (s j)) (j : ι) :
    equityOf v (bestOf (v j)) ≤ equityOf v (pick s j) := by
  by_cases hne : (agreed s).Nonempty
  · by_cases hall : ∀ k, IsBestCandidate (v k) (bestOf (v j))
    · have h1 : bestOf (v j) ∈ agreed s := mem_agreed.2 fun k => by
        rw [eq_bestOf (hv k) (hall k)]; exact (hs k).1
      have h2 : pick s j = bestOf (v j) := by
        refine pick_eq (by rwa [choiceSet_of_nonempty hne]) fun y _ => ?_
        rw [(hs j).2]
        exact bestOf_spec _ y
      rw [h2]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      refine (equityOf_le_half hk).trans (half_le_equityOf fun l hl => hw l ?_)
      rw [← eq_worstOf (hv l) hl]
      exact mem_agreed.1 (pick_mem_agreed hne j) l
  · rw [pick_of_empty (hv j) (hs j).2 hne]

/-- **The comparison in the proof of Proposition 10.15** (Börgers, pp. 200-201): at every type
vector truthful strategies in which nobody lists his worst candidate give at least the ex post
equity of random dictatorship. For any numbers of agents and candidates; the book has three
candidates. -/
theorem truthful_equity [Nontrivial C] (ht : IsTruthfulProfile U 𝒯 σ)
    (hw : AvoidsWorstProfile U 𝒯 σ) (τ : (i : ι) → T i) :
    expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ)
        (equityOf fun i => typeUtility U 𝒯 i (τ i)) ≤
      expect ((compromise P).outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) := by
  rw [expect_dictatorship, expect_outcomeAt_compromise]
  refine (expect_const (independent (σ.at τ)) _).symm.trans_le (expect_mono fun s hs => ?_)
  exact expect_mono fun j _ => equityOf_pick_ge (fun i => typeUtility_injective U 𝒯 i (τ i))
    (fun i => ht i _ _ (mem_support_independent.1 hs i))
    (fun i => hw i _ _ (mem_support_independent.1 hs i)) j

end Borgers.RobustDesign
