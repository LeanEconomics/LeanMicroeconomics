/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.RandomCompromiseTypes
import BorgersRobustDesign.VotingWelfare

/-!
# Random dictatorship with compromise dominates random dictatorship

Börgers, *An Introduction to the Theory of Mechanism Design*, Propositions 10.13 and 10.15
(pp. 199-201).

* `proposition_10_13_general`, `proposition_10_15_general`: any number of agents (at least two), any
  finite number of candidates (at least three), any weights `P`, and any type space which contains
  the finite type spaces and in which every type vector lies in a finite belief-closed subset. One
  equilibrium has all the properties (`exists_compromise_equilibrium`).
* `proposition_10_13`, `proposition_10_15`: the book's case, two agents and three candidates on the
  space of finite types.
* `proposition_10_13_all_weights`: Proposition 10.13 holds also for `p = 0` and `p = 1`. So the
  claim of endnote 8 is false, see the module `RandomCompromiseLimits`.

The proofs in the book allow arbitrary equilibria in truthful strategies. Such an equilibrium can
elect the candidate whom all agents like least (`proposition_10_13_proof_printed_false` in the
module `RandomCompromiseLimits`). Therefore an equilibrium is chosen in which nobody lists his worst
candidate.

**The construction.** Agent `i₀` with a positive weight has the best candidate `a` and the worst
candidate `c`, for the others it is the other way round; all like `b` second best. The type `X i₀`
wrongly expects types `Y` of the others who accept only `c`; so he can accept `a` and `b` without a
loss. The types `X j` of the others are certain of each other and of `X i₀`; they accept `c` and
`b`. The outcome is `b`. The book uses types for which the payoff types are common certainty; this
construction fails if a weight is zero or one, see the module `RandomCompromiseNumbers`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {C : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype C]

omit [Fintype ι] [DecidableEq ι] [Fintype C] in
theorem typeUtility_eq {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T} {i : ι} {x : T i}
    {θ : Θ i} {v : StrictUtility C} (hx : 𝒯.payoffType i x = θ) (hθ : U i θ = v) :
    typeUtility U 𝒯 i x = v.1 := by
  rw [typeUtility, hx, hθ]

/-- **The equilibrium for Propositions 10.13 and 10.15.** A Bayesian equilibrium of random
dictatorship with compromise in truthful strategies in which nobody lists his worst candidate.
At some type vector `τ` the candidate `b` is chosen for sure. Nobody likes `b` best or least, but
every best candidate of an agent is the worst one of another agent. Some type gains strictly
compared with random dictatorship. -/
theorem exists_compromise_equilibrium [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧
      IsTruthfulProfile U 𝒯 σ ∧ AvoidsWorstProfile U 𝒯 σ ∧
      (∃ (τ : (i : ι) → T i) (b : C), (compromise P).outcomeAt σ τ = dirac b ∧
        (∀ i, ¬ IsBestCandidate (typeUtility U 𝒯 i (τ i)) b) ∧
        (∀ i, ¬ IsWorstCandidate (typeUtility U 𝒯 i (τ i)) b) ∧
        ∀ i, ∃ j, IsWorstCandidate (typeUtility U 𝒯 j (τ j))
          (bestOf (typeUtility U 𝒯 i (τ i)))) ∧
      ∃ i x, interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) i x
          (dictatorStrategy U 𝒯 i x) <
        interimUtility (votingUtility U) 𝒯 (compromise P) σ i x (σ i x) := by
  classical
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
  obtain ⟨i₀, hi₀⟩ := P.support_weights_nonempty
  have hp : 0 < P.weights i₀ := weights_pos_iff.2 hi₀
  have hp1 : P.weights i₀ ≤ 1 := by
    rw [← expect_single]
    exact (expect_mono fun j _ => by split_ifs <;> norm_num).trans_eq (expect_const P 1)
  set η : ℝ := 1 - P.weights i₀ / 2 with hη
  set η' : ℝ := 1 - P.weights i₀ / 3 with hη'
  obtain ⟨v, hva, hvb, hvc, hv⟩ := exists_medal_utility hab hac hbc (η := η)
    (by linarith) (by linarith)
  obtain ⟨v', hva', hvb', hvc', hv'⟩ := exists_medal_utility hab hac hbc (η := η')
    (by linarith) (by linarith)
  obtain ⟨w, hwc, hwb, hwa, hw⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := η)
    (by linarith) (by linarith)
  obtain ⟨w', hwc', hwb', hwa', hw'⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := η')
    (by linarith) (by linarith)
  choose θ hθ using fun i => hU i (if i = i₀ then v else w)
  choose θ' hθ' using fun i => hU i (if i = i₀ then v' else w')
  obtain ⟨X, Y, hXθ, hYθ, hY, hr, hnr⟩ := exists_two_types hfin θ θ' (· = i₀)
  have hX0 : typeUtility U 𝒯 i₀ (X i₀) = v.1 :=
    typeUtility_eq (hXθ i₀) (by rw [hθ]; simp only [↓reduceIte])
  have hX : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (X i) = w.1 := fun i hi =>
    typeUtility_eq (hXθ i) (by rw [hθ]; simp only [hi, ↓reduceIte])
  have hY1 : ∀ i, i ≠ i₀ → typeUtility U 𝒯 i (Y i) = w'.1 := fun i hi =>
    typeUtility_eq (hYθ i) (by rw [hθ']; simp only [hi, ↓reduceIte])
  have hbestv : IsBestCandidate v.1 a := fun x => by
    by_cases hx : x = a
    · rw [hx]
    · rw [hva]; linarith [(hv x hx).2]
  have hbestw : ∀ x, w.1 x ≤ 1 := fun x => by
    by_cases hx : x = c
    · rw [hx, hwc]
    · linarith [(hw x hx).2]
  have hbestw' : IsBestCandidate w'.1 c := fun x => by
    by_cases hx : x = c
    · rw [hx]
    · rw [hwc']; linarith [(hw' x hx).2]
  have hav : bestOf v.1 = a := (eq_bestOf v.2 hbestv).symm
  have hcw : bestOf w.1 = c := (eq_bestOf w.2 fun x => by rw [hwc]; exact hbestw x).symm
  have hcw' : bestOf w'.1 = c := (eq_bestOf w'.2 hbestw').symm
  have hworstv : IsWorstCandidate v.1 c := fun x => by
    by_cases hx : x = a
    · rw [hx, hva, hvc]; exact zero_le_one
    · rw [hvc]; exact (hv x hx).1
  have hworstw : IsWorstCandidate w.1 a := fun x => by
    by_cases hx : x = c
    · rw [hx, hwc, hwa]; exact zero_le_one
    · rw [hwa]; exact (hw x hx).1
  have hXY : ∀ i, X i ≠ Y i := by
    intro i h
    have h1 : θ i = θ' i := by rw [← hXθ, ← hYθ, h]
    have h2 : (if i = i₀ then v else w) = if i = i₀ then v' else w' := by rw [← hθ, ← hθ', h1]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hvb'] at hvb; linarith
    · simp only [hi, ↓reduceIte] at h2
      rw [h2, hwb'] at hwb; linarith
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  -- the sets of acceptable candidates
  let E : ι → {D : Finset C // D.Nonempty} := fun i =>
    if i = i₀ then ⟨{a, b}, Finset.insert_nonempty _ _⟩ else ⟨{c, b}, Finset.insert_nonempty _ _⟩
  have hE0 : ∀ x, x ∈ (E i₀).1 ↔ x = a ∨ x = b := fun x => by simp [E]
  have hE1 : ∀ i, i ≠ i₀ → ∀ x, x ∈ (E i).1 ↔ x = c ∨ x = b := fun i hi x => by simp [E, hi]
  let D : ι → CompromiseStrategy C :=
    fun k => (E k, rankingOf _ (typeUtility_injective U 𝒯 k (X k)))
  have hbD : ∀ j, pick D j = b := by
    have hag : ∀ x, x ∈ agreed D ↔ x = b := by
      intro x
      rw [mem_agreed]
      constructor
      · intro h
        rcases (hE0 x).1 (h i₀) with hx | hx
        · rcases (hE1 j₀ hj₀ x).1 (h j₀) with hx' | hx'
          · exact absurd (hx.symm.trans hx') hac
          · exact hx'
        · exact hx
      · rintro rfl i
        by_cases hi : i = i₀
        · rw [hi]; exact (hE0 x).2 (Or.inr rfl)
        · exact (hE1 i hi x).2 (Or.inr rfl)
    intro j
    exact (hag _).1 (pick_mem_agreed ⟨b, (hag b).2 rfl⟩ j)
  obtain ⟨σ, hσ, hσX, hσo⟩ := exists_two_type_equilibrium (P := P) (r := (· = i₀)) h𝒯 U hXY hY hr
    hnr E (by
      rintro i rfl
      refine ⟨j₀, hj₀, ?_⟩
      rw [hY1 j₀ hj₀, hcw', hE0]
      rintro (h | h)
      · exact hac h.symm
      · exact hbc h.symm) (by
      intro i hi s
      have h1 : expect P (fun j => typeUtility U 𝒯 i (X i) (pick D j)) = η := by
        rw [hX i hi]
        simp only [hbD, hwb, expect_const]
      refine le_trans ?_ h1.ge
      rw [hX i hi]
      refine expect_pick_le (typeUtility_injective U 𝒯 i₀ (X i₀)) (k := i₀) ?_ ?_ ?_ hbestw ?_
      · rw [Function.update_of_ne (Ne.symm hi)]
      · intro x hx
        rw [Function.update_of_ne (Ne.symm hi)] at hx
        rcases (hE0 x).1 hx with rfl | rfl
        · rw [hwa]; linarith
        · rw [hwb]
      · rw [hX0, hav, hwa]
      · linarith)
  have htr : ∀ i x, ∀ s ∈ (σ i x).weights.support,
      IsTruthful (typeUtility_injective U 𝒯 i x) s ∧ AvoidsWorst (typeUtility U 𝒯 i x) s := by
    intro i x s hs
    by_cases hx : x = X i
    · subst hx
      rw [hσX, mem_support_dirac] at hs
      subst hs
      by_cases hi : i = i₀
      · subst hi
        refine ⟨⟨?_, rfl⟩, ?_⟩
        · change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
          rw [hX0, hav]; exact (hE0 a).2 (Or.inl rfl)
        · change worstOf (typeUtility U 𝒯 i (X i)) ∉ (E i).1
          rw [hX0, ← eq_worstOf v.2 hworstv]
          exact fun h => ((hE0 c).1 h).elim (fun h => hac h.symm) fun h => hbc h.symm
      · refine ⟨⟨?_, rfl⟩, ?_⟩
        · change bestOf (typeUtility U 𝒯 i (X i)) ∈ (E i).1
          rw [hX i hi, hcw]; exact (hE1 i hi c).2 (Or.inl rfl)
        · change worstOf (typeUtility U 𝒯 i (X i)) ∉ (E i).1
          rw [hX i hi, ← eq_worstOf w.2 hworstw]
          exact fun h => ((hE1 i hi a).1 h).elim (fun h => hac h) fun h => hab h
    · exact hσo i x hx s hs
  have hout : (compromise P).outcomeAt σ X = dirac b := by
    rw [outcomeAt_of_dirac hσX]
    refine lottery_ext_expect fun f => ?_
    rw [expect_compromise, expect_dirac]
    exact (expect_congr fun j _ => by rw [hbD]).trans (expect_const _ _)
  refine ⟨σ, hσ, fun i x s hs => (htr i x s hs).1, fun i x s hs => (htr i x s hs).2,
    ⟨X, b, hout, fun i h => ?_, fun i h => ?_, fun i => ?_⟩, j₀, X j₀, ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      have := h a
      rw [hX0, hva, hvb] at this; linarith
    · have := h c
      rw [hX i hi, hwc, hwb] at this; linarith
  · by_cases hi : i = i₀
    · subst hi
      have := h c
      rw [hX0, hvc, hvb] at this; linarith
    · have := h a
      rw [hX i hi, hwa, hwb] at this; linarith
  · by_cases hi : i = i₀
    · subst hi
      exact ⟨j₀, by rw [hX0, hav, hX j₀ hj₀]; exact hworstw⟩
    · exact ⟨i₀, by rw [hX i hi, hcw, hX0]; exact hworstv⟩
  · have h1 : interimUtility (votingUtility U) 𝒯 (compromise P) σ j₀ (X j₀) (σ j₀ (X j₀)) = η := by
      rw [interimUtility_voting_self, hnr j₀ hj₀, expect_dirac, combine_self, hout, expect_dirac,
        hX j₀ hj₀, hwb]
    have h2 : interimUtility (votingUtility U) 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) j₀ (X j₀)
        (dictatorStrategy U 𝒯 j₀ (X j₀)) = 1 - P.weights i₀ := by
      rw [interimUtility_dictatorship, hnr j₀ hj₀, expect_dirac, combine_self, hX j₀ hj₀,
        ← expect_single P i₀, ← expect_const P 1, ← expect_sub]
      refine expect_congr fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj
        rw [hX0, hav, hwa]; simp
      · rw [hX j hj, hcw, hwc]; simp [hj]
    rw [h1, h2]
    linarith

/-! ## Propositions 10.13 and 10.15 -/

/-- **Propositions 10.13 and 10.15** (Börgers, pp. 199-201) for any number of agents (at least two),
any finite number of candidates (at least three) and any weights `P`: one Bayesian equilibrium of
random dictatorship with compromise is in truthful strategies, is ranked above random dictatorship
by interim Pareto welfare and by ex post equity, and satisfies positive and negative unanimity. -/
theorem proposition_10_13_15_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 (compromise P) σ
        (dictatorship P) (dictatorStrategy U 𝒯) ∧
      RanksAbove (equityWelfare U) 𝒯 (compromise P) σ (dictatorship P) (dictatorStrategy U 𝒯) ∧
      PositiveUnanimity U 𝒯 (compromise P) σ ∧ NegativeUnanimity U 𝒯 (compromise P) σ := by
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨σ, h1, h2, h3, ⟨τ, b, h4, h5, h6, h7⟩, h8⟩ :=
    exists_compromise_equilibrium h𝒯 hfin hC hU P
  refine ⟨σ, h1, h2, ranksAbove_interim_iff.2
    ⟨fun i x => claim_10_11_truthful_interim h1 h2 i x, h8⟩,
    ranksAbove_equity_iff.2 ⟨truthful_equity h2 h3, τ, ?_⟩, truthful_positiveUnanimity h2,
    truthful_negativeUnanimity h2 h3⟩
  obtain ⟨i, -⟩ := P.support_weights_nonempty
  rw [h4, expect_dirac, equityOf_eq_half (v := fun i => typeUtility U 𝒯 i (τ i)) (h5 i) h6,
    expect_dictatorship, expect_congr (g := fun _ => 0) fun j _ => ?_, expect_const]
  · norm_num
  · obtain ⟨k, hk⟩ := h7 j
    exact equityOf_eq_zero (fun i => typeUtility_injective U 𝒯 i (τ i)) hk

/-- **Proposition 10.13** (Börgers, p. 199) for any number of agents and candidates and any weights:
see `proposition_10_13_15_general`. -/
theorem proposition_10_13_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 (compromise P) σ
        (dictatorship P) (dictatorStrategy U 𝒯) ∧
      PositiveUnanimity U 𝒯 (compromise P) σ ∧ NegativeUnanimity U 𝒯 (compromise P) σ :=
  (proposition_10_13_15_general h𝒯 hfin hC hU P).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **Proposition 10.15** (Börgers, p. 200) for any number of agents and candidates and any weights.
The book does not know whether the result holds for more than three candidates (p. 195). It does. -/
theorem proposition_10_15_general [Nontrivial ι] [Nonempty C] {𝒯 : TypeSpace Θ T}
    (h𝒯 : 𝒯.IsLocallyFinite) (hfin : 𝒯.ContainsFiniteSpaces) (hC : 3 ≤ Fintype.card C)
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    ∃ σ : StrategyProfile T fun _ => CompromiseStrategy C,
      IsBayesianEquilibrium (votingUtility U) 𝒯 (compromise P) σ ∧ IsTruthfulProfile U 𝒯 σ ∧
      RanksAbove (equityWelfare U) 𝒯 (compromise P) σ (dictatorship P) (dictatorStrategy U 𝒯) :=
  (proposition_10_13_15_general h𝒯 hfin hC hU P).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- **Proposition 10.13 for all weights** `p ∈ [0, 1]`, also for the deterministic dictatorships
`p = 0` and `p = 1`. Two agents, three candidates, the space of finite types. -/
theorem proposition_10_13_all_weights {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ ∧
      NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ :=
  proposition_10_13_general finiteTypes_isLocallyFinite finiteTypes_containsFiniteSpaces (by simp)
    hU _

/-- **Proposition 10.13** (Börgers, p. 199). Two agents, three candidates, and the space of finite
types. For every `p ∈ (0, 1)`, `p`-random dictatorship with compromise has a Bayesian equilibrium
which interim Pareto dominates `p`-random dictatorship and satisfies positive and negative
unanimity. The equilibrium is in truthful strategies. -/
theorem proposition_10_13 {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0.le h1.le)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (interimParetoWelfare (votingUtility U)) (finiteTypes hΘ)
        (compromise (bookWeights p h0.le h1.le)) σ
        (dictatorship (bookWeights p h0.le h1.le)) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0.le h1.le)) σ ∧
      NegativeUnanimity U (finiteTypes hΘ) (compromise (bookWeights p h0.le h1.le)) σ :=
  proposition_10_13_all_weights hΘ hU h0.le h1.le

/-- **Proposition 10.15** (Börgers, p. 200). Two agents, three candidates, and the space of finite
types. For every `p ∈ [0, 1]`, `p`-random dictatorship with compromise has a Bayesian equilibrium in
truthful strategies which dominates `p`-random dictatorship in terms of ex post equity. -/
theorem proposition_10_15 {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ σ : StrategyProfile (FiniteType Θ) fun _ => CompromiseStrategy (Fin 3),
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ)
        (compromise (bookWeights p h0 h1)) σ ∧
      IsTruthfulProfile U (finiteTypes hΘ) σ ∧
      RanksAbove (equityWelfare U) (finiteTypes hΘ) (compromise (bookWeights p h0 h1)) σ
        (dictatorship (bookWeights p h0 h1)) (dictatorStrategy U (finiteTypes hΘ)) :=
  proposition_10_15_general finiteTypes_isLocallyFinite finiteTypes_containsFiniteSpaces (by simp)
    hU _

end Borgers.RobustDesign
