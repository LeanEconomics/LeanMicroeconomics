/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.IncompleteInformation
import MWGSimultaneousMoveGames.Bayesian

/-!
# Games of incomplete information: MWG's Bayesian games, and examples

Krishna, *Auction Theory*, Appendix F, pp. 295-298.

* With finitely many signals, ex ante optimality (F.2) is MWG's Bayesian Nash equilibrium
  (Definition 8.E.1), interim payoffs are MWG's (8.E.2) at signals with positive probability, and
  (F.1) at those signals is MWG's Proposition 8.E.1. Every MWG Bayesian game with a prior arises
  in this way (`exists_toMWG_eq`).
* Two-player examples with binary actions and signals: a dominant strategy equilibrium
  (`matchGame`), an ex post equilibrium that is not in dominant strategies (`coordGame`), and a
  Bayesian-Nash equilibrium that is not ex post (`guessGame`), so both inclusions on p. 297 are
  strict in general.
* `claim_F_g`: with payoff-equivalent actions a strategy can be optimal against everything and
  still not dominant in the book's sense.
* `claim_F_h`: interim dominance is not weaker than the book's dominance as printed on p. 298:
  the strict inequality may occur only at signals of probability zero.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### MWG's Bayesian games -/

namespace IncompleteGame

variable {ι : Type*} [DecidableEq ι] {A X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The Bayesian game of MWG, Section 8.E, with the same payoffs and prior probabilities. -/
noncomputable def toMWG (G : IncompleteGame A X) :
    MWG.SimultaneousMoveGames.BayesianGame ι A X where
  prior x := G.prior.real {x}
  payoff := G.payoff

variable [Fintype ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (G : IncompleteGame A X)

/-- The prior probabilities are a probability vector. -/
theorem toMWG_isPrior : G.toMWG.IsPrior := by
  have := G.prior_prob
  refine ⟨fun x => measureReal_nonneg, ?_⟩
  change ∑ x, G.prior.real {x} = 1
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Ex ante payoffs are MWG's (8.E.1). -/
theorem exAnte_eq_expectedPayoff (α : ∀ i, X i → A i) (i : ι) :
    G.exAnte α i = G.toMWG.expectedPayoff α i := by
  have := G.prior_prob
  rw [exAnte, integral_fintype Integrable.of_finite]
  rfl

/-- With finitely many signals, ex ante optimality (F.2) is MWG's Definition 8.E.1. -/
theorem isExAnteEq_iff_toMWG (α : ∀ i, X i → A i) : G.IsExAnteEq α ↔ G.toMWG.IsBNE α := by
  have := G.prior_prob
  rw [MWG.SimultaneousMoveGames.BayesianGame.isBNE_iff]
  refine forall_congr' fun i => forall_congr' fun α' => ?_
  rw [exAnte_eq_expectedPayoff, exAnte_eq_expectedPayoff]
  exact ⟨fun h => h Integrable.of_finite, fun h _ => h⟩

/-- Player `i`'s signal is `t` with MWG's probability. -/
theorem prior_map_singleton (i : ι) [∀ i, DecidableEq (X i)] (t : X i) :
    (G.prior.map fun x => x i).real {t} = G.toMWG.typeProb i t := by
  have := G.prior_prob
  rw [measureReal_def, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton t),
    ← measureReal_def]
  change _ = ∑ x ∈ _, G.prior.real {x}
  rw [sum_measureReal_singleton]
  congr 1
  ext x
  simp

/-- Interim payoffs at signals with positive probability are MWG's (8.E.2). -/
theorem interim_eq_condPayoff [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) (i : ι) (t : X i)
    (ht : 0 < G.toMWG.typeProb i t) (a : A i) :
    G.interim α i t a = G.toMWG.condPayoff α i t a := by
  have := G.prior_prob
  have := (G.post_spec i).markov
  have hi : Measurable fun x : ∀ j, X j => x i := measurable_pi_apply i
  -- `P{x} = P(X_i = t) · post{x}` for profiles with `x_i = t`
  have hpost : ∀ x : ∀ j, X j, x i = t →
      G.prior.real {x} = G.toMWG.typeProb i t * (G.post i t).real {x} := by
    intro x hx
    have hbind : G.prior {x} = ∫⁻ s, G.post i s {x} ∂(G.prior.map fun x => x i) := by
      conv_lhs => rw [← (G.post_spec i).average]
      exact Measure.bind_apply (measurableSet_singleton x) (G.post i).aemeasurable
    have hzero : ∀ s, s ≠ t → G.post i s {x} = 0 := by
      intro s hs
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 ((G.post_spec i).own s))
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact fun h => hs (h.symm.trans hx)
    rw [lintegral_fintype, Finset.sum_eq_single t (fun s _ hs => by rw [hzero s hs, zero_mul])
      (fun h => absurd (Finset.mem_univ t) h)] at hbind
    rw [measureReal_def, hbind, ENNReal.toReal_mul, mul_comm, ← prior_map_singleton]
    rfl
  have hzero' : ∀ x : ∀ j, X j, x i ≠ t → (G.post i t).real {x} = 0 := by
    intro x hx
    rw [measureReal_def, measure_mono_null (fun y hy => ?_) (ae_iff.1 ((G.post_spec i).own t)),
      ENNReal.toReal_zero]
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hx
  rw [interim, integral_fintype Integrable.of_finite,
    MWG.SimultaneousMoveGames.BayesianGame.condPayoff, eq_div_iff ht.ne', Finset.sum_mul,
    MWG.SimultaneousMoveGames.BayesianGame.typeGain, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · change _ = G.prior.real {x} * G.payoff i _ x
    rw [hpost x hx, smul_eq_mul]
    change _ * G.payoff i (Function.update (playAt α x) i a) x * _ =
      _ * G.payoff i (Function.update (playAt α x) i a) x
    ring
  · rw [hzero' x hx, zero_smul, zero_mul]

/-- **Bridge to MWG, Proposition 8.E.1.** With finitely many signals, `α` is a Bayesian Nash
equilibrium of the MWG game iff (F.1) holds at every signal that has positive probability. -/
theorem toMWG_isBNE_iff [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) :
    G.toMWG.IsBNE α ↔ ∀ i (t : X i), 0 < G.toMWG.typeProb i t → ∀ a,
      G.interim α i t a ≤ G.interim α i t (α i t) := by
  rw [G.toMWG.proposition_8_E_1 G.toMWG_isPrior]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun ht =>
    forall_congr' fun a => ?_
  rw [G.interim_eq_condPayoff α i t ht, G.interim_eq_condPayoff α i t ht]

/-- If every signal of every player has positive probability, the two definitions of Bayesian-Nash
equilibrium agree. In general Krishna's implies MWG's. -/
theorem isBNE_iff_toMWG [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) :
    (G.IsBNE α → G.toMWG.IsBNE α) ∧
      ((∀ i t, 0 < G.toMWG.typeProb i t) → (G.IsBNE α ↔ G.toMWG.IsBNE α)) := by
  refine ⟨fun h => (G.toMWG_isBNE_iff α).2 fun i t _ a => h i t a, fun hpos => ?_⟩
  exact ⟨fun h => (G.toMWG_isBNE_iff α).2 fun i t _ a => h i t a,
    fun h i t a => (G.toMWG_isBNE_iff α).1 h i t (hpos i t) a⟩

/-- Every Bayesian game of MWG with a prior distribution is the game of an `IncompleteGame`. -/
theorem exists_toMWG_eq (M : MWG.SimultaneousMoveGames.BayesianGame ι A X) (hM : M.IsPrior) :
    ∃ G : IncompleteGame A X, G.toMWG = M := by
  set P : Measure (∀ j, X j) := ∑ x, ENNReal.ofReal (M.prior x) • Measure.dirac x with hP
  have hsing : ∀ x, P {x} = ENNReal.ofReal (M.prior x) := by
    intro x
    rw [hP, Measure.finsetSum_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · exact fun h => absurd (Finset.mem_univ x) h
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [hsing]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hM.1 x, hM.2, ENNReal.ofReal_one]
  obtain ⟨S, hS⟩ := exists_signalStructure P hprob
  refine ⟨⟨S, M.payoff⟩, ?_⟩
  have : (fun x => S.prior.real {x}) = M.prior := by
    funext x
    rw [hS, measureReal_def, hsing, ENNReal.toReal_ofReal (hM.1 x)]
  unfold toMWG
  rw [this]

end IncompleteGame

/-! ### Examples with two players, two signals and two actions -/

/-- A signal that is `true` with probability `p`. -/
noncomputable def bernoulliSignal (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- It is a probability measure for `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliSignal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliSignal p) := by
  refine ⟨?_⟩
  simp [bernoulliSignal, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]

/-- Expectations with respect to a binary signal. -/
theorem integral_bernoulliSignal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂(bernoulliSignal p) = p * g true + (1 - p) * g false := by
  rw [bernoulliSignal, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
    (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), smul_eq_mul, smul_eq_mul]

/-- Two independent binary signals: player `false`'s is `true` with probability `1/2`, player
`true`'s with probability `p`. -/
noncomputable def binarySignals (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    SignalStructure (fun _ : Bool => Bool) :=
  have : ∀ i : Bool, IsProbabilityMeasure (bernoulliSignal (if i then p else 1 / 2)) := fun i => by
    cases i
    · exact isProbabilityMeasure_bernoulliSignal (by norm_num) (by norm_num)
    · exact isProbabilityMeasure_bernoulliSignal h0 h1
  SignalStructure.indep fun i : Bool => bernoulliSignal (if i then p else 1 / 2)

/-- The interim payoff of player `false` with binary signals, when the payoff does not depend on his
own signal. -/
theorem interim_binarySignals {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (u : Bool → (Bool → Bool) → (Bool → Bool) → ℝ) (α : Bool → Bool → Bool) (t a : Bool)
    (g : Bool → ℝ)
    (hg : ∀ x : Bool → Bool,
      u false (Function.update (playAt α x) false a) (Function.update x false t) = g (x true)) :
    IncompleteGame.interim ⟨binarySignals p h0 h1, u⟩ α false t a =
      p * g true + (1 - p) * g false := by
  have : ∀ i : Bool, IsProbabilityMeasure (bernoulliSignal (if i then p else 1 / 2)) := fun i => by
    cases i
    · exact isProbabilityMeasure_bernoulliSignal (by norm_num) (by norm_num)
    · exact isProbabilityMeasure_bernoulliSignal h0 h1
  refine (IncompleteGame.interim_indep _ u α false t a (measurable_of_finite _)).trans ?_
  simp only [hg]
  have hev := measurePreserving_eval
    (fun i : Bool => bernoulliSignal (if i then p else 1 / 2)) true
  have := integral_map (μ := Measure.pi fun i : Bool => bernoulliSignal (if i then p else 1 / 2))
    (measurable_pi_apply true).aemeasurable (f := g)
    (measurable_of_finite g).aestronglyMeasurable
  refine this.symm.trans ?_
  have hmap : (Measure.pi fun i : Bool => bernoulliSignal (if i then p else 1 / 2)).map
      (fun x => x true) = bernoulliSignal p := by simpa using hev.map_eq
  rw [hmap]
  exact integral_bernoulliSignal h0 h1 g

/-- Each player wants to match his own signal: `u_i(a, x) = 1` if `a_i = x_i`, else `0`. -/
noncomputable def matchGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff i a x := if a i = x i then 1 else 0

/-- A game with a dominant strategy equilibrium: reporting one's own signal dominates every other
strategy in `matchGame`. It is also an ex post and an undominated equilibrium. -/
theorem matchGame_isDominantEq : matchGame.IsDominantEq (fun _ t => t) ∧
    matchGame.IsExPost (fun _ t => t) ∧ matchGame.IsUndominatedEq (fun _ t => t) := by
  have h : matchGame.IsDominantEq (fun _ t => t) := by
    intro i α' hα'
    refine ⟨fun x a => ?_, ?_⟩
    · simp only [matchGame, Function.update_self, ↓reduceIte]
      split_ifs <;> norm_num
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 hα'
      refine ⟨fun _ => t, fun _ => t, ?_⟩
      simp only [matchGame, Function.update_self, ↓reduceIte, ht]
      norm_num
  exact ⟨h, IncompleteGame.claim_F_c h (IncompleteGame.interimIntegrable_of_finite _),
    h.isUndominatedEq (IncompleteGame.interimIntegrable_of_finite _)⟩

/-- Both players want to choose the same action, whatever the signals. -/
noncomputable def coordGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff _ a _ := if a false = a true then 1 else 0

/-- The first inclusion on p. 297 can be strict: in `coordGame` both playing `true` is an ex post
equilibrium but not a dominant strategy equilibrium. -/
theorem claim_F_e_strict_left :
    coordGame.IsExPost (fun _ _ => true) ∧ ¬ coordGame.IsDominantEq (fun _ _ => true) := by
  constructor
  · refine IncompleteGame.NoRegret.isExPost ?_ (IncompleteGame.interimIntegrable_of_finite _)
    intro i x a
    simp only [coordGame, playAt, ↓reduceIte]
    split_ifs <;> norm_num
  · intro h
    have := (h false).isAlwaysOptimal (fun _ => true) (fun _ => false) false
    simp [coordGame] at this
    norm_num at this

/-- Player `false` wants to guess the signal of player `true`. -/
noncomputable def guessGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff i a x := if i = false ∧ a false = x true then 1 else 0

/-- The second inclusion on p. 297 can be strict: in `guessGame` always guessing `true` is a
Bayesian-Nash equilibrium, since each guess is right with probability `1/2`, but not an ex post
equilibrium. -/
theorem claim_F_e_strict_right :
    guessGame.IsBNE (fun _ _ => true) ∧ ¬ guessGame.IsExPost (fun _ _ => true) := by
  constructor
  · intro i t a
    cases i
    · have hval : ∀ b : Bool, guessGame.interim (fun _ _ => true) false t b = 1 / 2 := by
        intro b
        refine (interim_binarySignals _ _ _ _ t b (fun s => if b = s then 1 else 0)
          fun x => ?_).trans ?_
        · simp
        · cases b <;> norm_num
      rw [hval, hval]
    · refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      simp [IncompleteGame.devPayoff, guessGame]
  · rintro ⟨-, h⟩
    have := h false (fun _ => false) false
    simp [guessGame, playAt] at this
    norm_num at this

/-- Dominance in the book's sense (Krishna, p. 296) needs a strict inequality against *every* other
strategy. When all actions give the same payoff every strategy is optimal whatever the others do,
so every profile is an ex post equilibrium, but no strategy is dominant. -/
theorem claim_F_g (S : SignalStructure (fun _ : Bool => Bool)) :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) := ⟨S, fun _ _ _ => 0⟩
    (∀ i α, G.IsAlwaysOptimal i α) ∧ (∀ α, G.IsExPost α) ∧ ∀ i α, ¬ G.IsDominant i α := by
  intro G
  refine ⟨fun i α x a b => le_rfl, fun α => IncompleteGame.NoRegret.isExPost
    (fun i x a => le_rfl) (IncompleteGame.interimIntegrable_of_finite _), fun i α h => ?_⟩
  have hne : (fun t => !(α t)) ≠ α := fun h' => by simpa using congrFun h' true
  obtain ⟨x, a, hlt⟩ := (h _ hne).2
  exact lt_irrefl _ hlt

/-- Krishna, p. 298, calls interim dominance weaker than dominance. As printed this fails: here
player `true`'s signal is surely `false`, and player `false` gains from the action `true` only if
that signal is `true`. The action `true` dominates `false`, but the interim payoffs are equal. For
the corrected statement see `IncompleteGame.claim_F_f`. -/
theorem claim_F_h_printed_false :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) :=
      ⟨binarySignals 0 le_rfl zero_le_one,
        fun i a x => if i = false ∧ a false = true ∧ x true = true then 1 else 0⟩
    G.Dominates false (fun _ => true) (fun _ => false) ∧
      ¬ G.InterimDominates false (fun _ => true) (fun _ => false) := by
  intro G
  refine ⟨⟨fun x a => ?_, fun _ => true, fun _ => true, ?_⟩, ?_⟩
  · simp only [G, Function.update_self]
    split_ifs <;> simp_all
  · simp [G]
  · rintro ⟨-, β, t, hlt⟩
    have h1 : G.interim β false t true = 0 := by
      refine (interim_binarySignals le_rfl zero_le_one _ β t true (fun s => if s then 1 else 0)
        fun x => ?_).trans ?_
      · simp
      · norm_num
    have h2 : G.interim β false t false = 0 := by
      refine (interim_binarySignals le_rfl zero_le_one _ β t false (fun _ => 0)
        fun x => ?_).trans ?_
      · simp
      · norm_num
    rw [h1, h2] at hlt
    exact lt_irrefl _ hlt

/-- Interim dominance does not imply dominance (Krishna, p. 298): the action `true` gives player
`false` the payoff `3` or `-1` with equal chances and `false` gives `0`. -/
theorem claim_F_i :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) :=
      ⟨binarySignals (1 / 2) (by norm_num) (by norm_num),
        fun i a x => if i = false ∧ a false = true then (if x true then 3 else -1) else 0⟩
    G.InterimDominates false (fun _ => true) (fun _ => false) ∧
      ¬ G.Dominates false (fun _ => true) (fun _ => false) := by
  intro G
  have h1 : ∀ β t, G.interim β false t true = 1 := by
    intro β t
    refine (interim_binarySignals _ _ _ β t true (fun s => if s then 3 else -1)
      fun x => ?_).trans ?_
    · simp
    · norm_num
  have h2 : ∀ β t, G.interim β false t false = 0 := by
    intro β t
    refine (interim_binarySignals _ _ _ β t false (fun _ => 0) fun x => ?_).trans ?_
    · simp
    · norm_num
  refine ⟨⟨fun β t => ?_, fun _ _ => true, true, ?_⟩, fun h => ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num
  · have := h.1 (fun _ => false) (fun _ => false)
    simp [G] at this
    norm_num at this

end Krishna.Foundations
