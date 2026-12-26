/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Basic
import KrishnaFoundations.ProductMeasures
import MWGSimultaneousMoveGames.Dominance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Games of incomplete information

Krishna, *Auction Theory*, Appendix F, pp. 295-298.

* `SignalStructure X`: a common prior on signal profiles `x ∈ ×_j X_j` (any measurable spaces),
  and for each player `i` and signal `t` the conditional law of the profile given `X_i = t`.
  `IncompleteGame A X` adds payoffs `u_i(a, x)`. A strategy is a function `X_i → A_i`.
* Dominance, dominant and undominated strategies, dominant strategy equilibrium, with the book's
  requirement of a strict inequality somewhere (`Dominates`, `IsDominant`, `IsUndominated`).
* Bayesian-Nash equilibrium (F.1), ex ante optimality (F.2), `equation_F_2` ((F.1) implies (F.2)),
  and the almost-sure converse `equation_F_1_ae`.
* Ex post equilibrium: Nash equilibrium of `G(x)` for every `x`, robustness to the prior, and the
  inclusions between the three sets of equilibria.
* `SignalStructure.indep`: independent signals; `exists_signalStructure`: any prior on standard
  Borel signal spaces has conditional laws.

Choices the book leaves open:

1. (F.1) is required for *every* `x_i`, so it depends on the version of the conditional law at
   signals of probability zero. The version is part of the structure, and each `post i t` is
   concentrated on profiles with `x_i = t`.
2. Expected payoffs are Bochner integrals, which are `0` for functions that are not integrable.
   Results that compare expectations assume that the payoffs involved are integrable.
3. The converse needs measurable deviations: the interim payoff of every action must be
   approximated by actions from one countable set. This holds if `A_i` is countable, or if interim
   payoffs are continuous in the action.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### Games -/

/-- Krishna, p. 295: a game consists of players `ι`, action sets `A i`, and payoffs
`u_i : ×_j A_j → ℝ`. This is MWG's normal form. -/
abbrev Game (ι : Type*) (A : ι → Type*) := MWG.NoncooperativeGames.NormalForm ι A

variable {ι : Type*} [DecidableEq ι] {A X : ι → Type*}

/-- Krishna, p. 295: a Nash equilibrium of a game. This is MWG's definition. -/
abbrev IsNash (G : Game ι A) (a : ∀ i, A i) : Prop :=
  MWG.SimultaneousMoveGames.IsNashEquilibrium G a

/-- **Nash equilibrium** (Krishna, p. 295): `u_i(a*) ≥ u_i(a_i, a*_{-i})` for all `i` and
`a_i`. -/
theorem isNash_iff (G : Game ι A) (a : ∀ i, A i) :
    IsNash G a ↔ ∀ i (b : A i), G.payoff i (Function.update a i b) ≤ G.payoff i a := Iff.rfl

/-! ### Signals and games of incomplete information -/

variable [∀ i, MeasurableSpace (X i)]

variable (P : Measure (∀ j, X j)) (i : ι) (K : ProbabilityTheory.Kernel (X i) (∀ j, X j)) in
/-- `K` is a version of the conditional law of the signal profile given player `i`'s signal under
the prior `P`: given the signal `t`, the profile has `x_i = t`, and averaging `K` over the law of
`X_i` gives back `P`. -/
structure IsPosterior : Prop where
  markov : ProbabilityTheory.IsMarkovKernel K
  own : ∀ t, ∀ᵐ x ∂(K t), x i = t
  average : (P.map fun x => x i).bind K = P

variable (X) in
/-- The informational part of a game of incomplete information (Krishna, pp. 295-296): the
distribution of the signals `X = (X_i)`, and the conditional law of `X` given `X_i = t`. -/
structure SignalStructure where
  prior : Measure (∀ j, X j)
  prior_prob : IsProbabilityMeasure prior
  post : ∀ i, ProbabilityTheory.Kernel (X i) (∀ j, X j)
  post_spec : ∀ i, IsPosterior prior i (post i)

variable (A X) in
/-- **Game of incomplete information** (Krishna, p. 295): players `ι`, action sets `A i`, signal
sets `X i`, payoffs `u_i(a, x)`, and a distribution of the signals. -/
structure IncompleteGame where
  signals : SignalStructure X
  payoff : ι → (∀ j, A j) → (∀ j, X j) → ℝ

omit [DecidableEq ι] [∀ i, MeasurableSpace (X i)] in
/-- Krishna, p. 296: the actions `α(x) = (α_i(x_i))_i` played at the signal profile `x` under the
strategies `α_i : X_i → A_i`. -/
def playAt (α : ∀ i, X i → A i) (x : ∀ j, X j) : ∀ j, A j := fun j => α j (x j)

omit [∀ i, MeasurableSpace (X i)] in
/-- When player `i` switches to `α'`, only his action changes. -/
theorem playAt_update (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i) (x : ∀ j, X j) :
    playAt (Function.update α i α') x = Function.update (playAt α x) i (α' (x i)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [playAt]
  · simp [playAt, Function.update_of_ne hj]

omit [∀ i, MeasurableSpace (X i)] in
/-- Playing one's own strategy. -/
theorem playAt_update_self (α : ∀ i, X i → A i) (i : ι) (x : ∀ j, X j) :
    Function.update (playAt α x) i (α i (x i)) = playAt α x :=
  Function.update_eq_self i (playAt α x)

omit [DecidableEq ι] in
/-- The law of iterated expectations: conditional expectations given `X_i` exist and average to
the unconditional expectation. -/
theorem IsPosterior.integral_eq {P : Measure (∀ j, X j)} {i : ι}
    {K : ProbabilityTheory.Kernel (X i) (∀ j, X j)} (hK : IsPosterior P i K)
    {h : (∀ j, X j) → ℝ} (hh : Integrable h P) :
    Integrable (fun t => ∫ x, h x ∂(K t)) (P.map fun x => x i) ∧
      ∫ x, h x ∂P = ∫ t, ∫ x, h x ∂(K t) ∂(P.map fun x => x i) := by
  have := hK.markov
  have hh' : Integrable h ((P.map fun x => x i).bind K) := by rwa [hK.average]
  refine ⟨?_, ?_⟩
  · have h2 := hh'
    rw [Measure.comp_eq_comp_const_apply] at h2
    simpa using h2.integral_comp
  · conv_lhs => rw [← hK.average]
    have h2 := hh'
    rw [Measure.comp_eq_comp_const_apply] at h2 ⊢
    simpa using ProbabilityTheory.Kernel.integral_comp h2

namespace IncompleteGame

variable (G : IncompleteGame A X)

omit [DecidableEq ι] in
/-- The distribution of the signals. -/
abbrev prior : Measure (∀ j, X j) := G.signals.prior

omit [DecidableEq ι] in
/-- The conditional law of the signal profile given player `i`'s signal. -/
abbrev post (i : ι) : ProbabilityTheory.Kernel (X i) (∀ j, X j) := G.signals.post i

omit [DecidableEq ι] in
/-- The prior is a probability measure. -/
theorem prior_prob : IsProbabilityMeasure G.prior := G.signals.prior_prob

omit [DecidableEq ι] in
/-- `G.post i` is a version of the conditional law given player `i`'s signal. -/
theorem post_spec (i : ι) : IsPosterior G.prior i (G.post i) := G.signals.post_spec i

/-- Krishna, p. 297: the game `G(x)` with payoffs `u_i(·, x)`, in which the signals `x` are
known. -/
def gameAt (x : ∀ j, X j) : Game ι A where
  payoff i a := G.payoff i a x

/-- The payoff of player `i` at the signals `x` if he plays `a` and the others follow `α`. -/
def devPayoff (α : ∀ i, X i → A i) (i : ι) (a : A i) (x : ∀ j, X j) : ℝ :=
  G.payoff i (Function.update (playAt α x) i a) x

/-- **Interim expected payoff** (Krishna, (F.1), p. 296): `E[u_i(a, α_{-i}(X_{-i}), X) | X_i = t]`,
player `i`'s expected payoff from the action `a` when his signal is `t` and the others follow
`α`. -/
noncomputable def interim (α : ∀ i, X i → A i) (i : ι) (t : X i) (a : A i) : ℝ :=
  ∫ x, G.devPayoff α i a x ∂(G.post i t)

/-- **Ex ante expected payoff** (Krishna, (F.2), p. 296): `E[u_i(α(X), X)]`. -/
noncomputable def exAnte (α : ∀ i, X i → A i) (i : ι) : ℝ :=
  ∫ x, G.payoff i (playAt α x) x ∂G.prior

/-- **Bayesian-Nash equilibrium** (Krishna, (F.1), p. 296): for every player `i`, every signal `t`
and every action `a`, `E[u_i(α(X), X) | X_i = t] ≥ E[u_i(a, α_{-i}(X_{-i}), X) | X_i = t]`. -/
def IsBNE (α : ∀ i, X i → A i) : Prop :=
  ∀ i (t : X i) (a : A i), G.interim α i t a ≤ G.interim α i t (α i t)

/-- (F.1) for the signals `t ∈ T i` only. It is used when signals are modelled as real numbers but
the book's signal space is an interval such as `[0, ω]`. -/
def IsBNEOn (T : ∀ i, Set (X i)) (α : ∀ i, X i → A i) : Prop :=
  ∀ i, ∀ t ∈ T i, ∀ a : A i, G.interim α i t a ≤ G.interim α i t (α i t)

/-- A Bayesian-Nash equilibrium satisfies (F.1) on every set of signals. -/
theorem isBNE_iff_isBNEOn_univ (α : ∀ i, X i → A i) :
    G.IsBNE α ↔ G.IsBNEOn (fun _ => Set.univ) α :=
  ⟨fun h i t _ a => h i t a, fun h i t a => h i t (Set.mem_univ t) a⟩

/-- **Ex ante optimality** (Krishna, (F.2), p. 296): no player gains in ex ante expected payoff by
another strategy. Alternative strategies are those whose expected payoff exists. -/
def IsExAnteEq (α : ∀ i, X i → A i) : Prop :=
  ∀ i (α' : X i → A i),
    Integrable (fun x => G.payoff i (playAt (Function.update α i α') x) x) G.prior →
      G.exAnte (Function.update α i α') i ≤ G.exAnte α i

/-- The interim payoff of every action exists when the others follow `α`. -/
def InterimIntegrable (α : ∀ i, X i → A i) : Prop :=
  ∀ i (t : X i) (a : A i), Integrable (G.devPayoff α i a) (G.post i t)

/-! ### Interim and ex ante payoffs -/

/-- Given the signal `t`, only the action at `t` matters. -/
theorem interim_eq (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i) (t : X i) :
    G.interim α i t (α' t) =
      ∫ x, G.payoff i (playAt (Function.update α i α') x) x ∂(G.post i t) := by
  refine integral_congr_ae ?_
  filter_upwards [(G.post_spec i).own t] with x hx
  rw [devPayoff, playAt_update, hx]

/-- The interim payoff in equilibrium is `E[u_i(α(X), X) | X_i = t]`. -/
theorem interim_self (α : ∀ i, X i → A i) (i : ι) (t : X i) :
    G.interim α i t (α i t) = ∫ x, G.payoff i (playAt α x) x ∂(G.post i t) := by
  rw [interim_eq, Function.update_eq_self]

/-- Averaging interim payoffs over the signal gives the ex ante payoff. -/
theorem exAnte_update_eq (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i)
    (h : Integrable (fun x => G.payoff i (playAt (Function.update α i α') x) x) G.prior) :
    Integrable (fun t => G.interim α i t (α' t)) (G.prior.map fun x => x i) ∧
      G.exAnte (Function.update α i α') i =
        ∫ t, G.interim α i t (α' t) ∂(G.prior.map fun x => x i) := by
  simp only [interim_eq]
  exact (G.post_spec i).integral_eq h

/-- (F.1) implies (F.2) if (F.1) holds on sets of signals that have probability one. -/
theorem equation_F_2_on {T : ∀ i, Set (X i)} {α : ∀ i, X i → A i} (h : G.IsBNEOn T α)
    (hT : ∀ i, ∀ᵐ t ∂(G.prior.map fun x => x i), t ∈ T i)
    (hα : ∀ i, Integrable (fun x => G.payoff i (playAt α x) x) G.prior) : G.IsExAnteEq α := by
  intro i α' hα'
  have h1 := G.exAnte_update_eq α i α' hα'
  have h2 := G.exAnte_update_eq α i (α i) (by rw [Function.update_eq_self]; exact hα i)
  rw [Function.update_eq_self] at h2
  rw [h1.2, h2.2]
  exact integral_mono_ae h1.1 h2.1 ((hT i).mono fun t ht => h i t ht (α' t))

/-- **(F.1) implies (F.2)** (Krishna, p. 296): a Bayesian-Nash equilibrium is optimal ex ante. -/
theorem equation_F_2 {α : ∀ i, X i → A i} (h : G.IsBNE α)
    (hα : ∀ i, Integrable (fun x => G.payoff i (playAt α x) x) G.prior) : G.IsExAnteEq α :=
  G.equation_F_2_on ((G.isBNE_iff_isBNEOn_univ α).1 h)
    (fun _ => Filter.Eventually.of_forall fun t => Set.mem_univ t) hα

/-- One deviation: if `α` is optimal ex ante, a fixed action `d` is no better than `α i t` at almost
every signal `t`. -/
theorem interim_le_ae_of_isExAnteEq {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior) (d : A i)
    (hd : Integrable (G.devPayoff α i d) G.prior) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), G.interim α i t d ≤ G.interim α i t (α i t) := by
  classical
  have hpost := G.post_spec i
  have hset : ∀ (s : Set (X i)) (g : (∀ j, X j) → ℝ), MeasurableSet s → Integrable g G.prior →
      ∫ t in s, ∫ x, g x ∂(G.post i t) ∂(G.prior.map fun x => x i) =
        ∫ x in (fun x : ∀ j, X j => x i) ⁻¹' s, g x ∂G.prior := by
    intro s g hs hg
    have hsm : MeasurableSet ((fun x : ∀ j, X j => x i) ⁻¹' s) := measurable_pi_apply i hs
    rw [← integral_indicator hsm, (hpost.integral_eq (hg.indicator hsm)).2,
      ← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht]
      refine integral_congr_ae ?_
      filter_upwards [hpost.own t] with x hx
      rw [Set.indicator_of_mem]
      simpa [hx] using ht
    · simp only [Set.indicator_of_notMem ht]
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hpost.own t] with x hx
      rw [Set.indicator_of_notMem]
      · rfl
      · simpa [hx] using ht
  simp only [interim_self]
  refine ae_le_of_forall_setIntegral_le (hpost.integral_eq hd).1 (hpost.integral_eq hα).1
    fun s hs _ => ?_
  simp only [interim]
  rw [hset s _ hs hd, hset s _ hs hα]
  have hsm : MeasurableSet ((fun x : ∀ j, X j => x i) ⁻¹' s) := measurable_pi_apply i hs
  -- deviate to `d` at the signals in `s`
  have hdev : (fun x => G.payoff i (playAt (Function.update α i (s.piecewise (fun _ => d) (α i)))
      x) x) = ((fun x : ∀ j, X j => x i) ⁻¹' s).piecewise (G.devPayoff α i d)
        (fun x => G.payoff i (playAt α x) x) := by
    funext x
    rw [playAt_update]
    by_cases hx : x i ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ (show x ∈ (fun x : ∀ j, X j => x i) ⁻¹' s from hx)]
      rfl
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx,
        Set.piecewise_eq_of_notMem _ _ _ (show x ∉ (fun x : ∀ j, X j => x i) ⁻¹' s from hx),
        playAt_update_self]
  have hle := h i (s.piecewise (fun _ => d) (α i)) (by
    rw [hdev]; exact Integrable.piecewise hsm hd.integrableOn hα.integrableOn)
  rw [exAnte, exAnte, hdev, integral_piecewise hsm hd.integrableOn hα.integrableOn,
    ← integral_add_compl hsm hα] at hle
  linarith

/-- **(F.2) implies (F.1) almost surely** (Krishna, p. 296): if `α` is optimal ex ante, then (F.1)
can fail only for signals `t` of player `i` in a set of probability zero.

The exceptional set must serve all actions at once, so the interim payoff of every action is
assumed to be approximated by that of actions in one countable set `D`, almost surely. -/
theorem equation_F_1_ae {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior) {D : Set (A i)}
    (hD : D.Countable) (hint : ∀ d ∈ D, Integrable (G.devPayoff α i d) G.prior)
    (happrox : ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, ∀ ε > 0, ∃ d ∈ D,
      G.interim α i t a - ε ≤ G.interim α i t d) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) := by
  have hall : ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ d ∈ D,
      G.interim α i t d ≤ G.interim α i t (α i t) :=
    (ae_ball_iff hD).2 fun d hd => G.interim_le_ae_of_isExAnteEq h i hα d (hint d hd)
  filter_upwards [hall, happrox] with t ht hap a
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd, hle⟩ := hap a ε hε
  linarith [ht d hd]

/-- The almost-sure converse when player `i` has countably many actions. -/
theorem equation_F_1_ae_countable {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    [Countable (A i)] (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior)
    (hint : ∀ d, Integrable (G.devPayoff α i d) G.prior) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) :=
  G.equation_F_1_ae h i hα (Set.countable_univ) (fun d _ => hint d)
    (Filter.Eventually.of_forall fun _ a _ hε => ⟨a, Set.mem_univ a, sub_le_self _ hε.le⟩)

/-- The almost-sure converse when the actions form a separable space and interim payoffs are
continuous in the action. -/
theorem equation_F_1_ae_continuous {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    [TopologicalSpace (A i)] [TopologicalSpace.SeparableSpace (A i)]
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior)
    (hint : ∀ d, Integrable (G.devPayoff α i d) G.prior)
    (hcont : ∀ᵐ t ∂(G.prior.map fun x => x i), Continuous (G.interim α i t)) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (A i)
  refine G.equation_F_1_ae h i hα hDc (fun d _ => hint d) ?_
  filter_upwards [hcont] with t ht a ε hε
  obtain ⟨d, hdD, hd⟩ := hDd.exists_mem_open (isOpen_lt continuous_const ht)
    ⟨a, sub_lt_self (G.interim α i t a) hε⟩
  exact ⟨d, hdD, le_of_lt hd⟩

/-! ### Dominant strategies -/

/-- **Dominance** (Krishna, p. 296): `α` (weakly) dominates `α'` if for all signals `x` and all
actions `a_{-i}` of the others it does at least as well, and strictly better for some `x` and
`a_{-i}`. The coordinate `a i` of the profile `a` is irrelevant. -/
def Dominates (i : ι) (α α' : X i → A i) : Prop :=
  (∀ x a, G.payoff i (Function.update a i (α' (x i))) x ≤
      G.payoff i (Function.update a i (α (x i))) x) ∧
    ∃ x a, G.payoff i (Function.update a i (α' (x i))) x <
      G.payoff i (Function.update a i (α (x i))) x

/-- **Dominant strategy** (Krishna, p. 296): it dominates every other strategy. -/
def IsDominant (i : ι) (α : X i → A i) : Prop := ∀ α', α' ≠ α → G.Dominates i α α'

/-- **Dominant strategy equilibrium** (Krishna, p. 296): every player's strategy is dominant. -/
def IsDominantEq (α : ∀ i, X i → A i) : Prop := ∀ i, G.IsDominant i (α i)

/-- **Undominated strategy** (Krishna, p. 296): no strategy dominates it. -/
def IsUndominated (i : ι) (α : X i → A i) : Prop := ¬ ∃ α', G.Dominates i α' α

/-- A strategy that is optimal whatever the signals and the others' actions. Unlike the book's
dominance this does not require a strict inequality anywhere. -/
def IsAlwaysOptimal (i : ι) (α : X i → A i) : Prop :=
  ∀ x a (b : A i), G.payoff i (Function.update a i b) x ≤
    G.payoff i (Function.update a i (α (x i))) x

variable {G}

/-- A dominant strategy is optimal whatever the signals and the others' actions. -/
theorem IsDominant.isAlwaysOptimal {i : ι} {α : X i → A i} (h : G.IsDominant i α) :
    G.IsAlwaysOptimal i α := by
  classical
  intro x a b
  by_cases hb : b = α (x i)
  · rw [hb]
  · have hne : Function.update α (x i) b ≠ α := fun h' => hb (by
      have := congrFun h' (x i)
      rwa [Function.update_self] at this)
    have := (h _ hne).1 x a
    rwa [Function.update_self] at this

/-- The book's dominant strategies are the always-optimal ones that are not payoff equivalent to any
other strategy. -/
theorem isDominant_iff {i : ι} {α : X i → A i} :
    G.IsDominant i α ↔ G.IsAlwaysOptimal i α ∧ ∀ α', α' ≠ α →
      ∃ x a, G.payoff i (Function.update a i (α' (x i))) x ≠
        G.payoff i (Function.update a i (α (x i))) x := by
  constructor
  · intro h
    refine ⟨h.isAlwaysOptimal, fun α' hα' => ?_⟩
    obtain ⟨x, a, hlt⟩ := (h α' hα').2
    exact ⟨x, a, hlt.ne⟩
  · rintro ⟨h, hne⟩ α' hα'
    obtain ⟨x, a, hxa⟩ := hne α' hα'
    exact ⟨fun x a => h x a _, x, a, (h x a _).lt_of_ne hxa⟩

/-- Two strategies cannot dominate each other. -/
theorem Dominates.asymm {i : ι} {α α' : X i → A i} (h : G.Dominates i α α') :
    ¬ G.Dominates i α' α := by
  rintro ⟨h1, -⟩
  obtain ⟨x, a, hlt⟩ := h.2
  exact absurd (h1 x a) (not_le.2 hlt)

/-- A player has at most one dominant strategy. -/
theorem IsDominant.unique {i : ι} {α α' : X i → A i} (h : G.IsDominant i α)
    (h' : G.IsDominant i α') : α = α' := by
  by_contra hne
  exact (h α' (Ne.symm hne)).asymm (h' α hne)

/-- An always-optimal strategy is undominated. -/
theorem IsAlwaysOptimal.isUndominated {i : ι} {α : X i → A i} (h : G.IsAlwaysOptimal i α) :
    G.IsUndominated i α := by
  rintro ⟨α', -, x, a, hlt⟩
  exact absurd (h x a (α' (x i))) (not_le.2 hlt)

/-- A dominant strategy is undominated. -/
theorem IsDominant.isUndominated {i : ι} {α : X i → A i} (h : G.IsDominant i α) :
    G.IsUndominated i α := h.isAlwaysOptimal.isUndominated

/-! ### Ex post equilibria -/

variable (G) in
/-- The no-regret property (Krishna, p. 297): for all `x`, `α_i(x_i)` is optimal for `i` against
`α_{-i}(x_{-i})` even if he knows all the signals. -/
def NoRegret (α : ∀ i, X i → A i) : Prop :=
  ∀ i x (a : A i), G.payoff i (Function.update (playAt α x) i a) x ≤ G.payoff i (playAt α x) x

variable (G) in
/-- **Ex post equilibrium** (Krishna, p. 297): a Bayesian-Nash equilibrium without regret. -/
def IsExPost (α : ∀ i, X i → A i) : Prop := G.IsBNE α ∧ G.NoRegret α

variable (G) in
/-- **Undominated equilibrium** (Krishna, p. 297): a Bayesian-Nash equilibrium in undominated
strategies. -/
def IsUndominatedEq (α : ∀ i, X i → A i) : Prop :=
  G.IsBNE α ∧ ∀ i, G.IsUndominated i (α i)

/-- Krishna, p. 297: no regret means that for every `x` the actions `α(x)` are a Nash equilibrium
of the game `G(x)`. -/
theorem claim_F_a {α : ∀ i, X i → A i} :
    G.NoRegret α ↔ ∀ x, IsNash (G.gameAt x) (playAt α x) :=
  ⟨fun h x i a => h i x a, fun h i x a => h x i a⟩

/-- A profile without regret is a Bayesian-Nash equilibrium, and so an ex post equilibrium, provided
interim payoffs exist. -/
theorem NoRegret.isExPost {α : ∀ i, X i → A i} (h : G.NoRegret α)
    (hint : G.InterimIntegrable α) : G.IsExPost α := by
  refine ⟨fun i t a => ?_, h⟩
  refine integral_mono_ae (hint i t a) (hint i t (α i t)) ?_
  filter_upwards [(G.post_spec i).own t] with x hx
  have := h i x a
  rwa [← playAt_update_self α i x, hx, Function.update_idem] at this

/-- **Robustness** (Krishna, p. 297): an ex post equilibrium remains one when the signals have
another distribution `S`, provided interim payoffs exist under `S`. -/
theorem claim_F_b {α : ∀ i, X i → A i} (h : G.IsExPost α) (S : SignalStructure X)
    (hint : InterimIntegrable ⟨S, G.payoff⟩ α) : IsExPost ⟨S, G.payoff⟩ α :=
  NoRegret.isExPost (G := ⟨S, G.payoff⟩) h.2 hint

/-- If every player's strategy is optimal whatever the others do, there is no regret. -/
theorem noRegret_of_isAlwaysOptimal {α : ∀ i, X i → A i}
    (h : ∀ i, G.IsAlwaysOptimal i (α i)) : G.NoRegret α := by
  intro i x a
  have := h i x (playAt α x) a
  rwa [playAt_update_self] at this

/-- **Every dominant strategy equilibrium is an ex post equilibrium** (Krishna, p. 297), provided
interim payoffs exist. The strict inequality in the definition of dominance is not used. -/
theorem claim_F_c {α : ∀ i, X i → A i} (h : G.IsDominantEq α) (hint : G.InterimIntegrable α) :
    G.IsExPost α :=
  (noRegret_of_isAlwaysOptimal fun i => (h i).isAlwaysOptimal).isExPost hint

/-- Krishna, p. 297: every ex post equilibrium is a Bayesian-Nash equilibrium. -/
theorem claim_F_d {α : ∀ i, X i → A i} (h : G.IsExPost α) : G.IsBNE α := h.1

/-- A dominant strategy equilibrium is an undominated equilibrium. -/
theorem IsDominantEq.isUndominatedEq {α : ∀ i, X i → A i} (h : G.IsDominantEq α)
    (hint : G.InterimIntegrable α) : G.IsUndominatedEq α :=
  ⟨(claim_F_c h hint).1, fun i => (h i).isUndominated⟩

/-- Interim payoffs exist if payoffs are bounded and measurable and strategies are measurable. -/
theorem interimIntegrable_of_bounded [∀ i, MeasurableSpace (A i)] {α : ∀ i, X i → A i}
    (hα : ∀ i, Measurable (α i))
    (hu : ∀ i, Measurable fun p : (∀ j, A j) × (∀ j, X j) => G.payoff i p.1 p.2) {C : ℝ}
    (hC : ∀ i a x, |G.payoff i a x| ≤ C) : G.InterimIntegrable α := by
  intro i t a
  have := (G.post_spec i).markov
  have hplay : Measurable fun x : ∀ j, X j => playAt α x :=
    measurable_pi_iff.2 fun j => (hα j).comp (measurable_pi_apply j)
  have hm : Measurable (G.devPayoff α i a) :=
    (hu i).comp ((measurable_update_left.comp hplay).prodMk measurable_id)
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC i _ _)

/-- With finitely many signals all expected payoffs exist. -/
theorem interimIntegrable_of_finite [Finite ι] [∀ i, Finite (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (α : ∀ i, X i → A i) : G.InterimIntegrable α := by
  intro i t a
  have := (G.post_spec i).markov
  exact Integrable.of_finite

variable (G) in
/-- **The chain of inclusions** (Krishna, p. 297), when payoffs exist for every profile (here:
finitely many signals; in general see `claim_F_c`): dominant strategy equilibria are ex post
equilibria, and these are Bayesian-Nash equilibria. -/
theorem claim_F_e [Finite ι] [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)] :
    {α | G.IsDominantEq α} ⊆ {α | G.IsExPost α} ∧ {α | G.IsExPost α} ⊆ {α | G.IsBNE α} :=
  ⟨fun α h => claim_F_c h (interimIntegrable_of_finite α), fun _ h => h.1⟩

/-! ### Interim dominance -/

variable (G) in
/-- **Interim dominance** (Krishna, p. 298): `α` is never worse than `α'` in interim expected
payoff, whatever strategies `β` the others use, and strictly better against some `β`. -/
def InterimDominates (i : ι) (α α' : X i → A i) : Prop :=
  (∀ (β : ∀ j, X j → A j) t, G.interim β i t (α' t) ≤ G.interim β i t (α t)) ∧
    ∃ (β : ∀ j, X j → A j) (t : X i), G.interim β i t (α' t) < G.interim β i t (α t)

/-- Krishna, p. 298, with finitely many signals: dominance implies interim dominance if the strict
inequality occurs at a profile that has positive probability given the player's own signal. -/
theorem claim_F_f [Finite ι] [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)] {i : ι}
    {α α' : X i → A i} (h : G.Dominates i α α')
    (hpos : ∃ x a, G.payoff i (Function.update a i (α' (x i))) x <
      G.payoff i (Function.update a i (α (x i))) x ∧ G.post i (x i) {x} ≠ 0) :
    G.InterimDominates i α α' := by
  have hint : ∀ β : ∀ j, X j → A j, G.InterimIntegrable β := fun β =>
    interimIntegrable_of_finite β
  have hle : ∀ (β : ∀ j, X j → A j) t, ∀ᵐ x ∂(G.post i t),
      G.devPayoff β i (α' t) x ≤ G.devPayoff β i (α t) x := by
    intro β t
    filter_upwards [(G.post_spec i).own t] with x hx
    have := h.1 x (playAt β x)
    rwa [hx] at this
  refine ⟨fun β t => integral_mono_ae (hint β i t _) (hint β i t _) (hle β t), ?_⟩
  obtain ⟨x, a, hlt, hx⟩ := hpos
  refine ⟨fun j _ => a j, x i, ?_⟩
  refine (integral_mono_ae (hint _ i _ _) (hint _ i _ _) (hle _ _)).lt_of_ne fun heq => ?_
  have hae := (integral_eq_iff_of_ae_le (hint _ i _ _) (hint _ i _ _) (hle _ _)).1 heq
  refine hx (measure_mono_null (fun y hy => ?_) (ae_iff.1 hae))
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact hlt.ne

end IncompleteGame

/-! ### Existence of signal structures -/

omit [DecidableEq ι] in
/-- For any prior on standard Borel signal spaces, conditional laws of the signals given each
player's own signal exist, concentrated on `x_i = t` for *every* `t`. -/
theorem exists_signalStructure [Countable ι] [∀ i, StandardBorelSpace (X i)]
    (P : Measure (∀ j, X j)) (hP : IsProbabilityMeasure P) :
    ∃ S : SignalStructure X, S.prior = P := by
  classical
  have hne : Nonempty (∀ j, X j) := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  have x₀ := hne.some
  have key : ∀ i, ∃ K : ProbabilityTheory.Kernel (X i) (∀ j, X j), IsPosterior P i K := by
    intro i
    have hi : Measurable fun x : ∀ j, X j => x i := measurable_pi_apply i
    set K₀ := ProbabilityTheory.condDistrib id (fun x : ∀ j, X j => x i) P with hK₀
    have hcomp : (P.map fun x => x i).compProd K₀ = P.map fun x => (x i, x) :=
      ProbabilityTheory.compProd_map_condDistrib hi.aemeasurable aemeasurable_id
    have hdiag : MeasurableSet {p : X i × (∀ j, X j) | p.2 i = p.1} :=
      measurableSet_eq_fun (hi.comp measurable_snd) measurable_fst
    have hown : ∀ᵐ t ∂(P.map fun x => x i), ∀ᵐ x ∂(K₀ t), x i = t := by
      refine Measure.ae_ae_of_ae_compProd 
        (p := fun p : X i × (∀ j, X j) => p.2 i = p.1) ?_
      have hpair : Measurable fun x : ∀ j, X j => (x i, x) := hi.prodMk measurable_id
      rw [hcomp, ae_map_iff hpair.aemeasurable hdiag]
      exact Filter.Eventually.of_forall fun x => rfl
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hown)
    have hdirac : Measurable fun t : X i => Function.update x₀ i t := measurable_update x₀
    let K := ProbabilityTheory.Kernel.piecewise hNm.compl K₀
      (ProbabilityTheory.Kernel.deterministic _ hdirac)
    have hKin : ∀ t ∉ N, K t = K₀ t := fun t ht => by
      simp only [K, ProbabilityTheory.Kernel.piecewise_apply, Set.mem_compl_iff, ht,
        not_false_eq_true, ↓reduceIte]
    have hKout : ∀ t ∈ N, K t = Measure.dirac (Function.update x₀ i t) := fun t ht => by
      simp only [K, ProbabilityTheory.Kernel.piecewise_apply, Set.mem_compl_iff, ht,
        not_true_eq_false, ↓reduceIte, ProbabilityTheory.Kernel.deterministic_apply]
    refine ⟨K, inferInstance, fun t => ?_, ?_⟩
    · by_cases ht : t ∈ N
      · rw [hKout t ht, ae_dirac_iff (measurableSet_eq_fun hi measurable_const)]
        exact Function.update_self i t x₀
      · rw [hKin t ht]
        by_contra hcon
        exact ht (hN hcon)
    · have hae : K =ᵐ[P.map fun x => x i] K₀ := by
        have : ∀ᵐ t ∂(P.map fun x => x i), t ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
        filter_upwards [this] with t ht using hKin t ht
      rw [Measure.bind_congr_right hae, ← Measure.snd_compProd, hcomp, Measure.snd,
        Measure.map_map measurable_snd
          (hi.prodMk measurable_id : Measurable fun x : ∀ j, X j => (x i, x))]
      exact Measure.map_id
  choose K hK using key
  exact ⟨⟨P, hP, K, hK⟩, rfl⟩

/-! ### Independent signals -/

/-- With independent signals, player `i` with signal `t` believes that the others' signals have
their prior laws: draw a profile and replace its `i`-th coordinate by `t`. -/
noncomputable def indepPost [Fintype ι] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) : ProbabilityTheory.Kernel (X i) (∀ j, X j) where
  toFun t := (Measure.pi μ).map fun x => Function.update x i t
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 :=
      measurable_update'.comp measurable_swap
    have : ∀ t : X i, (Measure.pi μ).map (fun x => Function.update x i t) s =
        Measure.pi μ (Prod.mk t ⁻¹' ((fun p : X i × (∀ j, X j) =>
          Function.update p.2 i p.1) ⁻¹' s)) := fun t => by
      rw [Measure.map_apply measurable_update_left hs]
      rfl
    simp only [this]
    exact measurable_measure_prodMk_left (hm hs)

/-- The belief of player `i` with signal `t` under independent signals. -/
theorem indepPost_apply [Fintype ι] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) (t : X i) :
    indepPost μ i t = (Measure.pi μ).map fun x => Function.update x i t := rfl

/-- The beliefs under independent signals are conditional laws of the product prior. -/
theorem isPosterior_indepPost [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    IsPosterior (Measure.pi μ) i (indepPost μ i) := by
  refine ⟨⟨fun t => ?_⟩, fun t => ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_update_left.aemeasurable).2 inferInstance
  · have hs : MeasurableSet {x : ∀ j, X j | x i = t} :=
      measurable_pi_apply i (measurableSet_singleton t)
    rw [indepPost_apply, ae_map_iff measurable_update_left.aemeasurable hs]
    exact Filter.Eventually.of_forall fun x => Function.update_self i t x
  · rw [(measurePreserving_eval μ i).map_eq]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (indepPost μ i).aemeasurable]
    have hbox : ∀ t, indepPost μ i t (Set.univ.pi s) =
        (s i).indicator (fun _ => ∏ j ∈ Finset.univ.erase i, μ j (s j)) t := by
      intro t
      rw [indepPost_apply, Measure.map_apply measurable_update_left (MeasurableSet.univ_pi hs)]
      by_cases ht : t ∈ s i
      · have hset : (fun x : ∀ j, X j => Function.update x i t) ⁻¹' Set.univ.pi s =
            Set.univ.pi (Function.update s i Set.univ) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_univ_pi]
          refine forall_congr' fun j => ?_
          by_cases hj : j = i
          · subst hj; simp [ht]
          · simp [Function.update_of_ne hj]
        rw [hset, Measure.pi_pi, Set.indicator_of_mem ht,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ,
          one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · rw [Set.indicator_of_notMem ht]
        refine measure_mono_null (fun x hx => ?_) measure_empty
        exact absurd (by simpa using hx i (Set.mem_univ i)) ht
    simp only [hbox]
    rw [lintegral_indicator_const (hs i), mul_comm, Finset.mul_prod_erase _ (fun j => μ j (s j))
      (Finset.mem_univ i)]

/-- **Independent signals**: player `i`'s signal has the law `μ i`, and the signals are
independent. -/
noncomputable def SignalStructure.indep [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] : SignalStructure X where
  prior := Measure.pi μ
  prior_prob := inferInstance
  post := indepPost μ
  post_spec := isPosterior_indepPost μ

variable (ι) in
/-- Independent signals drawn from one distribution `F` with density `f` on `[0, ω]`, the
informational part of the symmetric private values model. -/
noncomputable def iidSignals [Fintype ι] (D : ValueDist) :
    SignalStructure fun _ : ι => ℝ :=
  have := D.isProbabilityMeasure_law
  SignalStructure.indep fun _ : ι => D.law

/-- With independent signals the interim payoff of player `i` with signal `t` integrates over the
others' signals with their prior laws. -/
theorem IncompleteGame.interim_indep [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → (∀ j, A j) → (∀ j, X j) → ℝ) (α : ∀ i, X i → A i) (i : ι) (t : X i) (a : A i)
    (hm : Measurable fun x => u i (Function.update (playAt α x) i a) x) :
    IncompleteGame.interim ⟨SignalStructure.indep μ, u⟩ α i t a =
      ∫ x, u i (Function.update (playAt α x) i a) (Function.update x i t) ∂(Measure.pi μ) := by
  refine (integral_map measurable_update_left.aemeasurable hm.aestronglyMeasurable).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hplay : Function.update (playAt α (Function.update x i t)) i a =
      Function.update (playAt α x) i a := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, playAt]
  change u i (Function.update (playAt α (Function.update x i t)) i a) _ = _
  rw [hplay]

end Krishna.Foundations
