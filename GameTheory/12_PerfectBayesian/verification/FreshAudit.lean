import ORImperfectInformation.Basic
import ORSequentialEquilibrium.Assessment
import TIOGameTheoryManual.PerfectBayesian
import MWGAdverseSelection.Refinements
import Mathlib.Topology.Sequences
import TIOGameTheoryManual.SignalingExamples
import MWGAdverseSelection.EducationIC
import ORPerfectInformation.NotableGames
import ORSequentialEquilibrium.Examples
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bayesian extensive games with observable actions and perfect Bayesian equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3 (pp. 231-234) and
§12.3.1 (p. 237): Definition 231.1, the associated extensive game, the outcomes `O_h(s)` and
`O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)`, Definition 232.1 and the definition of a signaling game.

## API notes (for the later modules of this library)

* **Game forms.** `Γ = ⟨N, H, P⟩` is project 05's `SimultaneousGameForm N X B` (histories are
  lists of action vectors `x : X`, `F.players h = P(h)`, `F.comp i x ∈ B i` is player `i`'s
  component). A game with one mover per history is `E.toSimultaneous` for an
  `ExtensiveGameForm N A` `E` (then `X = A`, `B = fun _ => A`, `P(h) = {E.player h}`;
  `moveProb_toSimultaneous`). Every result needs `hfin : F.form.H.Finite` and finite types
  `[Fintype N] [DecidableEq N] [∀ i, Fintype (B i)]` (and `[Fintype X]` for the recursions).
* **Definition 231.1.** `BEGOA F Θ` (types `Θ : N → Type*` with `[∀ i, Fintype (Θ i)]`):
  fields `prior` (`pᵢ`, positive, summing to one) and `payoff` (`uᵢ(θ, z)`); `jointPrior`.
* **Strategies and beliefs.** A profile is `σ : (i : N) → Θ i → List X → B i → ℝ`
  (`σ i t h b` = probability that type `t` of `i` chooses `b` after `h`), beliefs are
  `μ : (i : N) → List X → Θ i → ℝ` (`μ i h t` = common belief that `i` is of type `t`).
  `IsBehavStrategy F i s`.
* **Outcomes.** `moveProb F s h x` (probability of the vector `x` after `h`), `stepsProb`,
  `outcomeAt F s h z = O_h(s)(z)`, `termSet F hfin = Z`, `expectFrom F hfin s h g`
  (`∑_{z ∈ Z} O_h(s)(z) g(z)`). Recursions for computations: `expectFrom_of_terminal`,
  `expectFrom_of_nonterminal`, `expectFrom_of_not_mem`.
* **Compound lottery.** `othersWeight μ i t h θ` (`∏_{j ≠ i} μⱼ(h)(θⱼ)` on `θᵢ = t`),
  `devProfile σ θ i s`, `compOutcome` (`O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)`), `typePayoff G hfin σ μ i s t h`
  (type `t`'s expected payoff when `i` uses `s`).
* **Definition 232.1.** `IsPBE G hfin σ μ` (a structure with fields `behav`, `beliefs`,
  `seqRational`, `correctInitial`, `actionDetermined`, `bayes`); `definition_232_1`.
* **Bayes' rule along a path** (`claim_12_3_h`): `typeLikelihood σ i t h`, and the posterior
  formula `μ i h t = pᵢ(t) L(t, h) / ∑ pᵢ L` whenever the denominator is positive.
* **Signaling games** (`claim_12_3_p`): `IsSignalingGame`, the concrete constructor
  `sigBEGOA` (types of the sender `Fin n`, messages `M`, responses `R`, histories `[]`,
  `[inl m]`, `[inl m, inr r]`) and the payoff formulas `sig_typePayoff_sender`,
  `sig_typePayoff_receiver`.
* **Example.** `exGame` (a two-type signaling game in which player 2 wants to match player 1's
  type) with the separating profile `exσ` and beliefs `exμ` is a PBE (`ex_isPBE`); `exTypes`,
  `sum_exTypes0`, `sum_exTypes1`, `fin_two_cases` help with two-player computations.
* **The associated extensive game** (`claim_12_3_b`, `claim_12_3_c`) is in
  `ORPerfectBayesian.Associated`; the comparison with MWG's weak PBE, Tirole's PBE and MWG's
  signaling PBE is in `ORPerfectBayesian.Bridges`.

## Departures

* Lotteries over terminal histories (`O_h(s)`, p. 232, "see Section 6.2") are defined only
  for finite `Γ` (finitely many histories, finite action sets): O&R §6.2 defines `O_h` only for
  pure strategies, and Definition 232.1's compound lotteries need expected values. Every
  application in the chapter except Spence's model (Example 237.2, infinite) is finite.
* Payoffs `uᵢ(θ, ·)` are functions on lists; only their values on `Z` matter.
* The beliefs `µᵢ(h)` are indexed by all lists (O&R: `h ∈ H \ Z`); probability is required at
  the nonterminal histories, as in the book.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

variable {N X : Type*} {B : N → Type*}

/-! ### Products of finite sums over type profiles -/

/-- Summing a product over all type profiles is the product of the sums. -/
theorem sum_prod_types [Fintype N] [DecidableEq N] {Θ : N → Type*} [∀ i, Fintype (Θ i)]
    (f : (j : N) → Θ j → ℝ) : ∑ θ : (j : N) → Θ j, ∏ j, f j (θ j) = ∏ j, ∑ t, f j t :=
  (Fintype.prod_sum f).symm

open Classical in
/-- Summing `∏_{j ≠ i} f j (θ j)` over the type profiles with `θ i = t` gives
`∏_{j ≠ i} ∑ f j`. -/
theorem sum_ite_prod_erase [Fintype N] [DecidableEq N] {Θ : N → Type*} [∀ i, Fintype (Θ i)]
    (f : (j : N) → Θ j → ℝ) (i : N) (t : Θ i) :
    ∑ θ : (j : N) → Θ j, (if θ i = t then ∏ j ∈ Finset.univ.erase i, f j (θ j) else 0) =
      ∏ j ∈ Finset.univ.erase i, ∑ s, f j s := by
  set g : (j : N) → Θ j → ℝ := update f i (fun s => if s = t then 1 else 0) with hg
  have hterm : ∀ θ : (j : N) → Θ j,
      (if θ i = t then ∏ j ∈ Finset.univ.erase i, f j (θ j) else 0) = ∏ j, g j (θ j) := by
    intro θ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (θ j)) (Finset.mem_univ i)]
    have he : ∏ j ∈ Finset.univ.erase i, g j (θ j) = ∏ j ∈ Finset.univ.erase i, f j (θ j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [hg, update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he, hg, update_self]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun θ _ => hterm θ, sum_prod_types,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ s, g j s) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, ∑ s, g j s = ∏ j ∈ Finset.univ.erase i, ∑ s, f j s :=
    Finset.prod_congr rfl fun j hj => by rw [hg, update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, hg, update_self]
  simp

/-! ### Definition 231.1 -/

/-- **Definition 231.1** (O&R, pp. 231-232). A *Bayesian extensive game with observable
actions* `⟨Γ, (Θᵢ), (pᵢ), (uᵢ)⟩`: `Γ = F` is an extensive game form with perfect information
and simultaneous moves (§6.3.2, project 05's `SimultaneousGameForm`); `Θᵢ` is a finite set of
types of player `i` (`Fintype`); `pᵢ` (`prior i`) is a probability measure on `Θᵢ` with
`pᵢ(θᵢ) > 0` for every `θᵢ`, the `pᵢ` stochastically independent (the joint prior is the
product, `jointPrior`); `uᵢ(θ, h)` (`payoff i θ h`) is player `i`'s vNM payoff when the
profile of types is `θ` and the terminal history is `h` (values off `Z` are irrelevant). -/
structure BEGOA (F : SimultaneousGameForm N X B) (Θ : N → Type*) [∀ i, Fintype (Θ i)] where
  /-- `pᵢ(θᵢ)`, the probability that player `i` is of type `θᵢ`. -/
  prior : (i : N) → Θ i → ℝ
  /-- `pᵢ(θᵢ) > 0` for every type. -/
  prior_pos : ∀ i t, 0 < prior i t
  /-- `pᵢ` is a probability measure. -/
  prior_sum : ∀ i, ∑ t, prior i t = 1
  /-- `uᵢ(θ, h)`. -/
  payoff : N → ((i : N) → Θ i) → List X → ℝ

namespace BEGOA

variable {F : SimultaneousGameForm N X B} {Θ : N → Type*} [∀ i, Fintype (Θ i)]
  (G : BEGOA F Θ)

/-- The joint prior `∏ᵢ pᵢ(θᵢ)` of the type profile `θ` (independent types). -/
noncomputable def jointPrior [Fintype N] (θ : (i : N) → Θ i) : ℝ := ∏ i, G.prior i (θ i)

theorem jointPrior_pos [Fintype N] (θ : (i : N) → Θ i) : 0 < G.jointPrior θ :=
  Finset.prod_pos fun i _ => G.prior_pos i (θ i)

theorem jointPrior_sum [Fintype N] [DecidableEq N] : ∑ θ, G.jointPrior θ = 1 := by
  unfold jointPrior
  rw [sum_prod_types]
  simp [G.prior_sum]

include G in
/-- Every type set is nonempty (a probability measure lives on it). -/
theorem card_types_pos (i : N) : 0 < Fintype.card (Θ i) := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  have := G.prior_sum i
  simp at this

open Classical in
/-- The marginal of the joint prior on `Θᵢ` is `pᵢ`. -/
theorem jointPrior_marginal [Fintype N] [DecidableEq N] (i : N) (t : Θ i) :
    ∑ θ, (if θ i = t then G.jointPrior θ else 0) = G.prior i t := by
  have hterm : ∀ θ : (j : N) → Θ j, (if θ i = t then G.jointPrior θ else 0) =
      G.prior i t * (if θ i = t then ∏ j ∈ Finset.univ.erase i, G.prior j (θ j) else 0) := by
    intro θ
    by_cases h : θ i = t
    · simp only [h, ↓reduceIte]
      unfold jointPrior
      rw [← Finset.mul_prod_erase Finset.univ (fun j => G.prior j (θ j)) (Finset.mem_univ i), h]
    · simp [h]
  rw [Finset.sum_congr rfl fun θ _ => hterm θ, ← Finset.mul_sum, sum_ite_prod_erase]
  simp [G.prior_sum]

end BEGOA

open Classical in
/-- **Definition 231.1** (O&R, pp. 231-232). The data of a Bayesian extensive game with
observable actions: the type sets are finite, the priors are positive probability measures,
and the independent joint prior `∏ᵢ pᵢ(θᵢ)` is a positive probability measure on `Θ` whose
marginal on each `Θᵢ` is `pᵢ`. -/
theorem definition_231_1 [Fintype N] [DecidableEq N] {F : SimultaneousGameForm N X B}
    {Θ : N → Type*} [∀ i, Fintype (Θ i)] (G : BEGOA F Θ) :
    (∀ i, Finite (Θ i)) ∧ (∀ i t, 0 < G.prior i t) ∧ (∀ i, ∑ t, G.prior i t = 1) ∧
      (∀ θ, 0 < G.jointPrior θ) ∧ ∑ θ, G.jointPrior θ = 1 ∧
      ∀ i t, ∑ θ, (if θ i = t then G.jointPrior θ else 0) = G.prior i t :=
  ⟨fun _ => inferInstance, G.prior_pos, G.prior_sum, G.jointPrior_pos, G.jointPrior_sum,
    G.jointPrior_marginal⟩

/-! ### Behavioral strategies in `Γ` and the outcome `O_h(s)` (claim 12.3.d) -/

variable (F : SimultaneousGameForm N X B)

/-- A *behavioral strategy* of player `i` in `Γ` (O&R, p. 232; Definition 212.1 for `Γ`): after
every nonterminal history `h` with `i ∈ P(h)`, `s h` is a probability measure on `Aᵢ(h)`
(nonnegative, zero off `Aᵢ(h)`, summing to one). Values elsewhere play no role. -/
def IsBehavStrategy [∀ j, Fintype (B j)] (i : N) (s : List X → B i → ℝ) : Prop :=
  ∀ h, F.form.IsNonterminal h → i ∈ F.players h →
    (∀ b, 0 ≤ s h b) ∧ (∀ b, b ∉ F.actionSetOf i h → s h b = 0) ∧ ∑ b, s h b = 1

open Classical in
/-- The movers `P(h)`, as a finite set. -/
noncomputable def movers [Fintype N] (h : List X) : Finset N :=
  Finset.univ.filter (· ∈ F.players h)

theorem mem_movers [Fintype N] {h : List X} {i : N} : i ∈ movers F h ↔ i ∈ F.players h := by
  classical
  simp [movers]

/-- The probability that the profile `s` chooses the action vector `x` after `h`: the product of
the movers' probabilities of their components (the movers randomise independently). -/
noncomputable def moveProb [Fintype N] (s : (j : N) → List X → B j → ℝ) (h : List X) (x : X) :
    ℝ :=
  ∏ j ∈ movers F h, s j h (F.comp j x)

/-- The probability of the moves `y` played after `h` under `s`. -/
noncomputable def stepsProb [Fintype N] (s : (j : N) → List X → B j → ℝ) :
    List X → List X → ℝ
  | _, [] => 1
  | h, x :: t => moveProb F s h x * stepsProb s (h ++ [x]) t

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), definition. `O_h(s)(z)`: the probability of the terminal
history `z` generated by the profile `s` of behavioral strategies given that `h` has occurred
(zero unless `h` is an initial segment of `z`). -/
noncomputable def outcomeAt [Fintype N] (s : (j : N) → List X → B j → ℝ) (h z : List X) : ℝ :=
  if h <+: z then stepsProb F s h (z.drop h.length) else 0

open Classical in
/-- The (finite) set `Z` of terminal histories of a finite `Γ`. -/
noncomputable def termSet (hfin : F.form.H.Finite) : Finset (List X) :=
  hfin.toFinset.filter F.form.IsFiniteTerminal

theorem mem_termSet (hfin : F.form.H.Finite) {z : List X} :
    z ∈ termSet F hfin ↔ F.form.IsFiniteTerminal z := by
  classical
  simp only [termSet, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  exact fun hz => hz.1

/-- The expected value `∑_{z ∈ Z} O_h(s)(z) g(z)` of `g` under `O_h(s)`. -/
noncomputable def expectFrom [Fintype N] (hfin : F.form.H.Finite)
    (s : (j : N) → List X → B j → ℝ) (h : List X) (g : List X → ℝ) : ℝ :=
  ∑ z ∈ termSet F hfin, outcomeAt F s h z * g z

variable [Fintype N] (s : (j : N) → List X → B j → ℝ)

theorem stepsProb_nil (h : List X) : stepsProb F s h [] = 1 := rfl

theorem stepsProb_cons (h : List X) (x : X) (t : List X) :
    stepsProb F s h (x :: t) = moveProb F s h x * stepsProb F s (h ++ [x]) t := rfl

theorem outcomeAt_append (h y : List X) : outcomeAt F s h (h ++ y) = stepsProb F s h y := by
  classical
  simp [outcomeAt]

theorem outcomeAt_self (h : List X) : outcomeAt F s h h = 1 := by
  simpa [stepsProb_nil] using outcomeAt_append F s h []

theorem outcomeAt_of_not_prefix {h z : List X} (hz : ¬ h <+: z) : outcomeAt F s h z = 0 := by
  classical
  simp [outcomeAt, hz]

/-- `O_h(s)(z)` is zero unless `h` is an initial segment of `z`. -/
theorem prefix_of_outcomeAt_ne_zero {h z : List X} (hz : outcomeAt F s h z ≠ 0) : h <+: z := by
  by_contra hp
  exact hz (outcomeAt_of_not_prefix F s hp)

/-- One step of play: for `z ≠ h`, `O_h(s)(z) = ∑ₓ P(x | h) O_{(h, x)}(s)(z)`. -/
theorem outcomeAt_eq_sum [Fintype X] {h z : List X} (hz : z ≠ h) :
    outcomeAt F s h z = ∑ x, moveProb F s h x * outcomeAt F s (h ++ [x]) z := by
  classical
  by_cases hp : h <+: z
  · obtain ⟨y, rfl⟩ := hp
    cases y with
    | nil => exact absurd (List.append_nil h) hz
    | cons x0 t =>
      have e0 : h ++ x0 :: t = (h ++ [x0]) ++ t := by simp
      have e1 : outcomeAt F s (h ++ [x0]) (h ++ x0 :: t) = stepsProb F s (h ++ [x0]) t := by
        rw [e0, outcomeAt_append]
      rw [Finset.sum_eq_single x0, outcomeAt_append, e1, stepsProb_cons]
      · intro x _ hx
        have hnp : ¬ h ++ [x] <+: h ++ x0 :: t := by
          intro hx'
          rw [List.prefix_append_right_inj, List.cons_prefix_cons] at hx'
          exact hx hx'.1
        rw [outcomeAt_of_not_prefix F s hnp, mul_zero]
      · simp
  · rw [outcomeAt_of_not_prefix F s hp]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnp : ¬ h ++ [x] <+: z := fun hx => hp ((List.prefix_append h [x]).trans hx)
    rw [outcomeAt_of_not_prefix F s hnp, mul_zero]

open Classical in
/-- After a terminal history `h`, `O_h(s)` is the point mass at `h` (on histories). -/
theorem outcomeAt_of_terminal {h z : List X} (ht : F.form.IsFiniteTerminal h)
    (hz : z ∈ F.form.H) : outcomeAt F s h z = if z = h then 1 else 0 := by
  by_cases e : z = h
  · subst e
    simp [outcomeAt_self]
  · simp only [e, ↓reduceIte]
    apply outcomeAt_of_not_prefix
    rintro ⟨y, rfl⟩
    cases y with
    | nil => exact e (List.append_nil h)
    | cons x t =>
      exact ht.2 x (F.form.mem_of_prefix_mem ⟨t, by simp⟩ hz)

variable (hfin : F.form.H.Finite)

/-- **Recursion** (terminal histories): `E_h(s)[g] = g(h)` for `h ∈ Z`. -/
theorem expectFrom_of_terminal {h : List X} (ht : F.form.IsFiniteTerminal h) (g : List X → ℝ) :
    expectFrom F hfin s h g = g h := by
  unfold expectFrom
  rw [Finset.sum_eq_single h]
  · rw [outcomeAt_self, one_mul]
  · intro z hz hne
    rw [outcomeAt_of_terminal F s ht ((mem_termSet F hfin).mp hz).1]
    simp [hne]
  · intro hh
    exact absurd ((mem_termSet F hfin).mpr ht) hh

/-- **Recursion** (nonterminal histories): `E_h(s)[g] = ∑ₓ P(x | h) E_{(h, x)}(s)[g]`. -/
theorem expectFrom_of_nonterminal [Fintype X] {h : List X} (hh : F.form.IsNonterminal h)
    (g : List X → ℝ) :
    expectFrom F hfin s h g = ∑ x, moveProb F s h x * expectFrom F hfin s (h ++ [x]) g := by
  unfold expectFrom
  have key : ∀ z ∈ termSet F hfin, outcomeAt F s h z * g z =
      ∑ x, moveProb F s h x * (outcomeAt F s (h ++ [x]) z * g z) := by
    intro z hz
    have hzh : z ≠ h := by
      rintro rfl
      obtain ⟨a, ha⟩ := hh.2
      exact ((mem_termSet F hfin).mp hz).2 a ha
    rw [outcomeAt_eq_sum F s hzh, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- After a list that is not a history, every expectation is zero. -/
theorem expectFrom_of_not_mem {h : List X} (hh : h ∉ F.form.H) (g : List X → ℝ) :
    expectFrom F hfin s h g = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  have hnp : ¬ h <+: z := fun hp =>
    hh (F.form.mem_of_prefix_mem hp ((mem_termSet F hfin).mp hz).1)
  rw [outcomeAt_of_not_prefix F s hnp, zero_mul]

/-- With one mover per history (`Γ = E.toSimultaneous`), `P(x | h)` is the mover's
probability of `x`. -/
theorem moveProb_toSimultaneous {A : Type*} (E : ExtensiveGameForm N A)
    (s : (j : N) → List A → A → ℝ) (h : List A) (a : A) :
    moveProb E.toSimultaneous s h a = s (E.player h) h a := by
  classical
  have : movers E.toSimultaneous h = {E.player h} := by
    ext j
    rw [mem_movers, Finset.mem_singleton]
    rfl
  rw [moveProb, this, Finset.prod_singleton]

/-! ### `O_h(s)` is a probability measure on `Z` -/

variable [∀ j, Fintype (B j)]

/-- Along a history, the probabilities of behavioral strategies multiply to a nonnegative
number. -/
theorem stepsProb_nonneg (hs : ∀ j, IsBehavStrategy F j (s j)) :
    ∀ (y h : List X), h ++ y ∈ F.form.H → 0 ≤ stepsProb F s h y := by
  intro y
  induction y with
  | nil => intro h _; simp [stepsProb_nil]
  | cons x t ih =>
    intro h hy
    rw [stepsProb_cons]
    have hx : h ++ [x] ∈ F.form.H := F.form.mem_of_prefix_mem ⟨t, by simp⟩ hy
    have hn : F.form.IsNonterminal h := (F.form.isNonterminal_iff).mpr ⟨x, hx⟩
    refine mul_nonneg (Finset.prod_nonneg fun j hj => ?_) (ih _ (by simpa using hy))
    exact (hs j h hn ((mem_movers F).mp hj)).1 _

theorem outcomeAt_nonneg (hs : ∀ j, IsBehavStrategy F j (s j)) {h z : List X}
    (hz : z ∈ F.form.H) : 0 ≤ outcomeAt F s h z := by
  by_cases hp : h <+: z
  · obtain ⟨y, rfl⟩ := hp
    rw [outcomeAt_append]
    exact stepsProb_nonneg F s hs y h hz
  · rw [outcomeAt_of_not_prefix F s hp]

theorem moveProb_nonneg (hs : ∀ j, IsBehavStrategy F j (s j)) {h : List X}
    (hh : F.form.IsNonterminal h) (x : X) : 0 ≤ moveProb F s h x :=
  Finset.prod_nonneg fun j hj => (hs j h hh ((mem_movers F).mp hj)).1 _

open Classical in
/-- After a nonterminal history, the probabilities of the action vectors of `A(h)` sum to one:
`∑_{x ∈ A(h)} ∏_{i ∈ P(h)} sᵢ(h)(xᵢ) = ∏_{i ∈ P(h)} ∑_{b ∈ Aᵢ(h)} sᵢ(h)(b) = 1`, through
the product structure `A(h) = ×_{i ∈ P(h)} Aᵢ(h)` (`claim_6_3_c`). -/
theorem sum_moveProb [Fintype X] (hs : ∀ j, IsBehavStrategy F j (s j))
    {h : List X} (hh : F.form.IsNonterminal h) :
    ∑ x, (if h ++ [x] ∈ F.form.H then moveProb F s h x else 0) = 1 := by
  set M := movers F h with hM
  have hone : ∏ j ∈ M, ∑ b, s j h b = 1 :=
    Finset.prod_eq_one fun j hj => (hs j h hh ((mem_movers F).mp hj)).2.2
  rw [← hone, Finset.prod_sum]
  refine Finset.sum_bij_ne_zero (fun x _ _ => fun j _ => F.comp j x) ?_ ?_ ?_ ?_
  · intro x _ _
    simp
  · intro x₁ _ hx₁ x₂ _ hx₂ e
    have h₁ : h ++ [x₁] ∈ F.form.H := by
      by_contra hn
      simp [hn] at hx₁
    have h₂ : h ++ [x₂] ∈ F.form.H := by
      by_contra hn
      simp [hn] at hx₂
    refine F.comp_inj h x₁ x₂ h₁ h₂ fun j hj => ?_
    exact congrFun (congrFun e j) ((mem_movers F).mpr hj)
  · intro p _ hp
    have hact : ∀ j (hj : j ∈ F.players h),
        ∃ a, h ++ [a] ∈ F.form.H ∧ F.comp j a = p j ((mem_movers F).mpr hj) := by
      intro j hj
      by_contra hno
      apply hp
      refine Finset.prod_eq_zero (i := ⟨j, (mem_movers F).mpr hj⟩) (Finset.mem_attach _ _) ?_
      exact (hs j h hh hj).2.1 _ fun ⟨a, ha, e⟩ => hno ⟨a, ha, e⟩
    obtain ⟨b, hb, hc⟩ := F.comp_prod h hh (fun j hj => p j ((mem_movers F).mpr hj)) hact
    have hpb : (fun j (_ : j ∈ M) => F.comp j b) = p := by
      funext j hj
      exact hc j ((mem_movers F).mp hj)
    refine ⟨b, Finset.mem_univ _, ?_, hpb⟩
    simp only [hb, ↓reduceIte, moveProb]
    rw [← Finset.prod_attach]
    rw [← hpb] at hp
    exact hp
  · intro x _ hx
    have h₁ : h ++ [x] ∈ F.form.H := by
      by_contra hn
      simp [hn] at hx
    simp only [h₁, ↓reduceIte, moveProb]
    exact (Finset.prod_attach M (fun j => s j h (F.comp j x))).symm

/-- `E_h(s)[1] = 1` at every history: the outcome is a probability measure. -/
theorem expectFrom_one [Finite X] (hs : ∀ j, IsBehavStrategy F j (s j))
    {h : List X} (hh : h ∈ F.form.H) : expectFrom F hfin s h (fun _ => 1) = 1 := by
  have := Fintype.ofFinite X
  obtain ⟨L, hL⟩ := (hfin.image List.length).bddAbove
  have hbound : ∀ g ∈ F.form.H, g.length ≤ L := fun g hg => hL ⟨g, hg, rfl⟩
  suffices key : ∀ n, ∀ g ∈ F.form.H, L ≤ g.length + n →
      expectFrom F hfin s g (fun _ => 1) = 1 from key L h hh (by omega)
  intro n
  induction n with
  | zero =>
    intro g hg hgL
    have ht : F.form.IsFiniteTerminal g := ⟨hg, fun a ha => by
      have := hbound _ ha
      simp at this
      omega⟩
    exact expectFrom_of_terminal F s hfin ht _
  | succ n ih =>
    intro g hg hgL
    by_cases ht : ∃ a, g ++ [a] ∈ F.form.H
    · have hn : F.form.IsNonterminal g := ⟨hg, ht⟩
      rw [expectFrom_of_nonterminal F s hfin hn]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_moveProb F s hs hn)
      by_cases hx : g ++ [x] ∈ F.form.H
      · rw [ih _ hx (by simp; omega)]
        simp [hx]
      · rw [expectFrom_of_not_mem F s hfin hx]
        simp [hx]
    · exact expectFrom_of_terminal F s hfin ⟨hg, fun a ha => ht ⟨a, ha⟩⟩ _

/-- **Claim** (O&R, §12.3, p. 232). For a profile `s` of behavioral strategies in a finite `Γ`
and a history `h`, `O_h(s)` is a probability measure on the set `Z` of terminal histories,
concentrated on the terminal histories that extend `h`. -/
theorem claim_12_3_d [Finite X] (hs : ∀ j, IsBehavStrategy F j (s j))
    {h : List X} (hh : h ∈ F.form.H) :
    (∀ z ∈ termSet F hfin, 0 ≤ outcomeAt F s h z) ∧
      ∑ z ∈ termSet F hfin, outcomeAt F s h z = 1 ∧
      ∀ z, outcomeAt F s h z ≠ 0 → h <+: z := by
  refine ⟨fun z hz => outcomeAt_nonneg F s hs ((mem_termSet F hfin).mp hz).1, ?_,
    fun z hz => prefix_of_outcomeAt_ne_zero F s hz⟩
  have := expectFrom_one F s hfin hs hh
  simpa [expectFrom] using this


end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-! ### The compound lottery `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)` (claim 12.3.e) -/

open Classical in
/-- The weight `∏_{j ≠ i} µⱼ(h)(θⱼ)` that the players other than `i` give at `h` to the types
`θ₋ᵢ`, carried by the type profiles `θ` with `θᵢ = t` (the type of `i` under consideration;
O&R, p. 232). -/
noncomputable def othersWeight [Fintype N] [DecidableEq N] (μ : (j : N) → List X → Θ j → ℝ)
    (i : N) (t : Θ i) (h : List X) (θ : (j : N) → Θ j) : ℝ :=
  if θ i = t then ∏ j ∈ Finset.univ.erase i, μ j h (θ j) else 0

/-- The profile of behavioral strategies in `Γ` played when the types are `θ` and player `i`
uses `s` instead of `σᵢ(θᵢ)`: `((σⱼ(θⱼ))_{j ≠ i}, s)`. -/
def devProfile [DecidableEq N] (σ : (j : N) → Θ j → List X → B j → ℝ) (θ : (j : N) → Θ j)
    (i : N) (s : List X → B i → ℝ) : (j : N) → List X → B j → ℝ :=
  update (fun j => σ j (θ j)) i s

theorem devProfile_self [DecidableEq N] (σ : (j : N) → Θ j → List X → B j → ℝ)
    (θ : (j : N) → Θ j) (i : N) (s : List X → B i → ℝ) : devProfile σ θ i s i = s :=
  update_self _ _ _

theorem devProfile_of_ne [DecidableEq N] (σ : (j : N) → Θ j → List X → B j → ℝ)
    (θ : (j : N) → Θ j) {i j : N} (s : List X → B i → ℝ) (hj : j ≠ i) :
    devProfile σ θ i s j = σ j (θ j) :=
  update_of_ne hj _ _

/-- Without deviation, `devProfile` is the profile `(σⱼ(θⱼ))ⱼ`. -/
theorem devProfile_eq [DecidableEq N] (σ : (j : N) → Θ j → List X → B j → ℝ)
    (θ : (j : N) → Θ j) (i : N) : devProfile σ θ i (σ i (θ i)) = fun j => σ j (θ j) :=
  update_eq_self _ _

/-- `devProfile` does not depend on `θᵢ`. -/
theorem devProfile_update [DecidableEq N] (σ : (j : N) → Θ j → List X → B j → ℝ)
    (θ : (j : N) → Θ j) (i : N) (t : Θ i) (s : List X → B i → ℝ) :
    devProfile σ (update θ i t) i s = devProfile σ θ i s := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [devProfile_self]
  · rw [devProfile_of_ne σ _ s hj, devProfile_of_ne σ _ s hj, update_of_ne hj]

variable (F : SimultaneousGameForm N X B)

/-- **Claim** (O&R, §12.3, p. 232), definition. `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)(z)`: the compound lottery
in which the lottery `O_h((σⱼ(θⱼ))_{j ≠ i}, sᵢ)` has probability `∏_{j ≠ i} µⱼ(h)(θⱼ)` for each
`θ₋ᵢ` (computed here for the type `t` of `i`; it does not depend on `t`, `claim_12_3_e`). -/
noncomputable def compOutcome [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]
    (σ : (j : N) → Θ j → List X → B j → ℝ) (μ : (j : N) → List X → Θ j → ℝ) (i : N)
    (s : List X → B i → ℝ) (t : Θ i) (h z : List X) : ℝ :=
  ∑ θ, othersWeight μ i t h θ * outcomeAt F (devProfile σ θ i s) h z

/-- Type `t` of player `i`'s expected payoff from `O(σ₋ᵢ, s, µ₋ᵢ | h)`:
`∑_{θ₋ᵢ} ∏_{j ≠ i} µⱼ(h)(θⱼ) ∑_{z ∈ Z} O_h((σⱼ(θⱼ))_{j ≠ i}, s)(z) uᵢ((t, θ₋ᵢ), z)`. -/
noncomputable def typePayoff [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]
    {F : SimultaneousGameForm N X B}
    (G : BEGOA F Θ) (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (μ : (j : N) → List X → Θ j → ℝ) (i : N) (s : List X → B i → ℝ) (t : Θ i) (h : List X) :
    ℝ :=
  ∑ θ, othersWeight μ i t h θ * expectFrom F hfin (devProfile σ θ i s) h (G.payoff i θ)

theorem othersWeight_nonneg [Fintype N] [DecidableEq N] {μ : (j : N) → List X → Θ j → ℝ}
    {h : List X} (hμ : ∀ j t, 0 ≤ μ j h t) (i : N) (t : Θ i) (θ : (j : N) → Θ j) :
    0 ≤ othersWeight μ i t h θ := by
  unfold othersWeight
  split_ifs
  · exact Finset.prod_nonneg fun j _ => hμ j _
  · exact le_rfl

/-- The weights `∏_{j ≠ i} µⱼ(h)(θⱼ)` form a probability measure on `Θ₋ᵢ`. -/
theorem sum_othersWeight [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]
    {μ : (j : N) → List X → Θ j → ℝ}
    {h : List X} (i : N) (hμ : ∀ j, j ≠ i → ∑ t, μ j h t = 1) (t : Θ i) :
    ∑ θ, othersWeight μ i t h θ = 1 := by
  unfold othersWeight
  rw [sum_ite_prod_erase (fun j => μ j h) i t]
  exact Finset.prod_eq_one fun j hj => hμ j (Finset.ne_of_mem_erase hj)

open Classical in
/-- Moving the weight from the profiles with `θᵢ = t` to those with `θᵢ = t'` does not change a
sum whose summand does not depend on `θᵢ`. -/
theorem sum_ite_type_eq [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] (i : N)
    (t t' : Θ i)
    (Φ : ((j : N) → Θ j) → ℝ) (hΦ : ∀ θ (r : Θ i), Φ (update θ i r) = Φ θ) :
    ∑ θ, (if θ i = t then Φ θ else 0) = ∑ θ, (if θ i = t' then Φ θ else 0) := by
  set e : ((j : N) → Θ j) → ((j : N) → Θ j) :=
    fun θ => update θ i (Equiv.swap t t' (θ i)) with he
  have hinv : Involutive e := by
    intro θ
    simp only [he, update_self, update_idem, Equiv.swap_apply_self, update_eq_self]
  calc ∑ θ, (if θ i = t then Φ θ else 0)
      = ∑ θ, (if (e θ) i = t then Φ (e θ) else 0) :=
        (Equiv.sum_comp (hinv.toPerm e) (fun θ => if θ i = t then Φ θ else 0)).symm
    _ = ∑ θ, (if θ i = t' then Φ θ else 0) := Finset.sum_congr rfl fun θ _ => by
        simp only [he, update_self, hΦ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- **Claim** (O&R, §12.3, p. 232). `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)` is a probability measure on `Z` (when
the strategies are behavioral, `h` is a history and the beliefs `µⱼ(h)` are probability
measures); it does not depend on the type of `i` under consideration; and type `t`'s expected
payoff from it is `∑_{θ₋ᵢ} ∏_{j ≠ i} µⱼ(h)(θⱼ) ∑_z O_h(…)(z) uᵢ((t, θ₋ᵢ), z)`. -/
theorem claim_12_3_e [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] [∀ j, Fintype (B j)]
    [Finite X]
    (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (hσ : ∀ j t, IsBehavStrategy F j (σ j t)) (μ : (j : N) → List X → Θ j → ℝ) (i : N)
    (s : List X → B i → ℝ) (hs : IsBehavStrategy F i s) {h : List X} (hh : h ∈ F.form.H)
    (hμ : ∀ j t, 0 ≤ μ j h t) (hμ1 : ∀ j, j ≠ i → ∑ t, μ j h t = 1) (t : Θ i) :
    (∀ z ∈ termSet F hfin, 0 ≤ compOutcome F σ μ i s t h z) ∧
      ∑ z ∈ termSet F hfin, compOutcome F σ μ i s t h z = 1 ∧
      (∀ t' z, compOutcome F σ μ i s t' h z = compOutcome F σ μ i s t h z) ∧
      ∀ G : BEGOA F Θ, typePayoff G hfin σ μ i s t h = ∑ θ, othersWeight μ i t h θ *
        ∑ z ∈ termSet F hfin, outcomeAt F (devProfile σ θ i s) h z * G.payoff i θ z := by
  have hdev : ∀ θ j, IsBehavStrategy F j (devProfile σ θ i s j) := by
    intro θ j
    by_cases hj : j = i
    · subst hj
      rw [devProfile_self]
      exact hs
    · rw [devProfile_of_ne σ θ s hj]
      exact hσ j _
  refine ⟨fun z hz => Finset.sum_nonneg fun θ _ => mul_nonneg
    (othersWeight_nonneg hμ i t θ) (outcomeAt_nonneg F _ (hdev θ) ((mem_termSet F hfin).mp
      hz).1), ?_, fun t' z => ?_, fun G => rfl⟩
  · unfold compOutcome
    rw [Finset.sum_comm]
    have h1 : ∀ θ, ∑ z ∈ termSet F hfin, othersWeight μ i t h θ *
        outcomeAt F (devProfile σ θ i s) h z = othersWeight μ i t h θ := by
      intro θ
      rw [← Finset.mul_sum]
      have := (claim_12_3_d F (devProfile σ θ i s) hfin (hdev θ) hh).2.1
      rw [this, mul_one]
    rw [Finset.sum_congr rfl fun θ _ => h1 θ, sum_othersWeight i hμ1 t]
  · unfold compOutcome othersWeight
    simp only [ite_mul, zero_mul]
    refine sum_ite_type_eq i t' t _ fun θ r => ?_
    rw [devProfile_update]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-! ### Definition 232.1: perfect Bayesian equilibrium -/

variable [Fintype N] [DecidableEq N] [∀ j, Fintype (B j)] [∀ i, Fintype (Θ i)]
  {F : SimultaneousGameForm N X B}
  (G : BEGOA F Θ) (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
  (μ : (j : N) → List X → Θ j → ℝ) in
/-- **Definition 232.1** (O&R, pp. 232-233). The pair `((σᵢ), (µᵢ))` is a *perfect Bayesian
equilibrium* of the Bayesian extensive game with observable actions `G` (finite `Γ`): every
`σᵢ(θᵢ)` is a behavioral strategy of `i` in `Γ`, every `µᵢ(h)` (`h ∈ H \ Z`) is a probability
measure on `Θᵢ`, and
* **sequential rationality:** for every nonterminal `h`, every `i ∈ P(h)` and every `θᵢ`,
  `O(σ₋ᵢ, σᵢ(θᵢ), µ₋ᵢ | h)` is at least as good for type `θᵢ` as `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)` for
  every (behavioral) strategy `sᵢ` of `i` in `Γ` (expected payoffs `typePayoff`);
* **correct initial beliefs:** `µᵢ(∅) = pᵢ`;
* **action-determined beliefs:** if `i ∉ P(h)` and `a ∈ A(h)` then `µᵢ(h, a) = µᵢ(h)`; if
  `i ∈ P(h)`, `a, a' ∈ A(h)` and `aᵢ = a'ᵢ` then `µᵢ(h, a) = µᵢ(h, a')`;
* **Bayesian updating:** if `i ∈ P(h)` and `aᵢ` is in the support of `σᵢ(θᵢ)(h)` for some `θᵢ`
  in the support of `µᵢ(h)`, then `µᵢ(h, a)(θ'ᵢ) = σᵢ(θ'ᵢ)(h)(aᵢ) µᵢ(h)(θ'ᵢ) /
  ∑_{θᵢ} σᵢ(θᵢ)(h)(aᵢ) µᵢ(h)(θᵢ)` for every `θ'ᵢ`.
(The printed `θᵢ ∈ %Thetaᵢ` and "at least good" are typos, docs/corrections.md.) -/
structure IsPBE : Prop where
  /-- Each `σᵢ(θᵢ)` is a behavioral strategy of `i` in `Γ`. -/
  behav : ∀ i t, IsBehavStrategy F i (σ i t)
  /-- Each `µᵢ(h)`, `h ∈ H \ Z`, is a probability measure on `Θᵢ`. -/
  beliefs : ∀ i h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ i h t) ∧ ∑ t, μ i h t = 1
  /-- Sequential rationality. -/
  seqRational : ∀ h, F.form.IsNonterminal h → ∀ i ∈ F.players h, ∀ (t : Θ i)
    (s : List X → B i → ℝ), IsBehavStrategy F i s →
      typePayoff G hfin σ μ i s t h ≤ typePayoff G hfin σ μ i (σ i t) t h
  /-- Correct initial beliefs. -/
  correctInitial : ∀ i, μ i [] = G.prior i
  /-- Action-determined beliefs. -/
  actionDetermined : ∀ h a, h ++ [a] ∈ F.form.H →
    (∀ i, i ∉ F.players h → μ i (h ++ [a]) = μ i h) ∧
    ∀ i ∈ F.players h, ∀ a', h ++ [a'] ∈ F.form.H → F.comp i a = F.comp i a' →
      μ i (h ++ [a]) = μ i (h ++ [a'])
  /-- Bayesian updating. -/
  bayes : ∀ h a, h ++ [a] ∈ F.form.H → ∀ i ∈ F.players h,
    (∃ t, 0 < μ i h t ∧ 0 < σ i t h (F.comp i a)) → ∀ t',
      μ i (h ++ [a]) t' = σ i t' h (F.comp i a) * μ i h t' /
        ∑ t, σ i t h (F.comp i a) * μ i h t

/-- **Definition 232.1** (O&R, pp. 232-233), as the conjunction of its conditions. -/
theorem definition_232_1 [Fintype N] [DecidableEq N] [∀ j, Fintype (B j)]
    [∀ i, Fintype (Θ i)]
    {F : SimultaneousGameForm N X B} (G : BEGOA F Θ) (hfin : F.form.H.Finite)
    (σ : (j : N) → Θ j → List X → B j → ℝ) (μ : (j : N) → List X → Θ j → ℝ) :
    IsPBE G hfin σ μ ↔
      (∀ i t, IsBehavStrategy F i (σ i t)) ∧
      (∀ i h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ i h t) ∧ ∑ t, μ i h t = 1) ∧
      (∀ h, F.form.IsNonterminal h → ∀ i ∈ F.players h, ∀ (t : Θ i)
        (s : List X → B i → ℝ), IsBehavStrategy F i s →
          typePayoff G hfin σ μ i s t h ≤ typePayoff G hfin σ μ i (σ i t) t h) ∧
      (∀ i, μ i [] = G.prior i) ∧
      (∀ h a, h ++ [a] ∈ F.form.H →
        (∀ i, i ∉ F.players h → μ i (h ++ [a]) = μ i h) ∧
        ∀ i ∈ F.players h, ∀ a', h ++ [a'] ∈ F.form.H → F.comp i a = F.comp i a' →
          μ i (h ++ [a]) = μ i (h ++ [a'])) ∧
      (∀ h a, h ++ [a] ∈ F.form.H → ∀ i ∈ F.players h,
        (∃ t, 0 < μ i h t ∧ 0 < σ i t h (F.comp i a)) → ∀ t',
          μ i (h ++ [a]) t' = σ i t' h (F.comp i a) * μ i h t' /
            ∑ t, σ i t h (F.comp i a) * μ i h t) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-! ### Claims 12.3.g and 12.3.h: consequences of the belief conditions -/

/-- **Claim** (O&R, §12.3, p. 233), formal content of the interpretation of action-determined
beliefs: (i) the beliefs about player `i` do not change along a continuation `y` of `h` in
which `i` never moves; (ii) after `h` they depend only on `i`'s own action. -/
theorem claim_12_3_g [Fintype N] [DecidableEq N] [∀ j, Fintype (B j)]
    [∀ i, Fintype (Θ i)]
    {F : SimultaneousGameForm N X B} {G : BEGOA F Θ} {hfin : F.form.H.Finite}
    {σ : (j : N) → Θ j → List X → B j → ℝ} {μ : (j : N) → List X → Θ j → ℝ}
    (hP : IsPBE G hfin σ μ) (i : N) :
    (∀ (y h : List X), h ++ y ∈ F.form.H →
      (∀ p a, h <+: p → p ++ [a] <+: h ++ y → i ∉ F.players p) → μ i (h ++ y) = μ i h) ∧
    ∀ h a a', h ++ [a] ∈ F.form.H → h ++ [a'] ∈ F.form.H → F.comp i a = F.comp i a' →
      μ i (h ++ [a]) = μ i (h ++ [a']) := by
  refine ⟨fun y => ?_, fun h a a' ha ha' e => ?_⟩
  · induction y with
    | nil => intro h _ _; simp
    | cons x t ih =>
      intro h hy hno
      have hx : h ++ [x] ∈ F.form.H := F.form.mem_of_prefix_mem ⟨t, by simp⟩ hy
      have e1 : h ++ x :: t = (h ++ [x]) ++ t := by simp
      rw [e1] at hy hno ⊢
      rw [ih (h ++ [x]) hy fun p a hp hpa => hno p a ((List.prefix_append h [x]).trans hp) hpa]
      exact (hP.actionDetermined h x hx).1 i
        (hno h x (List.prefix_refl h) ((List.prefix_append _ t)))
  · by_cases hi : i ∈ F.players h
    · exact (hP.actionDetermined h a ha).2 i hi a' ha' e
    · rw [(hP.actionDetermined h a ha).1 i hi, (hP.actionDetermined h a' ha').1 i hi]

variable (F : SimultaneousGameForm N X B)

open Classical in
/-- The likelihood of the moves `y` (after `p`) for type `t` of player `i`: the product of the
probabilities `σᵢ(t)(p')(xᵢ)` of `i`'s components at the steps where `i` moves. -/
noncomputable def likeFrom (σ : (j : N) → Θ j → List X → B j → ℝ) (i : N) (t : Θ i) :
    List X → List X → ℝ
  | _, [] => 1
  | p, x :: y => (if i ∈ F.players p then σ i t p (F.comp i x) else 1) * likeFrom σ i t (p ++ [x]) y

/-- The likelihood `Lᵢ(t, h)` of the history `h` for type `t` of player `i`. -/
noncomputable def typeLikelihood (σ : (j : N) → Θ j → List X → B j → ℝ) (i : N) (t : Θ i)
    (h : List X) : ℝ :=
  likeFrom F σ i t [] h

open Classical in
theorem likeFrom_append (σ : (j : N) → Θ j → List X → B j → ℝ) (i : N) (t : Θ i) (x : X) :
    ∀ (y p : List X), likeFrom F σ i t p (y ++ [x]) =
      likeFrom F σ i t p y * (if i ∈ F.players (p ++ y) then σ i t (p ++ y) (F.comp i x) else 1)
  | [], p => by simp [likeFrom]
  | z :: y, p => by
    have := likeFrom_append σ i t x y (p ++ [z])
    simp only [List.cons_append, List.nil_append, likeFrom, this, List.append_assoc]
    ring

open Classical in
theorem typeLikelihood_append (σ : (j : N) → Θ j → List X → B j → ℝ) (i : N) (t : Θ i)
    (h : List X) (x : X) :
    typeLikelihood F σ i t (h ++ [x]) =
      typeLikelihood F σ i t h * (if i ∈ F.players h then σ i t h (F.comp i x) else 1) := by
  rw [typeLikelihood, likeFrom_append, List.nil_append]
  rfl

theorem typeLikelihood_nonneg [∀ j, Fintype (B j)] (σ : (j : N) → Θ j → List X → B j → ℝ)
    (i : N) (hσ : ∀ t, IsBehavStrategy F i (σ i t)) (t : Θ i) :
    ∀ h, h ∈ F.form.H → 0 ≤ typeLikelihood F σ i t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    have hn : F.form.IsNonterminal h := (F.form.isNonterminal_iff).mpr ⟨x, hx⟩
    rw [typeLikelihood_append]
    refine mul_nonneg (ih hh) ?_
    split_ifs with hi
    · exact (hσ t h hn hi).1 _
    · exact zero_le_one

/-- **Claim** (O&R, §12.3, pp. 233-234), formal content of the interpretation of Bayesian
updating: the players update their beliefs about `i` by Bayes' rule as long as `i`'s actions
are consistent with `σᵢ`. In a perfect Bayesian equilibrium, whenever the history `h` has
positive probability under the prior `pᵢ` and `σᵢ` (`∑ₜ pᵢ(t) Lᵢ(t, h) > 0`), the belief
`µᵢ(h)` is the Bayes posterior `pᵢ(t) Lᵢ(t, h) / ∑ₜ' pᵢ(t') Lᵢ(t', h)`. -/
theorem claim_12_3_h [Fintype N] [DecidableEq N] [∀ j, Fintype (B j)]
    [∀ i, Fintype (Θ i)]
    {F : SimultaneousGameForm N X B} {G : BEGOA F Θ} {hfin : F.form.H.Finite}
    {σ : (j : N) → Θ j → List X → B j → ℝ} {μ : (j : N) → List X → Θ j → ℝ}
    (hP : IsPBE G hfin σ μ) (i : N) :
    ∀ h, h ∈ F.form.H → 0 < ∑ t, G.prior i t * typeLikelihood F σ i t h → ∀ t',
      μ i h t' = G.prior i t' * typeLikelihood F σ i t' h /
        ∑ t, G.prior i t * typeLikelihood F σ i t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _ _ t'
    simp [typeLikelihood, likeFrom, hP.correctInitial, G.prior_sum]
  | append_singleton h x ih =>
    intro hx hpos t'
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    have hn : F.form.IsNonterminal h := (F.form.isNonterminal_iff).mpr ⟨x, hx⟩
    have hL := typeLikelihood_nonneg F σ i (hP.behav i)
    by_cases hi : i ∈ F.players h
    · simp only [typeLikelihood_append, hi, ↓reduceIte] at hpos ⊢
      have hσ0 : ∀ t, 0 ≤ σ i t h (F.comp i x) := fun t => (hP.behav i t h hn hi).1 _
      -- some type gives the action positive probability
      obtain ⟨t0, -, ht0⟩ : ∃ t ∈ Finset.univ,
          0 < G.prior i t * (typeLikelihood F σ i t h * σ i t h (F.comp i x)) := by
        by_contra hno
        have hle : ∀ t ∈ Finset.univ,
            G.prior i t * (typeLikelihood F σ i t h * σ i t h (F.comp i x)) ≤ 0 :=
          fun t ht => not_lt.mp fun hlt => hno ⟨t, ht, hlt⟩
        exact absurd (Finset.sum_nonpos hle) (not_le.mpr hpos)
      have hL0 : 0 < typeLikelihood F σ i t0 h := by
        rcases (hL t0 h hh).lt_or_eq with hlt | heq
        · exact hlt
        · rw [← heq] at ht0
          simp at ht0
      have hs0 : 0 < σ i t0 h (F.comp i x) := by
        rcases (hσ0 t0).lt_or_eq with hlt | heq
        · exact hlt
        · rw [← heq] at ht0
          simp at ht0
      have hS : 0 < ∑ t, G.prior i t * typeLikelihood F σ i t h :=
        lt_of_lt_of_le (mul_pos (G.prior_pos i t0) hL0) (Finset.single_le_sum
          (f := fun t => G.prior i t * typeLikelihood F σ i t h)
          (fun t _ => mul_nonneg (G.prior_pos i t).le (hL t h hh)) (Finset.mem_univ t0))
      have hμ := ih hh hS
      have hbu := hP.bayes h x hx i hi ⟨t0, by
        rw [hμ t0]
        exact div_pos (mul_pos (G.prior_pos i t0) hL0) hS, hs0⟩ t'
      rw [hbu]
      simp only [hμ]
      set S := ∑ t, G.prior i t * typeLikelihood F σ i t h
      have e : ∑ t, σ i t h (F.comp i x) * (G.prior i t * typeLikelihood F σ i t h / S) =
          (∑ t, G.prior i t * (typeLikelihood F σ i t h * σ i t h (F.comp i x))) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      rw [e]
      field_simp
    · simp only [typeLikelihood_append, hi, ↓reduceIte, mul_one] at hpos ⊢
      rw [(hP.actionDetermined h x hx).1 i hi]
      exact ih hh hpos t'

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

/-! ### §12.3.1: signaling games (claim 12.3.p) -/

/-- **Claim** (O&R, §12.3.1, p. 237), definition. A Bayesian extensive game with observable
actions with game form `F` and types `Θ` is a *signaling game* if `Γ` is a two-player game form
in which first player 1 (`0`) takes an action and then player 2 (`1`) takes an action (`∅` is
nonterminal with `P(∅) = {1}`, every history `(x)` is nonterminal with `P((x)) = {2}`, and no
history is longer than two), and player 2 has a single type (`|Θ₂| = 1`). -/
def IsSignalingGame {X : Type*} {B : Fin 2 → Type*} (F : SimultaneousGameForm (Fin 2) X B)
    (Θ : Fin 2 → Type*) [Fintype (Θ 1)] : Prop :=
  F.form.IsNonterminal [] ∧ F.players [] = {0} ∧
    (∀ x, [x] ∈ F.form.H → F.form.IsNonterminal [x] ∧ F.players [x] = {1}) ∧
    (∀ h ∈ F.form.H, h.length ≤ 2) ∧ Fintype.card (Θ 1) = 1

/-- The game form of a signaling game with messages `M` and responses `R` (actions `M ⊕ R`):
the histories `∅`, `(m)` and `(m, r)`; player 1 (`0`) moves at `∅`, player 2 (`1`) after
`(m)`. -/
def sigForm (M R : Type*) : ExtensiveGameForm (Fin 2) (M ⊕ R) where
  H := {h | h = [] ∨ (∃ m, h = [Sum.inl m]) ∨ ∃ m r, h = [Sum.inl m, Sum.inr r]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with hm | ⟨m, hm⟩ | ⟨m, r, hm⟩
    · exact Or.inl (List.append_eq_nil_iff.mp hm).1
    · rcases h with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm
        exact Or.inr (Or.inl ⟨m, by rw [hm.1]⟩)
      · simp at hm
    · rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm
        exact Or.inr (Or.inl ⟨m, by rw [hm.1]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm
        exact Or.inr (Or.inr ⟨m, r, by rw [hm.1, hm.2.1]⟩)
      · simp at hm
  player h := match h with
    | [] => 0
    | _ :: _ => 1

variable {M R : Type*}

theorem mem_sigForm {h : List (M ⊕ R)} :
    h ∈ (sigForm M R).H ↔
      h = [] ∨ (∃ m, h = [Sum.inl m]) ∨ ∃ m r, h = [Sum.inl m, Sum.inr r] :=
  Iff.rfl

theorem sigForm_player_nil : (sigForm M R).player [] = 0 := rfl

theorem sigForm_player_cons (a : M ⊕ R) (h : List (M ⊕ R)) : (sigForm M R).player (a :: h) = 1 :=
  rfl

theorem sigForm_not_mem_inr (r : R) : [Sum.inr r] ∉ (sigForm M R).H := by
  rintro (h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩) <;> simp at h1

theorem sigForm_not_mem_inl_inl (m m' : M) : [Sum.inl m, Sum.inl m'] ∉ (sigForm M R).H := by
  rintro (h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩) <;> simp at h1

theorem sigForm_isFiniteTerminal (m : M) (r : R) :
    (sigForm M R).IsFiniteTerminal [Sum.inl m, Sum.inr r] :=
  ⟨Or.inr (Or.inr ⟨m, r, rfl⟩), fun a ha => by
    rcases ha with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> simp at h1⟩

/-- One more move in the signaling game form: `(h, a)` is a history iff `h = ∅` and `a` is a
message, or `h = (m)` and `a` is a response. -/
theorem sigForm_append_mem {h : List (M ⊕ R)} {a : M ⊕ R} :
    h ++ [a] ∈ (sigForm M R).H ↔
      (h = [] ∧ ∃ m, a = Sum.inl m) ∨ ∃ m r, h = [Sum.inl m] ∧ a = Sum.inr r := by
  constructor
  · intro ha
    rcases h with _ | ⟨b, _ | ⟨c, t⟩⟩
    · rcases ha with h1 | ⟨m, h1⟩ | ⟨_, _, h1⟩
      · simp at h1
      · simp only [List.nil_append, List.cons.injEq, and_true] at h1
        exact Or.inl ⟨rfl, m, h1⟩
      · simp at h1
    · rcases ha with h1 | ⟨_, h1⟩ | ⟨m, r, h1⟩
      · simp at h1
      · simp at h1
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h1
        exact Or.inr ⟨m, r, by rw [h1.1], h1.2⟩
    · rcases ha with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> simp at h1
  · rintro (⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr ⟨m, r, rfl⟩)

theorem sigForm_isNonterminal_iff [Nonempty M] [Nonempty R] {h : List (M ⊕ R)} :
    (sigForm M R).IsNonterminal h ↔ h = [] ∨ ∃ m, h = [Sum.inl m] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    rcases sigForm_append_mem.mp ha with ⟨rfl, -⟩ | ⟨m, -, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · obtain ⟨m⟩ := ‹Nonempty M›
      exact ⟨Sum.inl m, sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩)⟩
    · obtain ⟨r⟩ := ‹Nonempty R›
      exact ⟨Sum.inr r, sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩)⟩

/-- A signaling game form with finitely many messages and responses is finite. -/
theorem sigForm_finite [Finite M] [Finite R] : (sigForm M R).H.Finite := by
  refine ((Set.finite_singleton ([] : List (M ⊕ R))).union
    ((Set.finite_range fun m : M => [Sum.inl m]).union
      (Set.finite_range fun p : M × R => [Sum.inl p.1, Sum.inr p.2]))).subset ?_
  rintro h (rfl | ⟨m, rfl⟩ | ⟨m, r, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨m, rfl⟩)
  · exact Or.inr (Or.inr ⟨(m, r), rfl⟩)

/-- The payoff function of a signaling game with payoffs `u i θ₁ m r` on the terminal histories
`(m, r)`. -/
def sigPay {Θ : Fin 2 → Type*} (u : Fin 2 → Θ 0 → M → R → ℝ) (i : Fin 2)
    (θ : (j : Fin 2) → Θ j) : List (M ⊕ R) → ℝ
  | [Sum.inl m, Sum.inr r] => u i (θ 0) m r
  | _ => 0

/-- The signaling game (a Bayesian extensive game with observable actions) with messages `M`,
responses `R`, types `Θ`, priors `p` and payoffs `uᵢ(θ₁, m, r)`. -/
def sigBEGOA (M R : Type*) {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (p : (i : Fin 2) → Θ i → ℝ)
    (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1) (u : Fin 2 → Θ 0 → M → R → ℝ) :
    BEGOA (sigForm M R).toSimultaneous Θ where
  prior := p
  prior_pos := hp
  prior_sum := hp1
  payoff := sigPay u

/-- **Claim** (O&R, §12.3.1, p. 237). `sigBEGOA` is a signaling game (with nonempty message and
response sets and a single type of player 2). -/
theorem sigForm_isSignalingGame [Nonempty M] [Nonempty R] {Θ : Fin 2 → Type*}
    [∀ i, Fintype (Θ i)] (hΘ : Fintype.card (Θ 1) = 1) :
    IsSignalingGame (sigForm M R).toSimultaneous Θ := by
  refine ⟨sigForm_isNonterminal_iff.mpr (Or.inl rfl), rfl, fun x hx => ⟨?_, rfl⟩, ?_, hΘ⟩
  · refine sigForm_isNonterminal_iff.mpr ?_
    rcases hx with h1 | ⟨m, h1⟩ | ⟨_, _, h1⟩
    · simp at h1
    · exact Or.inr ⟨m, h1⟩
    · simp at h1
  · rintro h (rfl | ⟨m, rfl⟩ | ⟨m, r, rfl⟩) <;> simp

/-- **Claim** (O&R, §12.3.1, p. 237): a signaling game is a Bayesian extensive game with
observable actions `⟨Γ, (Θᵢ), (pᵢ), (uᵢ)⟩` whose game form has player 1 move first, then
player 2, and whose `Θ₂` is a singleton; `sigBEGOA` builds one from messages, responses, types,
priors and payoffs. -/
theorem claim_12_3_p [Nonempty M] [Nonempty R] {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
    (p : (i : Fin 2) → Θ i → ℝ) (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1)
    (u : Fin 2 → Θ 0 → M → R → ℝ) (hΘ : Fintype.card (Θ 1) = 1) :
    IsSignalingGame (sigForm M R).toSimultaneous Θ ∧ (sigBEGOA M R p hp hp1 u).prior = p ∧
      ∀ i θ m r, (sigBEGOA M R p hp hp1 u).payoff i θ [Sum.inl m, Sum.inr r] = u i (θ 0) m r :=
  ⟨sigForm_isSignalingGame hΘ, rfl, fun _ _ _ _ => rfl⟩

/-! #### Expected payoffs in signaling games -/

variable [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]

omit [Fintype M] in
/-- In a signaling game, after the message `m`: `E[g] = ∑ᵣ s₂((m))(r) g(m, r)`. -/
theorem sig_expectFrom_msg [Finite M] (s : (j : Fin 2) → List (M ⊕ R) → M ⊕ R → ℝ) (m : M)
    (g : List (M ⊕ R) → ℝ) :
    expectFrom (sigForm M R).toSimultaneous sigForm_finite s [Sum.inl m] g =
      ∑ r, s 1 [Sum.inl m] (Sum.inr r) * g [Sum.inl m, Sum.inr r] := by
  have := Fintype.ofFinite M
  rw [expectFrom_of_nonterminal _ _ _ (sigForm_isNonterminal_iff.mpr (Or.inr ⟨m, rfl⟩)),
    Fintype.sum_sum_type]
  simp only [moveProb_toSimultaneous, List.cons_append, List.nil_append, sigForm_player_cons]
  have h1 : ∑ m' : M, s 1 [Sum.inl m] (Sum.inl m') * expectFrom (sigForm M R).toSimultaneous
      sigForm_finite s [Sum.inl m, Sum.inl m'] g = 0 :=
    Finset.sum_eq_zero fun m' _ => by
      rw [expectFrom_of_not_mem _ _ _ (sigForm_not_mem_inl_inl m m'), mul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [expectFrom_of_terminal _ _ _ (sigForm_isFiniteTerminal m r)]

/-- In a signaling game, at the start: `E[g] = ∑ₘ s₁(∅)(m) ∑ᵣ s₂((m))(r) g(m, r)`. -/
theorem sig_expectFrom_nil (s : (j : Fin 2) → List (M ⊕ R) → M ⊕ R → ℝ)
    (g : List (M ⊕ R) → ℝ) :
    expectFrom (sigForm M R).toSimultaneous sigForm_finite s [] g =
      ∑ m, s 0 [] (Sum.inl m) * ∑ r, s 1 [Sum.inl m] (Sum.inr r) * g [Sum.inl m, Sum.inr r] := by
  rw [expectFrom_of_nonterminal _ _ _ (sigForm_isNonterminal_iff.mpr (Or.inl rfl)),
    Fintype.sum_sum_type]
  simp only [moveProb_toSimultaneous, List.nil_append, sigForm_player_nil]
  have h2 : ∑ r : R, s 0 [] (Sum.inr r) * expectFrom (sigForm M R).toSimultaneous
      sigForm_finite s [Sum.inr r] g = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [expectFrom_of_not_mem _ _ _ (sigForm_not_mem_inr r),
      mul_zero]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun m _ => by rw [sig_expectFrom_msg]

/-- Sums over the type profiles of a two-player game. -/
theorem sum_types_fin_two {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
    (f : ((j : Fin 2) → Θ j) → ℝ) :
    ∑ θ, f θ = ∑ a : Θ 0, ∑ b : Θ 1, f ((piFinTwoEquiv Θ).symm (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (piFinTwoEquiv Θ).symm f).symm

variable {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (p : (i : Fin 2) → Θ i → ℝ)
  (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1) (u : Fin 2 → Θ 0 → M → R → ℝ)

open Classical in
/-- **The sender's expected payoff** in a signaling game: type `t` of player 1 using `s` gets
`∑_{θ₂} µ₂(∅)(θ₂) ∑ₘ s(∅)(m) ∑ᵣ σ₂(θ₂)((m))(r) u₁(t, m, r)`. -/
theorem sig_typePayoff_sender (σ : (j : Fin 2) → Θ j → List (M ⊕ R) → M ⊕ R → ℝ)
    (μ : (j : Fin 2) → List (M ⊕ R) → Θ j → ℝ) (s : List (M ⊕ R) → M ⊕ R → ℝ) (t : Θ 0) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite σ μ 0 s t [] =
      ∑ b, μ 1 [] b * ∑ m, s [] (Sum.inl m) * ∑ r, σ 1 b [Sum.inl m] (Sum.inr r) * u 0 t m r := by
  unfold typePayoff
  rw [sum_types_fin_two]
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [othersWeight, he, Finset.prod_singleton, sig_expectFrom_nil, devProfile_self,
    devProfile_of_ne σ _ s h10, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sigBEGOA,
    sigPay, Fin.cons_zero]

omit [Fintype M] in
open Classical in
/-- **The receiver's expected payoff** in a signaling game: after the message `m`, player 2
using `s` gets `∑_{θ₁} µ₁((m))(θ₁) ∑ᵣ s((m))(r) u₂(θ₁, m, r)`. -/
theorem sig_typePayoff_receiver [Finite M]
    (σ : (j : Fin 2) → Θ j → List (M ⊕ R) → M ⊕ R → ℝ)
    (μ : (j : Fin 2) → List (M ⊕ R) → Θ j → ℝ) (s : List (M ⊕ R) → M ⊕ R → ℝ) (w : Θ 1)
    (m : M) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite σ μ 1 s w [Sum.inl m] =
      ∑ a, μ 0 [Sum.inl m] a * ∑ r, s [Sum.inl m] (Sum.inr r) * u 1 a m r := by
  unfold typePayoff
  rw [sum_types_fin_two]
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [othersWeight, he, Finset.prod_singleton, sig_expectFrom_msg, devProfile_self,
    piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sigBEGOA,
    sigPay, Fin.cons_zero]

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

/-! ### A concrete example: a separating perfect Bayesian equilibrium

Player 1 has two equally likely types `0, 1`, sends a message `m ∈ {0, 1}`, player 2 (one
type) responds `r ∈ {0, 1}`; both get `1` if `r` equals player 1's type and `0` otherwise. Each
type sends its own name, player 2 responds with the message, and after `m` player 2 is sure
that player 1 is of type `m`. -/

/-- With one mover per history, `i ∈ P(h)` iff `i` is the mover. -/
theorem mem_players_toSimultaneous {N A : Type*} (E : ExtensiveGameForm N A) {i : N}
    {h : List A} : i ∈ E.toSimultaneous.players h ↔ i = E.player h :=
  Iff.rfl

/-- With one mover per history, `Aᵢ(h) = A(h)`. -/
theorem mem_actionSetOf_toSimultaneous {N A : Type*} (E : ExtensiveGameForm N A) {i : N}
    {h : List A} {b : A} : b ∈ E.toSimultaneous.actionSetOf i h ↔ h ++ [b] ∈ E.H :=
  ⟨fun ⟨_, ha, e⟩ => e ▸ ha, fun hb => ⟨b, hb, rfl⟩⟩

/-- The types of the example: player 1 has two types, player 2 one. -/
abbrev exTypes : Fin 2 → Type := fun i => Fin (if i = 0 then 2 else 1)

theorem sum_exTypes0 (f : exTypes 0 → ℝ) : ∑ a, f a = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two f

theorem sum_exTypes1 (f : exTypes 1 → ℝ) : ∑ a, f a = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

/-- The priors of the example: player 1's types are equally likely. -/
noncomputable def exPrior : (i : Fin 2) → exTypes i → ℝ := fun i _ => if i = 0 then 1 / 2 else 1

theorem exPrior_pos : ∀ i t, 0 < exPrior i t := by
  intro i t
  unfold exPrior
  split_ifs <;> norm_num

theorem exPrior_sum : ∀ i, ∑ t, exPrior i t = 1 := by
  intro i
  unfold exPrior
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> norm_num

/-- The payoffs of the example: `1` to both players if the response equals player 1's type. -/
def exU : Fin 2 → exTypes 0 → Fin 2 → Fin 2 → ℝ := fun _ t _ r => if (r : ℕ) = t then 1 else 0

/-- The example game. -/
noncomputable abbrev exGame : BEGOA (sigForm (Fin 2) (Fin 2)).toSimultaneous exTypes :=
  sigBEGOA (Fin 2) (Fin 2) exPrior exPrior_pos exPrior_sum exU

/-- Player 1's strategy: type `t` sends the message `t`. -/
def exSend (t : ℕ) : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl m => if (m : ℕ) = t then 1 else 0
  | Sum.inr _ => 0

/-- Player 2's strategy: respond to the message `m` by `m`. -/
def exRespond : List (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 → ℝ
  | [Sum.inl m], Sum.inr r => if r = m then 1 else 0
  | _, _ => 0

/-- The strategy profile of the example. -/
def exσ : (j : Fin 2) → exTypes j → List (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 → ℝ :=
  fun j t h => if j = 0 then exSend t else exRespond h

/-- Player 2's belief that player 1's type has value `t` after `h`. -/
noncomputable def exBelief : List (Fin 2 ⊕ Fin 2) → ℕ → ℝ
  | Sum.inl m :: _, t => if (m : ℕ) = t then 1 else 0
  | _, _ => 1 / 2

/-- The beliefs of the example. -/
noncomputable def exμ : (j : Fin 2) → List (Fin 2 ⊕ Fin 2) → exTypes j → ℝ :=
  fun j h t => if j = 0 then exBelief h t else 1

theorem exTypes0_cases (t : exTypes 0) : t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 2 := by simpa using htv
  interval_cases tv
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem exTypes1_eq (t : exTypes 1) : t = ⟨0, by decide⟩ := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 1 := by simpa using htv
  interval_cases tv
  rfl

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem ex_behav :
    ∀ i t, IsBehavStrategy (sigForm (Fin 2) (Fin 2)).toSimultaneous i (exσ i t) := by
  intro i t h hh hi
  rw [mem_players_toSimultaneous] at hi
  rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hi
    subst hi
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases b with m | r
      · by_cases hc : (m : ℕ) = t <;> simp [exσ, exSend, hc]
      · simp [exσ, exSend]
    · rcases b with m | r
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩))) hb
      · simp [exσ, exSend]
    · rcases exTypes0_cases t with rfl | rfl <;>
        rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two] <;> simp [exσ, exSend]
  · rw [sigForm_player_cons] at hi
    subst hi
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases b with m' | r
      · simp [exσ, exRespond]
      · by_cases hc : r = m <;> simp [exσ, exRespond, hc]
    · rcases b with m' | r
      · simp [exσ, exRespond]
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩))) hb
    · simp [exσ, exRespond, Fintype.sum_sum_type]

/-- Player 1's payoff in the example: type `t` using `s` gets the probability that `s` sends
the message `t`. -/
theorem ex_payoff_sender (s : List (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 → ℝ) (t : exTypes 0) :
    typePayoff exGame sigForm_finite exσ exμ 0 s t [] =
      ∑ m : Fin 2, s [] (Sum.inl m) * (if (m : ℕ) = t then 1 else 0) := by
  rw [sig_typePayoff_sender, sum_exTypes1]
  simp [exμ, exσ, exRespond, exU]

/-- Player 2's payoff in the example: after the message `m`, using `s` gives the probability
that `s` responds with `m`. -/
theorem ex_payoff_receiver (s : List (Fin 2 ⊕ Fin 2) → Fin 2 ⊕ Fin 2 → ℝ) (w : exTypes 1)
    (m : Fin 2) :
    typePayoff exGame sigForm_finite exσ exμ 1 s w [Sum.inl m] = s [Sum.inl m] (Sum.inr m) := by
  rw [sig_typePayoff_receiver, sum_exTypes0]
  fin_cases m <;> simp [exμ, exBelief, exU, Fin.sum_univ_two]

/-- **A perfect Bayesian equilibrium** (Definition 232.1) of a concrete Bayesian extensive game
with observable actions (a signaling game, `claim_12_3_p`): the separating profile `exσ` with
the beliefs `exμ`. The hypothesis bundle `IsPBE` is satisfiable. -/
theorem ex_isPBE : IsPBE exGame sigForm_finite exσ exμ := by
  refine ⟨ex_behav, fun i h hh => ?_, fun h hh i hi t s hs => ?_, fun i => ?_,
    fun h a ha => ?_, fun h a ha i hi hex t' => ?_⟩
  · -- beliefs
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩ <;>
      rcases fin_two_cases i with rfl | rfl
    · refine ⟨fun t => by simp [exμ, exBelief], ?_⟩
      rw [sum_exTypes0]
      simp [exμ, exBelief]
      norm_num
    · exact ⟨fun t => by simp [exμ], by rw [sum_exTypes1]; simp [exμ]⟩
    · refine ⟨fun t => ?_, ?_⟩
      · by_cases hc : (m : ℕ) = t <;> simp [exμ, exBelief, hc]
      · rw [sum_exTypes0]
        fin_cases m <;> simp [exμ, exBelief]
    · exact ⟨fun t => by simp [exμ], by rw [sum_exTypes1]; simp [exμ]⟩
  · -- sequential rationality
    rw [mem_players_toSimultaneous] at hi
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
    · rw [sigForm_player_nil] at hi
      subst hi
      have hn : (sigForm (Fin 2) (Fin 2)).toSimultaneous.form.IsNonterminal [] := hh
      obtain ⟨hs0, -, hs1⟩ := hs [] hn rfl
      rw [ex_payoff_sender, ex_payoff_sender]
      calc ∑ m : Fin 2, s [] (Sum.inl m) * (if (m : ℕ) = t then 1 else 0)
          ≤ ∑ m : Fin 2, s [] (Sum.inl m) := Finset.sum_le_sum fun m _ => by
            by_cases hc : (m : ℕ) = t <;> simp [hc, hs0]
        _ ≤ ∑ m : Fin 2, s [] (Sum.inl m) + ∑ r : Fin 2, s [] (Sum.inr r) :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => hs0 _)
        _ = 1 := by rw [← Fintype.sum_sum_type]; exact hs1
        _ = _ := by
            rcases exTypes0_cases t with rfl | rfl <;> simp [exσ, exSend, Fin.sum_univ_two]
    · rw [sigForm_player_cons] at hi
      subst hi
      have hn : (sigForm (Fin 2) (Fin 2)).toSimultaneous.form.IsNonterminal [Sum.inl m] := hh
      obtain ⟨hs0, -, hs1⟩ := hs [Sum.inl m] hn rfl
      rw [ex_payoff_receiver, ex_payoff_receiver]
      have hle : s [Sum.inl m] (Sum.inr m) ≤ 1 := by
        rw [← hs1, Fintype.sum_sum_type]
        refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => hs0 _) ?_
        exact Finset.single_le_sum (f := fun r => s [Sum.inl m] (Sum.inr r))
          (fun _ _ => hs0 _) (Finset.mem_univ m)
      simpa [exσ, exRespond, sigForm_player_cons] using hle
  · -- correct initial beliefs
    funext t
    rcases fin_two_cases i with rfl | rfl <;> simp [exμ, exBelief, exGame, sigBEGOA, exPrior]
  · -- action-determined beliefs
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
      · rw [mem_players_toSimultaneous, sigForm_player_nil] at hi
        rcases fin_two_cases i with rfl | rfl
        · exact absurd rfl hi
        · funext t
          simp [exμ]
      · have e' : Sum.inl m = a' := e
        subst e'
        rfl
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
      · rw [mem_players_toSimultaneous, sigForm_player_cons] at hi
        rcases fin_two_cases i with rfl | rfl
        · funext t
          simp [exμ, exBelief]
        · exact absurd rfl hi
      · have e' : Sum.inr r = a' := e
        subst e'
        rfl
  · -- Bayesian updating
    rw [mem_players_toSimultaneous] at hi
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hi
      subst hi
      rw [sum_exTypes0]
      rcases exTypes0_cases t' with rfl | rfl <;> fin_cases m <;>
        simp [exμ, exBelief, exσ, exSend]
    · rw [sigForm_player_cons] at hi
      subst hi
      rw [sum_exTypes1]
      obtain ⟨t0, -, ht0⟩ := hex
      rw [exTypes1_eq t']
      fin_cases m <;> fin_cases r <;> simp [exμ, exσ, exRespond] at ht0 ⊢

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The extensive game associated with a Bayesian extensive game with observable actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 232: the extensive
game with imperfect information associated with a Bayesian extensive game with observable
actions (claim 12.3.b) and the relation between a candidate `((σᵢ), (µᵢ))` and an assessment
(claim 12.3.c).

## API notes

* The associated game is built for a BEGOA `G : BEGOA E.toSimultaneous Θ` whose game form has
  one mover per history (`E : ExtensiveGameForm N A`), as in every game of the chapter. Its
  actions are `AssocAct Θ A = (type profiles) ⊕ A`; its histories are `∅` and
  `assocHist θ h = (θ, h)` (`mem_assocExt`); chance moves at `∅` and draws `θ` with probability
  `∏ᵢ pᵢ(θᵢ)` (`assocBase`, `assocBase_chance`); the information set of `(θ, h)` for the mover
  `i = P(h)` is `I(θᵢ, h) = {(θ', h) : θ'ᵢ = θᵢ}` (`assocForm`, `info_assocHist`).
  `movesAt_assoc_iff`, `isChanceHistory_assoc_iff`, `assoc_append_mem` describe the game form;
  `assoc_finite`, `assoc_chanceFullSupport`, `assoc_hasPerfectRecall` give the hypotheses of
  project 11's results.
* `assocBehav G σ i` is the behavioral strategy `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` of the associated
  game (`behavAt_assocBehav`); `prodBelief G μ` is the belief system
  `µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (`prodBelief_assocHist`).

## Departures

* O&R's associated game has "imperfect information and simultaneous moves", which no
  definition of the book covers (Definition 200.1 has one mover per history). We build it for
  game forms with one mover per history; with simultaneous moves the movers would have to be
  sequentialised inside information sets (as project 11's `fig248sForm` does for one game).
  That general construction is OPEN (docs/corrections.md); no game of the chapter needs it.
* The perfect recall and the full support of chance (needed for sequential equilibria, project
  11) are not stated by O&R; they are proved here (`assoc_hasPerfectRecall`,
  `assoc_chanceFullSupport`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*}

/-- The actions of the associated game: chance's draw of a type profile, or an action of
`Γ`. -/
abbrev AssocAct (Θ : N → Type*) (A : Type*) : Type _ := ((i : N) → Θ i) ⊕ A

/-- The history `(θ, h)` of the associated game: chance draws `θ`, then `h` is played. -/
def assocHist (θ : (i : N) → Θ i) (h : List A) : List (AssocAct Θ A) :=
  Sum.inl θ :: h.map Sum.inr

theorem assocHist_inj {θ θ' : (i : N) → Θ i} {h h' : List A} :
    assocHist θ h = assocHist θ' h' ↔ θ = θ' ∧ h = h' := by
  simp only [assocHist, List.cons.injEq, Sum.inl.injEq,
    (List.map_injective_iff.mpr Sum.inr_injective).eq_iff]

theorem assocHist_append (θ : (i : N) → Θ i) (h : List A) (x : A) :
    assocHist θ h ++ [Sum.inr x] = assocHist θ (h ++ [x]) := by
  simp [assocHist]

theorem assocHist_nil (θ : (i : N) → Θ i) : assocHist θ ([] : List A) = [] ++ [Sum.inl θ] :=
  rfl

theorem filterMap_getRight_map (h : List A) :
    (h.map (Sum.inr : A → AssocAct Θ A)).filterMap Sum.getRight? = h := by
  induction h with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.filterMap_cons, Sum.getRight?_inr, ih]

/-! ### Claim 12.3.b: the associated extensive game -/

variable (E : ExtensiveGameForm N A) (Θ)

/-- The histories `{∅} ∪ (Θ × H)` of the associated game and its player function: chance
(`none`) at `∅`, `P(h)` after `(θ, h)`. -/
def assocExt : ExtensiveGameForm (Option N) (AssocAct Θ A) where
  H := {l | l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h}
  nil_mem := Or.inl rfl
  mem_of_append_mem l l' hm := by
    rcases hm with hm | ⟨θ, h, hh, hm⟩
    · exact Or.inl (List.append_eq_nil_iff.mp hm).1
    · rcases l with _ | ⟨a, l0⟩
      · exact Or.inl rfl
      · simp only [assocHist, List.cons_append, List.cons.injEq] at hm
        obtain ⟨rfl, hm⟩ := hm
        obtain ⟨h1, h2, rfl, e1, -⟩ := List.map_eq_append_iff.mp hm.symm
        exact Or.inr ⟨θ, h1, E.mem_of_append_mem h1 h2 hh, by rw [assocHist, e1]⟩
  player l := match l with
    | [] => none
    | _ :: t => some (E.player (t.filterMap Sum.getRight?))

variable {E Θ}

theorem mem_assocExt {l : List (AssocAct Θ A)} :
    l ∈ (assocExt Θ E).H ↔ l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h :=
  Iff.rfl

theorem assocHist_mem {θ : (i : N) → Θ i} {h : List A} :
    assocHist θ h ∈ (assocExt Θ E).H ↔ h ∈ E.H := by
  refine ⟨fun hm => ?_, fun hh => Or.inr ⟨θ, h, hh, rfl⟩⟩
  rcases hm with hm | ⟨θ', h', hh', hm⟩
  · simp [assocHist] at hm
  · rw [(assocHist_inj.mp hm).2]
    exact hh'

theorem assocExt_player (θ : (i : N) → Θ i) (h : List A) :
    (assocExt Θ E).player (assocHist θ h) = some (E.player h) := by
  change some (E.player ((h.map Sum.inr).filterMap Sum.getRight?)) = _
  rw [filterMap_getRight_map]

theorem assocExt_player_nil : (assocExt Θ E).player [] = none := rfl

/-- One more move after `(θ, h)` is a move `x` of `Γ` with `(h, x) ∈ H`. -/
theorem assoc_append_mem {θ : (i : N) → Θ i} {h : List A} {a : AssocAct Θ A} :
    assocHist θ h ++ [a] ∈ (assocExt Θ E).H ↔ ∃ x, a = Sum.inr x ∧ h ++ [x] ∈ E.H := by
  constructor
  · rintro (hm | ⟨θ', h', hh', hm⟩)
    · simp [assocHist] at hm
    · simp only [assocHist, List.cons_append, List.cons.injEq] at hm
      obtain ⟨-, hm⟩ := hm
      obtain ⟨h1, h2, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hm.symm
      have e1' : h1 = h := (List.map_injective_iff.mpr Sum.inr_injective) e1
      subst e1'
      obtain ⟨x, rfl, rfl⟩ := List.map_eq_singleton_iff.mp e2
      exact ⟨x, rfl, hh'⟩
  · rintro ⟨x, rfl, hx⟩
    exact Or.inr ⟨θ, h ++ [x], hx, assocHist_append θ h x⟩

theorem assoc_isNonterminal_iff {θ : (i : N) → Θ i} {h : List A} :
    (assocExt Θ E).IsNonterminal (assocHist θ h) ↔ E.IsNonterminal h := by
  rw [ExtensiveGameForm.isNonterminal_iff, ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, -, hx⟩ := assoc_append_mem.mp ha
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Sum.inr x, assoc_append_mem.mpr ⟨x, rfl, hx⟩⟩

theorem assoc_isFiniteTerminal_iff {θ : (i : N) → Θ i} {h : List A} :
    (assocExt Θ E).IsFiniteTerminal (assocHist θ h) ↔ E.IsFiniteTerminal h := by
  constructor
  · rintro ⟨hm, hno⟩
    exact ⟨assocHist_mem.mp hm, fun x hx => hno (Sum.inr x) (assoc_append_mem.mpr ⟨x, rfl, hx⟩)⟩
  · rintro ⟨hm, hno⟩
    refine ⟨assocHist_mem.mpr hm, fun a ha => ?_⟩
    obtain ⟨x, -, hx⟩ := assoc_append_mem.mp ha
    exact hno x hx

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]

/-- The joint prior `∏ᵢ pᵢ(θᵢ)` as a probability mass function on the type profiles. -/
noncomputable def priorPMF {X : Type*} {B : N → Type*} {F : SimultaneousGameForm N X B}
    (G : BEGOA F Θ) : PMF ((i : N) → Θ i) :=
  PMF.ofFintype (fun θ => ENNReal.ofReal (G.jointPrior θ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ => (G.jointPrior_pos θ).le, G.jointPrior_sum,
      ENNReal.ofReal_one])

/-- The associated game form with chance moves: chance draws the type profile `θ` at `∅` with
probability `∏ᵢ pᵢ(θᵢ)`. -/
noncomputable def assocBase (G : BEGOA E.toSimultaneous Θ) : ChanceGameForm N (AssocAct Θ A) where
  form := assocExt Θ E
  chance _ _ := (priorPMF G).map Sum.inl
  chance_mem h hc a ha := by
    have hh : h = [] := by
      rcases hc.1.1 with rfl | ⟨θ, g, -, rfl⟩
      · rfl
      · have := hc.2
        rw [assocExt_player] at this
        exact absurd this (Option.some_ne_none _)
    subst hh
    obtain ⟨θ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
    exact Or.inr ⟨θ, [], E.nil_mem, rfl⟩

variable (G : BEGOA E.toSimultaneous Θ)

omit [Fintype N] [DecidableEq N] in
include G in
/-- Every type profile exists (the type sets are nonempty). -/
theorem nonempty_profiles : Nonempty ((i : N) → Θ i) :=
  ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp (G.card_types_pos i))⟩

/-- Player `i` moves after the history `l` of the associated game iff `l = (θ, h)` with `h` a
nonterminal history of `Γ` and `P(h) = i`. -/
theorem movesAt_assoc_iff {i : N} {l : List (AssocAct Θ A)} :
    MovesAt (assocBase G) i l ↔
      ∃ θ h, l = assocHist θ h ∧ E.IsNonterminal h ∧ E.player h = i := by
  constructor
  · rintro ⟨hn, hp⟩
    rcases hn.1 with rfl | ⟨θ, h, -, rfl⟩
    · have h2 : (none : Option N) = some i := hp
      exact absurd h2.symm (Option.some_ne_none i)
    · refine ⟨θ, h, rfl, assoc_isNonterminal_iff.mp hn, ?_⟩
      have hp' : (assocExt Θ E).player (assocHist θ h) = some i := hp
      rw [assocExt_player] at hp'
      exact Option.some_injective _ hp'
  · rintro ⟨θ, h, rfl, hn, rfl⟩
    exact ⟨assoc_isNonterminal_iff.mpr hn, assocExt_player θ h⟩

/-- Chance moves exactly at `∅`. -/
theorem isChanceHistory_assoc_iff {l : List (AssocAct Θ A)} :
    (assocBase G).IsChanceHistory l ↔ l = [] := by
  constructor
  · rintro ⟨hn, hp⟩
    rcases hn.1 with rfl | ⟨θ, h, -, rfl⟩
    · rfl
    · have hp' : (assocExt Θ E).player (assocHist θ h) = none := hp
      rw [assocExt_player] at hp'
      exact absurd hp' (Option.some_ne_none _)
  · rintro rfl
    obtain ⟨θ⟩ := nonempty_profiles G
    exact ⟨⟨Or.inl rfl, Sum.inl θ, Or.inr ⟨θ, [], E.nil_mem, rfl⟩⟩, rfl⟩

/-- **Claim** (O&R, §12.3, p. 232). The *extensive game associated with* the Bayesian
extensive game with observable actions `G`: histories `{∅} ∪ (Θ × H)`, chance draws `θ` at `∅`
with probability `∏ᵢ pᵢ(θᵢ)`, and the information set of `(θ, h)` for the player `i = P(h)` is
`I(θᵢ, h) = {((θᵢ, θ'₋ᵢ), h) : θ'₋ᵢ ∈ Θ₋ᵢ}`. -/
noncomputable def assocForm : ImperfectGameForm N (AssocAct Θ A) where
  base := assocBase G
  info l := {l' | ∃ θ θ' h, l = assocHist θ h ∧ l' = assocHist θ' h ∧
    θ' (E.player h) = θ (E.player h)}
  mem_info i l hm := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    exact ⟨θ, θ, h, rfl, rfl, rfl⟩
  info_movesAt i l hm l' hl' := by
    obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, -⟩ := hl'
    obtain ⟨-, rfl⟩ := assocHist_inj.mp e
    exact (movesAt_assoc_iff G).mpr ⟨θb, h, rfl, hn, hp⟩
  info_eq i l hm l' hl' := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, hb⟩ := hl'
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    ext l''
    constructor
    · rintro ⟨θc, θd, g', e', rfl, hd⟩
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e'
      exact ⟨θ, θd, h, rfl, rfl, hd.trans hb⟩
    · rintro ⟨θc, θd, g', e', rfl, hd⟩
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e'
      exact ⟨θb, θd, h, rfl, rfl, hd.trans hb.symm⟩
  info_actions i l hm l' hl' a := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, -⟩ := hl'
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    exact assoc_append_mem.trans assoc_append_mem.symm

theorem assocForm_base : (assocForm G).base = assocBase G := rfl

theorem mem_info_assoc {θ θ' : (i : N) → Θ i} {h : List A} :
    assocHist θ' h ∈ (assocForm G).info (assocHist θ h) ↔ θ' (E.player h) = θ (E.player h) := by
  constructor
  · rintro ⟨θa, θb, g, e, e', hb⟩
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    obtain ⟨rfl, -⟩ := assocHist_inj.mp e'
    exact hb
  · intro hb
    exact ⟨θ, θ', h, rfl, rfl, hb⟩

/-- The information set `I(θᵢ, h)`: the histories `(θ', h)` with `θ'ᵢ = θᵢ`, `i = P(h)`. -/
theorem info_assocHist (θ : (i : N) → Θ i) (h : List A) :
    (assocForm G).info (assocHist θ h) =
      (fun θ' => assocHist θ' h) '' {θ' | θ' (E.player h) = θ (E.player h)} := by
  ext l
  constructor
  · rintro ⟨θa, θb, g, e, rfl, hb⟩
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    exact ⟨θb, hb, rfl⟩
  · rintro ⟨θ', hb, rfl⟩
    exact (mem_info_assoc G).mpr hb

open Classical in
/-- `|I(θᵢ, h)| = |Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|`. -/
theorem ncard_info_assoc (θ : (i : N) → Θ i) (h : List A) :
    ((assocForm G).info (assocHist θ h)).ncard =
      ∏ j ∈ Finset.univ.erase (E.player h), Fintype.card (Θ j) := by
  rw [info_assocHist, Set.ncard_image_of_injective _ fun θ₁ θ₂ e => (assocHist_inj.mp e).1]
  have hs : {θ' : (j : N) → Θ j | θ' (E.player h) = θ (E.player h)} =
      ↑(Finset.univ.filter fun θ' : (j : N) → Θ j => θ' (E.player h) = θ (E.player h)) := by
    ext
    simp
  rw [hs, Set.ncard_coe_finset]
  have key : ((Finset.univ.filter fun θ' : (j : N) → Θ j =>
      θ' (E.player h) = θ (E.player h)).card : ℝ) =
      ∏ j ∈ Finset.univ.erase (E.player h), (Fintype.card (Θ j) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have := sum_ite_prod_erase (fun j (_ : Θ j) => (1 : ℝ)) (E.player h) (θ (E.player h))
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun θ' _ => by split_ifs <;> simp
  exact_mod_cast key

/-- The chance move at `∅` draws `θ` with probability `∏ᵢ pᵢ(θᵢ)`. -/
theorem assocBase_chance (hc : (assocBase G).IsChanceHistory []) (θ : (i : N) → Θ i) :
    (assocBase G).chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) := by
  change ((priorPMF G).map Sum.inl) (Sum.inl θ) = _
  rw [PMF.map_apply, tsum_eq_single θ]
  · simp [priorPMF]
  · intro θ' hne
    simp [Ne.symm hne]

/-- **Claim** (O&R, §12.3, p. 232). The associated extensive game: its histories are
`{∅} ∪ (Θ × H)`; chance draws the type profile `θ` at `∅` with probability `∏ᵢ pᵢ(θᵢ)`; player
`i` moves after `(θ, h)` iff `P(h) = i`; the information set containing `(θ, h)` is
`I(θᵢ, h) = {((θᵢ, θ'₋ᵢ), h)}`, which has `|Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|` members. -/
theorem claim_12_3_b :
    (∀ l, l ∈ (assocForm G).base.form.H ↔ l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h) ∧
    (∀ hc θ, (assocForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ)) ∧
    (∀ i l, MovesAt (assocForm G).base i l ↔
      ∃ θ h, l = assocHist θ h ∧ E.IsNonterminal h ∧ E.player h = i) ∧
    (∀ θ h, (assocForm G).info (assocHist θ h) =
      (fun θ' => assocHist θ' h) '' {θ' | θ' (E.player h) = θ (E.player h)}) ∧
    ∀ θ h, ((assocForm G).info (assocHist θ h)).ncard =
      ∏ j ∈ Finset.univ.erase (E.player h), Fintype.card (Θ j) :=
  ⟨fun _ => Iff.rfl, assocBase_chance G, fun _ _ => movesAt_assoc_iff G, info_assocHist G,
    ncard_info_assoc G⟩

/-- The associated game is finite when `Γ` is. -/
theorem assoc_finite (hfin : E.H.Finite) : (assocForm G).base.form.H.Finite := by
  refine ((Set.finite_singleton []).union
    ((Set.finite_univ.prod hfin).image fun p : ((i : N) → Θ i) × List A =>
      assocHist p.1 p.2)).subset ?_
  rintro l (rfl | ⟨θ, h, hh, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨(θ, h), ⟨Set.mem_univ _, hh⟩, rfl⟩

/-- Chance moves of the associated game have full support (`pᵢ(θᵢ) > 0`; a hypothesis of
consistency in project 11). -/
theorem assoc_chanceFullSupport : ChanceFullSupport (assocForm G) := by
  intro h hc a ha
  have hh : h = [] := (isChanceHistory_assoc_iff G).mp hc
  subst hh
  rcases ha with ha | ⟨θ, g, -, e⟩
  · simp at ha
  · have e' : [a] = assocHist θ g := e
    rcases g with _ | ⟨x, g⟩
    · simp only [assocHist, List.map_nil, List.cons.injEq, and_true] at e'
      subst e'
      change (assocBase G).chance [] hc (Sum.inl θ) ≠ 0
      rw [assocBase_chance G hc θ]
      exact (ENNReal.ofReal_pos.mpr (G.jointPrior_pos θ)).ne'
    · simp [assocHist] at e'

/-- The record of a player's past moves along `(θ, h)` depends on `θ` only through the
player's own type. -/
theorem past_assocHist {i : N} {θ θ' : (j : N) → Θ j} (hθ : θ i = θ' i) (h : List A) :
    (assocForm G).past i (assocHist θ h) = (assocForm G).past i (assocHist θ' h) := by
  induction h using List.reverseRecOn with
  | nil =>
    have hn : ¬ MovesAt (assocForm G).base i [] := fun hm => by
      have h2 : (none : Option N) = some i := hm.2
      exact absurd h2.symm (Option.some_ne_none i)
    rw [assocHist_nil, assocHist_nil, (assocForm G).past_append_singleton_of_not hn,
      (assocForm G).past_append_singleton_of_not hn]
  | append_singleton h x ih =>
    rw [← assocHist_append, ← assocHist_append]
    by_cases hm : MovesAt (assocForm G).base i (assocHist θ h)
    · obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
      have eg : h = g := (assocHist_inj.mp e).2
      subst eg
      have hm' : MovesAt (assocForm G).base i (assocHist θ' h) :=
        (movesAt_assoc_iff G).mpr ⟨θ', h, rfl, hn, hp⟩
      rw [(assocForm G).past_append_singleton_of_movesAt hm,
        (assocForm G).past_append_singleton_of_movesAt hm', ih]
      have hmem : assocHist θ' h ∈ (assocForm G).info (assocHist θ h) :=
        (mem_info_assoc G).mpr (by rw [hp]; exact hθ.symm)
      rw [(assocForm G).info_eq i _ hm _ hmem]
    · have hm' : ¬ MovesAt (assocForm G).base i (assocHist θ' h) := fun hm' => by
        obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm'
        have eg : h = g := (assocHist_inj.mp e).2
        subst eg
        exact hm ((movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, hp⟩)
      rw [(assocForm G).past_append_singleton_of_not hm,
        (assocForm G).past_append_singleton_of_not hm', ih]

/-- The associated game has perfect recall (Definition 203.3): the histories `(θ, h)` and
`(θ', h)` of `I(θᵢ, h)` give player `i` the same experience. Not stated by O&R; needed for
project 11's results. -/
theorem assoc_hasPerfectRecall : (assocForm G).HasPerfectRecall := by
  intro i l l' hm hl'
  rw [(assocForm G).experience_eq_iff_past hm hl']
  obtain ⟨θ, h, rfl, -, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨θa, θb, g, e, rfl, hb⟩ := hl'
  obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
  rw [hp] at hb
  exact past_assocHist G hb.symm h

/-! ### Claim 12.3.c: candidates and assessments -/

/-- A representative `(θ, h)` of an information set of the associated game. -/
noncomputable def infoRep {i : N} (S : (assocForm G).InfoSet i) : ((j : N) → Θ j) × List A :=
  (((movesAt_assoc_iff G).mp S.2.choose_spec.1).choose,
    ((movesAt_assoc_iff G).mp S.2.choose_spec.1).choose_spec.choose)

/-- The representative of `I(θᵢ, h)` has history `h` and `i`'s type `θᵢ`. -/
theorem infoRep_infoOf {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    (infoRep G ((assocForm G).infoOf hm)).2 = h ∧
      (infoRep G ((assocForm G).infoOf hm)).1 i = θ i := by
  have hp : E.player h = i := by
    obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
    rw [(assocHist_inj.mp e).2]
    exact hp
  have hspec := ((assocForm G).infoOf hm).2.choose_spec
  have hrep := ((movesAt_assoc_iff G).mp hspec.1).choose_spec.choose_spec
  have hmem := (assocForm G).mem_info i _ hspec.1
  rw [hspec.2, hrep.1] at hmem
  change _ ∈ (assocForm G).info (assocHist θ h) at hmem
  rw [info_assocHist] at hmem
  obtain ⟨θ', hθ', e'⟩ := hmem
  obtain ⟨e1, e2⟩ := assocHist_inj.mp e'
  have h3 : θ' i = θ i := by
    have h4 : θ' (E.player h) = θ (E.player h) := hθ'
    rw [← hp]
    exact h4
  refine ⟨e2.symm, ?_⟩
  have h5 : (infoRep G ((assocForm G).infoOf hm)).1 =
      ((movesAt_assoc_iff G).mp hspec.1).choose := rfl
  rw [h5, ← e1]
  exact h3

/-- The behavioral strategy of player `i` in the associated game given by the type-indexed
strategies `σᵢ`: `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` (O&R, p. 232). -/
noncomputable def assocBehav (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    (assocForm G).InfoSet i → AssocAct Θ A → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (fun b => σ i ((infoRep G S).1 i) (infoRep G S).2 b) a

/-- `βᵢ(θ, h)(x) = σᵢ(θᵢ)(h)(x)`. -/
theorem behavAt_assocBehav (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {θ : (j : N) → Θ j} {h : List A} (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (x : A) : (assocForm G).behavAt (assocBehav G σ i) hm (Sum.inr x) = σ i (θ i) h x := by
  obtain ⟨h1, h2⟩ := infoRep_infoOf G hm
  simp only [ImperfectGameForm.behavAt, assocBehav, Sum.elim_inr, h1, h2]

theorem behavAt_assocBehav_inl (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {l : List (AssocAct Θ A)} (hm : MovesAt (assocForm G).base i l) (θ' : (j : N) → Θ j) :
    (assocForm G).behavAt (assocBehav G σ i) hm (Sum.inl θ') = 0 :=
  rfl

/-- `A(I(θᵢ, h))` consists of the moves `x ∈ A(h)` of `Γ`. -/
theorem mem_actionsAt_assoc {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) {a : AssocAct Θ A} :
    a ∈ (assocForm G).actionsAt ((assocForm G).info (assocHist θ h)) ↔
      ∃ x, a = Sum.inr x ∧ h ++ [x] ∈ E.H := by
  rw [(assocForm G).actionsAt_info hm]
  exact assoc_append_mem

/-- Every information set of `i` is `I(θᵢ, h)` for a nonterminal `h` with `P(h) = i`. -/
theorem exists_infoSet_assoc {i : N} (S : (assocForm G).InfoSet i) :
    ∃ θ h, ∃ hm : MovesAt (assocForm G).base i (assocHist θ h),
      S = (assocForm G).infoOf hm ∧ E.IsNonterminal h ∧ E.player h = i := by
  obtain ⟨l, hl, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hl
  exact ⟨θ, h, hl, rfl, hn, hp⟩

/-- **Claim** (O&R, §12.3, p. 232), strategies. `assocBehav G σ i` is a behavioral strategy of
the associated game iff every `σᵢ(θᵢ)` is a behavioral strategy of `i` in `Γ`. -/
theorem isBehavioral_assocBehav [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    (assocForm G).IsBehavioral i (assocBehav G σ i) ↔
      ∀ t, IsBehavStrategy E.toSimultaneous i (σ i t) := by
  constructor
  · intro hβ t h hn hi
    have hi' : i = E.player h := hi
    obtain ⟨θ0⟩ := nonempty_profiles G
    have hm : MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) :=
      (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hi'.symm⟩
    obtain ⟨h0, h1, h2⟩ := hβ ((assocForm G).infoOf hm)
    have hv : ∀ x, assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inr x) = σ i t h x := by
      intro x
      have := behavAt_assocBehav G σ hm x
      rw [update_self] at this
      exact this
    have h3 : ∀ θ', assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inl θ') = 0 := fun _ => rfl
    refine ⟨fun x => by rw [← hv x]; exact h0 _, fun x hx => ?_, ?_⟩
    · rw [← hv x]
      refine h1 _ fun hmem => hx ?_
      obtain ⟨y, e, hy⟩ := (mem_actionsAt_assoc G hm).mp hmem
      obtain rfl := Sum.inr_injective e
      exact ⟨x, hy, rfl⟩
    · rw [Fintype.sum_sum_type] at h2
      simpa only [h3, hv, Finset.sum_const_zero, zero_add] using h2
  · intro hσ S
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨h0, h1, h2⟩ := hσ (θ i) h hn hp.symm
    have hv : ∀ x, assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inr x) = σ i (θ i) h x :=
      fun x => behavAt_assocBehav G σ hm x
    have h3 : ∀ θ', assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inl θ') = 0 := fun _ => rfl
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with θ' | x
      · exact le_rfl
      · rw [hv]
        exact h0 x
    · rcases a with θ' | x
      · rfl
      · rw [hv]
        refine h1 x fun hx => ha ?_
        obtain ⟨y, hy, e⟩ := hx
        subst e
        exact (mem_actionsAt_assoc G hm).mpr ⟨y, rfl, hy⟩
    · rw [Fintype.sum_sum_type]
      simpa only [h3, hv, Finset.sum_const_zero, zero_add] using h2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), strategies. Every behavioral strategy of `i` in the
associated game is `assocBehav G σ i` for some type-indexed strategies `σᵢ`. -/
theorem exists_assocBehav [Fintype A] {i : N} (β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (hβ : (assocForm G).IsBehavioral i β) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, assocBehav G σ i = β := by
  obtain ⟨θ0⟩ := nonempty_profiles G
  have hmk : ∀ (t : Θ i) (h : List A), E.IsNonterminal h ∧ E.player h = i →
      MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) := fun t h hh =>
    (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hh.1, hh.2⟩
  let σi : Θ i → List A → A → ℝ := fun t h x =>
    if hh : E.IsNonterminal h ∧ E.player h = i then β ((assocForm G).infoOf (hmk t h hh))
      (Sum.inr x) else 0
  refine ⟨update (fun _ _ _ _ => 0) i σi, ?_⟩
  funext S a
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  rcases a with θ' | x
  · refine ((hβ ((assocForm G).infoOf hm)).2.1 _ fun hmem => ?_).symm
    obtain ⟨y, e, -⟩ := (mem_actionsAt_assoc G hm).mp hmem
    exact Sum.inl_ne_inr e
  · have e1 := behavAt_assocBehav G (update (fun _ _ _ _ => 0) i σi) hm x
    rw [update_self] at e1
    unfold ImperfectGameForm.behavAt at e1
    rw [e1]
    have hc : E.IsNonterminal h ∧ E.player h = i := ⟨hn, hp⟩
    simp only [σi, hc, and_self, ↓reduceDIte]
    congr 1
    apply Subtype.ext
    change (assocForm G).info _ = (assocForm G).info _
    refine (assocForm G).info_eq i _ hm _ ((mem_info_assoc G).mpr ?_)
    rw [hp, update_self]

/-- **Claim** (O&R, §12.3, p. 232), strategies. Two type-indexed profiles give player `i` the
same behavioral strategy of the associated game iff they agree at the nonterminal histories
of `Γ` after which `i` moves. -/
theorem assocBehav_eq_iff (σ σ' : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    assocBehav G σ i = assocBehav G σ' i ↔
      ∀ t h, E.IsNonterminal h → E.player h = i → σ i t h = σ' i t h := by
  constructor
  · intro e t h hn hp
    obtain ⟨θ0⟩ := nonempty_profiles G
    have hm : MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) :=
      (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hp⟩
    funext x
    have h1 := behavAt_assocBehav G σ hm x
    have h2 := behavAt_assocBehav G σ' hm x
    rw [update_self] at h1 h2
    rw [← h1, ← h2]
    unfold ImperfectGameForm.behavAt
    rw [e]
  · intro e
    funext S a
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    rcases a with θ' | x
    · rfl
    · have h1 := behavAt_assocBehav G σ hm x
      have h2 := behavAt_assocBehav G σ' hm x
      unfold ImperfectGameForm.behavAt at h1 h2
      rw [h1, h2, e (θ i) h hn hp]

/-- The belief system of the associated game given by the common beliefs `µ`:
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (O&R, p. 232). -/
noncomputable def prodBelief (μ : (j : N) → List A → Θ j → ℝ) :
    (i : N) → (assocForm G).InfoSet i → List (AssocAct Θ A) → ℝ :=
  fun i _ l => match l with
    | Sum.inl θ :: t => ∏ j ∈ Finset.univ.erase i, μ j (t.filterMap Sum.getRight?) (θ j)
    | _ => 0

theorem prodBelief_assocHist (μ : (j : N) → List A → Θ j → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List A) :
    prodBelief G μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ j h (θ j) := by
  simp only [prodBelief, assocHist, filterMap_getRight_map]

open Classical in
/-- The histories of `I(θᵢ, h)`, as a finite set. -/
theorem infoFinset_assoc [DecidableEq (List (AssocAct Θ A))] (hfin : E.H.Finite) {i : N}
    {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    infoFinset (assocForm G) (assoc_finite G hfin) ((assocForm G).info (assocHist θ h)) =
      (Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i).image
        fun θ' => assocHist θ' h := by
  obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
  ext l
  refine (mem_infoFinset (hfin := assoc_finite G hfin) ((assocForm G).infoOf hm)).trans ?_
  change l ∈ (assocForm G).info (assocHist θ h) ↔ _
  rw [info_assocHist, hp, Finset.mem_image]
  simp

/-- **Claim** (O&R, §12.3, p. 232), beliefs. The common beliefs `µⱼ(h)` (probability measures
at the nonterminal histories) give the belief system `∏_{j ≠ i} µⱼ(h)(θⱼ)` of the associated
game (Definition 222.1). -/
theorem isBeliefs_prodBelief (hfin : E.H.Finite) (μ : (j : N) → List A → Θ j → ℝ)
    (hμ : ∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) :
    IsBeliefs (assocForm G) (assoc_finite G hfin) (prodBelief G μ) := by
  classical
  intro i S
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  refine ⟨fun l hl => ?_, ?_⟩
  · change l ∈ (assocForm G).info (assocHist θ h) at hl
    rw [info_assocHist] at hl
    obtain ⟨θ', -, rfl⟩ := hl
    rw [prodBelief_assocHist]
    exact Finset.prod_nonneg fun j _ => (hμ j h hn).1 _
  · change ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), prodBelief G μ i _ l = 1
    rw [infoFinset_assoc G hfin hm,
      Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1]
    simp only [prodBelief_assocHist]
    rw [Finset.sum_filter, sum_ite_prod_erase (fun j => μ j h) i (θ i)]
    exact Finset.prod_eq_one fun j _ => (hμ j h hn).2

/-- **Claim** (O&R, §12.3, p. 232). A candidate `((σᵢ), (µᵢ))` for an equilibrium "is closely
related to an assessment" of the associated game: `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` (`assocBehav`) is a
behavioral strategy iff every `σᵢ(θᵢ)` is one; every behavioral strategy of the associated game
arises so; two candidates give the same `βᵢ` iff they agree where `i` moves; and the common
beliefs give the belief system `µ(I(θᵢ, h))((θ, h)) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (`prodBelief`). -/
theorem claim_12_3_c [Fintype A] (hfin : E.H.Finite) :
    (∀ (σ : (j : N) → Θ j → List A → A → ℝ) i, (assocForm G).IsBehavioral i (assocBehav G σ i) ↔
      ∀ t, IsBehavStrategy E.toSimultaneous i (σ i t)) ∧
    (∀ i (β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ), (assocForm G).IsBehavioral i β →
      ∃ σ : (j : N) → Θ j → List A → A → ℝ, assocBehav G σ i = β) ∧
    (∀ (σ σ' : (j : N) → Θ j → List A → A → ℝ) i, assocBehav G σ i = assocBehav G σ' i ↔
      ∀ t h, E.IsNonterminal h → E.player h = i → σ i t h = σ' i t h) ∧
    (∀ μ : (j : N) → List A → Θ j → ℝ,
      (∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) →
        IsBeliefs (assocForm G) (assoc_finite G hfin) (prodBelief G μ)) ∧
    ∀ (μ : (j : N) → List A → Θ j → ℝ) i (S : (assocForm G).InfoSet i) θ h,
      prodBelief G μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ j h (θ j) :=
  ⟨isBehavioral_assocBehav G, fun _ β hβ => exists_assocBehav G β hβ, assocBehav_eq_iff G,
    isBeliefs_prodBelief G hfin, fun μ _ S θ h => prodBelief_assocHist G μ S θ h⟩

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect Bayesian equilibrium versus MWG's weak PBE and Tirole's PBE

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, Definition 232.1 (pp. 232-233),
compared with MWG's weak perfect Bayesian equilibrium (Definition 9.C.3, `IsWeakPBE`, project
MWG 9) and Tirole's perfect Bayesian equilibrium ((11.1)-(11.2), `IsTPBE`, Tirole 11), both
stated on MWG extensive forms.

* **Expected payoffs in the associated game.** `condExpPayoff_assoc`: at the information set
  `I(θᵢ, h)` of the associated game (claim 12.3.b), with the beliefs
  `∏_{j ≠ i} µⱼ(h)(θⱼ)` (claim 12.3.c), project 11's conditional expected payoff of the profile
  `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` is type `θᵢ`'s payoff `typePayoff` of Definition 232.1.
  `behavOutcome_assoc`: the probability of `(θ, h)` is `∏ᵢ pᵢ(θᵢ) × P(h | σ(θ))`, which factors
  into the players' likelihoods (`stepsProb_eq_prod_likelihood`).
* **O&R's PBE is a weak PBE** (`isWeakPBE_of_isPBE`) and a Tirole PBE (`isTPBE_of_isPBE`) of
  the associated game (through project 10's MWG tree `toMWG`), for every finite Bayesian
  extensive game with observable actions with one mover per history. Under the weaker
  conditions (`isWeakPBE_of_conditions`) the beliefs need only be Bayes posteriors at the
  histories reached with positive probability.
* **The converse fails** (`isWeakPBE_not_isPBE`, `isTPBE_not_isPBE`): in a game in which
  player 2 moves twice and player 1 (two types) never moves, the profile in which player 2 ends
  the game and would answer `U` after his own deviation is a weak PBE and a Tirole PBE (with the
  belief that player 1 is of the first type after the deviation) but is the strategy profile of
  no PBE of O&R: action-determined beliefs keep the prior after player 2's own move, under
  which `D` is strictly better.

## Departures

* As for the associated game (`ORPerfectBayesian.Associated`), the comparison is made for game
  forms with one mover per history; for simultaneous moves it is OPEN with the associated game.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*}

/-- The probability of the moves `y ++ [x]` after `h`. -/
theorem stepsProb_append {X : Type*} {B : N → Type*} [Fintype N]
    (F : SimultaneousGameForm N X B) (s : (j : N) → List X → B j → ℝ) (x : X) :
    ∀ (y h : List X), stepsProb F s h (y ++ [x]) = stepsProb F s h y * moveProb F s (h ++ y) x
  | [], h => by simp [stepsProb_nil, stepsProb_cons]
  | z :: y, h => by
    rw [List.cons_append, stepsProb_cons, stepsProb_cons, stepsProb_append F s x y (h ++ [z])]
    simp only [List.append_assoc, List.singleton_append, mul_assoc]

theorem assocHist_prefix_iff {θ θ' : (i : N) → Θ i} {h z : List A} :
    assocHist θ h <+: assocHist θ' z ↔ θ = θ' ∧ h <+: z := by
  simp only [assocHist, List.cons_prefix_cons, Sum.inl.injEq,
    List.prefix_map_iff_of_injective Sum.inr_injective]

/-- `devProfile` ignores `σᵢ`. -/
theorem devProfile_update_self [DecidableEq N] (σ : (j : N) → Θ j → List A → A → ℝ)
    (θ : (j : N) → Θ j)
    (i : N) (x : Θ i → List A → A → ℝ) (s : List A → A → ℝ) :
    devProfile (update σ i x) θ i s = devProfile σ θ i s := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [devProfile_self]
  · rw [devProfile_of_ne (update σ i x) θ s hj, devProfile_of_ne σ θ s hj, update_of_ne hj]

/-- With one mover per history, the probability of `h` under `(σⱼ(θⱼ))ⱼ` is the product of the
players' likelihoods `Lⱼ(θⱼ, h)`. -/
theorem stepsProb_eq_prod_likelihood [Fintype N] {E : ExtensiveGameForm N A}
    (σ : (j : N) → Θ j → List A → A → ℝ)
    (θ : (j : N) → Θ j) (h : List A) :
    stepsProb E.toSimultaneous (fun j => σ j (θ j)) [] h =
      ∏ j, typeLikelihood E.toSimultaneous σ j (θ j) h := by
  induction h using List.reverseRecOn with
  | nil => simp [stepsProb_nil, typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    rw [stepsProb_append, List.nil_append, ih, moveProb_toSimultaneous]
    simp only [typeLikelihood_append, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (E.player h)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

variable {E : ExtensiveGameForm N A} [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]

variable (G : BEGOA E.toSimultaneous Θ)

theorem assoc_h0 : (assocForm G).base.form.IsNonterminal [] :=
  ((isChanceHistory_assoc_iff G).mpr rfl).1

/-- The payoffs of the associated game: `uᵢ(θ, z)` at the terminal history `(θ, z)`. -/
noncomputable def assocPayoff : N → (assocForm G).base.form.Terminal → ℝ := fun j zz =>
  Sum.elim (fun l => match l with
    | Sum.inl θ :: t => G.payoff j θ (t.filterMap Sum.getRight?)
    | _ => 0) (fun _ => 0) zz.1

theorem liftPayoff_assoc (j : N) {θ : (i : N) → Θ i} {z : List A} (hz : E.IsFiniteTerminal z) :
    (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z) = G.payoff j θ z := by
  have hz' : (assocForm G).base.form.IsFiniteTerminal (assocHist θ z) :=
    assoc_isFiniteTerminal_iff.mpr hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte]
  simp only [assocPayoff, Sum.elim_inl, assocHist, filterMap_getRight_map]

/-- The profile of behavioral strategies of the associated game given by `σ`. -/
noncomputable abbrev assocProfile (σ : (j : N) → Θ j → List A → A → ℝ) :
    (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ :=
  fun j => assocBehav G σ j

theorem assocForm_chance (hc : (assocForm G).base.IsChanceHistory []) (θ : (i : N) → Θ i) :
    (assocForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) :=
  assocBase_chance G hc θ

/-- The weight `pⱼ(t) Lⱼ(t, h)` of type `t` of player `j` after `h`. -/
noncomputable def typeWeight (σ : (j : N) → Θ j → List A → A → ℝ) (j : N) (h : List A)
    (t : Θ j) : ℝ :=
  G.prior j t * typeLikelihood E.toSimultaneous σ j t h

omit [Fintype N] [DecidableEq N] in
theorem typeWeight_nonneg [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (j : N) {h : List A}
    (hh : h ∈ E.H) (t : Θ j) : 0 ≤ typeWeight G σ j h t :=
  mul_nonneg (G.prior_pos j t).le (typeLikelihood_nonneg _ σ j (hσ j) t h hh)

/-- `typePayoff` ignores `σᵢ`. -/
theorem typePayoff_update_self (hfin : E.H.Finite) (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) (i : N) (x : Θ i → List A → A → ℝ)
    (s : List A → A → ℝ) (t : Θ i) (h : List A) :
    typePayoff G hfin (update σ i x) μ i s t h = typePayoff G hfin σ μ i s t h := by
  unfold typePayoff
  simp only [devProfile_update_self]

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

omit [Fintype A] in
/-- The terminal histories of the associated game are the `(θ, z)`, `z ∈ Z`. -/
theorem assoc_termSet :
    (assocForm G).termSet (assoc_finite G hfin) =
      (Finset.univ ×ˢ termSet E.toSimultaneous hfin).image fun p => assocHist p.1 p.2 := by
  ext zz
  rw [(assocForm G).mem_termSet (assoc_finite G hfin), Finset.mem_image]
  constructor
  · intro hz
    rcases hz.1 with rfl | ⟨θ, z, -, rfl⟩
    · obtain ⟨a, ha⟩ := (assoc_h0 G).2
      exact absurd ha (hz.2 a)
    · exact ⟨(θ, z), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (mem_termSet _ hfin).mpr ((assoc_isFiniteTerminal_iff (E := E)).mp hz)⟩, rfl⟩
  · rintro ⟨⟨θ, z⟩, hp, rfl⟩
    exact (assoc_isFiniteTerminal_iff (E := E)).mpr
      ((mem_termSet _ hfin).mp (Finset.mem_product.mp hp).2)

/-- The probability of the moves from `(θ, h)` to `(θ, (h, y))` in the associated game is the
probability of `y` after `h` under `(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_assoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i) (h : List A) :
    ∀ y, h ++ y ∈ E.H →
      pathProb (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h) (assocHist θ (h ++ y)) =
        stepsProb E.toSimultaneous (fun j => σ j (θ j)) h y := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, pathProb_self, stepsProb_nil]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : h ++ y ∈ E.H := E.mem_of_append_mem _ [x] hy
    have hn : E.IsNonterminal (h ++ y) := E.isNonterminal_iff.mpr ⟨x, hy⟩
    have hm : MovesAt (assocForm G).base (E.player (h ++ y)) (assocHist θ (h ++ y)) :=
      (movesAt_assoc_iff G).mpr ⟨θ, _, rfl, hn, rfl⟩
    have hpre : assocHist θ h <+: assocHist θ (h ++ y) :=
      assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩
    rw [← List.append_assoc, ← assocHist_append, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      ih hy', behavAt_assocBehav, stepsProb_append, moveProb_toSimultaneous]

/-- **Expected payoffs in the associated game.** At `I(θᵢ, h)`, with the beliefs
`∏_{j ≠ i} µⱼ(h)(θⱼ)`, player `i`'s conditional expected payoff (project 11's
`condExpPayoff`, O&R p. 223) from the profile `βⱼ(I(θⱼ, h')) = σⱼ(θⱼ)(h')` is type `θᵢ`'s
expected payoff `typePayoff` from `O(σ₋ᵢ, σᵢ(θᵢ), µ₋ᵢ | h)` (Definition 232.1). -/
theorem condExpPayoff_assoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (prodBelief G μ) ((assocForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ i (θ i)) (θ i) h := by
  have hNA := (assoc_hasPerfectRecall G).noAbsentMindedness
  have hp : E.player h = i := by
    obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
    rw [(assocHist_inj.mp e).2]
    exact hp
  have hmemS : ∀ θ', assocHist θ' h ∈ ((assocForm G).infoOf hm).1 ↔ θ' i = θ i := by
    intro θ'
    change _ ∈ (assocForm G).info (assocHist θ h) ↔ _
    rw [mem_info_assoc, hp]
  unfold condExpPayoff typePayoff
  rw [assoc_termSet G hfin, Finset.sum_image fun p _ q _ e => by
    obtain ⟨e1, e2⟩ := assocHist_inj.mp e
    exact Prod.ext e1 e2, Finset.sum_product]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  unfold expectFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := (mem_termSet _ hfin).mp hz
  rw [liftPayoff_assoc G i hzT]
  by_cases hc : θ' i = θ i ∧ h <+: z
  · obtain ⟨hθ, y, rfl⟩ := hc
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ ((hmemS θ').mpr hθ)
      (assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩), prodBelief_assocHist,
      pathProb_assoc G hfin σ θ' h y hzT.1, outcomeAt_append]
    have hdev : devProfile σ θ' i (σ i (θ i)) = fun j => σ j (θ' j) := by
      rw [← hθ]
      exact devProfile_eq σ θ' i
    simp only [othersWeight, hθ, ↓reduceIte, hdev]
    ring
  · rw [condOutcome_of_no_prefix]
    · by_cases hθ : θ' i = θ i
      · have hz' : ¬ h <+: z := fun hz' => hc ⟨hθ, hz'⟩
        rw [outcomeAt_of_not_prefix _ _ hz']
        simp
      · simp [othersWeight, hθ]
    · intro l hl hpre
      change l ∈ (assocForm G).info (assocHist θ h) at hl
      rw [info_assocHist, hp] at hl
      obtain ⟨θ'', hθ'', rfl⟩ := hl
      obtain ⟨rfl, hpz⟩ := assocHist_prefix_iff.mp hpre
      exact hc ⟨hθ'', hpz⟩

/-- **Probability of a history of the associated game**: `O(β)((θ, h)) = ∏ᵢ pᵢ(θᵢ) ×
P(h | (σⱼ(θⱼ))ⱼ)`. -/
theorem behavOutcome_assoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i) :
    ∀ h, h ∈ E.H →
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h) =
        G.jointPrior θ * stepsProb E.toSimultaneous (fun j => σ j (θ j)) [] h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (assocForm G).base.IsChanceHistory [] := (isChanceHistory_assoc_iff G).mpr rfl
    rw [assocHist_nil, (assocForm G).behavOutcome_append_chance _ _ _ _ hc,
      ImperfectGameForm.behavOutcome_nil, assocForm_chance G hc θ,
      ENNReal.toReal_ofReal (G.jointPrior_pos θ).le, stepsProb_nil]
    ring
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    have hm : MovesAt (assocForm G).base (E.player h) (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, rfl⟩
    rw [← assocHist_append, (assocForm G).behavOutcome_append_movesAt _ _ _ _ hm, ih hh,
      behavAt_assocBehav, stepsProb_append, List.nil_append, moveProb_toSimultaneous]
    ring

/-- **Bayes' rule in the associated game.** If the beliefs are the Bayes posteriors
`pⱼ(t) Lⱼ(t, h) / ∑ pⱼ Lⱼ` at every history reached with positive probability, then at every
information set `I(θᵢ, h)` reached with positive probability the beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)`
are the Bayes beliefs `O(β)((θ', h)) / ∑_{(θ'', h) ∈ I(θᵢ, h)} O(β)((θ'', h))`. -/
theorem prodBelief_eq_bayes (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (μ : (j : N) → List A → Θ j → ℝ)
    (hB : ∀ h ∈ E.H, (∀ j, 0 < ∑ t, typeWeight G σ j h t) →
      ∀ j t, μ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t')
    {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (hpos : 0 < ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l)
    {θ' : (j : N) → Θ j} (hθ' : θ' i = θ i) :
    prodBelief G μ i ((assocForm G).infoOf hm) (assocHist θ' h) =
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ' h) /
        ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
          ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome
            (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l := by
  obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨e1, e2⟩ := assocHist_inj.mp e
  subst e1 e2
  have hh : h ∈ E.H := hn.1
  set w := fun j t => typeWeight G σ j h t with hw
  have hJ : ∀ θ'' : (j : N) → Θ j, (assocForm G).behavOutcome (assoc_finite G hfin)
      (assoc_h0 G) (assocPayoff G) (assocProfile G σ) (assocHist θ'' h) =
      ∏ j, w j (θ'' j) := by
    intro θ''
    rw [behavOutcome_assoc G hfin σ θ'' h hh, stepsProb_eq_prod_likelihood, BEGOA.jointPrior,
      ← Finset.prod_mul_distrib]
    rfl
  have hsplit : ∀ θ'' : (j : N) → Θ j, θ'' i = θ i →
      ∏ j, w j (θ'' j) = w i (θ i) * ∏ j ∈ Finset.univ.erase i, w j (θ'' j) := by
    intro θ'' h''
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h'']
  have hsum : ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l =
      w i (θ i) * ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rw [infoFinset_assoc G hfin hm, Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1,
      Finset.sum_filter]
    simp only [hJ]
    rw [← sum_ite_prod_erase w i (θ i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ'' _ => ?_
    by_cases h'' : θ'' i = θ i
    · simp only [h'', ↓reduceIte]
      exact hsplit θ'' h''
    · simp [h'']
  rw [hsum] at hpos ⊢
  have hw0 : ∀ j t, 0 ≤ w j t := fun j t => typeWeight_nonneg G σ hσ j hh t
  have hWnn : ∀ j, 0 ≤ ∑ t, w j t := fun j => Finset.sum_nonneg fun t _ => hw0 j t
  have hwi : 0 < w i (θ i) := by
    rcases (hw0 i (θ i)).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rcases (Finset.prod_nonneg fun j _ => hWnn j :
        0 ≤ ∏ j ∈ Finset.univ.erase i, ∑ t, w j t).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hWpos : ∀ j, 0 < ∑ t, w j t := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact lt_of_lt_of_le hwi (Finset.single_le_sum (f := w j) (fun t _ => hw0 j t)
        (Finset.mem_univ _))
    · rcases (hWnn j).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have : ∏ j ∈ Finset.univ.erase i, ∑ t, w j t = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) heq.symm
        rw [this] at hprod
        exact lt_irrefl 0 hprod
  rw [prodBelief_assocHist, hJ, hsplit θ' hθ']
  have hμ : ∀ j ∈ Finset.univ.erase i, μ j h (θ' j) = w j (θ' j) / ∑ t, w j t :=
    fun j _ => hB h hh hWpos j (θ' j)
  rw [Finset.prod_congr rfl hμ, Finset.prod_div_distrib, mul_div_mul_left _ _ hwi.ne']

/-- **Weak PBE from the PBE conditions.** In a finite Bayesian extensive game with observable
actions with one mover per history, a profile of behavioral strategies `σ` with beliefs `µ`
that are probability measures, sequentially rational in the sense of Definition 232.1 and
Bayes posteriors at every history reached with positive probability, is a weak perfect
Bayesian equilibrium (MWG Definition 9.C.3) of the associated game. -/
theorem isWeakPBE_of_conditions (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t))
    (hμ : ∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1)
    (hSR : ∀ h, E.IsNonterminal h → ∀ i ∈ E.toSimultaneous.players h, ∀ (t : Θ i)
      (s : List A → A → ℝ), IsBehavStrategy E.toSimultaneous i s →
        typePayoff G hfin σ μ i s t h ≤ typePayoff G hfin σ μ i (σ i t) t h)
    (hB : ∀ h ∈ E.H, (∀ j, 0 < ∑ t, typeWeight G σ j h t) →
      ∀ j t, μ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t') :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) := by
  set F := assocForm G with hF
  set hfA := assoc_finite G hfin
  set h0A := assoc_h0 G
  set uA := assocPayoff G
  have hAss : IsAssessment F hfA (assocProfile G σ) (prodBelief G μ) :=
    ⟨fun j => (isBehavioral_assocBehav G σ j).mpr (hσ j), isBeliefs_prodBelief G hfin μ hμ⟩
  obtain ⟨hBP, hBS⟩ := (definition_222_1 F hfA h0A uA _ _).mp hAss
  refine ⟨hBP, hBS, (definition_224_1 F hfA h0A uA _ _).mp ?_, ?_⟩
  · intro i S β' hβ'
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨σ', rfl⟩ := exists_assocBehav G β' hβ'
    have hupd : update (assocProfile G σ) i (assocBehav G σ' i) =
        assocProfile G (update σ i (σ' i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [update_self, assocProfile]
        unfold assocBehav
        simp only [update_self]
      · simp only [update_of_ne hj, assocProfile]
        unfold assocBehav
        simp only [update_of_ne hj]
    rw [hupd, condExpPayoff_assoc G hfin, condExpPayoff_assoc G hfin, update_self,
      typePayoff_update_self]
    have hs : IsBehavStrategy E.toSimultaneous i (σ' i (θ i)) :=
      (isBehavioral_assocBehav G σ' i).mp hβ' (θ i)
    exact hSR h hn i hp.symm (θ i) _ hs
  · intro k hk x hx
    obtain ⟨g, hg, rfl⟩ := exists_info_eq F hfA h0A uA k
    rcases F.nonterminal_cases hg with ⟨j, hmj⟩ | hc
    · obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hmj
      set S := F.infoOf hmj
      have hk' : (F.toMWG hfA h0A uA).info (assocHist θ h).reverse =
          (F.toMWGInfoSet hfA h0A uA j S).1 :=
        (F.toMWGInfoSet_infoOf hfA h0A uA hmj).symm
      rw [hk'] at hx hk ⊢
      have hxS : x.reverse ∈ S.1 := (mem_toMWG_infoSet F hfA h0A uA S).mp hx
      have hprob : MWG.DynamicGames.probInfo (F.toMWG hfA h0A uA)
          ((F.toMWG hfA h0A uA).assemble fun j => F.toMWGBeh hfA h0A uA (assocProfile G σ j))
          (F.toMWGInfoSet hfA h0A uA j S).1 =
          ∑ l ∈ infoFinset F hfA S.1, F.behavOutcome hfA h0A uA (assocProfile G σ) l := by
        rw [MWG.DynamicGames.probInfo, sum_toMWG_infoSet]
        rfl
      rw [hprob] at hk ⊢
      have hxS' : x.reverse ∈ F.info (assocHist θ h) := hxS
      rw [info_assocHist, hp] at hxS'
      obtain ⟨θ', hθ', hxe⟩ := hxS'
      have hxe2 : assocHist θ' h = x.reverse := hxe
      have hxe' : x = (assocHist θ' h).reverse := by rw [hxe2, List.reverse_reverse]
      subst hxe'
      have hmemS : assocHist θ' h ∈ S.1 := by
        rw [← List.reverse_reverse (assocHist θ' h)]
        exact hxS
      rw [toMWGBelief_of_mem F (prodBelief G μ) S hmemS]
      have hθ'' : θ' j = θ j := hθ'
      exact prodBelief_eq_bayes G hfin σ hσ μ hB hmj hk hθ''
    · have hx' : x = g.reverse := by
        rw [toMWG_infoSet_of_chance F hfA h0A uA hc, Finset.mem_singleton] at hx
        exact hx
      subst hx'
      rw [toMWGBelief_of_chance F _ hc]
      rw [MWG.DynamicGames.probInfo, toMWG_infoSet_of_chance F hfA h0A uA hc,
        Finset.sum_singleton] at hk ⊢
      exact (div_self hk.ne').symm

/-- **O&R's perfect Bayesian equilibrium is a weak PBE** (MWG Definition 9.C.3): for a finite
Bayesian extensive game with observable actions with one mover per history, if `((σᵢ), (µᵢ))`
is a perfect Bayesian equilibrium (Definition 232.1), then the profile
`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` with the beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)` (claim 12.3.c) is a weak
perfect Bayesian equilibrium of the associated game (on project 10's MWG tree). -/
theorem isWeakPBE_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  isWeakPBE_of_conditions G hfin σ μ hP.behav hP.beliefs hP.seqRational
    fun h hh hW j t => claim_12_3_h hP j h hh (hW j) t

/-- **O&R's perfect Bayesian equilibrium is a Tirole PBE** ((11.1)-(11.2), Tirole p. 438) of
the associated game, through `isTPBE_iff_isWeakPBE`. -/
theorem isTPBE_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    TIO.GameTheoryManual.IsTPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  (TIO.GameTheoryManual.isTPBE_iff_isWeakPBE _ _ _).mpr (isWeakPBE_of_isPBE G hfin hP)

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

/-! ### The converse fails: a weak PBE (and Tirole PBE) that is not a PBE of O&R

Player 1 (`0`) has two types (`0` with probability `1/3`, `1` with probability `2/3`) and never
moves. Player 2 (`1`, one type) chooses `L = 0` (payoff `2`, end) or `R = 1`; after `R` he
chooses `U = 0` (payoff `1` iff player 1 is of type `0`) or `D = 1` (payoff `1` iff player 1 is
of type `1`). Player 2 plays `L` and would play `U`; after his own deviation `R` he believes
that player 1 is of type `0`. -/

/-- The histories of the counterexample. -/
def cxHist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1]]

/-- The game form of the counterexample: player 2 (`1`) moves at every nonterminal history. -/
abbrev cxForm : ExtensiveGameForm (Fin 2) (Fin 2) :=
  ExtensiveGameForm.ofList cxHist (by decide) (by decide) fun _ => 1

theorem cx_mem {h : List (Fin 2)} : h ∈ cxForm.H ↔ h ∈ cxHist :=
  ExtensiveGameForm.mem_ofList

theorem cx_finite : cxForm.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The priors: player 1 is of type `0` with probability `1/3`. -/
noncomputable def cxPrior : (i : Fin 2) → exTypes i → ℝ := fun i t =>
  if i = 0 then (if (t : ℕ) = 0 then 1 / 3 else 2 / 3) else 1

theorem cxPrior_pos : ∀ i t, 0 < cxPrior i t := by
  intro i t
  unfold cxPrior
  split
  · split <;> norm_num
  · norm_num

theorem cxPrior_sum : ∀ i, ∑ t, cxPrior i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_exTypes0]
    simp [cxPrior]
    norm_num
  · rw [sum_exTypes1]
    simp [cxPrior]

/-- Player 2's payoffs (player 1's are zero). -/
def cxPay2 (t : ℕ) : List (Fin 2) → ℝ
  | [0] => 2
  | [1, 0] => if t = 0 then 1 else 0
  | [1, 1] => if t = 1 then 1 else 0
  | _ => 0

/-- The counterexample game. -/
noncomputable def cxGame : BEGOA cxForm.toSimultaneous exTypes where
  prior := cxPrior
  prior_pos := cxPrior_pos
  prior_sum := cxPrior_sum
  payoff i θ z := if i = 1 then cxPay2 (θ 0) z else 0

/-- Player 2 chooses `L` and would choose `U`; player 1 has no moves. -/
def cxσ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ :=
  fun j _ _ x => if j = 1 ∧ x = 0 then 1 else 0

/-- Player 2's belief about player 1: the prior, except that after his own deviation `R` he is
sure that player 1 is of type `0`. -/
noncomputable def cxBelief : List (Fin 2) → ℕ → ℝ
  | 1 :: _, t => if t = 0 then 1 else 0
  | _, t => if t = 0 then 1 / 3 else 2 / 3

/-- The beliefs of the weak PBE. -/
noncomputable def cxμ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ :=
  fun j h t => if j = 0 then cxBelief h t else 1

theorem cx_terminal0 : cxForm.IsFiniteTerminal [0] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_terminal10 : cxForm.IsFiniteTerminal [1, 0] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_terminal11 : cxForm.IsFiniteTerminal [1, 1] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_nonterminal_nil : cxForm.IsNonterminal [] :=
  ⟨cx_mem.mpr (by decide), 0, cx_mem.mpr (by decide)⟩

theorem cx_nonterminal_one : cxForm.IsNonterminal [1] :=
  ⟨cx_mem.mpr (by decide), 0, cx_mem.mpr (by decide)⟩

theorem cx_nonterminal_iff {h : List (Fin 2)} : cxForm.IsNonterminal h ↔ h = [] ∨ h = [1] := by
  constructor
  · rintro ⟨hh, a, ha⟩
    rw [cx_mem] at hh ha
    revert hh ha
    fin_cases a <;> rcases h with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [cxHist]
  · rintro (rfl | rfl)
    · exact cx_nonterminal_nil
    · exact cx_nonterminal_one

/-- Expected values after `(R)`. -/
theorem cx_expect_one (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom cxForm.toSimultaneous cx_finite s [1] g =
      s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * g [1, 1] := by
  rw [expectFrom_of_nonterminal _ _ _ cx_nonterminal_one, Fin.sum_univ_two]
  simp only [moveProb_toSimultaneous, List.cons_append, List.nil_append]
  rw [expectFrom_of_terminal _ _ _ cx_terminal10, expectFrom_of_terminal _ _ _ cx_terminal11]

/-- Expected values at the start. -/
theorem cx_expect_nil (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom cxForm.toSimultaneous cx_finite s [] g =
      s 1 [] 0 * g [0] + s 1 [] 1 * (s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * g [1, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ cx_nonterminal_nil, Fin.sum_univ_two]
  simp only [moveProb_toSimultaneous, List.nil_append]
  rw [expectFrom_of_terminal _ _ _ cx_terminal0, cx_expect_one]

/-- Player 2's payoff after `(R)` when he believes that player 1 is of type `0` with
probability `q`, as a function of his strategy. -/
theorem cx_typePayoff_one (μ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ)
    (s : List (Fin 2) → Fin 2 → ℝ) (w : exTypes 1) :
    typePayoff cxGame cx_finite cxσ μ 1 s w [1] =
      μ 0 [1] ⟨0, by decide⟩ * s [1] 0 + μ 0 [1] ⟨1, by decide⟩ * s [1] 1 := by
  unfold typePayoff
  rw [sum_types_fin_two, sum_exTypes0, sum_exTypes1, sum_exTypes1]
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [othersWeight, he, Finset.prod_singleton, cx_expect_one, devProfile_self,
    piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, exTypes1_eq w]
  simp [cxGame, cxPay2]

/-- Player 2's behavioral strategies in the counterexample. -/
theorem cx_behav_of (s : List (Fin 2) → Fin 2 → ℝ) (hs0 : ∀ h x, 0 ≤ s h x)
    (hs1 : ∀ h, s h 0 + s h 1 = 1) : IsBehavStrategy cxForm.toSimultaneous 1 s := by
  intro h hn _
  refine ⟨hs0 h, fun b hb => ?_, by rw [Fin.sum_univ_two]; exact hs1 h⟩
  exfalso
  apply hb
  refine ⟨b, ?_, rfl⟩
  rw [cx_mem]
  rcases cx_nonterminal_iff.mp hn with rfl | rfl <;> fin_cases b <;> decide

theorem cxσ_behav : ∀ j t, IsBehavStrategy cxForm.toSimultaneous j (cxσ j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  have hj1 : j = 1 := hj
  subst hj1
  exact cx_behav_of _ (fun _ x => by unfold cxσ; split_ifs <;> norm_num)
    (fun _ => by simp [cxσ]) h hn rfl

theorem cx_isWeakPBE :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) := by
  refine isWeakPBE_of_conditions cxGame cx_finite cxσ cxμ cxσ_behav ?_ ?_ ?_
  · intro j h hn
    rcases cx_nonterminal_iff.mp hn with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · refine ⟨fun t => by simp only [cxμ, ↓reduceIte, cxBelief]; split <;> norm_num, ?_⟩
      rw [sum_exTypes0]
      simp [cxμ, cxBelief]
      norm_num
    · exact ⟨fun t => by simp [cxμ], by rw [sum_exTypes1]; simp [cxμ]⟩
    · refine ⟨fun t => by simp only [cxμ, ↓reduceIte, cxBelief]; split <;> norm_num, ?_⟩
      rw [sum_exTypes0]
      simp [cxμ, cxBelief]
    · exact ⟨fun t => by simp [cxμ], by rw [sum_exTypes1]; simp [cxμ]⟩
  · intro h hn i hi t s hs
    rw [mem_players_toSimultaneous] at hi
    have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨hs0n, -, hs1n⟩ := hs [] (cx_nonterminal_iff.mpr (Or.inl rfl)) rfl
    obtain ⟨hs0o, -, hs1o⟩ := hs [1] (cx_nonterminal_iff.mpr (Or.inr rfl)) rfl
    rw [Fin.sum_univ_two] at hs1n hs1o
    rcases cx_nonterminal_iff.mp hn with rfl | rfl
    · -- at the start: `L` gives 2, the best possible
      have hle : ∀ θ : (j : Fin 2) → exTypes j,
          expectFrom cxForm.toSimultaneous cx_finite (devProfile cxσ θ 1 s) []
            (cxGame.payoff 1 θ) ≤ 2 := by
        intro θ
        rw [cx_expect_nil, devProfile_self]
        have h1 : cxGame.payoff 1 θ [0] = 2 := by simp [cxGame, cxPay2]
        have h2 : cxGame.payoff 1 θ [1, 0] ≤ 1 := by
          simp only [cxGame, ↓reduceIte, cxPay2]
          split <;> norm_num
        have h3 : cxGame.payoff 1 θ [1, 1] ≤ 1 := by
          simp only [cxGame, ↓reduceIte, cxPay2]
          split <;> norm_num
        rw [h1]
        nlinarith [hs0n 0, hs0n 1, hs0o 0, hs0o 1, mul_le_mul_of_nonneg_left h2 (hs0o 0),
          mul_le_mul_of_nonneg_left h3 (hs0o 1)]
      have heq : ∀ θ : (j : Fin 2) → exTypes j,
          expectFrom cxForm.toSimultaneous cx_finite (devProfile cxσ θ 1 (cxσ 1 t)) []
            (cxGame.payoff 1 θ) = 2 := by
        intro θ
        rw [cx_expect_nil, devProfile_self]
        simp [cxσ, cxGame, cxPay2]
      have hw := sum_othersWeight (μ := cxμ) (h := []) 1 (fun j hj => by
        rcases fin_two_cases j with rfl | rfl
        · rw [sum_exTypes0]
          simp [cxμ, cxBelief]
          norm_num
        · exact absurd rfl hj) t
      unfold typePayoff
      simp only [heq]
      rw [← Finset.sum_mul, hw, one_mul]
      calc ∑ θ, othersWeight cxμ 1 t [] θ * expectFrom cxForm.toSimultaneous cx_finite
            (devProfile cxσ θ 1 s) [] (cxGame.payoff 1 θ)
          ≤ ∑ θ, othersWeight cxμ 1 t [] θ * 2 := Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (hle θ) (othersWeight_nonneg (fun j t' => by
              rcases fin_two_cases j with rfl | rfl
              · simp only [cxμ, ↓reduceIte, cxBelief]
                split <;> norm_num
              · simp [cxμ]) 1 t θ)
        _ = 2 := by rw [← Finset.sum_mul, hw, one_mul]
    · -- after `(R)`: player 2 is sure that player 1 is of type `0`, so `U` is best
      rw [cx_typePayoff_one, cx_typePayoff_one]
      simp [cxμ, cxBelief, cxσ]
      linarith [hs0o 1]
  · intro h hh hW j t
    have hl0 : ∀ (t : exTypes 0) (y p : List (Fin 2)),
        likeFrom cxForm.toSimultaneous cxσ 0 t p y = 1 := by
      intro t y
      induction y with
      | nil => intro p; rfl
      | cons x y ih =>
        intro p
        have hn : (0 : Fin 2) ∉ cxForm.toSimultaneous.players p := by
          rw [mem_players_toSimultaneous]
          exact fun h => (by decide : (0 : Fin 2) ≠ 1) h
        simp only [likeFrom, hn, ↓reduceIte, ih, one_mul]
    rcases fin_two_cases j with rfl | rfl
    · have hW0 : ∑ t', typeWeight cxGame cxσ 0 h t' = 1 := by
        simp only [typeWeight, typeLikelihood, hl0, mul_one]
        exact cxPrior_sum 0
      rw [hW0, div_one]
      simp only [typeWeight, typeLikelihood, hl0, mul_one]
      have hW1 := hW 1
      rw [sum_exTypes1] at hW1
      rw [cx_mem] at hh
      simp only [cxHist, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · simp [cxμ, cxBelief, cxGame, cxPrior]
      · simp [cxμ, cxBelief, cxGame, cxPrior]
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
    · have hW1 := hW 1
      rw [sum_exTypes1] at hW1 ⊢
      rw [exTypes1_eq t, div_self hW1.ne']
      simp [cxμ]

/-- No perfect Bayesian equilibrium (Definition 232.1) of the counterexample has the strategy
profile `cxσ`: by action-determined beliefs player 2 keeps the prior after his own move `R`,
and then `D` (expected payoff `2/3`) is strictly better than `U` (`1/3`). -/
theorem cx_not_isPBE : ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ := by
  rintro ⟨μ, hP⟩
  have h1 : μ 0 [1] = μ 0 [] :=
    (hP.actionDetermined [] 1 (cx_mem.mpr (by decide))).1 0
      (by rw [mem_players_toSimultaneous]; decide)
  have h2 : μ 0 [] = cxPrior 0 := hP.correctInitial 0
  have hsD : IsBehavStrategy cxForm.toSimultaneous 1 fun _ x => if x = 1 then 1 else 0 :=
    cx_behav_of _ (fun _ x => by split_ifs <;> norm_num) fun _ => by simp
  have hSR := hP.seqRational [1] cx_nonterminal_one 1 rfl ⟨0, by decide⟩ _ hsD
  rw [cx_typePayoff_one, cx_typePayoff_one, h1, h2] at hSR
  simp [cxσ, cxPrior] at hSR
  norm_num at hSR

/-- **The converse fails** (MWG). A weak perfect Bayesian equilibrium (MWG Definition 9.C.3) of
the associated game of a finite Bayesian extensive game with observable actions need not come
from a perfect Bayesian equilibrium of O&R: `cxσ` with the beliefs `cxμ` is a weak PBE, but no
PBE has the strategies `cxσ`. -/
theorem isWeakPBE_not_isPBE :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) ∧
    ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ :=
  ⟨cx_isWeakPBE, cx_not_isPBE⟩

/-- **The converse fails** (Tirole): the same profile is a Tirole PBE ((11.1)-(11.2)) of the
associated game and the strategy profile of no PBE of O&R. -/
theorem isTPBE_not_isPBE :
    TIO.GameTheoryManual.IsTPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) ∧
    ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ :=
  ⟨(TIO.GameTheoryManual.isTPBE_iff_isWeakPBE _ _ _).mpr cx_isWeakPBE, cx_not_isPBE⟩

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

/-! ### Signaling games: O&R's PBE and MWG's signaling PBE (claim 12.3.p) -/

variable {M R : Type*} [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M]
  [DecidableEq R] {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]

/-- **Claim** (O&R, §12.3.1, p. 237), bridge. The signaling game of MWG's Appendix A to
Chapter 13 (`MWG.AdverseSelection.SignalingGame`, one responder) with the payoffs of the
signaling game `sigBEGOA`: player 1's payoff `u₁(a, s, θ) = u₁(θ, a, s₂)`, player 2's
`u₂(θ, a, s₂)`. -/
def toMWG13 (u : Fin 2 → Θ 0 → M → R → ℝ) :
    MWG.AdverseSelection.SignalingGame (Θ 0) M Unit (fun _ => R) where
  u1 m s θ := u 0 θ m (s ())
  u _ m s θ := u 1 θ m (s ())

/-- The pure strategy profile of a signaling game in which type `t` of player 1 sends the
message `aS t` and player 2 answers the message `m` by `sS m`. -/
def sigPure (aS : Θ 0 → M) (sS : M → R) : (j : Fin 2) → Θ j → List (M ⊕ R) → M ⊕ R → ℝ :=
  Fin.cons (fun t _ x => if x = Sum.inl (aS t) then 1 else 0)
    (fun _ _ h x => match h with
      | Sum.inl m :: _ => if x = Sum.inr (sS m) then 1 else 0
      | _ => 0)

/-- The beliefs of a signaling game given MWG's beliefs `µ(m)` after each message: player 2
believes `µ(m)` after `(m)` and `(m, r)`, the prior at `∅`; player 2's type is known. -/
def sigBel (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) :
    (j : Fin 2) → List (M ⊕ R) → Θ j → ℝ :=
  Fin.cons (fun h t => match h with
      | Sum.inl m :: _ => μ' m t
      | _ => p 0 t)
    (fun i _ t => p i.succ t)

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [∀ i, Fintype (Θ i)] in
theorem sigPure_zero (aS : Θ 0 → M) (sS : M → R) (t : Θ 0) (h : List (M ⊕ R)) (x : M ⊕ R) :
    sigPure aS sS 0 t h x = if x = Sum.inl (aS t) then 1 else 0 :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [∀ i, Fintype (Θ i)] in
theorem sigPure_one (aS : Θ 0 → M) (sS : M → R) (w : Θ 1) (m : M) (h : List (M ⊕ R))
    (x : M ⊕ R) : sigPure aS sS 1 w (Sum.inl m :: h) x = if x = Sum.inr (sS m) then 1 else 0 :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_zero_msg (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (m : M)
    (h : List (M ⊕ R)) (t : Θ 0) : sigBel p μ' 0 (Sum.inl m :: h) t = μ' m t :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_zero_nil (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (t : Θ 0) :
    sigBel (R := R) p μ' 0 [] t = p 0 t :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_one (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (h : List (M ⊕ R))
    (t : Θ 1) : sigBel p μ' 1 h t = p 1 t :=
  rfl

variable (p : (i : Fin 2) → Θ i → ℝ) (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1)
  (u : Fin 2 → Θ 0 → M → R → ℝ) (aS : Θ 0 → M) (sS : M → R) (μ' : M → Θ 0 → ℝ)

omit [Fintype R] in
/-- Player 1's expected payoff against `sS`: `∑ₘ s(∅)(m) u₁(t, m, sS(m))`. -/
theorem sig_pure_sender [Finite R] (s : List (M ⊕ R) → M ⊕ R → ℝ) (t : Θ 0) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') 0 s t [] =
      ∑ m, s [] (Sum.inl m) * u 0 t m (sS m) := by
  have := Fintype.ofFinite R
  rw [sig_typePayoff_sender]
  have hin : ∀ (b : Θ 1) (m : M),
      ∑ r, sigPure aS sS 1 b [Sum.inl m] (Sum.inr r) * u 0 t m r = u 0 t m (sS m) := by
    intro b m
    simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp only [sigBel_one, hin]
  rw [← Finset.sum_mul, hp1 1, one_mul]

omit [Fintype M] in
/-- Player 2's expected payoff after `(m)`: `∑_θ µ(m)(θ) ∑ᵣ s((m))(r) u₂(θ, m, r)`. -/
theorem sig_pure_receiver [Finite M] (s : List (M ⊕ R) → M ⊕ R → ℝ) (w : Θ 1) (m : M) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') 1 s w
        [Sum.inl m] =
      ∑ a, μ' m a * ∑ r, s [Sum.inl m] (Sum.inr r) * u 1 a m r :=
  sig_typePayoff_receiver p hp hp1 u _ _ s w m

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sig_comp {j : Fin 2} {a a' : M ⊕ R}
    (e : (sigForm M R).toSimultaneous.comp j a = (sigForm M R).toSimultaneous.comp j a') :
    a = a' :=
  e

omit [DecidableEq M] [DecidableEq R] in
/-- A behavioral strategy of player 1 in a signaling game puts probability one on messages. -/
theorem sig_sum_inl {s : List (M ⊕ R) → M ⊕ R → ℝ}
    (hs : IsBehavStrategy (sigForm M R).toSimultaneous 0 s) : ∑ m, s [] (Sum.inl m) = 1 := by
  obtain ⟨-, h0, h1⟩ := hs [] (sigForm_isNonterminal_iff.mpr (Or.inl rfl)) rfl
  rw [Fintype.sum_sum_type] at h1
  have hz : ∑ r : R, s [] (Sum.inr r) = 0 := Finset.sum_eq_zero fun r _ => h0 _ fun hr =>
    sigForm_not_mem_inr r ((mem_actionSetOf_toSimultaneous _).mp hr)
  rw [hz, add_zero] at h1
  exact h1

omit [DecidableEq M] [DecidableEq R] in
/-- A behavioral strategy of player 2 in a signaling game puts probability one on
responses. -/
theorem sig_sum_inr {s : List (M ⊕ R) → M ⊕ R → ℝ}
    (hs : IsBehavStrategy (sigForm M R).toSimultaneous 1 s) (m : M) :
    ∑ r, s [Sum.inl m] (Sum.inr r) = 1 := by
  obtain ⟨-, h0, h1⟩ := hs [Sum.inl m] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨m, rfl⟩)) rfl
  rw [Fintype.sum_sum_type] at h1
  have hz : ∑ m' : M, s [Sum.inl m] (Sum.inl m') = 0 := Finset.sum_eq_zero fun m' _ => h0 _
    fun hr => sigForm_not_mem_inl_inl m m' ((mem_actionSetOf_toSimultaneous _).mp hr)
  rw [hz, zero_add] at h1
  exact h1

omit [∀ i, Fintype (Θ i)] in
/-- The pure profile is a profile of behavioral strategies. -/
theorem sigPure_behav :
    ∀ j t, IsBehavStrategy (sigForm M R).toSimultaneous j (sigPure aS sS j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rw [sigPure_zero]
      split <;> norm_num
    · rw [sigPure_zero]
      split
      · rename_i hxe
        subst hxe
        exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, _, rfl⟩))) hx
      · rfl
    · simp [sigPure_zero]
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rw [sigPure_one]
      split <;> norm_num
    · rw [sigPure_one]
      split
      · rename_i hxe
        subst hxe
        exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, _, rfl, rfl⟩))) hx
      · rfl
    · simp [sigPure_one]

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq R] [∀ i, Fintype (Θ i)] in
/-- The indicator of `aS t = a`, whatever the proof of decidability used. -/
theorem sig_ite_eq (a : M) (t : Θ 0) (inst : Decidable (aS t = a)) :
    @ite ℝ (aS t = a) inst (p 0 t) 0 = (if a = aS t then (1 : ℝ) else 0) * p 0 t := by
  by_cases h : aS t = a
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Claim** (O&R, §12.3.1, p. 237), bridge to MWG. In a finite signaling game, the pure
strategy profile `(aS, sS)` with the beliefs `µ(m)` after the message `m` (`sigBel`) is a
perfect Bayesian equilibrium of O&R (Definition 232.1) iff `(aS, sS, µ)` is a perfect Bayesian
equilibrium of MWG's signaling game (Appendix A to Chapter 13, p. 468, `IsPBE`). In signaling
games action-determined beliefs and Bayesian updating off the path add nothing. -/
theorem sig_isPBE_iff :
    IsPBE (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') ↔
      (toMWG13 u).IsPBE (p 0) aS (fun m _ => sS m) μ' := by
  constructor
  · intro hP
    refine ⟨fun θ a => ?_, fun a θ ⟨θ', hθ'⟩ => ?_, fun a => ⟨?_, fun j r => ?_⟩⟩
    · -- (i): a pure deviation of type `θ`
      have hs : IsBehavStrategy (sigForm M R).toSimultaneous 0
          (fun _ x => if x = Sum.inl a then 1 else 0) := by
        have := sigPure_behav (fun _ => a) sS 0 θ
        exact this
      have := hP.seqRational [] (sigForm_isNonterminal_iff.mpr (Or.inl rfl)) 0 rfl θ _ hs
      rw [sig_pure_sender, sig_pure_sender] at this
      simpa [sigPure_zero, toMWG13] using this
    · -- (ii): Bayes' rule on the path
      have hbu := hP.bayes [] (Sum.inl a) (sigForm_append_mem.mpr (Or.inl ⟨rfl, a, rfl⟩)) 0 rfl
        ⟨θ', by rw [sigBel_zero_nil]; exact hp 0 θ', by simp [sigPure_zero, hθ']⟩ θ
      simp only [List.nil_append, sigBel_zero_msg, sigBel_zero_nil, sigPure_zero,
        Sum.inl.injEq] at hbu
      have hS : 0 < ∑ t, (if a = aS t then (1 : ℝ) else 0) * p 0 t :=
        lt_of_lt_of_le (by simpa [hθ'] using hp 0 θ') (Finset.single_le_sum
          (f := fun t => (if a = aS t then (1 : ℝ) else 0) * p 0 t)
          (fun t _ => mul_nonneg (by split <;> norm_num) (hp 0 t).le) (Finset.mem_univ θ'))
      rw [Finset.sum_filter]
      simp only [sig_ite_eq p aS]
      rw [hbu, div_mul_cancel₀ _ hS.ne']
    · -- (iii) beliefs
      obtain ⟨h0, h1⟩ := hP.beliefs 0 [Sum.inl a] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨a, rfl⟩))
      exact ⟨fun t => h0 t, h1, fun _ _ => Set.mem_univ _⟩
    · -- (iii) player 2's response is a best reply
      obtain ⟨w⟩ : Nonempty (Θ 1) := Fintype.card_pos_iff.mp
        ((sigBEGOA M R p hp hp1 u).card_types_pos 1)
      have hs : IsBehavStrategy (sigForm M R).toSimultaneous 1
          (sigPure aS (fun _ => r) 1 w) := sigPure_behav aS _ 1 w
      have := hP.seqRational [Sum.inl a] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨a, rfl⟩)) 1
        rfl w _ hs
      rw [sig_pure_receiver, sig_pure_receiver] at this
      simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at this
      simpa [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13] using this
  · rintro ⟨hi, hii, hiii⟩
    refine ⟨sigPure_behav aS sS, fun i h hh => ?_, fun h hh i hi' t s hs => ?_, fun i => ?_,
      fun h a ha => ?_, fun h a ha i hi' hex t' => ?_⟩
    · -- beliefs
      rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩ <;>
        rcases fin_two_cases i with rfl | rfl
      · exact ⟨fun t => (hp 0 t).le, hp1 0⟩
      · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
      · exact ⟨fun t => (hiii m).1.1 t, (hiii m).1.2.1⟩
      · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
    · -- sequential rationality
      rw [mem_players_toSimultaneous] at hi'
      rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
      · rw [sigForm_player_nil] at hi'
        subst hi'
        rw [sig_pure_sender, sig_pure_sender]
        have hown : ∑ m, sigPure aS sS 0 t [] (Sum.inl m) * u 0 t m (sS m) =
            u 0 t (aS t) (sS (aS t)) := by
          simp [sigPure_zero]
        rw [hown]
        calc ∑ m, s [] (Sum.inl m) * u 0 t m (sS m)
            ≤ ∑ m, s [] (Sum.inl m) * u 0 t (aS t) (sS (aS t)) :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hi t m)
                ((hs [] hh rfl).1 _)
          _ = u 0 t (aS t) (sS (aS t)) := by rw [← Finset.sum_mul, sig_sum_inl hs, one_mul]
      · rw [sigForm_player_cons] at hi'
        subst hi'
        rw [sig_pure_receiver, sig_pure_receiver]
        have hne := (hiii m).2 ()
        have hbr : ∀ r, ∑ a, μ' m a * u 1 a m r ≤ ∑ a, μ' m a * u 1 a m (sS m) := by
          intro r
          have := hne r
          simpa [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13] using this
        simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ r, ∑ a, μ' m a * (s [Sum.inl m] (Sum.inr r) * u 1 a m r)
            = ∑ r, s [Sum.inl m] (Sum.inr r) * ∑ a, μ' m a * u 1 a m r :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ∑ r, s [Sum.inl m] (Sum.inr r) * ∑ a, μ' m a * u 1 a m (sS m) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbr r)
                ((hs [Sum.inl m] hh rfl).1 _)
          _ = ∑ a, μ' m a * u 1 a m (sS m) := by rw [← Finset.sum_mul, sig_sum_inr hs, one_mul]
    · -- correct initial beliefs
      funext t
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · rfl
    · -- action-determined beliefs
      rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
      · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
        rw [mem_players_toSimultaneous, sigForm_player_nil] at hi
        rcases fin_two_cases i with rfl | rfl
        · exact absurd rfl hi
        · rfl
      · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
        rw [mem_players_toSimultaneous, sigForm_player_cons] at hi
        rcases fin_two_cases i with rfl | rfl
        · rfl
        · exact absurd rfl hi
    · -- Bayesian updating
      rw [mem_players_toSimultaneous] at hi'
      rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
      · rw [sigForm_player_nil] at hi'
        subst hi'
        obtain ⟨θ', -, hσ⟩ := hex
        have hθ' : aS θ' = m := by
          by_contra hne
          simp [sigPure_zero, Ne.symm hne] at hσ
        have h2 := hii m t' ⟨θ', hθ'⟩
        rw [Finset.sum_filter] at h2
        simp only [sig_ite_eq p aS] at h2
        have hS : 0 < ∑ t, (if m = aS t then (1 : ℝ) else 0) * p 0 t :=
          lt_of_lt_of_le (by simpa [hθ'] using hp 0 θ') (Finset.single_le_sum
            (f := fun t => (if m = aS t then (1 : ℝ) else 0) * p 0 t)
            (fun t _ => mul_nonneg (by split <;> norm_num) (hp 0 t).le) (Finset.mem_univ θ'))
        simp only [List.nil_append, sigBel_zero_msg, sigBel_zero_nil, sigPure_zero,
          Sum.inl.injEq]
        rw [eq_div_iff hS.ne', h2]
      · rw [sigForm_player_cons] at hi'
        subst hi'
        obtain ⟨θ', -, hσ⟩ := hex
        simp only [sigBel_one] at hσ ⊢
        simp only [sigPure_one] at hσ ⊢
        have hr : r = sS m := by
          by_contra hne
          simp [hne] at hσ
        subst hr
        simp [hp1 1]

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential equilibria of the associated game are perfect Bayesian equilibria

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 234: Proposition 234.1,
Exercise 234.2 (prove the proposition) and the claim preceding it (claim 12.3.i) that every
sequential equilibrium of the extensive game associated with a finite Bayesian extensive game
with observable actions is equivalent to a perfect Bayesian equilibrium.

## The proof

Let `(β, µ)` be a sequential equilibrium of the associated game (project 11's
`IsSeqEquilibrium`) and `βⁿ → β` completely mixed profiles whose Bayes beliefs converge to `µ`.
Every `βⁿ` is `βⁿᵢ(I(θᵢ, h)) = σⁿᵢ(θᵢ)(h)` for type-indexed strategies `σⁿ`
(`exists_assocBehav`), under which every history of `Γ` has positive likelihood for every type
(`typeLikelihood_pos`). Let `νⁿⱼ(h)(t) = pⱼ(t) Lⱼⁿ(t, h) / ∑ₜ' pⱼ(t') Lⱼⁿ(t', h)` be the Bayes
posterior of the type of `j` after `h` (`typePosterior`). Because the type draws are
independent and each player's moves depend only on his own type, the Bayes belief of `βⁿ` at
`I(θᵢ, h)` is the product `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` (`prodBelief_eq_bayes`). The posteriors lie in
the compact cube `[0, 1]^(N × H × Θ)`, so a subsequence converges to some `µ'`; then
* the SE beliefs are `µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` (limits of products);
* correct initial beliefs, action-determined beliefs and Bayesian updating hold for every `νⁿ`
  (`typePosterior_nil`, `typePosterior_append_of_not`, `typePosterior_append`) and pass to the
  limit (for Bayesian updating the limit denominator is positive by hypothesis);
* sequential rationality of `(σ, µ')` is that of `(β, µ)`: at `I(θᵢ, h)`, with the product
  beliefs, the conditional expected payoff of the associated game is type `θᵢ`'s payoff from
  `O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)` (`condExpPayoff_assoc`), and the SE beliefs agree with the product
  beliefs on the information set (`condExpPayoff_congr_assoc`).

## Departures

* As for the associated game itself (`ORPerfectBayesian.Associated`), the game form `Γ` has one
  mover per history (`E.toSimultaneous`), which covers every game of the chapter; the
  simultaneous-move case is OPEN with the associated game (docs/corrections.md).
* The printed product formula "for all `θ ∈ Θ` and `h ∈ H`" is read for the histories `(θ, h)`
  of the information sets `I(θᵢ, h)` (`h` nonterminal, `i = P(h)`, `θ` with `i`-th component
  `θᵢ`), the only histories at which `µ(I(θᵢ, h))` is defined; the `µ'ⱼ(h)` are probability
  measures at every `h ∈ H`, as printed.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {N A : Type*} {Θ : N → Type*}

/-- If every action of player `j` has positive probability under `σⱼ(t)`, then every history of
`Γ` has positive likelihood `Lⱼ(t, h)` for type `t` of `j`. -/
theorem typeLikelihood_pos {E : ExtensiveGameForm N A} (σ : (k : N) → Θ k → List A → A → ℝ)
    (j : N) (t : Θ j)
    (hσ : ∀ h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H → 0 < σ j t h x) :
    ∀ h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous σ j t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    rw [typeLikelihood_append]
    refine mul_pos (ih hh) ?_
    split_ifs with hj
    · exact hσ h x hn ((mem_players_toSimultaneous E).mp hj).symm hx
    · exact zero_lt_one

variable {E : ExtensiveGameForm N A} [∀ i, Fintype (Θ i)]

variable (G : BEGOA E.toSimultaneous Θ)

/-- One more move of player `i = P(h)` multiplies the weight `pᵢ(t) Lᵢ(t, h)` by the
probability `σᵢ(t)(h)(x)`. -/
theorem typeWeight_append_of_mem (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    (x : A) (hi : i ∈ E.toSimultaneous.players h) (t : Θ i) :
    typeWeight G σ i (h ++ [x]) t = typeWeight G σ i h t * σ i t h (E.toSimultaneous.comp i x) := by
  unfold typeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte]
  ring

/-- A move of another player does not change the weight `pᵢ(t) Lᵢ(t, h)`. -/
theorem typeWeight_append_of_not (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    (x : A) (hi : i ∉ E.toSimultaneous.players h) (t : Θ i) :
    typeWeight G σ i (h ++ [x]) t = typeWeight G σ i h t := by
  unfold typeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte, mul_one]

open Classical in
/-- The Bayes posterior `νⱼ(h)(t) = pⱼ(t) Lⱼ(t, h) / ∑ₜ' pⱼ(t') Lⱼ(t', h)` of the type of `j`
after the history `h` of `Γ` under the type-indexed profile `σ` (zero off `H`). -/
noncomputable def typePosterior (σ : (j : N) → Θ j → List A → A → ℝ) :
    (j : N) → List A → Θ j → ℝ :=
  fun j h t => if h ∈ E.H then typeWeight G σ j h t / ∑ t', typeWeight G σ j h t' else 0

theorem typePosterior_of_mem (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∈ E.H) (t : Θ j) :
    typePosterior G σ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t' := by
  simp [typePosterior, hh]

theorem typePosterior_of_not_mem (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∉ E.H) (t : Θ j) : typePosterior G σ j h t = 0 := by
  simp [typePosterior, hh]

/-- The posteriors sum to one where the weights are not all zero. -/
theorem sum_typePosterior (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hh : h ∈ E.H) (hpos : 0 < ∑ t, typeWeight G σ j h t) : ∑ t, typePosterior G σ j h t = 1 := by
  simp only [typePosterior_of_mem G σ hh]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- The posterior at `∅` is the prior. -/
theorem typePosterior_nil (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    typePosterior G σ i [] = G.prior i := by
  funext t
  rw [typePosterior_of_mem G σ E.nil_mem]
  simp [typeWeight, typeLikelihood, likeFrom, G.prior_sum]

/-- A move of another player does not change the posterior about `i`. -/
theorem typePosterior_append_of_not (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {h : List A} {x : A} (hx : h ++ [x] ∈ E.H) (hi : i ∉ E.toSimultaneous.players h) :
    typePosterior G σ i (h ++ [x]) = typePosterior G σ i h := by
  funext t
  have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
  simp only [typePosterior_of_mem G σ hx, typePosterior_of_mem G σ hh,
    typeWeight_append_of_not G σ x hi]

/-- Bayes' rule for the posteriors: after a move `x` of `i = P(h)`,
`νᵢ(h, x)(t') = σᵢ(t')(h)(x) νᵢ(h)(t') / ∑ₜ σᵢ(t)(h)(x) νᵢ(h)(t)`. -/
theorem typePosterior_append (σ : (j : N) → Θ j → List A → A → ℝ) {i : N} {h : List A}
    {x : A} (hx : h ++ [x] ∈ E.H) (hi : i ∈ E.toSimultaneous.players h)
    (hpos : 0 < ∑ t, typeWeight G σ i h t) (t' : Θ i) :
    typePosterior G σ i (h ++ [x]) t' =
      σ i t' h (E.toSimultaneous.comp i x) * typePosterior G σ i h t' /
        ∑ t, σ i t h (E.toSimultaneous.comp i x) * typePosterior G σ i h t := by
  have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
  simp only [typePosterior_of_mem G σ hx, typePosterior_of_mem G σ hh,
    typeWeight_append_of_mem G σ x hi]
  set S := ∑ t, typeWeight G σ i h t
  have e : ∑ t, σ i t h (E.toSimultaneous.comp i x) * (typeWeight G σ i h t / S) =
      (∑ t, typeWeight G σ i h t * σ i t h (E.toSimultaneous.comp i x)) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [e, show σ i t' h (E.toSimultaneous.comp i x) * (typeWeight G σ i h t' / S) =
      typeWeight G σ i h t' * σ i t' h (E.toSimultaneous.comp i x) / S by ring,
    div_div_div_cancel_right₀ hpos.ne']

/-- The weights `pⱼ(t) Lⱼ(t, h)` have a positive sum when every likelihood is positive. -/
theorem sum_typeWeight_pos (σ : (j : N) → Θ j → List A → A → ℝ) {j : N} {h : List A}
    (hL : ∀ t, 0 < typeLikelihood E.toSimultaneous σ j t h) : 0 < ∑ t, typeWeight G σ j h t := by
  obtain ⟨t0⟩ : Nonempty (Θ j) := Fintype.card_pos_iff.mp (G.card_types_pos j)
  exact Finset.sum_pos (fun t _ => mul_pos (G.prior_pos j t) (hL t)) ⟨t0, Finset.mem_univ t0⟩

/-- The posteriors lie in `[0, 1]`. -/
theorem typePosterior_mem_Icc [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (j : N) (h : List A) (t : Θ j) :
    typePosterior G σ j h t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : h ∈ E.H
  · rw [typePosterior_of_mem G σ hh]
    have h0 : ∀ t, 0 ≤ typeWeight G σ j h t := typeWeight_nonneg G σ hσ j hh
    exact ⟨div_nonneg (h0 t) (Finset.sum_nonneg fun t _ => h0 t),
      div_le_one_of_le₀ (Finset.single_le_sum (f := fun t => typeWeight G σ j h t)
        (fun t _ => h0 t) (Finset.mem_univ t)) (Finset.sum_nonneg fun t _ => h0 t)⟩
  · rw [typePosterior_of_not_mem G σ hh]
    exact ⟨le_rfl, zero_le_one⟩

variable [Fintype N] [DecidableEq N]

/-- `σᵢ(θᵢ)(h)(x) = βᵢ(I(θᵢ, h))(x)` when `β` is the behavioral profile given by `σ`. -/
theorem assocBehav_apply_infoOf (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ} (hβ : assocBehav G σ i = β)
    {θ : (j : N) → Θ j} {h : List A} (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (x : A) : σ i (θ i) h x = β ((assocForm G).infoOf hm) (Sum.inr x) := by
  rw [← hβ]
  exact (behavAt_assocBehav G σ hm x).symm

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

/-- Every information set `I(θᵢ, h)` is reached with positive probability when every history
of `Γ` has positive likelihood for every type. -/
theorem infoReach_pos_assoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (hL : ∀ j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous σ j t h)
    {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    0 < ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l := by
  obtain ⟨θa, g, e, hn, -⟩ := (movesAt_assoc_iff G).mp hm
  have hh : h ∈ E.H := by
    rw [(assocHist_inj.mp e).2]
    exact hn.1
  rw [infoFinset_assoc G hfin hm, Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1]
  refine Finset.sum_pos (fun θ' _ => ?_) ⟨θ, by simp⟩
  rw [behavOutcome_assoc G hfin σ θ' h hh, stepsProb_eq_prod_likelihood]
  exact mul_pos (G.jointPrior_pos θ') (Finset.prod_pos fun j _ => hL j (θ' j) h hh)

/-- Project 11's conditional expected payoff at `S` depends on the beliefs only through their
values on `S`. -/
theorem condExpPayoff_congr_assoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    {μ μ' : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ} {i : N}
    (S : (assocForm G).InfoSet i) (hμ : ∀ l ∈ S.1, μ i S l = μ' i S l) (j : N) :
    condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ S j =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ' S j := by
  unfold condExpPayoff condOutcome
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hμ l ((mem_infoFinset S).mp hl)]

/-- **Proposition 234.1** (O&R, p. 234). Let `(β, µ)` be a sequential equilibrium of the
extensive game associated with the finite Bayesian extensive game with observable actions `G`
(one mover per history). Let `σᵢ(θᵢ)(h) = βᵢ(I(θᵢ, h))` (`assocBehav G σ i = β i`; pointwise
`assocBehav_apply_infoOf`). Then there are probability measures `µ'ⱼ(h)` on `Θⱼ` (`h ∈ H`) with
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` at every history `(θ, h)` of every information set
`I(θᵢ, h)`, and `((σᵢ), (µ'ᵢ))` is a perfect Bayesian equilibrium of `G`. -/
theorem proposition_234_1 {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨⟨hβ, -⟩, hSR, βs, hcm, hlim, hbel⟩ := hSE
  -- the type-indexed strategies of `β` and of the trembles `βⁿ`
  have hex : ∀ j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = β j :=
    fun j => exists_assocBehav G (β j) (hβ j)
  choose τ hτ using hex
  obtain ⟨σ, hσβ⟩ : ∃ σ : (j : N) → Θ j → List A → A → ℝ, ∀ j, assocBehav G σ j = β j :=
    ⟨fun j => τ j j, hτ⟩
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = βs n j :=
    fun n j => exists_assocBehav G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      ∀ n j, assocBehav G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprof : β = assocProfile G σ := funext fun j => (hσβ j).symm
  have hprofs : ∀ n, βs n = assocProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
  have hσb : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t) := fun j =>
    (isBehavioral_assocBehav G σ j).mp (by rw [hσβ j]; exact hβ j)
  have hσsb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t) := fun n j =>
    (isBehavioral_assocBehav G (σs n) j).mp (by rw [hσs n j]; exact (hcm n).1 j)
  obtain ⟨θ0⟩ := nonempty_profiles G
  have hmk : ∀ j (t : Θ j) h, E.IsNonterminal h → E.player h = j →
      MovesAt (assocForm G).base j (assocHist (update θ0 j t) h) :=
    fun j t h hn hp => (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hp⟩
  have hval : ∀ (τ : (k : N) → Θ k → List A → A → ℝ) (j : N) (t : Θ j) (h : List A) (x : A)
      (hm : MovesAt (assocForm G).base j (assocHist (update θ0 j t) h)),
      assocBehav G τ j ((assocForm G).infoOf hm) (Sum.inr x) = τ j t h x := by
    intro τ j t h x hm
    have e := behavAt_assocBehav G τ hm x
    rw [update_self] at e
    exact e
  -- the trembles give every action positive probability
  have hσspos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x := by
    intro n j t h x hn hp hx
    have hm := hmk j t h hn hp
    have hc := (hcm n).2 j ((assocForm G).infoOf hm) (Sum.inr x)
      ((mem_actionsAt_assoc G hm).mpr ⟨x, rfl, hx⟩)
    rw [← hσs n j, hval] at hc
    exact hc
  have hL : ∀ n j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous (σs n) j t h :=
    fun n j t => typeLikelihood_pos (σs n) j t fun h x hn hp hx => hσspos n j t h x hn hp hx
  have hWpos : ∀ n j h, h ∈ E.H → 0 < ∑ t, typeWeight G (σs n) j h t :=
    fun n j h hh => sum_typeWeight_pos G (σs n) fun t => hL n j t h hh
  -- the trembles converge to `σ` where it matters
  have hσconv : ∀ j (t : Θ j) h x, E.IsNonterminal h → E.player h = j →
      Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)) := by
    intro j t h x hn hp
    have hm := hmk j t h hn hp
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((assocForm G).infoOf hm)) (Sum.inr x)
    have e : β j ((assocForm G).infoOf hm) (Sum.inr x) = σ j t h x := by rw [← hσβ j, hval]
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval]
  -- a convergent subsequence of the posteriors
  have hνK : ∀ n, typePosterior G (σs n) ∈ Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List A => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1 := fun n =>
    Set.mem_univ_pi.mpr fun j => Set.mem_univ_pi.mpr fun h => Set.mem_univ_pi.mpr fun t =>
      typePosterior_mem_Icc G (σs n) (hσsb n) j h t
  have hK : IsCompact (Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List A => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  obtain ⟨ν', hν'K, φ, hφ, hconv⟩ := hK.tendsto_subseq hνK
  have hco : ∀ j h t, Tendsto (fun n => typePosterior G (σs (φ n)) j h t) atTop
      (𝓝 (ν' j h t)) :=
    fun j h t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv j) h) t
  have hν'01 : ∀ j h t, ν' j h t ∈ Set.Icc (0 : ℝ) 1 := fun j h t =>
    Set.mem_univ_pi.mp (Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hν'K j) h) t
  have hν'sum : ∀ j h, h ∈ E.H → ∑ t, ν' j h t = 1 := by
    intro j h hh
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun t _ => hco j h t) ?_
    exact tendsto_const_nhds.congr fun n =>
      (sum_typePosterior G (σs (φ n)) hh (hWpos _ j h hh)).symm
  -- the SE beliefs are the products of the limit posteriors
  have hprod : ∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
      μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, ν' j h (θ j) := by
    intro i S θ h hmem
    have hm : MovesAt (assocForm G).base i (assocHist θ h) := movesAt_of_mem S hmem
    have hS : (assocForm G).infoOf hm = S := infoOf_eq_of_mem S hmem
    subst hS
    have hbel' := (hbel i _ _ hmem).comp hφ.tendsto_atTop
    have hlimP : Tendsto (fun n => ∏ j ∈ Finset.univ.erase i, typePosterior G (σs (φ n)) j h (θ j))
        atTop (𝓝 (∏ j ∈ Finset.univ.erase i, ν' j h (θ j))) :=
      tendsto_finsetProd _ fun j _ => hco j h (θ j)
    refine tendsto_nhds_unique hbel' (hlimP.congr fun n => ?_)
    change _ = bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (βs (φ n)) i ((assocForm G).infoOf hm) (assocHist θ h)
    rw [hprofs (φ n), ← prodBelief_assocHist G (typePosterior G (σs (φ n)))
      ((assocForm G).infoOf hm)]
    exact prodBelief_eq_bayes G hfin (σs (φ n)) (hσsb (φ n)) (typePosterior G (σs (φ n)))
      (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
      (infoReach_pos_assoc G hfin (σs (φ n)) (hL (φ n)) hm) rfl
  -- correct initial beliefs
  have hinit : ∀ i, ν' i [] = G.prior i := by
    intro i
    funext t
    refine tendsto_nhds_unique (hco i [] t) ?_
    exact tendsto_const_nhds.congr fun n => by rw [typePosterior_nil]
  refine ⟨σ, hσβ, ν', fun j h hh => ⟨fun t => (hν'01 j h t).1, hν'sum j h hh⟩, hprod, ?_⟩
  refine
    { behav := hσb
      beliefs := fun j h hn => ⟨fun t => (hν'01 j h t).1, hν'sum j h hn.1⟩
      seqRational := ?_
      correctInitial := hinit
      actionDetermined := ?_
      bayes := ?_ }
  · -- sequential rationality, from that of the sequential equilibrium
    intro h hn i hi t s hs
    have hp : E.player h = i := ((mem_players_toSimultaneous E).mp hi).symm
    have hm := hmk i t h hn hp
    have hβ' : (assocForm G).IsBehavioral i (assocBehav G (update σ i fun _ => s) i) :=
      (isBehavioral_assocBehav G _ i).mpr fun _ => by rw [update_self]; exact hs
    have hupd : update β i (assocBehav G (update σ i fun _ => s) i) =
        assocProfile G (update σ i fun _ => s) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
      · rw [update_of_ne hj, ← hσβ j]
        change assocBehav G σ j = assocBehav G (update σ i fun _ => s) j
        unfold assocBehav
        rw [update_of_ne hj]
    have hcongr : ∀ τ : (j : N) → Θ j → List A → A → ℝ,
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G τ) μ ((assocForm G).infoOf hm) i =
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G τ) (prodBelief G ν') ((assocForm G).infoOf hm) i := by
      intro τ
      refine condExpPayoff_congr_assoc G hfin _ _ (fun l hl => ?_) i
      have hl' := hl
      change l ∈ (assocForm G).info (assocHist (update θ0 i t) h) at hl
      rw [info_assocHist] at hl
      obtain ⟨θ', -, rfl⟩ := hl
      rw [prodBelief_assocHist]
      exact hprod i _ θ' h hl'
    have key := hSR i ((assocForm G).infoOf hm) _ hβ'
    rw [hupd, hprof, hcongr, hcongr, condExpPayoff_assoc G hfin _ ν' hm,
      condExpPayoff_assoc G hfin _ ν' hm, typePayoff_update_self] at key
    simp only [update_self] at key
    exact key
  · -- action-determined beliefs
    intro h a ha
    refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i h t).congr fun n => by rw [typePosterior_append_of_not G _ ha hi]
    · have e' : a = a' := e
      rw [e']
  · -- Bayesian updating
    intro h a ha i hi ⟨t0, ht0μ, ht0σ⟩ t'
    have hh : h ∈ E.H := E.mem_of_append_mem h [a] ha
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨a, ha⟩
    have hp : E.player h = i := ((mem_players_toSimultaneous E).mp hi).symm
    have hconvσ : ∀ t, Tendsto (fun n => σs (φ n) i t h (E.toSimultaneous.comp i a)) atTop
        (𝓝 (σ i t h (E.toSimultaneous.comp i a))) :=
      fun t => (hσconv i t h a hn hp).comp hφ.tendsto_atTop
    have hden : 0 < ∑ t, σ i t h (E.toSimultaneous.comp i a) * ν' i h t :=
      Finset.sum_pos' (fun t _ => mul_nonneg ((hσb i t h hn hi).1 _) (hν'01 i h t).1)
        ⟨t0, Finset.mem_univ _, mul_pos ht0σ ht0μ⟩
    refine tendsto_nhds_unique (hco i (h ++ [a]) t') ?_
    refine (((hconvσ t').mul (hco i h t')).div (tendsto_finsetSum _ fun t _ =>
      (hconvσ t).mul (hco i h t)) hden.ne').congr fun n => ?_
    exact (typePosterior_append G _ ha hi (hWpos _ i h hh) t').symm

/-- **Exercise 234.2** (O&R, p. 234). "Prove the proposition": Proposition 234.1, with the main
difficulty that the beliefs of the sequential equilibrium are reproduced by common independent
beliefs `µ'ⱼ(h)` about the players' types (the factorisation `µ(I(θᵢ, h))(θ, h) =
∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`). -/
theorem exercise_234_2 {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' :=
  proposition_234_1 G hfin hSE

/-- **Claim** (O&R, §12.3, p. 234). Every sequential equilibrium `(β, µ)` of the extensive game
associated with a finite Bayesian extensive game with observable actions (one mover per
history) is equivalent to a perfect Bayesian equilibrium `((σᵢ), (µ'ᵢ))`: the same behaviour
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) and the same beliefs (`µ` agrees on every information set with
the beliefs `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)` of the PBE, claim 12.3.c). -/
theorem claim_12_3_i {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ (σ : (j : N) → Θ j → List A → A → ℝ) (μ' : (j : N) → List A → Θ j → ℝ),
      IsPBE G hfin σ μ' ∧ assocProfile G σ = β ∧
        ∀ i (S : (assocForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = prodBelief G μ' i S l := by
  obtain ⟨σ, hσ, μ', -, hμ, hP⟩ := proposition_234_1 G hfin hSE
  refine ⟨σ, μ', hP, funext hσ, fun i S l hl => ?_⟩
  have hl' := hl
  obtain ⟨θ, h, hm, rfl, -, -⟩ := exists_infoSet_assoc G S
  change l ∈ (assocForm G).info (assocHist θ h) at hl
  rw [info_assocHist] at hl
  obtain ⟨θ', -, rfl⟩ := hl
  rw [prodBelief_assocHist]
  exact hμ i _ θ' h hl'

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The associated extensive game with simultaneous moves

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 232: the extensive
game "with imperfect information and simultaneous moves" associated with a Bayesian extensive
game with observable actions `⟨Γ, (Θᵢ), (pᵢ), (uᵢ)⟩` (claim 12.3.b), for a general game form
`Γ = F : SimultaneousGameForm N X B` in which several players may move after a history.
`ORPerfectBayesian.Associated` treats the games with one mover per history.

## API notes

* **Sequentialisation.** Definition 200.1 (one mover per history) cannot express simultaneous
  moves, so the movers `P(h)` move one after the other, in the fixed order
  `sqMovers F h = (movers F h).toList`, each without seeing the choices of the earlier movers
  at `h`; then a chance move (the *assembly* step) records the action vector. The actions are
  `SqAct Θ X B = Θ ⊕ (((i : N) × B i) ⊕ X)`: `inl θ` is chance's draw of the type profile,
  `inr (inl ⟨k, b⟩)` is mover `k` choosing the component `b`, `inr (inr x)` is the assembly
  step recording `x` (a Dirac chance move).
* **Encoding.** `sqBlock F g x` (the components of `x` after `g`, in mover order), `sqSteps`,
  `sqHist F θ h` (the play of `h` after the draw `θ`; `sqHist_append`) and
  `sqPos F θ h x r = sqHist F θ h ++ take r (sqBlock F h x)` (the first `r` movers at `h` have
  chosen their components of `x`). Decoding: `sqX` (the `Γ`-history), `sqTrail` (the components
  chosen at the current history), `sqHead` (the type profile); `sqPos_inj`, `sqHist_inj`.
* **The game.** `sqExt Θ F` (histories `mem_sqExt`, `sq_append_mem`; player function
  `sqExt_player_sqPos`), `sqBase G` (chance: the prior at `∅`, `sqBase_chance_nil`; the Dirac
  assembly step, `sqBase_chance_assembly`), `sqForm G` (information sets `info_sqPos`:
  `I(θₖ, h, r) = {sqPos θ' h x' r : θ'ₖ = θₖ, x' ∈ A(h)}` for the `r`-th mover `k` at `h`;
  `mem_info_sqPos_iff`: exactly the histories whose first `r` components lie in the `Aⱼ(h)`).
  `movesAt_sq_iff`, `isChanceHistory_sq_iff`, `sqPos_append_mem_iff` (the actions of the
  `r`-th mover `k` are the components `b ∈ Aₖ(h)`) describe it; `claim_12_3_b_general` collects
  the claim. `sq_finite`, `sq_chanceFullSupport`, `sq_hasPerfectRecall` give the hypotheses of
  project 11's results.
* **Claim 12.3.c.** `sqProfile G σ j` (at `I(θⱼ, h, r)`, `j` chooses the component `b` with
  probability `σⱼ(θⱼ)(h)(b)`; `behavAt_sqProfile`), `isBehavioral_sqProfile`,
  `exists_sqProfile`; `sqBelief G σ µ` (the types' product `∏_{j ≠ i} µⱼ(h)(θⱼ)` times the
  probabilities of the components already chosen at `h`; `sqBelief_sqPos`),
  `isBeliefs_sqBelief` (via the layers `sqLayer`, `sum_sqLayer`), `sum_sqBelief_type` (the
  weight of the type profile `θ'` in `I(θᵢ, h, r)` is `∏_{j ≠ i} µⱼ(h)(θ'ⱼ)`);
  `claim_12_3_c_general` collects them.

## Departures

* O&R do not define extensive games with imperfect information and simultaneous moves; the
  sequentialisation of the movers inside information sets and the assembly chance step are
  ours (as project 11's `fig248sForm` does for one game). Every mover at `h` is ignorant of the
  components already chosen at `h`, so the information of a player is that of O&R's
  simultaneous move. The assembly step makes the `Γ`-history readable from the history of the
  associated game.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- The actions of the sequentialised associated game: chance's draw of a type profile (`inl`),
a mover's choice of a component (`inr (inl ⟨k, b⟩)`), or chance's record of the action vector
(`inr (inr x)`, the assembly step). -/
abbrev SqAct (Θ : N → Type*) (X : Type*) (B : N → Type*) : Type _ :=
  ((i : N) → Θ i) ⊕ (((i : N) × B i) ⊕ X)

/-! ### Decoding -/

/-- The action vector recorded by an assembly step. -/
def sqXOf : SqAct Θ X B → Option X
  | Sum.inr (Sum.inr x) => some x
  | _ => none

/-- The history of `Γ` recorded along a history of the associated game. -/
def sqX (l : List (SqAct Θ X B)) : List X := l.filterMap sqXOf

/-- One step of `sqTrail`: a component is appended, any other action resets the trail. -/
def sqTrailStep (acc : List ((i : N) × B i)) : SqAct Θ X B → List ((i : N) × B i)
  | Sum.inr (Sum.inl e) => acc ++ [e]
  | _ => []

/-- The components chosen since the last assembly step (or the draw of types). -/
def sqTrail (l : List (SqAct Θ X B)) : List ((i : N) × B i) := l.foldl sqTrailStep []

/-- The type profile drawn at the start of a history. -/
def sqHead : List (SqAct Θ X B) → Option ((i : N) → Θ i)
  | Sum.inl θ :: _ => some θ
  | _ => none

theorem sqX_append (l l' : List (SqAct Θ X B)) : sqX (l ++ l') = sqX l ++ sqX l' :=
  List.filterMap_append

theorem sqX_map_comp (cs : List ((i : N) × B i)) :
    sqX (cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) = [] := by
  simp [sqX, sqXOf]

theorem sqTrail_map_comp (acc cs : List ((i : N) × B i)) :
    (cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)).foldl sqTrailStep acc = acc ++ cs := by
  induction cs generalizing acc with
  | nil => simp
  | cons e t ih => simp [sqTrailStep, ih]

theorem sqTrail_append_map_comp (l : List (SqAct Θ X B)) (cs : List ((i : N) × B i)) :
    sqTrail (l ++ cs.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) = sqTrail l ++ cs := by
  rw [sqTrail, List.foldl_append, sqTrail_map_comp]
  rfl

theorem sqTrail_append_asm (l : List (SqAct Θ X B)) (x : X) :
    sqTrail (l ++ [(Sum.inr (Sum.inr x) : SqAct Θ X B)]) = [] := by
  simp [sqTrail, List.foldl_append, sqTrailStep]

/-! ### Encoding -/

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The movers `P(h)` in the order in which they move in the associated game. -/
noncomputable def sqMovers (h : List X) : List N := (movers F h).toList

theorem nodup_sqMovers (h : List X) : (sqMovers F h).Nodup := Finset.nodup_toList _

theorem mem_sqMovers {h : List X} {i : N} : i ∈ sqMovers F h ↔ i ∈ F.players h := by
  rw [sqMovers, Finset.mem_toList, mem_movers]

/-- The components `⟨k, xₖ⟩` of `x` for the movers `k` at `g`, in mover order. -/
noncomputable def sqComps (g : List X) (x : X) : List ((i : N) × B i) :=
  (sqMovers F g).map fun k => ⟨k, F.comp k x⟩

theorem length_sqComps (g : List X) (x : X) :
    (sqComps F g x).length = (sqMovers F g).length :=
  List.length_map _

/-- The block of moves by which the movers at `g` choose their components of `x`. -/
noncomputable def sqBlock (g : List X) (x : X) : List (SqAct Θ X B) :=
  (sqComps F g x).map fun e => Sum.inr (Sum.inl e)

theorem sqBlock_eq (g : List X) (x : X) :
    (sqBlock F g x : List (SqAct Θ X B)) =
      (sqMovers F g).map fun k => Sum.inr (Sum.inl ⟨k, F.comp k x⟩) := by
  simp [sqBlock, sqComps, Function.comp_def]

theorem length_sqBlock (g : List X) (x : X) :
    (sqBlock F g x : List (SqAct Θ X B)).length = (sqMovers F g).length := by
  rw [sqBlock, List.length_map, length_sqComps]

/-- The moves of the associated game that play the moves `h` of `Γ` after the history `g`:
each vector `x` is played as the block `sqBlock F g x` followed by the assembly step. -/
noncomputable def sqSteps : List X → List X → List (SqAct Θ X B)
  | _, [] => []
  | g, x :: t => sqBlock F g x ++ [Sum.inr (Sum.inr x)] ++ sqSteps (g ++ [x]) t

theorem sqSteps_append (g h : List X) (x : X) :
    (sqSteps F g (h ++ [x]) : List (SqAct Θ X B)) =
      sqSteps F g h ++ sqBlock F (g ++ h) x ++ [Sum.inr (Sum.inr x)] := by
  induction h generalizing g with
  | nil => simp [sqSteps]
  | cons y t ih => simp [sqSteps, ih]

/-- The history of the associated game in which chance draws `θ` and then `h` is played. -/
noncomputable def sqHist (θ : (i : N) → Θ i) (h : List X) : List (SqAct Θ X B) :=
  Sum.inl θ :: sqSteps F [] h

theorem sqHist_nil (θ : (i : N) → Θ i) :
    sqHist F θ ([] : List X) = ([] : List (SqAct Θ X B)) ++ [Sum.inl θ] :=
  rfl

theorem sqHist_append (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqHist F θ (h ++ [x]) = sqHist F θ h ++ sqBlock F h x ++ [Sum.inr (Sum.inr x)] := by
  simp [sqHist, sqSteps_append]

/-- The history at which the first `r` movers at `h` have chosen their components of `x`. -/
noncomputable def sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    List (SqAct Θ X B) :=
  sqHist F θ h ++ (sqBlock F h x).take r

theorem sqPos_zero (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqPos F θ h x 0 = sqHist F θ h := by
  simp [sqPos]

theorem sqPos_full (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqPos F θ h x (sqMovers F h).length = sqHist F θ h ++ sqBlock F h x := by
  rw [sqPos, List.take_of_length_le (le_of_eq (length_sqBlock F h x))]

theorem sqHist_append_eq_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) :
    sqHist F θ (h ++ [x]) = sqPos F θ h x (sqMovers F h).length ++ [Sum.inr (Sum.inr x)] := by
  rw [sqPos_full, sqHist_append]

theorem sqPos_succ (θ : (i : N) → Θ i) {h : List X} (x : X) {r : ℕ} {k : N}
    (hk : (sqMovers F h)[r]? = some k) :
    sqPos F θ h x (r + 1) = sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, F.comp k x⟩)] := by
  rw [sqPos, sqPos, List.take_add_one, List.append_assoc]
  simp [sqBlock, sqComps, hk]

theorem sqHead_sqHist_append (θ : (i : N) → Θ i) (h : List X) (l : List (SqAct Θ X B)) :
    sqHead (sqHist F θ h ++ l) = some θ :=
  rfl

theorem sqX_sqHist (θ : (i : N) → Θ i) (h : List X) : sqX (sqHist F θ h) = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [sqHist_append, sqX_append, sqX_append, ih, sqBlock, sqX_map_comp]
    simp [sqX, sqXOf]

theorem sqTrail_sqHist (θ : (i : N) → Θ i) (h : List X) : sqTrail (sqHist F θ h) = [] := by
  rcases List.eq_nil_or_concat h with rfl | ⟨g, y, rfl⟩
  · rfl
  · rw [List.concat_eq_append, sqHist_append]
    exact sqTrail_append_asm _ _

theorem sqX_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqX (sqPos F θ h x r) = h := by
  rw [sqPos, sqX_append, sqX_sqHist, sqBlock, ← List.map_take, sqX_map_comp, List.append_nil]

theorem sqTrail_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqTrail (sqPos F θ h x r) = (sqComps F h x).take r := by
  rw [sqPos, sqBlock, ← List.map_take, sqTrail_append_map_comp, sqTrail_sqHist, List.nil_append]

theorem sqHist_inj {θ θ' : (i : N) → Θ i} {h h' : List X} :
    sqHist F θ h = sqHist F θ' h' ↔ θ = θ' ∧ h = h' := by
  constructor
  · intro e
    have e1 := congrArg sqHead e
    have e2 := congrArg sqX e
    rw [← List.append_nil (sqHist F θ h), ← List.append_nil (sqHist F θ' h'),
      sqHead_sqHist_append, sqHead_sqHist_append] at e1
    rw [sqX_sqHist, sqX_sqHist] at e2
    exact ⟨Option.some_injective _ e1, e2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Taking the first `r` components of `x` or of `x'` gives the same list iff `x` and `x'` agree
on the first `r` movers. -/
theorem take_sqComps_eq_iff {h : List X} {x x' : X} {r : ℕ} :
    (sqComps F h x).take r = (sqComps F h x').take r ↔
      ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x' := by
  rw [sqComps, sqComps, ← List.map_take, ← List.map_take, List.map_inj_left]
  refine forall₂_congr fun k _ => ?_
  simp

/-- The decoding of `sqPos`: the type profile, the history of `Γ`, the position and the first
`r` components are determined. -/
theorem sqPos_inj {θ θ' : (i : N) → Θ i} {h h' : List X} {x x' : X} {r r' : ℕ}
    (e : sqPos F θ h x r = sqPos F θ' h' x' r') (hr : r ≤ (sqMovers F h).length)
    (hr' : r' ≤ (sqMovers F h').length) :
    θ = θ' ∧ h = h' ∧ r = r' ∧ ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x' := by
  have e1 := congrArg sqHead e
  rw [sqPos, sqPos, sqHead_sqHist_append, sqHead_sqHist_append] at e1
  have e2 := congrArg sqX e
  rw [sqX_sqPos, sqX_sqPos] at e2
  subst e2
  have e3 := congrArg sqTrail e
  rw [sqTrail_sqPos, sqTrail_sqPos] at e3
  have e4 := congrArg List.length e3
  simp only [List.length_take, length_sqComps] at e4
  have er : r = r' := by omega
  subst er
  exact ⟨Option.some_injective _ e1, rfl, rfl, (take_sqComps_eq_iff F).mp e3⟩

/-- `sqPos` depends on `x` only through the components of the first `r` movers. -/
theorem sqPos_congr (θ : (i : N) → Θ i) {h : List X} {x x' : X} {r : ℕ}
    (hx : ∀ k ∈ (sqMovers F h).take r, F.comp k x = F.comp k x') :
    sqPos F θ h x r = sqPos F θ h x' r := by
  rw [sqPos, sqPos, sqBlock, sqBlock, ← List.map_take, ← List.map_take,
    (take_sqComps_eq_iff F).mpr hx]

omit [Fintype N] in
/-- In a list without duplicates the `r`-th entry is not among the first `r` entries. -/
theorem sq_not_mem_take_of_getElem_opt {L : List N} (hnd : L.Nodup) {r : ℕ} {k : N}
    (hk : L[r]? = some k) : k ∉ L.take r := by
  intro hmem
  obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_take] at hs
  split_ifs at hs with hsr
  · have hsl : s < L.length := (List.getElem?_eq_some_iff.mp hs).1
    have := (List.Nodup.getElem?_inj hsl hnd).mp (hs.trans hk.symm)
    omega

omit [Fintype N] in
/-- In a list without duplicates an entry has one position. -/
theorem sq_eq_of_getElem_opt_eq {L : List N} (hnd : L.Nodup) {r s : ℕ} {k : N}
    (hr : L[r]? = some k) (hs : L[s]? = some k) : r = s :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hr).1 hnd).mp (hr.trans hs.symm)

/-! ### The histories -/

variable (Θ) in
/-- The histories of the associated game: `∅`, the histories `sqHist θ h` (`h ∈ H`), and the
histories `sqPos θ h x r` inside the block of moves at `h` (`(h, x) ∈ H`, `r ≤ |P(h)|`). -/
def sqH : Set (List (SqAct Θ X B)) :=
  {l | l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
    ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r}

theorem sqHist_eq_append {θ : (i : N) → Θ i} {h : List X} {l : List (SqAct Θ X B)}
    {a : SqAct Θ X B} (e : sqHist F θ h = l ++ [a]) :
    (h = [] ∧ l = [] ∧ a = Sum.inl θ) ∨ ∃ g y, h = g ++ [y] ∧
      l = sqPos F θ g y (sqMovers F g).length ∧ a = Sum.inr (Sum.inr y) := by
  rcases List.eq_nil_or_concat h with rfl | ⟨g, y, hgy⟩
  · rw [sqHist_nil] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact Or.inl ⟨rfl, e1.symm, (List.singleton_inj.mp e2).symm⟩
  · rw [List.concat_eq_append] at hgy
    subst hgy
    rw [sqHist_append_eq_sqPos] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact Or.inr ⟨g, y, rfl, e1.symm, (List.singleton_inj.mp e2).symm⟩

omit [Fintype N] in
theorem sq_lt_of_getElem_opt_eq_some {L : List N} {r : ℕ} {k : N} (hk : L[r]? = some k) :
    r < L.length :=
  (List.getElem?_eq_some_iff.mp hk).1

/-- One more move in the associated game: chance's draw of types at `∅`; the component of the
`r`-th mover `k` at a history `sqPos θ h x r`; the assembly step after the last mover. -/
theorem sq_append_mem {l : List (SqAct Θ X B)} {a : SqAct Θ X B} :
    l ++ [a] ∈ sqH Θ F ↔ (l = [] ∧ ∃ θ, a = Sum.inl θ) ∨
      (∃ θ h x r k, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧ l = sqPos F θ h x r ∧
        a = Sum.inr (Sum.inl ⟨k, F.comp k x⟩)) ∨
      ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqPos F θ h x (sqMovers F h).length ∧
        a = Sum.inr (Sum.inr x) := by
  constructor
  · have key : ∀ θ h, h ∈ F.form.H → l ++ [a] = sqHist F θ h → (l = [] ∧ ∃ θ, a = Sum.inl θ) ∨
        (∃ θ h x r k, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧
          l = sqPos F θ h x r ∧ a = Sum.inr (Sum.inl ⟨k, F.comp k x⟩)) ∨
        ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqPos F θ h x (sqMovers F h).length ∧
          a = Sum.inr (Sum.inr x) := by
      intro θ h hh he
      rcases sqHist_eq_append F he.symm with ⟨-, rfl, rfl⟩ | ⟨g, y, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, θ, rfl⟩
      · exact Or.inr (Or.inr ⟨θ, g, y, hh, rfl, rfl⟩)
    rintro (he | ⟨θ, h, hh, he⟩ | ⟨θ, h, x, r, hx, hr, he⟩)
    · simp at he
    · exact key θ h hh he
    · rcases r with _ | s
      · rw [sqPos_zero] at he
        exact key θ h (F.form.mem_of_append_mem h [x] hx) he
      · obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [sqPos_succ F θ x hk] at he
        obtain ⟨e1, e2⟩ := List.append_inj' he rfl
        exact Or.inr (Or.inl ⟨θ, h, x, s, k, hx, hk, e1, List.singleton_inj.mp e2⟩)
  · rintro (⟨rfl, θ, rfl⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, rfl⟩ | ⟨θ, h, x, hx, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨θ, [], F.form.nil_mem, rfl⟩)
    · exact Or.inr (Or.inr ⟨θ, h, x, r + 1, hx, sq_lt_of_getElem_opt_eq_some hk,
        (sqPos_succ F θ x hk).symm⟩)
    · exact Or.inr (Or.inl ⟨θ, h ++ [x], hx, (sqHist_append_eq_sqPos F θ h x).symm⟩)

theorem sqPos_mem {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hx : h ++ [x] ∈ F.form.H)
    (hr : r ≤ (sqMovers F h).length) : sqPos F θ h x r ∈ sqH Θ F :=
  Or.inr (Or.inr ⟨θ, h, x, r, hx, hr, rfl⟩)

theorem sqH_dropLast {l : List (SqAct Θ X B)} {a : SqAct Θ X B} (hl : l ++ [a] ∈ sqH Θ F) :
    l ∈ sqH Θ F := by
  rcases (sq_append_mem F).mp hl with ⟨rfl, -⟩ | ⟨θ, g, x, r, k, hx, hk, rfl, -⟩ |
    ⟨θ, g, x, hx, rfl, -⟩
  · exact Or.inl rfl
  · exact sqPos_mem F hx (sq_lt_of_getElem_opt_eq_some hk).le
  · exact sqPos_mem F hx le_rfl

theorem sqH_prefix (l l' : List (SqAct Θ X B)) (hl : l ++ l' ∈ sqH Θ F) : l ∈ sqH Θ F := by
  induction l' using List.reverseRecOn with
  | nil => simpa using hl
  | append_singleton l'' a ih =>
    rw [← List.append_assoc] at hl
    exact ih (sqH_dropLast F hl)

/-- The player function: chance (`none`) at `∅`; the `r`-th mover at `h` (if any) after the
`r`-th component at `h`; chance (the assembly step) after the last component. -/
noncomputable def sqPlayer : List (SqAct Θ X B) → Option N
  | [] => none
  | a :: t => (sqMovers F (sqX (a :: t)))[(sqTrail (a :: t)).length]?

variable (Θ) in
/-- The histories and the player function of the associated game. -/
noncomputable def sqExt : ExtensiveGameForm (Option N) (SqAct Θ X B) where
  H := sqH Θ F
  nil_mem := Or.inl rfl
  mem_of_append_mem := sqH_prefix F
  player := sqPlayer F

theorem mem_sqExt {l : List (SqAct Θ X B)} :
    l ∈ (sqExt Θ F).H ↔ l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
      ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r :=
  Iff.rfl

theorem sqExt_player_nil : (sqExt Θ F).player [] = none := rfl

theorem sqExt_player_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) {r : ℕ}
    (hr : r ≤ (sqMovers F h).length) :
    (sqExt Θ F).player (sqPos F θ h x r) = (sqMovers F h)[r]? := by
  change (sqMovers F (sqX (sqPos F θ h x r)))[(sqTrail (sqPos F θ h x r)).length]? = _
  rw [sqX_sqPos, sqTrail_sqPos, List.length_take, length_sqComps, min_eq_left hr]

theorem sqHist_mem {θ : (i : N) → Θ i} {h : List X} :
    sqHist F θ h ∈ (sqExt Θ F).H ↔ h ∈ F.form.H := by
  refine ⟨fun hm => ?_, fun hh => Or.inr (Or.inl ⟨θ, h, hh, rfl⟩)⟩
  rcases hm with hm | ⟨θ', h', hh', hm⟩ | ⟨θ', h', x, r, hx, -, hm⟩
  · simp [sqHist] at hm
  · rw [((sqHist_inj F).mp hm).2]
    exact hh'
  · have e := congrArg sqX hm
    rw [sqX_sqHist, sqX_sqPos] at e
    rw [e]
    exact F.form.mem_of_append_mem h' [x] hx

/-- The `r`-th mover `k` at `h` can combine any component `b ∈ Aₖ(h)` with the components of
`x ∈ A(h)` chosen by the earlier movers (`A(h) = ×ⱼ Aⱼ(h)`, project 05's `comp_prod`). -/
theorem exists_comp_agree {h : List X} {x z : X} {r : ℕ} {k : N} (hx : h ++ [x] ∈ F.form.H)
    (hz : h ++ [z] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) :
    ∃ y, h ++ [y] ∈ F.form.H ∧ (∀ j ∈ (sqMovers F h).take r, F.comp j x = F.comp j y) ∧
      F.comp k y = F.comp k z := by
  classical
  obtain ⟨y, hy, hc⟩ := F.comp_prod h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
    (fun j _ => if j ∈ (sqMovers F h).take r then F.comp j x else F.comp j z) (fun j _ => by
      split_ifs
      · exact ⟨x, hx, rfl⟩
      · exact ⟨z, hz, rfl⟩)
  refine ⟨y, hy, fun j hj => ?_, ?_⟩
  · have e := hc j ((mem_sqMovers F).mp (List.mem_of_mem_take hj))
    simp only [hj, ↓reduceIte] at e
    exact e.symm
  · have e := hc k ((mem_sqMovers F).mp (List.mem_of_getElem? hk))
    simp only [sq_not_mem_take_of_getElem_opt (nodup_sqMovers F h) hk, ↓reduceIte] at e
    exact e

/-- The actions after `sqPos θ h x r`, where the `r`-th mover at `h` is `k`: the components
`b ∈ Aₖ(h)` of `k` (whatever the earlier movers chose). -/
theorem sqPos_append_mem_iff {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {k : N}
    (hx : h ++ [x] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) {a : SqAct Θ X B} :
    sqPos F θ h x r ++ [a] ∈ sqH Θ F ↔ ∃ b ∈ F.actionSetOf k h, a = Sum.inr (Sum.inl ⟨k, b⟩) := by
  constructor
  · intro ha
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', h', x', r', k', hx', hk', e, rfl⟩ |
      ⟨θ', h', x', -, e, -⟩
    · simp [sqPos, sqHist] at e
    · obtain ⟨-, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨F.comp k x', ⟨x', hx', rfl⟩, rfl⟩
    · obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le le_rfl
      exact absurd (sq_lt_of_getElem_opt_eq_some hk) (lt_irrefl _)
  · rintro ⟨b, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx hz hk
    rw [sqPos_congr F θ hag, ← hyk, ← sqPos_succ F θ y hk]
    exact sqPos_mem F hy (sq_lt_of_getElem_opt_eq_some hk)

/-- After the last mover at `h` (`(h, x) ∈ H`), the only action is the assembly step recording
`x`. -/
theorem sqPos_full_append_mem {θ : (i : N) → Θ i} {h : List X} {x : X} {a : SqAct Θ X B}
    (hx : h ++ [x] ∈ F.form.H) :
    sqPos F θ h x (sqMovers F h).length ++ [a] ∈ sqH Θ F ↔ a = Sum.inr (Sum.inr x) := by
  constructor
  · intro ha
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', h', x', r, k, -, hk, e, -⟩ |
      ⟨θ', h', x', hx', e, rfl⟩
    · simp [sqPos, sqHist] at e
    · obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e le_rfl (sq_lt_of_getElem_opt_eq_some hk).le
      exact absurd (sq_lt_of_getElem_opt_eq_some hk) (lt_irrefl _)
    · obtain ⟨-, rfl, -, hag⟩ := sqPos_inj F e le_rfl le_rfl
      rw [List.take_length] at hag
      rw [F.comp_inj h x x' hx hx' fun i hi => hag i ((mem_sqMovers F).mpr hi)]
  · rintro rfl
    exact (sq_append_mem F).mpr (Or.inr (Or.inr ⟨θ, h, x, hx, rfl, rfl⟩))

/-! ### The associated game form with chance moves -/

variable [DecidableEq N] [∀ i, Fintype (Θ i)]

variable {F}

/-- The associated game form with chance moves: chance draws the type profile `θ` at `∅` with
probability `∏ᵢ pᵢ(θᵢ)`; at the other chance histories (after the last mover at `h`) the
assembly step is the only available action, which chance takes with probability one. -/
noncomputable def sqBase (G : BEGOA F Θ) : ChanceGameForm N (SqAct Θ X B) where
  form := sqExt Θ F
  chance l hc := match l, hc with
    | [], _ => (priorPMF G).map Sum.inl
    | _ :: _, hc => PMF.pure hc.1.2.choose
  chance_mem l hc a ha := by
    rcases l with _ | ⟨b, t⟩
    · obtain ⟨θ, -, rfl⟩ :=
        (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
      exact (sq_append_mem F).mpr (Or.inl ⟨rfl, θ, rfl⟩)
    · have e : a = hc.1.2.choose :=
        (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
      rw [e]
      exact hc.1.2.choose_spec

variable (G : BEGOA F Θ)

omit [Fintype N] [DecidableEq N] in
include G in
/-- Every type profile exists (the type sets are nonempty). -/
theorem sq_nonempty_profiles : Nonempty ((i : N) → Θ i) :=
  ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp (G.card_types_pos i))⟩

/-- Player `i` moves after the history `l` iff `l = sqPos θ h x r` with `(h, x) ∈ H` and `i`
the `r`-th mover at `h`. -/
theorem movesAt_sq_iff {i : N} {l : List (SqAct Θ X B)} :
    MovesAt (sqBase G) i l ↔ ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some i ∧
      l = sqPos F θ h x r := by
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨a, ha⟩ := hn.2
    rcases (sq_append_mem F).mp ha with ⟨rfl, -⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, -⟩ |
      ⟨θ, h, x, hx, rfl, -⟩
    · have h2 : (none : Option N) = some i := hp
      exact absurd h2.symm (Option.some_ne_none i)
    · have hp' : (sqExt Θ F).player (sqPos F θ h x r) = some i := hp
      rw [sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hk).le] at hp'
      exact ⟨θ, h, x, r, hx, hp', rfl⟩
    · have hp' : (sqExt Θ F).player (sqPos F θ h x (sqMovers F h).length) = some i := hp
      rw [sqExt_player_sqPos F θ h x le_rfl, List.getElem?_eq_none le_rfl] at hp'
      exact absurd hp'.symm (Option.some_ne_none i)
  · rintro ⟨θ, h, x, r, hx, hi, rfl⟩
    refine ⟨⟨sqPos_mem F hx (sq_lt_of_getElem_opt_eq_some hi).le, _, (sq_append_mem F).mpr
      (Or.inr (Or.inl ⟨θ, h, x, r, i, hx, hi, rfl, rfl⟩))⟩, ?_⟩
    exact (sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hi).le).trans hi

/-- Chance moves at `∅` (the draw of types) and after the last mover at every nonterminal
history `h` of `Γ` (the assembly step). -/
theorem isChanceHistory_sq_iff {l : List (SqAct Θ X B)} :
    (sqBase G).IsChanceHistory l ↔
      l = [] ∨ ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqHist F θ h ++ sqBlock F h x := by
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨a, ha⟩ := hn.2
    rcases (sq_append_mem F).mp ha with ⟨rfl, -⟩ | ⟨θ, h, x, r, k, hx, hk, rfl, -⟩ |
      ⟨θ, h, x, hx, rfl, -⟩
    · exact Or.inl rfl
    · have hp' : (sqExt Θ F).player (sqPos F θ h x r) = none := hp
      rw [sqExt_player_sqPos F θ h x (sq_lt_of_getElem_opt_eq_some hk).le, hk] at hp'
      exact absurd hp' (Option.some_ne_none k)
    · exact Or.inr ⟨θ, h, x, hx, sqPos_full F θ h x⟩
  · rintro (rfl | ⟨θ, h, x, hx, rfl⟩)
    · obtain ⟨θ⟩ := sq_nonempty_profiles G
      exact ⟨⟨Or.inl rfl, Sum.inl θ, (sq_append_mem F).mpr (Or.inl ⟨rfl, θ, rfl⟩)⟩, rfl⟩
    · rw [← sqPos_full]
      refine ⟨⟨sqPos_mem F hx le_rfl, Sum.inr (Sum.inr x), (sq_append_mem F).mpr
        (Or.inr (Or.inr ⟨θ, h, x, hx, rfl, rfl⟩))⟩, ?_⟩
      exact (sqExt_player_sqPos F θ h x le_rfl).trans (List.getElem?_eq_none le_rfl)

/-- The chance move at `∅` draws `θ` with probability `∏ᵢ pᵢ(θᵢ)`. -/
theorem sqBase_chance_nil (hc : (sqBase G).IsChanceHistory []) (θ : (i : N) → Θ i) :
    (sqBase G).chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) := by
  change ((priorPMF G).map Sum.inl) (Sum.inl θ) = _
  rw [PMF.map_apply, tsum_eq_single θ]
  · simp [priorPMF]
  · intro θ' hne
    simp [Ne.symm hne]

theorem sqBase_chance_of_ne_nil {l : List (SqAct Θ X B)} (hc : (sqBase G).IsChanceHistory l)
    (hl : l ≠ []) : (sqBase G).chance l hc = PMF.pure hc.1.2.choose := by
  rcases l with _ | ⟨b, t⟩
  · exact absurd rfl hl
  · rfl

/-- The assembly step after the last mover at `h`, on the way to `(h, x)`, records `x` with
probability one. -/
theorem sqBase_chance_assembly {θ : (i : N) → Θ i} {h : List X} {x : X}
    (hx : h ++ [x] ∈ F.form.H)
    (hc : (sqBase G).IsChanceHistory (sqHist F θ h ++ sqBlock F h x)) :
    (sqBase G).chance _ hc = PMF.pure (Sum.inr (Sum.inr x)) := by
  rw [sqBase_chance_of_ne_nil G hc (by simp [sqHist])]
  have hs := hc.1.2.choose_spec
  generalize hc.1.2.choose = c at hs ⊢
  rw [← sqPos_full] at hs
  rw [(sqPos_full_append_mem F hx).mp hs]

/-- **Claim** (O&R, §12.3, p. 232). The extensive game associated with the Bayesian extensive
game with observable actions `G`, with the simultaneous movers sequentialised: the information
set of the history `sqPos θ h x r` of the `r`-th mover `k` at `h` is
`I(θₖ, h, r) = {sqPos θ' h x' r : θ'ₖ = θₖ, (h, x') ∈ H}`: `k` knows his type and `h`, but
neither the other players' types nor the components chosen by the earlier movers at `h`. -/
noncomputable def sqForm : ImperfectGameForm N (SqAct Θ X B) where
  base := sqBase G
  info l := {l' | ∃ θ θ' h x x' r k, l = sqPos F θ h x r ∧ l' = sqPos F θ' h x' r ∧
    h ++ [x'] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k ∧ θ' k = θ k}
  mem_info i l hm := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    exact ⟨θ, θ, h, x, x, r, i, rfl, rfl, hx, hi, rfl⟩
  info_movesAt i l hm l' hl' := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, -⟩ := hl'
    obtain ⟨-, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
    exact (movesAt_sq_iff G).mpr ⟨θb, h, y', r, hy', hi, rfl⟩
  info_eq i l hm l' hl' := by
    obtain ⟨θa, θb, h, x, x', r, k, rfl, rfl, hx', hk, hb⟩ := hl'
    ext l''
    constructor
    · rintro ⟨θc, θd, g, y, y', s, k', e, rfl, hy', hk', hd⟩
      obtain ⟨rfl, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨θa, θd, h, x, y', r, k, rfl, rfl, hy', hk, hd.trans hb⟩
    · rintro ⟨θc, θd, g, y, y', s, k', e, rfl, hy', hk', hd⟩
      obtain ⟨rfl, rfl, rfl, -⟩ :=
        sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
      obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
      exact ⟨θb, θd, h, x', y', r, k, rfl, rfl, hy', hk, hd.trans hb.symm⟩
  info_actions i l hm l' hl' a := by
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, -⟩ := hl'
    obtain ⟨-, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
    exact (sqPos_append_mem_iff F hx hi).trans (sqPos_append_mem_iff F hy' hi).symm

theorem sqForm_base : (sqForm G).base = sqBase G := rfl

/-- The information set `I(θₖ, h, r)` of the `r`-th mover `k` at `h`. -/
theorem info_sqPos {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {k : N}
    (hk : (sqMovers F h)[r]? = some k) :
    (sqForm G).info (sqPos F θ h x r) =
      {l' | ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' k = θ k ∧ l' = sqPos F θ' h x' r} := by
  ext l'
  constructor
  · rintro ⟨θa, θb, g, y, y', s, k', e, rfl, hy', hk', hb⟩
    obtain ⟨rfl, rfl, rfl, -⟩ :=
      sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le (sq_lt_of_getElem_opt_eq_some hk').le
    obtain rfl : k = k' := Option.some_injective _ (hk.symm.trans hk')
    exact ⟨θb, y', hy', hb, rfl⟩
  · rintro ⟨θ', x', hx', hb, rfl⟩
    exact ⟨θ, θ', h, x, x', r, k, rfl, rfl, hx', hk, hb⟩

/-- The histories of `I(θₖ, h, r)` are exactly the `sqPos θ' h x' r` with `θ'ₖ = θₖ` whose
first `r` components (those of the movers before `k` at `h`) lie in the sets `Aⱼ(h)`. -/
theorem mem_info_sqPos_iff {θ θ' : (i : N) → Θ i} {h : List X} {x x' : X} {r : ℕ} {k : N}
    (hx : h ++ [x] ∈ F.form.H) (hk : (sqMovers F h)[r]? = some k) :
    sqPos F θ' h x' r ∈ (sqForm G).info (sqPos F θ h x r) ↔
      θ' k = θ k ∧ ∀ j ∈ (sqMovers F h).take r, F.comp j x' ∈ F.actionSetOf j h := by
  classical
  rw [info_sqPos G hk]
  constructor
  · rintro ⟨θ'', x'', hx'', hb, e⟩
    obtain ⟨rfl, -, -, hag⟩ := sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hk).le
      (sq_lt_of_getElem_opt_eq_some hk).le
    exact ⟨hb, fun j hj => ⟨x'', hx'', (hag j hj).symm⟩⟩
  · rintro ⟨hb, hcomp⟩
    obtain ⟨y, hy, hc⟩ := F.comp_prod h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
      (fun j _ => if j ∈ (sqMovers F h).take r then F.comp j x' else F.comp j x) (fun j _ => by
        split_ifs with hj
        · exact hcomp j hj
        · exact ⟨x, hx, rfl⟩)
    refine ⟨θ', y, hy, hb, sqPos_congr F θ' fun j hj => ?_⟩
    have e := hc j ((mem_sqMovers F).mp (List.mem_of_mem_take hj))
    simp only [hj, ↓reduceIte] at e
    exact e.symm

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The associated extensive game
(`sqForm G`): its histories are `∅`, the `sqHist θ h` (`h ∈ H`) and the `sqPos θ h x r`
(`(h, x) ∈ H`, `r ≤ |P(h)|`); chance draws the type profile `θ` at `∅` with probability
`∏ᵢ pᵢ(θᵢ)`, and records the action vector `x` (with probability one) after the last mover at
`h`; player `i` moves after `sqPos θ h x r` iff `i` is the `r`-th mover at `h`, choosing a
component `b ∈ Aᵢ(h)`; the information set of such a history is
`I(θᵢ, h, r) = {sqPos θ' h x' r : θ'ᵢ = θᵢ, (h, x') ∈ H}`. -/
theorem claim_12_3_b_general :
    (∀ l, l ∈ (sqForm G).base.form.H ↔ l = [] ∨ (∃ θ h, h ∈ F.form.H ∧ l = sqHist F θ h) ∨
      ∃ θ h x r, h ++ [x] ∈ F.form.H ∧ r ≤ (sqMovers F h).length ∧ l = sqPos F θ h x r) ∧
    (∀ hc θ, (sqForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ)) ∧
    (∀ l, (sqForm G).base.IsChanceHistory l ↔
      l = [] ∨ ∃ θ h x, h ++ [x] ∈ F.form.H ∧ l = sqHist F θ h ++ sqBlock F h x) ∧
    (∀ (θ : (i : N) → Θ i) (h : List X) (x : X)
      (hc : (sqForm G).base.IsChanceHistory (sqHist F θ h ++ sqBlock F h x)),
      h ++ [x] ∈ F.form.H → (sqForm G).base.chance _ hc = PMF.pure (Sum.inr (Sum.inr x))) ∧
    (∀ i l, MovesAt (sqForm G).base i l ↔ ∃ θ h x r, h ++ [x] ∈ F.form.H ∧
      (sqMovers F h)[r]? = some i ∧ l = sqPos F θ h x r) ∧
    (∀ (θ : (i : N) → Θ i) (h : List X) (x : X) r k a, h ++ [x] ∈ F.form.H →
      (sqMovers F h)[r]? = some k → (sqPos F θ h x r ++ [a] ∈ (sqForm G).base.form.H ↔
        ∃ b ∈ F.actionSetOf k h, a = Sum.inr (Sum.inl ⟨k, b⟩))) ∧
    ∀ (θ : (i : N) → Θ i) (h : List X) (x : X) r k, (sqMovers F h)[r]? = some k →
      (sqForm G).info (sqPos F θ h x r) =
        {l' | ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' k = θ k ∧ l' = sqPos F θ' h x' r} :=
  ⟨fun _ => Iff.rfl, sqBase_chance_nil G, fun _ => isChanceHistory_sq_iff G,
    fun _ _ _ hc hx => sqBase_chance_assembly G hx hc, fun _ _ => movesAt_sq_iff G,
    fun _ _ _ _ _ _ hx hk => sqPos_append_mem_iff F hx hk,
    fun _ _ _ _ _ hk => info_sqPos G hk⟩

/-- The associated game is finite when `Γ` is. -/
theorem sq_finite (hfin : F.form.H.Finite) : (sqForm G).base.form.H.Finite := by
  have hP : {p : List X × X | p.1 ++ [p.2] ∈ F.form.H}.Finite := by
    have hinj : Injective fun p : List X × X => p.1 ++ [p.2] := by
      intro p q e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      exact Prod.ext e1 (List.singleton_inj.mp e2)
    exact hfin.preimage hinj.injOn
  refine (((Set.finite_singleton []).union ((Set.finite_univ.prod hfin).image
    fun p : ((i : N) → Θ i) × List X => sqHist F p.1 p.2)).union
    ((Set.finite_univ.prod (hP.prod (Set.finite_Iic (Fintype.card N)))).image
      fun q : ((i : N) → Θ i) × ((List X × X) × ℕ) =>
        sqPos F q.1 q.2.1.1 q.2.1.2 q.2.2)).subset ?_
  rintro l (rfl | ⟨θ, h, hh, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨(θ, h), ⟨Set.mem_univ _, hh⟩, rfl⟩)
  · refine Or.inr ⟨(θ, (h, x), r), ⟨Set.mem_univ _, hx, ?_⟩, rfl⟩
    have hc : (sqMovers F h).length ≤ Fintype.card N := by
      rw [sqMovers, Finset.length_toList]
      exact Finset.card_le_univ _
    exact hr.trans hc

/-- Chance moves of the associated game have full support (`pᵢ(θᵢ) > 0`, and the assembly step
is the only action after the last mover; a hypothesis of consistency in project 11). -/
theorem sq_chanceFullSupport : ChanceFullSupport (sqForm G) := by
  intro l hc a ha
  rcases (isChanceHistory_sq_iff G).mp hc with rfl | ⟨θ, h, x, hx, rfl⟩
  · rcases (sq_append_mem F).mp ha with ⟨-, θ, rfl⟩ | ⟨θ, h, x, r, k, -, -, e, -⟩ |
      ⟨θ, h, x, -, e, -⟩
    · change (sqBase G).chance [] hc (Sum.inl θ) ≠ 0
      rw [sqBase_chance_nil G hc θ]
      exact (ENNReal.ofReal_pos.mpr (G.jointPrior_pos θ)).ne'
    · simp [sqPos, sqHist] at e
    · simp [sqPos, sqHist] at e
  · change (sqBase G).chance _ hc a ≠ 0
    rw [sqBase_chance_assembly G hx hc]
    have ha' : sqHist F θ h ++ sqBlock F h x ++ [a] ∈ sqH Θ F := ha
    rw [← sqPos_full] at ha'
    rw [(sqPos_full_append_mem F hx).mp ha']
    simp

/-! ### Perfect recall -/

/-- At a history inside the block of moves at `h`, player `i` moves iff `i` is the next mover
at `h`. -/
theorem movesAt_sqPos_iff {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hr : r ≤ (sqMovers F h).length) :
    MovesAt (sqForm G).base i (sqPos F θ h x r) ↔ (sqMovers F h)[r]? = some i := by
  constructor
  · intro hm
    obtain ⟨θ', h', x', r', -, hi, e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e hr (sq_lt_of_getElem_opt_eq_some hi).le
    exact hi
  · intro hi
    exact (movesAt_sq_iff G).mpr ⟨θ, h, x, r, hx, hi, rfl⟩

/-- Before his own move at `h`, the `r`-th mover `i` at `h` has not moved at `h`: his record of
past moves is the one at `sqHist θ h`. -/
theorem past_sqPos_eq_past_sqHist {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hi : (sqMovers F h)[r]? = some i) :
    ∀ s ≤ r, (sqForm G).past i (sqPos F θ h x s) = (sqForm G).past i (sqHist F θ h) := by
  have hrn := sq_lt_of_getElem_opt_eq_some hi
  intro s hs
  induction s with
  | zero => rw [sqPos_zero]
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [sqPos_succ F θ x hk, (sqForm G).past_append_singleton_of_not, ih (by omega)]
    intro hm
    obtain ⟨θ', h', x', r', -, hi', e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨-, rfl, rfl, -⟩ := sqPos_inj F e (by omega) (sq_lt_of_getElem_opt_eq_some hi').le
    have := sq_eq_of_getElem_opt_eq (nodup_sqMovers F h) hi' hi
    omega

/-- Along the block of moves at `h`, player `i`'s record of past moves depends on the type
profile only through `θᵢ` (given that it does at `sqHist θ h`). -/
theorem past_sqPos_congr {θ θ' : (i : N) → Θ i} {h : List X} {y : X} {i : N}
    (hy : h ++ [y] ∈ F.form.H) (hθ : θ i = θ' i)
    (hp : (sqForm G).past i (sqHist F θ h) = (sqForm G).past i (sqHist F θ' h)) :
    ∀ s ≤ (sqMovers F h).length,
      (sqForm G).past i (sqPos F θ h y s) = (sqForm G).past i (sqPos F θ' h y s) := by
  intro s hs
  induction s with
  | zero => rw [sqPos_zero, sqPos_zero, hp]
  | succ s ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[s]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [sqPos_succ F θ y hk, sqPos_succ F θ' y hk]
    by_cases hki : k = i
    · subst hki
      have hm : MovesAt (sqForm G).base k (sqPos F θ h y s) :=
        (movesAt_sqPos_iff G hy (by omega)).mpr hk
      have hm' : MovesAt (sqForm G).base k (sqPos F θ' h y s) :=
        (movesAt_sqPos_iff G hy (by omega)).mpr hk
      rw [(sqForm G).past_append_singleton_of_movesAt hm,
        (sqForm G).past_append_singleton_of_movesAt hm', ih (by omega)]
      have hmem : sqPos F θ' h y s ∈ (sqForm G).info (sqPos F θ h y s) :=
        ⟨θ, θ', h, y, y, s, k, rfl, rfl, hy, hk, hθ.symm⟩
      rw [(sqForm G).info_eq k _ hm _ hmem]
    · have hn : ∀ θ'' : (j : N) → Θ j, ¬ MovesAt (sqForm G).base i (sqPos F θ'' h y s) :=
        fun θ'' hm => hki (Option.some_injective _
          (hk.symm.trans ((movesAt_sqPos_iff G hy (by omega)).mp hm)))
      rw [(sqForm G).past_append_singleton_of_not (hn θ),
        (sqForm G).past_append_singleton_of_not (hn θ'), ih (by omega)]

/-- Player `i`'s record of past moves along `sqHist θ h` depends on `θ` only through `θᵢ`. -/
theorem past_sqHist_congr {θ θ' : (i : N) → Θ i} {i : N} (hθ : θ i = θ' i) :
    ∀ h ∈ F.form.H, (sqForm G).past i (sqHist F θ h) = (sqForm G).past i (sqHist F θ' h) := by
  intro h hh
  induction h using List.reverseRecOn with
  | nil =>
    have hn : ¬ MovesAt (sqForm G).base i [] := fun hm => by
      have h2 : (none : Option N) = some i := hm.2
      exact absurd h2.symm (Option.some_ne_none i)
    rw [sqHist_nil, sqHist_nil, (sqForm G).past_append_singleton_of_not hn,
      (sqForm G).past_append_singleton_of_not hn]
  | append_singleton h y ih =>
    have hn : ∀ θ'' : (j : N) → Θ j,
        ¬ MovesAt (sqForm G).base i (sqPos F θ'' h y (sqMovers F h).length) := fun θ'' hm => by
      have e := (movesAt_sqPos_iff G hh le_rfl).mp hm
      rw [List.getElem?_eq_none le_rfl] at e
      exact Option.some_ne_none i e.symm
    rw [sqHist_append_eq_sqPos, sqHist_append_eq_sqPos,
      (sqForm G).past_append_singleton_of_not (hn θ),
      (sqForm G).past_append_singleton_of_not (hn θ')]
    exact past_sqPos_congr G hh hθ (ih (F.form.mem_of_append_mem h [y] hh)) _ le_rfl

/-- The associated game has perfect recall (Definition 203.3): the histories of `I(θᵢ, h, r)`
give player `i` the same experience. Not stated by O&R; needed for project 11's results. -/
theorem sq_hasPerfectRecall : (sqForm G).HasPerfectRecall := by
  intro i l l' hm hl'
  rw [(sqForm G).experience_eq_iff_past hm hl']
  obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  obtain ⟨θa, θb, g, y, y', s, k, e, rfl, hy', hk, hb⟩ := hl'
  obtain ⟨rfl, rfl, rfl, -⟩ :=
    sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hi).le (sq_lt_of_getElem_opt_eq_some hk).le
  obtain rfl : i = k := Option.some_injective _ (hi.symm.trans hk)
  rw [past_sqPos_eq_past_sqHist G hi r le_rfl, past_sqPos_eq_past_sqHist G hi r le_rfl]
  exact past_sqHist_congr G hb.symm h (F.form.mem_of_append_mem h [x] hx)

/-! ### Claim 12.3.c: candidates and assessments -/

/-- A representative `(θ, h)` of an information set of the associated game. -/
noncomputable def sqInfoRep {j : N} (S : (sqForm G).InfoSet j) : ((i : N) → Θ i) × List X :=
  (((movesAt_sq_iff G).mp S.2.choose_spec.1).choose,
    ((movesAt_sq_iff G).mp S.2.choose_spec.1).choose_spec.choose)

/-- The representative of `I(θⱼ, h, r)` has history `h` and `j`'s type `θⱼ`. -/
theorem sqInfoRep_infoOf {j : N} {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hj : (sqMovers F h)[r]? = some j) (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) :
    (sqInfoRep G ((sqForm G).infoOf hm)).2 = h ∧
      (sqInfoRep G ((sqForm G).infoOf hm)).1 j = θ j := by
  have hspec := ((sqForm G).infoOf hm).2.choose_spec
  have hrep := ((movesAt_sq_iff G).mp hspec.1).choose_spec.choose_spec.choose_spec.choose_spec
  have hmem := (sqForm G).mem_info j _ hspec.1
  rw [hspec.2, hrep.2.2] at hmem
  change _ ∈ (sqForm G).info (sqPos F θ h x r) at hmem
  rw [info_sqPos G hj] at hmem
  obtain ⟨θ', x', -, hθ', e⟩ := hmem
  obtain ⟨e1, e2, -, -⟩ :=
    sqPos_inj F e (sq_lt_of_getElem_opt_eq_some hrep.2.1).le (sq_lt_of_getElem_opt_eq_some hj).le
  refine ⟨e2, ?_⟩
  have e3 : (sqInfoRep G ((sqForm G).infoOf hm)).1 =
      ((movesAt_sq_iff G).mp hspec.1).choose := rfl
  rw [e3, e1]
  exact hθ'

/-- The behavioral strategy of player `j` in the associated game given by the type-indexed
strategies `σⱼ`: at `I(θⱼ, h, r)` player `j` chooses the component `b` with probability
`σⱼ(θⱼ)(h)(b)` (O&R, p. 232). -/
noncomputable def sqProfile (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) :
    (sqForm G).InfoSet j → SqAct Θ X B → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (Sum.elim (fun e => if hk : e.1 = j then
    σ j ((sqInfoRep G S).1 j) (sqInfoRep G S).2 (hk ▸ e.2) else 0) (fun _ => 0)) a

/-- `βⱼ(I(θⱼ, h, r))(⟨k, b⟩) = σⱼ(θⱼ)(h)(b)` if `k = j`, and `0` otherwise. -/
theorem sqProfile_infoOf (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) (k : N) (b : B k) :
    sqProfile G σ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨k, b⟩)) =
      if hk : k = j then σ j (θ j) h (hk ▸ b) else 0 := by
  obtain ⟨h1, h2⟩ := sqInfoRep_infoOf G hj hm
  simp only [sqProfile, Sum.elim_inr, Sum.elim_inl, h1, h2]

/-- `βⱼ(θ, h, r)(⟨j, b⟩) = σⱼ(θⱼ)(h)(b)`. -/
theorem behavAt_sqProfile (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) (b : B j) :
    (sqForm G).behavAt (sqProfile G σ j) hm (Sum.inr (Sum.inl ⟨j, b⟩)) = σ j (θ j) h b := by
  unfold ImperfectGameForm.behavAt
  rw [sqProfile_infoOf G σ hj hm]
  simp

omit [DecidableEq N] [∀ i, Fintype (Θ i)] in
/-- A sum over the actions of the associated game of a function vanishing off the components
of player `j`. -/
theorem sum_sqAct [Fintype ((i : N) → Θ i)] [Fintype X] [∀ k, Fintype (B k)]
    (f : SqAct Θ X B → ℝ) (j : N) (h1 : ∀ θ, f (Sum.inl θ) = 0)
    (h2 : ∀ x, f (Sum.inr (Sum.inr x)) = 0)
    (h3 : ∀ k b, k ≠ j → f (Sum.inr (Sum.inl ⟨k, b⟩)) = 0) :
    ∑ a, f a = ∑ b, f (Sum.inr (Sum.inl ⟨j, b⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [h1, h2, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    exact Finset.sum_eq_zero fun b _ => h3 k b hk
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The actions at `I(θⱼ, h, r)` are the components `b ∈ Aⱼ(h)` of `j`. -/
theorem mem_actionsAt_sq {j : N} {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hx : h ++ [x] ∈ F.form.H) (hj : (sqMovers F h)[r]? = some j)
    (hm : MovesAt (sqForm G).base j (sqPos F θ h x r)) {a : SqAct Θ X B} :
    a ∈ (sqForm G).actionsAt ((sqForm G).infoOf hm).1 ↔
      ∃ b ∈ F.actionSetOf j h, a = Sum.inr (Sum.inl ⟨j, b⟩) := by
  change a ∈ (sqForm G).actionsAt ((sqForm G).info _) ↔ _
  rw [(sqForm G).actionsAt_info hm]
  exact sqPos_append_mem_iff F hx hj

/-- **Claim** (O&R, §12.3, p. 232), strategies. `sqProfile G σ j` is a behavioral strategy of
the associated game iff every `σⱼ(θⱼ)` is a behavioral strategy of `j` in `Γ`. -/
theorem isBehavioral_sqProfile [Fintype X] [∀ k, Fintype (B k)]
    (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) :
    (sqForm G).IsBehavioral j (sqProfile G σ j) ↔ ∀ t, IsBehavStrategy F j (σ j t) := by
  constructor
  · intro hβ t h hn hj
    obtain ⟨θ0⟩ := sq_nonempty_profiles G
    obtain ⟨x, hx⟩ := hn.2
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp ((mem_sqMovers F).mpr hj)
    have hm : MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r) :=
      (movesAt_sq_iff G).mpr ⟨_, h, x, r, hx, hr, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hβ ((sqForm G).infoOf hm)
    have hv : ∀ b, sqProfile G σ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) =
        σ j t h b := by
      intro b
      rw [sqProfile_infoOf G σ hr hm]
      simp
    refine ⟨fun b => by rw [← hv b]; exact h0 _, fun b hb => ?_, ?_⟩
    · rw [← hv b]
      refine h1 _ fun hmem => hb ?_
      obtain ⟨b', hb', e⟩ := (mem_actionsAt_sq G hx hr hm).mp hmem
      have e' : b = b' := by simpa using e
      rw [e']
      exact hb'
    · rw [sum_sqAct _ j (fun _ => rfl) (fun _ => rfl) fun k b hk => by
        rw [sqProfile_infoOf G σ hr hm]; simp [hk]] at h2
      simpa only [hv] using h2
  · intro hσ S
    obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
    obtain ⟨θ, h, x, r, hx, hj, rfl⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨h0, h1, h2⟩ := hσ (θ j) h (F.form.isNonterminal_iff.mpr ⟨x, hx⟩)
      ((mem_sqMovers F).mp (List.mem_of_getElem? hj))
    have hv := sqProfile_infoOf G σ hj hm
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with θ' | ⟨k, b⟩ | y
      · exact le_rfl
      · rw [hv]
        split_ifs with hk
        · subst hk
          exact h0 b
        · exact le_rfl
      · exact le_rfl
    · rcases a with θ' | ⟨k, b⟩ | y
      · rfl
      · rw [hv]
        split_ifs with hk
        · subst hk
          refine h1 b fun hb => ha ?_
          exact (mem_actionsAt_sq G hx hj hm).mpr ⟨b, hb, rfl⟩
        · rfl
      · rfl
    · rw [sum_sqAct _ j (fun _ => rfl) (fun _ => rfl) fun k b hk => by rw [hv]; simp [hk]]
      simpa [hv] using h2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), strategies. Every behavioral strategy of `j` in the
associated game is `sqProfile G σ j` for some type-indexed strategies `σ`. -/
theorem exists_sqProfile [Fintype X] [∀ k, Fintype (B k)] {j : N}
    (β : (sqForm G).InfoSet j → SqAct Θ X B → ℝ) (hβ : (sqForm G).IsBehavioral j β) :
    ∃ σ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G σ j = β := by
  obtain ⟨θ0⟩ := sq_nonempty_profiles G
  have hmk : ∀ (t : Θ j) (h : List X)
      (hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some j),
      MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h hh.choose hh.choose_spec.choose) :=
    fun t h hh => (movesAt_sq_iff G).mpr ⟨_, h, _, _, hh.choose_spec.choose_spec.1,
      hh.choose_spec.choose_spec.2, rfl⟩
  let σj : Θ j → List X → B j → ℝ := fun t h b =>
    if hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some j then
      β ((sqForm G).infoOf (hmk t h hh)) (Sum.inr (Sum.inl ⟨j, b⟩)) else 0
  refine ⟨update (fun _ _ _ _ => 0) j σj, ?_⟩
  funext S a
  obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, x, r, hx, hj, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hzero := (hβ ((sqForm G).infoOf hm)).2.1
  rcases a with θ' | ⟨k, b⟩ | y
  · refine (hzero _ fun hmem => ?_).symm
    obtain ⟨b, -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
    simp at e
  · rw [sqProfile_infoOf G _ hj hm]
    split_ifs with hk
    · subst hk
      have hh : ∃ x r, h ++ [x] ∈ F.form.H ∧ (sqMovers F h)[r]? = some k := ⟨x, r, hx, hj⟩
      simp only [update_self, σj, hh, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      change (sqForm G).info _ = (sqForm G).info _
      refine (sqForm G).info_eq k _ hm _ ?_
      have hr' := hh.choose_spec.choose_spec
      rw [info_sqPos G hj]
      refine ⟨update θ0 k (θ k), hh.choose, hr'.1, update_self .., ?_⟩
      rw [sq_eq_of_getElem_opt_eq (nodup_sqMovers F h) hr'.2 hj]
    · refine (hzero _ fun hmem => hk ?_).symm
      obtain ⟨b', -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
      exact congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective e))
  · refine (hzero _ fun hmem => ?_).symm
    obtain ⟨b, -, e⟩ := (mem_actionsAt_sq G hx hj hm).mp hmem
    simp at e

/-- The belief system of the associated game given by the common beliefs `µ` and the profile
`σ`: at a history `sqPos θ h x r` of `I(θᵢ, h, r)`, the product `∏_{j ≠ i} µⱼ(h)(θⱼ)` of the
beliefs about the other players' types times the probabilities `σₖ(θₖ)(h)(xₖ)` of the
components already chosen at `h` (what consistency forces inside the block of moves at `h`).
Read from the history: the type profile `sqHead l`, the history `sqX l` of `Γ` and the chosen
components `sqTrail l`. -/
noncomputable def sqBelief (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) (i : N) (_S : (sqForm G).InfoSet i)
    (l : List (SqAct Θ X B)) : ℝ :=
  match sqHead l with
  | some θ => (∏ j ∈ Finset.univ.erase i, μ j (sqX l) (θ j)) *
      ((sqTrail l).map fun e => σ e.1 (θ e.1) (sqX l) e.2).prod
  | none => 0

theorem sqBelief_sqHist_append (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (cs : List ((k : N) × B k)) :
    sqBelief G σ μ i S (sqHist F θ h ++ cs.map fun e => Sum.inr (Sum.inl e)) =
      (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
        (cs.map fun e => σ e.1 (θ e.1) h e.2).prod := by
  unfold sqBelief
  rw [sqHead_sqHist_append]
  simp only
  rw [sqX_append, sqX_sqHist, sqX_map_comp, List.append_nil, sqTrail_append_map_comp,
    sqTrail_sqHist, List.nil_append]

/-- `µ(I(θᵢ, h, r))(sqPos θ' h x' r) = ∏_{j ≠ i} µⱼ(h)(θ'ⱼ) · ∏_{s < r} σₖₛ(θ'ₖₛ)(h)(x'ₖₛ)`. -/
theorem sqBelief_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (x : X) (r : ℕ) :
    sqBelief G σ μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
      (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod := by
  rw [sqPos, sqBlock, ← List.map_take, sqBelief_sqHist_append, sqComps, ← List.map_take,
    List.map_map]
  rfl

theorem sqBelief_sqPos_append (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    (h : List X) (x : X) (r : ℕ) (k : N) (b : B k) :
    sqBelief G σ μ i S (sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, b⟩)]) =
      sqBelief G σ μ i S (sqPos F θ h x r) * σ k (θ k) h b := by
  have e : sqPos F θ h x r ++ [Sum.inr (Sum.inl ⟨k, b⟩)] = sqHist F θ h ++
      (((sqComps F h x).take r ++ ([⟨k, b⟩] : List ((j : N) × B j))).map
        fun e => Sum.inr (Sum.inl e)) := by
    rw [sqPos, sqBlock, ← List.map_take, List.append_assoc, List.map_append]
    rfl
  rw [e, sqPos, sqBlock, ← List.map_take, sqBelief_sqHist_append, sqBelief_sqHist_append,
    List.map_append, List.prod_append]
  simp [mul_assoc]

open Classical in
/-- The histories `sqPos θ' h x' r` (`(h, x') ∈ H`) whose type profile satisfies `p`, as a
finite set (a layer of the block of moves at `h`). -/
noncomputable def sqLayer (hfin : F.form.H.Finite) (p : ((j : N) → Θ j) → Prop) (h : List X)
    (r : ℕ) : Finset (List (SqAct Θ X B)) :=
  (sq_finite G hfin).toFinset.filter fun l =>
    ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ p θ' ∧ l = sqPos F θ' h x' r

theorem mem_sqLayer (hfin : F.form.H.Finite) {p : ((j : N) → Θ j) → Prop} {h : List X}
    {r : ℕ} (hr : r ≤ (sqMovers F h).length) {l : List (SqAct Θ X B)} :
    l ∈ sqLayer G hfin p h r ↔ ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ p θ' ∧ l = sqPos F θ' h x' r := by
  classical
  simp only [sqLayer, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun hl => hl.2, fun hl => ⟨?_, hl⟩⟩
  obtain ⟨θ', x', hx', -, rfl⟩ := hl
  exact sqPos_mem F hx' hr

open Classical in
theorem sqLayer_zero (hfin : F.form.H.Finite) (p : ((j : N) → Θ j) → Prop) {h : List X}
    {x : X} (hx : h ++ [x] ∈ F.form.H) :
    sqLayer G hfin p h 0 = (Finset.univ.filter p).image fun θ' => sqHist F θ' h := by
  ext l
  rw [mem_sqLayer G hfin (Nat.zero_le _), Finset.mem_image]
  constructor
  · rintro ⟨θ', x', -, hp, rfl⟩
    exact ⟨θ', by simpa using hp, (sqPos_zero F θ' h x').symm⟩
  · rintro ⟨θ', hp, rfl⟩
    exact ⟨θ', x, hx, by simpa using hp, (sqPos_zero F θ' h x).symm⟩

open Classical in
theorem sqLayer_succ [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (p : ((j : N) → Θ j) → Prop) {h : List X} {r : ℕ}
    {k : N} (hk : (sqMovers F h)[r]? = some k) :
    sqLayer G hfin p h (r + 1) = (sqLayer G hfin p h r ×ˢ
      Finset.univ.filter fun b => b ∈ F.actionSetOf k h).image
        fun q => q.1 ++ [Sum.inr (Sum.inl ⟨k, q.2⟩)] := by
  have hr := sq_lt_of_getElem_opt_eq_some hk
  ext l
  rw [mem_sqLayer G hfin hr, Finset.mem_image]
  constructor
  · rintro ⟨θ', x', hx', hp, rfl⟩
    refine ⟨(sqPos F θ' h x' r, F.comp k x'), ?_, (sqPos_succ F θ' x' hk).symm⟩
    rw [Finset.mem_product, mem_sqLayer G hfin hr.le, Finset.mem_filter]
    exact ⟨⟨θ', x', hx', hp, rfl⟩, Finset.mem_univ _, x', hx', rfl⟩
  · rintro ⟨⟨l', b⟩, hq, rfl⟩
    rw [Finset.mem_product, mem_sqLayer G hfin hr.le, Finset.mem_filter] at hq
    obtain ⟨⟨θ', x', hx', hp, rfl⟩, -, z, hz, rfl⟩ := hq
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx' hz hk
    refine ⟨θ', y, hy, hp, ?_⟩
    change sqPos F θ' h x' r ++ [Sum.inr (Sum.inl ⟨k, F.comp k z⟩)] = _
    rw [sqPos_congr F θ' hag, ← hyk, ← sqPos_succ F θ' y hk]

omit [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] in
open Classical in
/-- A behavioral strategy sums to one over `Aₖ(h)`. -/
theorem sum_actionSetOf_behav [∀ k, Fintype (B k)] {k : N} {s : List X → B k → ℝ}
    (hs : IsBehavStrategy F k s) {h : List X} (hn : F.form.IsNonterminal h)
    (hk : k ∈ F.players h) :
    ∑ b ∈ Finset.univ.filter (fun b => b ∈ F.actionSetOf k h), s h b = 1 := by
  classical
  obtain ⟨-, h1, h2⟩ := hs h hn hk
  rw [Finset.sum_filter, ← h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rfl
  · exact (h1 b hb).symm

open Classical in
/-- Summing the beliefs over a layer: `∑ = ∑_{θ' : p θ'} ∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` when the `σ`s
are behavioral strategies (the components' probabilities sum to one). -/
theorem sum_sqLayer [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} (S : (sqForm G).InfoSet i)
    (p : ((j : N) → Θ j) → Prop) {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) :
    ∀ r ≤ (sqMovers F h).length, ∑ l ∈ sqLayer G hfin p h r, sqBelief G σ μ i S l =
      ∑ θ' ∈ Finset.univ.filter p, ∏ j ∈ Finset.univ.erase i, μ j h (θ' j) := by
  have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨x, hx⟩
  intro r hr
  induction r with
  | zero =>
    rw [sqLayer_zero G hfin p hx, Finset.sum_image fun θ₁ _ θ₂ _ e => ((sqHist_inj F).mp e).1]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    have e := sqBelief_sqHist_append G σ μ S θ' h []
    simpa using e
  | succ r ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hinj : ∀ q₁ ∈ sqLayer G hfin p h r ×ˢ
        Finset.univ.filter (fun b => b ∈ F.actionSetOf k h),
        ∀ q₂ ∈ sqLayer G hfin p h r ×ˢ Finset.univ.filter (fun b => b ∈ F.actionSetOf k h),
        (q₁.1 ++ [(Sum.inr (Sum.inl ⟨k, q₁.2⟩) : SqAct Θ X B)] =
          q₂.1 ++ [Sum.inr (Sum.inl ⟨k, q₂.2⟩)]) → q₁ = q₂ := by
      intro q₁ _ q₂ _ e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      exact Prod.ext e1 (by simpa using e2)
    rw [sqLayer_succ G hfin p hk, Finset.sum_image hinj, Finset.sum_product, ← ih (by omega)]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨θ', x', -, -, rfl⟩ := (mem_sqLayer G hfin (by omega)).mp hl
    simp only [sqBelief_sqPos_append]
    rw [← Finset.mul_sum, sum_actionSetOf_behav (hσ k (θ' k)) hn
      ((mem_sqMovers F).mp (List.mem_of_getElem? hk)), mul_one]

open Classical in
/-- The histories of `I(θᵢ, h, r)` form the layer of the type profiles `θ'` with `θ'ᵢ = θᵢ`. -/
theorem infoFinset_sq (hfin : F.form.H.Finite) {i : N} {θ : (j : N) → Θ j} {h : List X}
    {x : X} {r : ℕ} (hi : (sqMovers F h)[r]? = some i)
    (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1 =
      sqLayer G hfin (fun θ' => θ' i = θ i) h r := by
  ext l
  rw [mem_infoFinset (hfin := sq_finite G hfin) ((sqForm G).infoOf hm),
    mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le]
  change l ∈ (sqForm G).info _ ↔ _
  rw [info_sqPos G hi]
  rfl

/-- **Claim** (O&R, §12.3, p. 232), beliefs. The common beliefs `µⱼ(h)` (probability measures
at the nonterminal histories) and behavioral strategies `σ` give the belief system
`sqBelief G σ µ` of the associated game (Definition 222.1). -/
theorem isBeliefs_sqBelief [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ)
    (hμ : ∀ j h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) :
    IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelief G σ μ) := by
  classical
  intro i S
  obtain ⟨l, hm, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨x, hx⟩
  refine ⟨fun l hl => ?_, ?_⟩
  · change l ∈ (sqForm G).info _ at hl
    rw [info_sqPos G hi] at hl
    obtain ⟨θ', x', -, -, rfl⟩ := hl
    rw [sqBelief_sqPos]
    refine mul_nonneg (Finset.prod_nonneg fun j _ => (hμ j h hn).1 _) (List.prod_nonneg ?_)
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact (hσ k (θ' k) h hn ((mem_sqMovers F).mp (List.mem_of_mem_take hk))).1 _
  · rw [infoFinset_sq G hfin hi hm, sum_sqLayer G hfin σ hσ μ _ _ hx r
      (sq_lt_of_getElem_opt_eq_some hi).le, Finset.sum_filter, sum_ite_prod_erase (fun j => μ j h) i
      (θ i)]
    exact Finset.prod_eq_one fun j _ => (hμ j h hn).2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), beliefs. Summing `sqBelief G σ µ` over the histories of
`I(θᵢ, h, r)` with the type profile `θ'` (`θ'ᵢ = θᵢ`) gives the book's belief
`∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` about the other players' types, when the `σ`s are behavioral. -/
theorem sum_sqBelief_type [∀ k, Fintype (B k)] (hfin : F.form.H.Finite)
    (σ : (k : N) → Θ k → List X → B k → ℝ) (hσ : ∀ k t, IsBehavStrategy F k (σ k t))
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ θ' : (j : N) → Θ j} {h : List X} {x : X}
    {r : ℕ} (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i)
    (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) (hθ' : θ' i = θ i) :
    ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1).filter
        (fun l => sqHead l = some θ'), sqBelief G σ μ i ((sqForm G).infoOf hm) l =
      ∏ j ∈ Finset.univ.erase i, μ j h (θ' j) := by
  have e : (infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1).filter
      (fun l => sqHead l = some θ') = sqLayer G hfin (fun θ'' => θ'' = θ') h r := by
    rw [infoFinset_sq G hfin hi hm]
    ext l
    rw [Finset.mem_filter, mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le,
      mem_sqLayer G hfin (sq_lt_of_getElem_opt_eq_some hi).le]
    constructor
    · rintro ⟨⟨θ'', x', hx', -, rfl⟩, hh⟩
      rw [sqPos, sqHead_sqHist_append] at hh
      exact ⟨θ'', x', hx', Option.some_injective _ hh, rfl⟩
    · rintro ⟨θ'', x', hx', rfl, rfl⟩
      exact ⟨⟨θ'', x', hx', hθ', rfl⟩, sqHead_sqHist_append F θ'' h _⟩
  rw [e, sum_sqLayer G hfin σ hσ μ _ _ hx r (sq_lt_of_getElem_opt_eq_some hi).le]
  rw [Finset.sum_filter, Finset.sum_eq_single θ']
  · split_ifs with hc
    · rfl
    · exact absurd rfl hc
  · intro b _ hne
    split_ifs with hc
    · exact absurd hc hne
    · rfl
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- **Claim** (O&R, §12.3, p. 232). A candidate `((σᵢ), (µᵢ))` for an equilibrium "is closely
related to an assessment" of the associated game with simultaneous moves: `sqProfile G σ j`
(`j` chooses his component with probability `σⱼ(θⱼ)(h)`) is a behavioral strategy iff every
`σⱼ(θⱼ)` is one; every behavioral strategy of the associated game arises so; and the common
beliefs together with behavioral `σ` give the belief system `sqBelief G σ µ`, whose total weight
on the histories of `I(θᵢ, h, r)` with type profile `θ'` is `∏_{j ≠ i} µⱼ(h)(θ'ⱼ)`. -/
theorem claim_12_3_c_general [Fintype X] [∀ k, Fintype (B k)] (hfin : F.form.H.Finite) :
    (∀ (σ : (k : N) → Θ k → List X → B k → ℝ) j,
      (sqForm G).IsBehavioral j (sqProfile G σ j) ↔ ∀ t, IsBehavStrategy F j (σ j t)) ∧
    (∀ j (β : (sqForm G).InfoSet j → SqAct Θ X B → ℝ), (sqForm G).IsBehavioral j β →
      ∃ σ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G σ j = β) ∧
    (∀ (σ : (k : N) → Θ k → List X → B k → ℝ), (∀ k t, IsBehavStrategy F k (σ k t)) →
      ∀ μ : (k : N) → List X → Θ k → ℝ,
      (∀ j h, F.form.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) →
        IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelief G σ μ)) ∧
    ∀ (σ : (k : N) → Θ k → List X → B k → ℝ) (μ : (k : N) → List X → Θ k → ℝ) i
      (S : (sqForm G).InfoSet i) θ h x r, sqBelief G σ μ i S (sqPos F θ h x r) =
        (∏ j ∈ Finset.univ.erase i, μ j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod :=
  ⟨isBehavioral_sqProfile G, fun _ β hβ => exists_sqProfile G β hβ,
    fun σ hσ μ hμ => isBeliefs_sqBelief G hfin σ hσ μ hμ,
    fun σ μ _ S θ h x r => sqBelief_sqPos G σ μ S θ h x r⟩

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The size of the information sets of the associated game (general form)

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, p. 232: in the associated game the
information set of player `i` after `(θ, h)` is `I(θᵢ, h)`, which has `|Θ₋ᵢ|` members. For the
sequentialised associated game `sqForm G` of `ORPerfectBayesian.AssociatedGeneral` (several
movers after a history), the information set `I(θᵢ, h, r)` of the `r`-th mover `i` at `h` also
records the components already chosen at `h` by the `r` earlier movers, each unseen by `i`.

* `sqCompLists F h M`: the lists of components `⟨k, b⟩` along the movers `M`, with `b ∈ Aₖ(h)`;
  `ncard_sqCompLists`: there are `∏_{k ∈ M} |Aₖ(h)|` of them.
* `exists_take_sqComps`: every such list along the first `r` movers at `h` is the list of the
  first `r` components of some `x ∈ A(h)` (`A(h) = ×ₖ Aₖ(h)`, through `exists_comp_agree`).
* `ncard_info_sq`: `|I(θᵢ, h, r)| = ∏_{j ≠ i} |Θⱼ| · ∏_{s < r} |A_{k_s}(h)|`, where `k_s` is the
  `s`-th mover at `h`; `ncard_info_sq_first`: for the first mover (`r = 0`) this is O&R's
  `|Θ₋ᵢ|`.

## Assumptions

None beyond those of `sqForm G` (`N` and the type sets finite): `Set.ncard` is `0` on infinite
sets, and both sides vanish together when some `Aₖ(h)` is infinite.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- The lists of components `⟨k, b⟩` along the movers `M` with `b ∈ Aₖ(h)`. -/
def sqCompLists (F : SimultaneousGameForm N X B) (h : List X) (M : List N) :
    Set (List ((i : N) × B i)) :=
  {L | L.map Sigma.fst = M ∧ ∀ e ∈ L, e.2 ∈ F.actionSetOf e.1 h}

/-- There are `∏_{k ∈ M} |Aₖ(h)|` lists of components along `M`. -/
theorem ncard_sqCompLists (F : SimultaneousGameForm N X B) (h : List X) (M : List N) :
    (sqCompLists F h M).ncard = (M.map fun k => (F.actionSetOf k h).ncard).prod := by
  induction M with
  | nil =>
    have e : sqCompLists F h [] = {[]} := by
      ext L
      constructor
      · rintro ⟨hL, -⟩
        exact List.map_eq_nil_iff.mp hL
      · rintro rfl
        exact ⟨rfl, by simp⟩
    rw [e, Set.ncard_singleton, List.map_nil, List.prod_nil]
  | cons k M ih =>
    have e : sqCompLists F h (k :: M) =
        (fun p : B k × List ((i : N) × B i) => (⟨k, p.1⟩ : (i : N) × B i) :: p.2) ''
          (F.actionSetOf k h ×ˢ sqCompLists F h M) := by
      ext L
      constructor
      · rintro ⟨hL, hA⟩
        obtain ⟨⟨k', b⟩, L', rfl, hk, hL'⟩ := List.map_eq_cons_iff.mp hL
        obtain rfl : k' = k := hk
        exact ⟨(b, L'), ⟨hA _ List.mem_cons_self,
          hL', fun e he => hA e (List.mem_cons_of_mem _ he)⟩, rfl⟩
      · rintro ⟨⟨b, L'⟩, ⟨hb, hL', hA⟩, rfl⟩
        refine ⟨by simp [hL'], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hb
        · exact hA e he
    have hinj : Injective fun p : B k × List ((i : N) × B i) =>
        (⟨k, p.1⟩ : (i : N) × B i) :: p.2 := by
      rintro ⟨b₁, L₁⟩ ⟨b₂, L₂⟩ e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      exact Prod.ext (sigma_mk_injective e1) e2
    rw [e, Set.ncard_image_of_injective _ hinj, Set.ncard_prod, ih, List.map_cons,
      List.prod_cons]

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The first `r` components of a vector `x' ∈ A(h)` form a list of components along the first
`r` movers at `h`. -/
theorem take_sqComps_mem {h : List X} {x' : X} (hx' : h ++ [x'] ∈ F.form.H) (r : ℕ) :
    (sqComps F h x').take r ∈ sqCompLists F h ((sqMovers F h).take r) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [sqComps, ← List.map_take, List.map_map]
    exact List.map_id' _
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
    exact ⟨x', hx', rfl⟩

/-- Every list of components along the first `r` movers at `h` (each in its `Aₖ(h)`) is the list
of the first `r` components of some `x' ∈ A(h)` (`A(h) = ×ₖ Aₖ(h)`). -/
theorem exists_take_sqComps {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) :
    ∀ r, r ≤ (sqMovers F h).length → ∀ L ∈ sqCompLists F h ((sqMovers F h).take r),
      ∃ x', h ++ [x'] ∈ F.form.H ∧ (sqComps F h x').take r = L := by
  intro r
  induction r with
  | zero =>
    rintro - L ⟨hL, -⟩
    rw [List.take_zero, List.map_eq_nil_iff] at hL
    exact ⟨x, hx, by rw [hL, List.take_zero]⟩
  | succ r ih =>
    intro hr L ⟨hL, hA⟩
    have hrl : r < (sqMovers F h).length := hr
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F h)[r]? = some k := ⟨_, List.getElem?_eq_getElem hrl⟩
    rw [List.take_add_one, hk, Option.toList_some] at hL
    obtain ⟨L₀, L₁, rfl, hL₀, hL₁⟩ := List.map_eq_append_iff.mp hL
    obtain ⟨⟨k', b⟩, rfl, hk'⟩ := List.map_eq_singleton_iff.mp hL₁
    have hk'' : k' = k := hk'
    subst hk''
    obtain ⟨x₀, hx₀, e₀⟩ := ih (Nat.le_of_succ_le hr) L₀
      ⟨hL₀, fun e he => hA e (List.mem_append_left _ he)⟩
    obtain ⟨z, hz, hzb⟩ := hA ⟨k', b⟩ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨y, hy, hag, hyk⟩ := exists_comp_agree F hx₀ hz hk
    refine ⟨y, hy, ?_⟩
    have hc : (sqComps F h y)[r]? = some ⟨k', F.comp k' y⟩ := by
      rw [sqComps, List.getElem?_map, hk]
      rfl
    rw [List.take_add_one, hc, Option.toList_some, hyk, ← e₀,
      show F.comp k' z = b from hzb,
      (take_sqComps_eq_iff F).mpr fun j hj => (hag j hj).symm]

variable [DecidableEq N] [∀ i, Fintype (Θ i)] {F} (G : BEGOA F Θ)

/-- The information set `I(θᵢ, h, r)` of the `r`-th mover `i` at `h` is the image of the type
profiles `θ'` with `θ'ᵢ = θᵢ` and the lists of components along the earlier movers. -/
theorem info_sqPos_eq_image {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i) :
    (sqForm G).info (sqPos F θ h x r) =
      (fun p : ((j : N) → Θ j) × List ((j : N) × B j) =>
        sqHist F p.1 h ++ p.2.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B)) ''
        ({θ' | θ' i = θ i} ×ˢ sqCompLists F h ((sqMovers F h).take r)) := by
  rw [info_sqPos G hi]
  ext l
  constructor
  · rintro ⟨θ', x', hx', hθ, rfl⟩
    refine ⟨(θ', (sqComps F h x').take r), ⟨hθ, take_sqComps_mem F hx' r⟩, ?_⟩
    simp only [sqPos, sqBlock, ← List.map_take]
  · rintro ⟨⟨θ', L⟩, ⟨hθ, hL⟩, rfl⟩
    obtain ⟨x', hx', e⟩ :=
      exists_take_sqComps F hx r (sq_lt_of_getElem_opt_eq_some hi).le L hL
    refine ⟨θ', x', hx', hθ, ?_⟩
    simp only [sqPos, sqBlock, ← List.map_take, e]

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The information set
`I(θᵢ, h, r)` of the `r`-th mover `i` at `h` (`(h, x) ∈ H`) has
`∏_{j ≠ i} |Θⱼ| · ∏_{s < r} |A_{k_s}(h)|` members: the types of the other players times the
action sets `A_{k_s}(h)` of the movers `k_s` before `i` at `h`, whose choices `i` does not see. -/
theorem ncard_info_sq {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[r]? = some i) :
    ((sqForm G).info (sqPos F θ h x r)).ncard =
      (∏ j ∈ Finset.univ.erase i, Fintype.card (Θ j)) *
        (((sqMovers F h).take r).map fun k => (F.actionSetOf k h).ncard).prod := by
  classical
  have hinj : Injective fun p : ((j : N) → Θ j) × List ((j : N) × B j) =>
      sqHist F p.1 h ++ p.2.map fun e => (Sum.inr (Sum.inl e) : SqAct Θ X B) := by
    rintro ⟨θ₁, L₁⟩ ⟨θ₂, L₂⟩ e
    have e1 := congrArg sqHead e
    have e2 := congrArg sqTrail e
    rw [sqHead_sqHist_append, sqHead_sqHist_append] at e1
    rw [sqTrail_append_map_comp, sqTrail_append_map_comp, sqTrail_sqHist,
      sqTrail_sqHist, List.nil_append, List.nil_append] at e2
    exact Prod.ext (Option.some_injective _ e1) e2
  rw [info_sqPos_eq_image G hx hi, Set.ncard_image_of_injective _ hinj, Set.ncard_prod,
    ncard_sqCompLists]
  congr 1
  have hs : {θ' : (j : N) → Θ j | θ' i = θ i} =
      ↑(Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i) := by
    ext
    simp
  rw [hs, Set.ncard_coe_finset]
  have key : ((Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i).card : ℝ) =
      ∏ j ∈ Finset.univ.erase i, (Fintype.card (Θ j) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have := sum_ite_prod_erase (fun j (_ : Θ j) => (1 : ℝ)) i (θ i)
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun θ' _ => by split_ifs <;> simp
  exact_mod_cast key

/-- **Claim** (O&R, §12.3, p. 232), for simultaneous moves. The information set
`I(θᵢ, h)` of the first mover `i` at `h` (`(h, x) ∈ H`) has `|Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|` members,
as in O&R's associated game. -/
theorem ncard_info_sq_first {θ : (i : N) → Θ i} {h : List X} {x : X} {i : N}
    (hx : h ++ [x] ∈ F.form.H) (hi : (sqMovers F h)[0]? = some i) :
    ((sqForm G).info (sqHist F θ h)).ncard = ∏ j ∈ Finset.univ.erase i, Fintype.card (Θ j) := by
  rw [← sqPos_zero F θ h x, ncard_info_sq G hx hi, List.take_zero, List.map_nil,
    List.prod_nil, mul_one]

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payoffs, outcomes and Bayes' rule in the associated game with simultaneous moves

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, pp. 232-233, for a general game form
`Γ = F : SimultaneousGameForm N X B` (several movers after a history), with the sequentialised
associated game `sqForm G` of `ORPerfectBayesian.AssociatedGeneral`.

* **Payoffs.** `sqPayoff G`: `uⱼ(θ, z)` at the terminal history `sqHist θ z` (`liftPayoff_sq`);
  the terminal histories of `sqForm G` are the `sqHist θ z`, `z ∈ Z` (`sq_termSet`).
* **Path probabilities.** `pathProb_sq`: under `sqProfile G σ` the probability of the moves from
  `sqHist θ h` to `sqHist θ (h, y)` is the probability `stepsProb` of `y` after `h` under
  `(σⱼ(θⱼ))ⱼ`; `pathProb_sqPos`: to the node at which the first `r` movers at `(h, y)` have
  chosen their components of `x`, times their probabilities.
* **Outcomes.** `behavOutcome_sq`: `O(β)(sqHist θ h) = ∏ᵢ pᵢ(θᵢ) · P(h | σ(θ))`;
  `behavOutcome_sqPos` inside the block of moves at `h`.
* **Conditional expected payoffs.** `condExpPayoff_sq`: at every information set `I(θᵢ, h, r)`,
  with the beliefs `sqBelief G σ µ`, player `i`'s conditional expected payoff (project 11's
  `condExpPayoff`) is type `θᵢ`'s payoff `typePayoff` of Definition 232.1;
  `condExpPayoff_sq_dev`: the same after `i` switches to `σ'ᵢ` (the value is `typePayoff` of
  `σ'ᵢ(θᵢ)`).
* **Bayes' rule.** `sqBelief_eq_bayes`: on an information set reached with positive probability,
  if `µ` is the Bayes posterior of the types (`sqTypeWeight`), the beliefs `sqBelief G σ µ` are
  the Bayes beliefs `O(β)(l) / ∑_{l' ∈ I} O(β)(l')`.

## Assumptions

The action set `X`, the component sets `B k` and the type sets are finite and have decidable
equality (`Fintype`/`DecidableEq`), so that the actions `SqAct Θ X B` of the associated game are
(project 11's results need `[Fintype A] [DecidableEq A]`); `N` is finite with decidable
equality; `Γ` is finite (`hfin : F.form.H.Finite`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-! ### Encoding lemmas -/

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The moves playing `h ++ y` after `g`: those playing `h`, then those playing `y`. -/
theorem sqSteps_append_list :
    ∀ (g h y : List X), (sqSteps F g (h ++ y) : List (SqAct Θ X B)) =
      sqSteps F g h ++ sqSteps F (g ++ h) y
  | g, [], y => by simp [sqSteps]
  | g, x :: t, y => by
    simp [sqSteps, sqSteps_append_list (g ++ [x]) t y, List.append_assoc]

theorem sqHist_append_list (θ : (i : N) → Θ i) (h y : List X) :
    sqHist F θ (h ++ y) = sqHist F θ h ++ sqSteps F h y := by
  simp [sqHist, sqSteps_append_list]

theorem sqHist_prefix (θ : (i : N) → Θ i) (h y : List X) :
    sqHist F θ h <+: sqHist F θ (h ++ y) :=
  ⟨_, (sqHist_append_list F θ h y).symm⟩

theorem sqHist_prefix_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqHist F θ h <+: sqPos F θ h x r :=
  List.prefix_append _ _

theorem sqPos_prefix_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) {r r' : ℕ} (hr : r ≤ r') :
    sqPos F θ h x r <+: sqPos F θ h x r' := by
  rw [sqPos, sqPos, List.prefix_append_right_inj]
  have e : (sqBlock F h x : List (SqAct Θ X B)).take r =
      ((sqBlock F h x).take r').take r := by
    rw [List.take_take, min_eq_left hr]
  rw [e]
  exact List.take_prefix _ _

theorem sqPos_prefix_sqHist_append (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqPos F θ h x r <+: sqHist F θ (h ++ [x]) := by
  rw [sqHist_append]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  rw [sqPos, List.prefix_append_right_inj]
  exact List.take_prefix _ _

/-- A history `sqPos θ'' h x r` that is an initial segment of `sqHist θ' z` has the type profile
`θ'` and `h` is an initial segment of `z`. -/
theorem sqPos_prefix_sqHist {θ'' θ' : (i : N) → Θ i} {h z : List X} {x : X} {r : ℕ}
    (hp : sqPos F θ'' h x r <+: sqHist F θ' z) : θ'' = θ' ∧ h <+: z := by
  refine ⟨?_, ?_⟩
  · have hp' := hp
    simp only [sqPos, sqHist, List.cons_append, List.cons_prefix_cons, Sum.inl.injEq] at hp'
    exact hp'.1
  · have hp' := hp.filterMap sqXOf
    have e1 : (sqPos F θ'' h x r).filterMap sqXOf = h := sqX_sqPos F θ'' h x r
    have e2 : (sqHist F θ' z).filterMap sqXOf = z := sqX_sqHist F θ' z
    rw [e1, e2] at hp'
    exact hp'

/-- Every node `sqPos θ h x r` (`(h, x) ∈ H`, `r ≤ |P(h)|`) has a successor. -/
theorem exists_sqPos_append {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hx : h ++ [x] ∈ F.form.H) (hr : r ≤ (sqMovers F h).length) :
    ∃ a, sqPos F θ h x r ++ [a] ∈ sqH Θ F := by
  rcases hk : (sqMovers F h)[r]? with _ | k
  · have e : r = (sqMovers F h).length := le_antisymm hr (List.getElem?_eq_none_iff.mp hk)
    subst e
    exact ⟨_, (sqPos_full_append_mem F hx).mpr rfl⟩
  · exact ⟨_, (sq_append_mem F).mpr (Or.inr (Or.inl ⟨θ, h, x, r, k, hx, hk, rfl, rfl⟩))⟩

/-- `sqHist θ h` is terminal in the associated game iff `h` is terminal in `Γ`. -/
theorem sq_isFiniteTerminal_iff {θ : (i : N) → Θ i} {h : List X} :
    (sqExt Θ F).IsFiniteTerminal (sqHist F θ h) ↔ F.form.IsFiniteTerminal h := by
  constructor
  · rintro ⟨hm, hno⟩
    refine ⟨(sqHist_mem F).mp hm, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := exists_sqPos_append F (θ := θ) hx (Nat.zero_le _)
    rw [sqPos_zero] at ha
    exact hno a ha
  · rintro ⟨hm, hno⟩
    refine ⟨(sqHist_mem F).mpr hm, fun a ha => ?_⟩
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', g, x, r, k, hx, -, e, -⟩ |
      ⟨θ', g, x, hx, e, -⟩
    · simp [sqHist] at e
    · have e2 := congrArg sqX e
      rw [sqX_sqHist, sqX_sqPos] at e2
      subst e2
      exact hno x hx
    · have e2 := congrArg sqX e
      rw [sqX_sqHist, sqX_sqPos] at e2
      subst e2
      exact hno x hx

/-- The product of the movers' probabilities of their components, in mover order, is
`moveProb`. -/
theorem prod_sqMovers (s : (j : N) → List X → B j → ℝ) (h : List X) (x : X) :
    ((sqMovers F h).map fun k => s k h (F.comp k x)).prod = moveProb F s h x := by
  rw [sqMovers, Finset.prod_map_toList]
  rfl

/-! ### Payoffs and terminal histories -/

variable [DecidableEq N] [∀ i, Fintype (Θ i)] {F} (G : BEGOA F Θ)

theorem sq_h0 : (sqForm G).base.form.IsNonterminal [] :=
  ((isChanceHistory_sq_iff G).mpr (Or.inl rfl)).1

/-- The payoffs of the associated game: `uⱼ(θ, z)` at the terminal history `sqHist θ z` (read
from the history: the type profile `sqHead` and the history `sqX` of `Γ`). -/
noncomputable def sqPayoff : N → (sqForm G).base.form.Terminal → ℝ := fun j zz =>
  Sum.elim (fun l => match sqHead l with
    | some θ => G.payoff j θ (sqX l)
    | none => 0) (fun _ => 0) zz.1

theorem liftPayoff_sq (j : N) {θ : (i : N) → Θ i} {z : List X}
    (hz : F.form.IsFiniteTerminal z) :
    (sqForm G).base.liftPayoff (sqPayoff G j) (sqHist F θ z) = G.payoff j θ z := by
  have hz' : (sqForm G).base.form.IsFiniteTerminal (sqHist F θ z) :=
    (sq_isFiniteTerminal_iff F).mpr hz
  have e1 : sqHead (sqHist F θ z) = some θ := rfl
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte]
  simp only [sqPayoff, Sum.elim_inl, e1, sqX_sqHist]

/-- The terminal histories of the associated game are the `sqHist θ z`, `z` terminal in `Γ`. -/
theorem sq_isFiniteTerminal_cases {l : List (SqAct Θ X B)}
    (hl : (sqForm G).base.form.IsFiniteTerminal l) :
    ∃ θ z, F.form.IsFiniteTerminal z ∧ l = sqHist F θ z := by
  rcases hl.1 with rfl | ⟨θ, z, -, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩
  · obtain ⟨a, ha⟩ := (sq_h0 G).2
    exact absurd ha (hl.2 a)
  · exact ⟨θ, z, (sq_isFiniteTerminal_iff F).mp hl, rfl⟩
  · obtain ⟨a, ha⟩ := exists_sqPos_append F (θ := θ) hx hr
    exact absurd ha (hl.2 a)

variable [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] (hfin : F.form.H.Finite)

omit [Fintype X] [∀ k, Fintype (B k)] in
/-- The terminal histories of the associated game are the `sqHist θ z`, `z ∈ Z`. -/
theorem sq_termSet :
    (sqForm G).termSet (sq_finite G hfin) =
      (Finset.univ ×ˢ termSet F hfin).image fun p => sqHist F p.1 p.2 := by
  ext zz
  rw [(sqForm G).mem_termSet (sq_finite G hfin), Finset.mem_image]
  constructor
  · intro hz
    obtain ⟨θ, z, hz', rfl⟩ := sq_isFiniteTerminal_cases G hz
    exact ⟨(θ, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_termSet _ hfin).mpr hz'⟩,
      rfl⟩
  · rintro ⟨⟨θ, z⟩, hp, rfl⟩
    exact (sq_isFiniteTerminal_iff F).mpr ((mem_termSet _ hfin).mp (Finset.mem_product.mp hp).2)

/-! ### Path probabilities -/

/-- Inside the block of moves at `g`: from any `l₀` before the node of the `r₀`-th mover, the
probability of reaching the node of the `r`-th mover gains the factors `σₖ(θₖ)(g)(xₖ)` of the
movers `k` in positions `r₀, …, r - 1`. -/
theorem pathProb_sqPos_of (σ : (k : N) → Θ k → List X → B k → ℝ) {l₀ : List (SqAct Θ X B)}
    (θ : (i : N) → Θ i) {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) {r₀ : ℕ}
    (hl₀ : l₀ <+: sqPos F θ g x r₀) :
    ∀ r, r₀ ≤ r → r ≤ (sqMovers F g).length →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
          (sqPos F θ g x r) =
        pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
            (sqPos F θ g x r₀) *
          ((((sqMovers F g).take r).drop r₀).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  intro r hr₀
  induction r, hr₀ using Nat.le_induction with
  | base =>
    intro _
    rw [List.drop_eq_nil_of_le (List.length_take_le _ _), List.map_nil, List.prod_nil,
      mul_one]
  | succ r hr₀ ih =>
    intro hr
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F g)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm : MovesAt (sqForm G).base k (sqPos F θ g x r) :=
      (movesAt_sq_iff G).mpr ⟨θ, g, x, r, hx, hk, rfl⟩
    have hpre : l₀ <+: sqPos F θ g x r := hl₀.trans (sqPos_prefix_sqPos F θ g x hr₀)
    have hlen : r₀ ≤ ((sqMovers F g).take r).length := by
      rw [List.length_take]
      omega
    rw [sqPos_succ F θ x hk, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      behavAt_sqProfile G σ hk hm, ih (by omega), List.take_add_one, hk, Option.toList_some,
      List.drop_append_of_le_length hlen, List.map_append, List.prod_append, mul_assoc]
    simp

/-- From any `l₀` before `sqHist θ g`, the moves playing `y` after `g` have the probability
`stepsProb` of `y` after `g` under `(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_sqHist_of (σ : (k : N) → Θ k → List X → B k → ℝ) {l₀ : List (SqAct Θ X B)}
    (θ : (i : N) → Θ i) {g : List X} (hl₀ : l₀ <+: sqHist F θ g) :
    ∀ y, g ++ y ∈ F.form.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
          (sqHist F θ (g ++ y)) =
        pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
            (sqHist F θ g) * stepsProb F (fun j => σ j (θ j)) g y := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, stepsProb_nil, mul_one]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : g ++ y ∈ F.form.H := F.form.mem_of_append_mem _ [x] hy
    have hpre0 : l₀ <+: sqHist F θ (g ++ y) := hl₀.trans (sqHist_prefix F θ g y)
    have hpre : l₀ <+: sqHist F θ (g ++ y) ++ sqBlock F (g ++ y) x :=
      hpre0.trans (List.prefix_append _ _)
    have hc : (sqForm G).base.IsChanceHistory (sqHist F θ (g ++ y) ++ sqBlock F (g ++ y) x) :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, g ++ y, x, hy, rfl⟩)
    have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hy hc]
      simp
    rw [← List.append_assoc, sqHist_append, pathProb_append_chance _ _ _ _ _ hpre hc, hch,
      mul_one, ← sqPos_full, pathProb_sqPos_of G hfin σ θ hy (r₀ := 0)
        (by rw [sqPos_zero]; exact hpre0) _ (Nat.zero_le _) le_rfl, sqPos_zero, ih hy',
      List.drop_zero, List.take_length, prod_sqMovers, stepsProb_append, mul_assoc]

/-- **Path probabilities in the associated game.** Under `sqProfile G σ`, the probability of
the moves from `sqHist θ h` to `sqHist θ (h, y)` is the probability of `y` after `h` under
`(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_sq (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i) (h : List X) :
    ∀ y, h ++ y ∈ F.form.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqHist F θ h) (sqHist F θ (h ++ y)) =
        stepsProb F (fun j => σ j (θ j)) h y := by
  intro y hy
  rw [pathProb_sqHist_of G hfin σ θ (List.prefix_refl _) y hy, pathProb_self, one_mul]

/-- **Path probabilities in the associated game**, inside a block: the probability of the moves
from `sqHist θ h` to the node at which the first `r` movers at `(h, y)` have chosen their
components of `x` is `P(y | h) · ∏_{s < r} σₖₛ(θₖₛ)(h, y)(xₖₛ)`. -/
theorem pathProb_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    (h y : List X) (x : X) (hx : h ++ y ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F (h ++ y)).length) :
    pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqHist F θ h) (sqPos F θ (h ++ y) x r) =
      stepsProb F (fun j => σ j (θ j)) h y *
        (((sqMovers F (h ++ y)).take r).map fun k => σ k (θ k) (h ++ y) (F.comp k x)).prod := by
  have hpre : sqHist F θ h <+: sqPos F θ (h ++ y) x 0 := by
    rw [sqPos_zero]
    exact sqHist_prefix F θ h y
  rw [pathProb_sqPos_of G hfin σ θ hx hpre r (Nat.zero_le _) hr, sqPos_zero,
    pathProb_sq G hfin σ θ h y (F.form.mem_of_append_mem _ [x] hx), List.drop_zero]

/-- From the node of the `r`-th mover at `g` to `sqHist θ (g, x)`: the probabilities of the
components of `x` of the movers in positions `r, r + 1, …`. -/
theorem pathProb_sqPos_sqHist (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F g).length) :
    pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ g x r) (sqHist F θ (g ++ [x])) =
      (((sqMovers F g).drop r).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  have hpre : sqPos F θ g x r <+: sqHist F θ g ++ sqBlock F g x := by
    rw [← sqPos_full]
    exact sqPos_prefix_sqPos F θ g x hr
  have hc : (sqForm G).base.IsChanceHistory (sqHist F θ g ++ sqBlock F g x) :=
    (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, g, x, hx, rfl⟩)
  have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
    change ((sqBase G).chance _ hc _).toReal = 1
    rw [sqBase_chance_assembly G hx hc]
    simp
  rw [sqHist_append, pathProb_append_chance _ _ _ _ _ hpre hc, hch, mul_one, ← sqPos_full,
    pathProb_sqPos_of G hfin σ θ hx (List.prefix_refl _) _ hr le_rfl, pathProb_self, one_mul,
    List.take_length]

/-! ### Outcomes -/

/-- Inside the block of moves at `g`: `O(β)` gains the factors `σₖ(θₖ)(g)(xₖ)` of the first `r`
movers. -/
theorem behavOutcome_sqPos_of (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) :
    ∀ r ≤ (sqMovers F g).length,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqPos F θ g x r) =
        (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
            (sqHist F θ g) *
          (((sqMovers F g).take r).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  intro r hr
  induction r with
  | zero => rw [sqPos_zero, List.take_zero, List.map_nil, List.prod_nil, mul_one]
  | succ r ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F g)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm : MovesAt (sqForm G).base k (sqPos F θ g x r) :=
      (movesAt_sq_iff G).mpr ⟨θ, g, x, r, hx, hk, rfl⟩
    rw [sqPos_succ F θ x hk, (sqForm G).behavOutcome_append_movesAt _ _ _ _ hm,
      behavAt_sqProfile G σ hk hm, ih (by omega), List.take_add_one, hk, Option.toList_some,
      List.map_append, List.prod_append, mul_assoc]
    simp

/-- **Probability of a history of the associated game**: `O(β)(sqHist θ h) = ∏ᵢ pᵢ(θᵢ) ×
P(h | (σⱼ(θⱼ))ⱼ)` for `β = sqProfile G σ`. -/
theorem behavOutcome_sq (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i) :
    ∀ h, h ∈ F.form.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqHist F θ h) =
        G.jointPrior θ * stepsProb F (fun j => σ j (θ j)) [] h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (sqForm G).base.IsChanceHistory [] := (isChanceHistory_sq_iff G).mpr (Or.inl rfl)
    have hch : ((sqForm G).base.chance [] hc (Sum.inl θ)).toReal = G.jointPrior θ := by
      change ((sqBase G).chance [] hc _).toReal = _
      rw [sqBase_chance_nil G hc θ, ENNReal.toReal_ofReal (G.jointPrior_pos θ).le]
    rw [sqHist_nil, (sqForm G).behavOutcome_append_chance _ _ _ _ hc,
      ImperfectGameForm.behavOutcome_nil, hch, stepsProb_nil]
    ring
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    have hc : (sqForm G).base.IsChanceHistory (sqHist F θ h ++ sqBlock F h x) :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
    have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hx hc]
      simp
    rw [sqHist_append, (sqForm G).behavOutcome_append_chance _ _ _ _ hc, hch, mul_one,
      ← sqPos_full, behavOutcome_sqPos_of G hfin σ θ hx _ le_rfl, ih hh, List.take_length,
      prod_sqMovers, stepsProb_append, List.nil_append, mul_assoc]

/-- **Probability of a history of the associated game**, inside a block:
`O(β)(sqPos θ h x r) = ∏ᵢ pᵢ(θᵢ) · P(h | σ(θ)) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)`. -/
theorem behavOutcome_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F h).length) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ h x r) =
      G.jointPrior θ * stepsProb F (fun j => σ j (θ j)) [] h *
        (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod := by
  rw [behavOutcome_sqPos_of G hfin σ θ hx r hr,
    behavOutcome_sq G hfin σ θ h (F.form.mem_of_append_mem h [x] hx)]

/-! ### Conditional expected payoffs -/

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] in
/-- Replacing `σᵢ` by `σ'ᵢ` replaces `i`'s strategy in `sqProfile G σ` by `sqProfile G σ' i`. -/
theorem sqProfile_update (σ σ' : (k : N) → Θ k → List X → B k → ℝ) (i : N) :
    update (sqProfile G σ) i (sqProfile G σ' i) = sqProfile G (update σ i (σ' i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    unfold sqProfile
    simp only [update_self]
  · simp only [update_of_ne hj]
    unfold sqProfile
    simp only [update_of_ne hj]

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] in
/-- The beliefs at the histories of `I(θᵢ, h, r)` do not involve `σᵢ` (only the earlier movers at
`h` have chosen components). -/
theorem sqBelief_update (σ : (k : N) → Θ k → List X → B k → ℝ) (μ : (k : N) → List X → Θ k → ℝ)
    {i : N} (τ : Θ i → List X → B i → ℝ) (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    {h : List X} (x : X) {r : ℕ} (hi : (sqMovers F h)[r]? = some i) :
    sqBelief G (update σ i τ) μ i S (sqPos F θ h x r) = sqBelief G σ μ i S (sqPos F θ h x r) := by
  rw [sqBelief_sqPos, sqBelief_sqPos]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have hki : k ≠ i := fun e => sq_not_mem_take_of_getElem_opt (nodup_sqMovers F h) hi (e ▸ hk)
  rw [update_of_ne hki]

/-- **Expected payoffs in the associated game**, with a deviation. At `I(θᵢ, h, r)`, with the
beliefs `sqBelief G σ µ`, player `i`'s conditional expected payoff (project 11's
`condExpPayoff`, O&R p. 223) from the profile `sqProfile G σ` in which `i` uses `σ'ᵢ` instead of
`σᵢ` is type `θᵢ`'s expected payoff `typePayoff` from `O(σ₋ᵢ, σ'ᵢ(θᵢ), µ₋ᵢ | h)`
(Definition 232.1). -/
theorem condExpPayoff_sq_update (σ σ' : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G (update σ i (σ' i))) (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ' i (θ i)) (θ i) h := by
  have hNA := (sq_hasPerfectRecall G).noAbsentMindedness
  set σ'' := update σ i (σ' i) with hσ''
  obtain ⟨xh, hxh⟩ : ∃ y, h ++ [y] ∈ F.form.H := by
    obtain ⟨θa, h', x', r', hx', -, e⟩ := (movesAt_sq_iff G).mp hm
    have e2 := congrArg sqX e
    rw [sqX_sqPos, sqX_sqPos] at e2
    exact ⟨x', e2 ▸ hx'⟩
  have hS : ∀ l, l ∈ ((sqForm G).infoOf hm).1 ↔
      ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' i = θ i ∧ l = sqPos F θ' h x' r := by
    intro l
    change l ∈ (sqForm G).info (sqPos F θ h x r) ↔ _
    rw [info_sqPos G hi]
    rfl
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  unfold condExpPayoff typePayoff
  rw [sq_termSet G hfin, Finset.sum_image fun p _ q _ e => by
    obtain ⟨e1, e2⟩ := (sqHist_inj F).mp e
    exact Prod.ext e1 e2, Finset.sum_product]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  unfold expectFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := (mem_termSet _ hfin).mp hz
  rw [liftPayoff_sq G i hzT]
  by_cases hc : θ' i = θ i ∧ h <+: z
  · obtain ⟨hθ, y, rfl⟩ := hc
    rcases y with _ | ⟨w, rest⟩
    · rw [List.append_nil] at hzT
      exact absurd hxh (hzT.2 xh)
    have ez : h ++ w :: rest = h ++ [w] ++ rest := by simp
    have hzH : h ++ [w] ++ rest ∈ F.form.H := ez ▸ hzT.1
    have hw : h ++ [w] ∈ F.form.H := F.form.mem_of_append_mem _ rest hzH
    have hmem : sqPos F θ' h w r ∈ ((sqForm G).infoOf hm).1 :=
      (hS _).mpr ⟨θ', w, hw, hθ, rfl⟩
    have hpre : sqPos F θ' h w r <+: sqHist F θ' (h ++ w :: rest) := by
      rw [ez]
      exact (sqPos_prefix_sqHist_append F θ' h w r).trans (sqHist_prefix F θ' _ rest)
    have hdev : devProfile σ θ' i (σ' i (θ i)) = fun j => σ'' j (θ' j) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [devProfile_self, hσ'', update_self, hθ]
      · rw [devProfile_of_ne σ θ' _ hj, hσ'', update_of_ne hj]
    have hsplit : ((sqMovers F h).map fun k => σ'' k (θ' k) h (F.comp k w)).prod =
        (((sqMovers F h).take r).map fun k => σ'' k (θ' k) h (F.comp k w)).prod *
          (((sqMovers F h).drop r).map fun k => σ'' k (θ' k) h (F.comp k w)).prod := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ hmem hpre, ← sqBelief_update G σ μ (σ' i) _ θ' w hi,
      sqBelief_sqPos, ez, pathProb_sqHist_of G hfin σ'' θ'
        (sqPos_prefix_sqHist_append F θ' h w r) rest hzH,
      pathProb_sqPos_sqHist G hfin σ'' θ' hw hr, ← ez, outcomeAt_append, hdev, stepsProb_cons,
      ← prod_sqMovers F _ h w, hsplit]
    simp only [othersWeight, hθ, ↓reduceIte]
    ring
  · rw [condOutcome_of_no_prefix]
    · by_cases hθ : θ' i = θ i
      · have hz' : ¬ h <+: z := fun hz' => hc ⟨hθ, hz'⟩
        rw [outcomeAt_of_not_prefix _ _ hz']
        simp
      · simp [othersWeight, hθ]
    · intro l hl hpre
      obtain ⟨θ'', x'', -, hθ'', rfl⟩ := (hS l).mp hl
      obtain ⟨rfl, hpz⟩ := sqPos_prefix_sqHist F hpre
      exact hc ⟨hθ'', hpz⟩

/-- **Expected payoffs in the associated game.** At every information set `I(θᵢ, h, r)` of the
`r`-th mover `i` at `h`, with the beliefs `sqBelief G σ µ` (claim 12.3.c), player `i`'s
conditional expected payoff (project 11's `condExpPayoff`, O&R p. 223) from the profile
`sqProfile G σ` is type `θᵢ`'s expected payoff `typePayoff` from `O(σ₋ᵢ, σᵢ(θᵢ), µ₋ᵢ | h)`
(Definition 232.1). -/
theorem condExpPayoff_sq (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ i (θ i)) (θ i) h := by
  have e := condExpPayoff_sq_update G hfin σ σ μ hi hm
  rwa [update_eq_self] at e

/-- **Expected payoffs in the associated game**, after a deviation of `i` to the strategy
`sqProfile G σ' i` (any type-indexed `σ'ᵢ`): the value at `I(θᵢ, h, r)` is type `θᵢ`'s payoff
`typePayoff` of `σ'ᵢ(θᵢ)` (what sequential rationality compares). -/
theorem condExpPayoff_sq_dev (σ σ' : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (update (sqProfile G σ) i (sqProfile G σ' i)) (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ' i (θ i)) (θ i) h := by
  rw [sqProfile_update]
  exact condExpPayoff_sq_update G hfin σ σ' μ hi hm

/-! ### Bayes' rule -/

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] [DecidableEq N] [∀ i, Fintype (Θ i)] in
/-- The probability of `h` under `(σⱼ(θⱼ))ⱼ` is the product of the players' likelihoods
`Lⱼ(θⱼ, h)` (the movers randomise independently). -/
theorem stepsProb_eq_prod_typeLikelihood (σ : (k : N) → Θ k → List X → B k → ℝ)
    (θ : (j : N) → Θ j) (h : List X) :
    stepsProb F (fun j => σ j (θ j)) [] h = ∏ j, typeLikelihood F σ j (θ j) h := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp [stepsProb_nil, typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    rw [stepsProb_append, List.nil_append, ih]
    simp only [typeLikelihood_append, Finset.prod_mul_distrib]
    congr 1
    unfold moveProb movers
    rw [Finset.prod_filter]

/-- The weight `pⱼ(t) Lⱼ(t, h)` of type `t` of player `j` after `h` (the numerator of the
Bayes posterior). -/
noncomputable def sqTypeWeight (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (h : List X)
    (t : Θ j) : ℝ :=
  G.prior j t * typeLikelihood F σ j t h

omit [Fintype X] [DecidableEq X] [∀ k, DecidableEq (B k)] [∀ i, DecidableEq (Θ i)]
  [DecidableEq N] [Fintype N] in
theorem sqTypeWeight_nonneg (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (j : N) {h : List X} (hh : h ∈ F.form.H)
    (t : Θ j) : 0 ≤ sqTypeWeight G σ j h t :=
  mul_nonneg (G.prior_pos j t).le (typeLikelihood_nonneg _ σ j (hσ j) t h hh)

/-- `O(β)(sqPos θ' h x' r) = wᵢ(θ'ᵢ) · sqBelief(w)`: the probability of a history of
`I(θᵢ, h, r)` is `i`'s type weight times the belief formula with the type weights in place of
`µ`. -/
theorem behavOutcome_sqPos_eq_weight (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    (S : (sqForm G).InfoSet i) (θ' : (j : N) → Θ j) {h : List X} {x' : X}
    (hx' : h ++ [x'] ∈ F.form.H) {r : ℕ} (hr : r ≤ (sqMovers F h).length) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ' h x' r) =
      sqTypeWeight G σ i h (θ' i) *
        sqBelief G σ (fun k g t => sqTypeWeight G σ k g t) i S (sqPos F θ' h x' r) := by
  rw [behavOutcome_sqPos G hfin σ θ' hx' hr, sqBelief_sqPos, stepsProb_eq_prod_typeLikelihood,
    BEGOA.jointPrior, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [sqTypeWeight]
  ring

/-- **Bayes' rule in the associated game.** If the `σⱼ` are behavioral strategies and the beliefs
are the Bayes posteriors `pⱼ(t) Lⱼ(t, h) / ∑ pⱼ Lⱼ` at every history reached with positive
probability, then at every information set `I(θᵢ, h, r)` reached with positive probability the
beliefs `sqBelief G σ µ` (`∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` times the earlier movers' probabilities of
their components) are the Bayes beliefs `O(β)(l) / ∑_{l' ∈ I(θᵢ, h, r)} O(β)(l')`. -/
theorem sqBelief_eq_bayes (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (μ : (k : N) → List X → Θ k → ℝ)
    (hB : ∀ h ∈ F.form.H, (∀ j, 0 < ∑ t, sqTypeWeight G σ j h t) →
      ∀ j t, μ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t')
    {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r))
    (hpos : 0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l)
    {θ' : (j : N) → Θ j} {x' : X} (hx' : h ++ [x'] ∈ F.form.H) (hθ' : θ' i = θ i) :
    sqBelief G σ μ i ((sqForm G).infoOf hm) (sqPos F θ' h x' r) =
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqPos F θ' h x' r) /
        ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
          (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
            (sqProfile G σ) l := by
  classical
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x'] hx'
  set w := fun j t => sqTypeWeight G σ j h t with hw
  set W : (k : N) → List X → Θ k → ℝ := fun k g t => sqTypeWeight G σ k g t with hW
  have hsum : ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l =
      w i (θ i) * ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rw [infoFinset_sq G hfin hi hm]
    have e : ∀ l ∈ sqLayer G hfin (fun θ'' => θ'' i = θ i) h r,
        (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l =
          w i (θ i) * sqBelief G σ W i ((sqForm G).infoOf hm) l := by
      intro l hl
      obtain ⟨θ'', x'', hx'', hθ'', rfl⟩ := (mem_sqLayer G hfin hr).mp hl
      rw [behavOutcome_sqPos_eq_weight G hfin σ ((sqForm G).infoOf hm) θ'' hx'' hr, hθ'']
    obtain ⟨xh, hxh⟩ : ∃ y, h ++ [y] ∈ F.form.H := ⟨x', hx'⟩
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_sqLayer G hfin σ hσ W _ _ hxh r hr,
      Finset.sum_filter, sum_ite_prod_erase (fun j => W j h) i (θ i)]
  rw [hsum] at hpos ⊢
  have hw0 : ∀ j t, 0 ≤ w j t := fun j t => sqTypeWeight_nonneg G σ hσ j hh t
  have hWnn : ∀ j, 0 ≤ ∑ t, w j t := fun j => Finset.sum_nonneg fun t _ => hw0 j t
  have hwi : 0 < w i (θ i) := by
    rcases (hw0 i (θ i)).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rcases (Finset.prod_nonneg fun j _ => hWnn j :
        0 ≤ ∏ j ∈ Finset.univ.erase i, ∑ t, w j t).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hWpos : ∀ j, 0 < ∑ t, w j t := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact lt_of_lt_of_le hwi (Finset.single_le_sum (f := w j) (fun t _ => hw0 j t)
        (Finset.mem_univ _))
    · rcases (hWnn j).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have : ∏ j ∈ Finset.univ.erase i, ∑ t, w j t = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) heq.symm
        rw [this] at hprod
        exact lt_irrefl 0 hprod
  have hμ : ∀ j ∈ Finset.univ.erase i, μ j h (θ' j) = w j (θ' j) / ∑ t, w j t :=
    fun j _ => hB h hh hWpos j (θ' j)
  rw [behavOutcome_sqPos_eq_weight G hfin σ ((sqForm G).infoOf hm) θ' hx' hr, hθ',
    sqBelief_sqPos, sqBelief_sqPos, Finset.prod_congr rfl hμ, Finset.prod_div_distrib,
    mul_div_mul_left _ _ hwi.ne', div_mul_eq_mul_div]

/-- **Bayes' rule in the associated game**, for every history `l` of the information set. -/
theorem sqBelief_eq_bayes_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (μ : (k : N) → List X → Θ k → ℝ)
    (hB : ∀ h ∈ F.form.H, (∀ j, 0 < ∑ t, sqTypeWeight G σ j h t) →
      ∀ j t, μ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t')
    {i : N} {l₀ : List (SqAct Θ X B)} (hm : MovesAt (sqForm G).base i l₀)
    (hpos : 0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l)
    {l : List (SqAct Θ X B)} (hl : l ∈ ((sqForm G).infoOf hm).1) :
    sqBelief G σ μ i ((sqForm G).infoOf hm) l =
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l /
        ∑ l' ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
          (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
            (sqProfile G σ) l' := by
  obtain ⟨θ, h, x, r, -, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hl' : l ∈ (sqForm G).info (sqPos F θ h x r) := hl
  rw [info_sqPos G hi] at hl'
  obtain ⟨θ', x', hx', hθ', rfl⟩ := hl'
  exact sqBelief_eq_bayes G hfin σ hσ μ hB hi hm hpos hx' hθ'

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential equilibria of the associated game are perfect Bayesian equilibria (general form)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 234: Proposition 234.1,
Exercise 234.2 (prove the proposition) and the claim preceding it (claim 12.3.i), for a finite
Bayesian extensive game with observable actions whose game form `Γ = F` may have several movers
after a history (O&R's general `SimultaneousGameForm`), with the sequentialised associated game
`sqForm G` of `ORPerfectBayesian.AssociatedGeneral`.

## The proof

Let `(β, µ)` be a sequential equilibrium of `sqForm G` and `βⁿ → β` completely mixed profiles
whose Bayes beliefs converge to `µ`. Every `βⁿ` is `sqProfile G σⁿ` for type-indexed strategies
`σⁿ` (`exists_sqProfile`), which give every available component positive probability, so every
history of `Γ` has positive likelihood for every type (`sqTypeLikelihood_pos`) and every
information set is reached (`infoReach_pos_sq`). Let `νⁿⱼ(h)` be the Bayes posterior of the type
of `j` after `h` (`sqTypePosterior`). By Bayes' rule in the associated game
(`sqBelief_eq_bayes_of_mem`) the Bayes belief of `βⁿ` at the history `sqPos θ h x r` of
`I(θᵢ, h, r)` is `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` times the earlier movers' probabilities
`σⁿₖ(θₖ)(h)(xₖ)`. A subsequence of the posteriors converges to some `µ'` (compactness); the
trembles converge to `σ` at every component that matters; hence
* the SE beliefs are `sqBelief G σ µ'`: `µ(I(θᵢ, h, r))(sqPos θ h x r) =
  ∏_{j ≠ i} µ'ⱼ(h)(θⱼ) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)`, and summed over the members with the type
  profile `θ` they give the book's `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`;
* correct initial beliefs, action-determined beliefs (a posterior about `i` depends only on
  `i`'s own component) and Bayesian updating hold for every `νⁿ` and pass to the limit;
* sequential rationality of `(σ, µ')` is that of `(β, µ)` (`condExpPayoff_sq_dev`).

## Departures

* The associated game with several movers after `h` is the sequentialised game of
  `ORPerfectBayesian.AssociatedGeneral` (the book does not define an extensive game with
  imperfect information and simultaneous moves; docs/corrections.md, item 6). Its beliefs at the
  information set of the `r`-th mover at `h` carry, besides the product of the type beliefs, the
  probabilities of the components already chosen by the earlier movers at `h`; the book's product
  formula is the marginal of these beliefs on the type profiles.
* As in `ORPerfectBayesian.SEtoPBE`, the printed product formula "for all `θ ∈ Θ` and `h ∈ H`" is
  read for the histories of the information sets; the `µ'ⱼ(h)` are probability measures at every
  `h ∈ H`, as printed.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- If every available component of player `j` has positive probability under `σⱼ(t)`, then
every history of `Γ` has positive likelihood `Lⱼ(t, h)` for type `t` of `j`. -/
theorem sqTypeLikelihood_pos {F : SimultaneousGameForm N X B}
    (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (t : Θ j)
    (hσ : ∀ h x, h ++ [x] ∈ F.form.H → j ∈ F.players h → 0 < σ j t h (F.comp j x)) :
    ∀ h, h ∈ F.form.H → 0 < typeLikelihood F σ j t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    rw [typeLikelihood_append]
    refine mul_pos (ih hh) ?_
    split_ifs with hj
    · exact hσ h x hx hj
    · exact zero_lt_one

variable [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)

/-- One more move of a mover `i ∈ P(h)` multiplies the weight `pᵢ(t) Lᵢ(t, h)` by the
probability `σᵢ(t)(h)(xᵢ)` of `i`'s component. -/
theorem sqTypeWeight_append_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} (x : X) (hi : i ∈ F.players h) (t : Θ i) :
    sqTypeWeight G σ i (h ++ [x]) t = sqTypeWeight G σ i h t * σ i t h (F.comp i x) := by
  unfold sqTypeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte]
  ring

/-- A move in which `i` does not take part does not change the weight `pᵢ(t) Lᵢ(t, h)`. -/
theorem sqTypeWeight_append_of_not (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} (x : X) (hi : i ∉ F.players h) (t : Θ i) :
    sqTypeWeight G σ i (h ++ [x]) t = sqTypeWeight G σ i h t := by
  unfold sqTypeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte, mul_one]

open Classical in
/-- The Bayes posterior `νⱼ(h)(t) = pⱼ(t) Lⱼ(t, h) / ∑ₜ' pⱼ(t') Lⱼ(t', h)` of the type of `j`
after the history `h` of `Γ` under the type-indexed profile `σ` (zero off `H`). -/
noncomputable def sqTypePosterior (σ : (k : N) → Θ k → List X → B k → ℝ) :
    (j : N) → List X → Θ j → ℝ :=
  fun j h t => if h ∈ F.form.H then sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t'
    else 0

theorem sqTypePosterior_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hh : h ∈ F.form.H) (t : Θ j) :
    sqTypePosterior G σ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t' := by
  simp [sqTypePosterior, hh]

theorem sqTypePosterior_of_not_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {h : List X} (hh : h ∉ F.form.H) (t : Θ j) : sqTypePosterior G σ j h t = 0 := by
  simp [sqTypePosterior, hh]

/-- The posteriors sum to one where the weights are not all zero. -/
theorem sum_sqTypePosterior (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hh : h ∈ F.form.H) (hpos : 0 < ∑ t, sqTypeWeight G σ j h t) :
    ∑ t, sqTypePosterior G σ j h t = 1 := by
  simp only [sqTypePosterior_of_mem G σ hh]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- The posterior at `∅` is the prior. -/
theorem sqTypePosterior_nil (σ : (k : N) → Θ k → List X → B k → ℝ) (i : N) :
    sqTypePosterior G σ i [] = G.prior i := by
  funext t
  rw [sqTypePosterior_of_mem G σ F.form.nil_mem]
  simp [sqTypeWeight, typeLikelihood, likeFrom, G.prior_sum]

/-- A move in which `i` does not take part does not change the posterior about `i`. -/
theorem sqTypePosterior_append_of_not (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) (hi : i ∉ F.players h) :
    sqTypePosterior G σ i (h ++ [x]) = sqTypePosterior G σ i h := by
  funext t
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hh,
    sqTypeWeight_append_of_not G σ x hi]

/-- After `h` the posterior about a mover `i ∈ P(h)` depends only on `i`'s own component. -/
theorem sqTypePosterior_append_congr (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} {x x' : X} (hx : h ++ [x] ∈ F.form.H) (hx' : h ++ [x'] ∈ F.form.H)
    (hi : i ∈ F.players h) (e : F.comp i x = F.comp i x') :
    sqTypePosterior G σ i (h ++ [x]) = sqTypePosterior G σ i (h ++ [x']) := by
  funext t
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hx',
    sqTypeWeight_append_of_mem G σ _ hi, e]

/-- Bayes' rule for the posteriors: after an action `x` at `h`, for a mover `i ∈ P(h)`,
`νᵢ(h, x)(t') = σᵢ(t')(h)(xᵢ) νᵢ(h)(t') / ∑ₜ σᵢ(t)(h)(xᵢ) νᵢ(h)(t)`. -/
theorem sqTypePosterior_append (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N} {h : List X}
    {x : X} (hx : h ++ [x] ∈ F.form.H) (hi : i ∈ F.players h)
    (hpos : 0 < ∑ t, sqTypeWeight G σ i h t) (t' : Θ i) :
    sqTypePosterior G σ i (h ++ [x]) t' =
      σ i t' h (F.comp i x) * sqTypePosterior G σ i h t' /
        ∑ t, σ i t h (F.comp i x) * sqTypePosterior G σ i h t := by
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hh,
    sqTypeWeight_append_of_mem G σ x hi]
  set S := ∑ t, sqTypeWeight G σ i h t
  have e : ∑ t, σ i t h (F.comp i x) * (sqTypeWeight G σ i h t / S) =
      (∑ t, sqTypeWeight G σ i h t * σ i t h (F.comp i x)) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [e, show σ i t' h (F.comp i x) * (sqTypeWeight G σ i h t' / S) =
      sqTypeWeight G σ i h t' * σ i t' h (F.comp i x) / S by ring,
    div_div_div_cancel_right₀ hpos.ne']

/-- The weights `pⱼ(t) Lⱼ(t, h)` have a positive sum when every likelihood is positive. -/
theorem sum_sqTypeWeight_pos (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hL : ∀ t, 0 < typeLikelihood F σ j t h) : 0 < ∑ t, sqTypeWeight G σ j h t := by
  obtain ⟨t0⟩ : Nonempty (Θ j) := Fintype.card_pos_iff.mp (G.card_types_pos j)
  exact Finset.sum_pos (fun t _ => mul_pos (G.prior_pos j t) (hL t)) ⟨t0, Finset.mem_univ t0⟩

/-- The posteriors lie in `[0, 1]`. -/
theorem sqTypePosterior_mem_Icc [∀ k, Fintype (B k)] (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (j : N) (h : List X) (t : Θ j) :
    sqTypePosterior G σ j h t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : h ∈ F.form.H
  · rw [sqTypePosterior_of_mem G σ hh]
    have h0 : ∀ t, 0 ≤ sqTypeWeight G σ j h t := sqTypeWeight_nonneg G σ hσ j hh
    exact ⟨div_nonneg (h0 t) (Finset.sum_nonneg fun t _ => h0 t),
      div_le_one_of_le₀ (Finset.single_le_sum (f := fun t => sqTypeWeight G σ j h t)
        (fun t _ => h0 t) (Finset.mem_univ t)) (Finset.sum_nonneg fun t _ => h0 t)⟩
  · rw [sqTypePosterior_of_not_mem G σ hh]
    exact ⟨le_rfl, zero_le_one⟩

variable [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)]
  [∀ k, DecidableEq (B k)] [∀ i, DecidableEq (Θ i)] (hfin : F.form.H.Finite)

/-- Every information set `I(θᵢ, h, r)` is reached with positive probability when every
available component has positive probability. -/
theorem infoReach_pos_sq (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t h x, h ++ [x] ∈ F.form.H → k ∈ F.players h → 0 < σ k t h (F.comp k x))
    {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ} (hx : h ++ [x] ∈ F.form.H)
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l := by
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  rw [infoFinset_sq G hfin hi hm]
  refine Finset.sum_pos (fun l hl => ?_) ⟨sqPos F θ h x r,
    (mem_sqLayer G hfin hr).mpr ⟨θ, x, hx, rfl, rfl⟩⟩
  obtain ⟨θ', x', hx', -, rfl⟩ := (mem_sqLayer G hfin hr).mp hl
  rw [behavOutcome_sqPos G hfin σ θ' hx' hr, stepsProb_eq_prod_typeLikelihood]
  refine mul_pos (mul_pos (G.jointPrior_pos θ') (Finset.prod_pos fun j _ =>
    sqTypeLikelihood_pos σ j (θ' j) (fun g y hy hj => hσ j _ g y hy hj) h hh))
    (List.prod_pos fun a ha => ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  exact hσ k (θ' k) h x' hx' ((mem_sqMovers F).mp (List.mem_of_mem_take hk))

/-- Project 11's conditional expected payoff at `S` depends on the beliefs only through their
values on `S`. -/
theorem condExpPayoff_congr_sq (β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ)
    {μ μ' : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ} {i : N}
    (S : (sqForm G).InfoSet i) (hμ : ∀ l ∈ S.1, μ i S l = μ' i S l) (j : N) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ S j =
      condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ' S j := by
  unfold condExpPayoff condOutcome
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hμ l ((mem_infoFinset S).mp hl)]

open Classical in
/-- **Proposition 234.1** (O&R, p. 234), for a general game form `Γ` (several movers after a
history). Let `(β, µ)` be a sequential equilibrium of the (sequentialised) extensive game
associated with the finite Bayesian extensive game with observable actions `G`, and let
`σᵢ(θᵢ)(h) = βᵢ(I(θᵢ, h, r))` (`sqProfile G σ i = β i`). Then there are probability measures
`µ'ⱼ(h)` on `Θⱼ` (`h ∈ H`) such that
* at every history of every information set the beliefs `µ` are `sqBelief G σ µ'`: at the history
  `sqPos θ h x r` of the information set of the `r`-th mover `i` at `h`,
  `µ = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)` (the types of the others and the
  components already chosen by the earlier movers at `h`);
* the book's formula: the total belief of the histories of `I(θᵢ, h, r)` with type profile `θ`
  is `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`;
* `((σᵢ), (µ'ᵢ))` is a perfect Bayesian equilibrium of `G`. -/
theorem proposition_234_1_general
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List X → B j → ℝ, (∀ i, sqProfile G σ i = β i) ∧
      ∃ μ' : (j : N) → List X → Θ j → ℝ,
        (∀ j h, h ∈ F.form.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          sqPos F θ h x r ∈ S.1 →
          μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) *
            (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          h ++ [x] ∈ F.form.H →
          (sqMovers F h)[r]? = some i → sqPos F θ h x r ∈ S.1 →
          ∀ θ' : (j : N) → Θ j, θ' i = θ i →
            ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) S.1).filter
              (fun l => sqHead l = some θ'), μ i S l =
              ∏ j ∈ Finset.univ.erase i, μ' j h (θ' j)) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨⟨hβ, -⟩, hSR, βs, hcm, hlim, hbel⟩ := hSE
  -- the type-indexed strategies of `β` and of the trembles `βⁿ`
  have hex : ∀ j, ∃ τ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G τ j = β j :=
    fun j => exists_sqProfile G (β j) (hβ j)
  choose τ hτ using hex
  obtain ⟨σ, hσβ⟩ : ∃ σ : (j : N) → Θ j → List X → B j → ℝ, ∀ j, sqProfile G σ j = β j :=
    ⟨fun j => τ j j, hτ⟩
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G τ j = βs n j :=
    fun n j => exists_sqProfile G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List X → B j → ℝ,
      ∀ n j, sqProfile G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprof : β = sqProfile G σ := funext fun j => (hσβ j).symm
  have hprofs : ∀ n, βs n = sqProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
  have hσb : ∀ j t, IsBehavStrategy F j (σ j t) := fun j =>
    (isBehavioral_sqProfile G σ j).mp (by rw [hσβ j]; exact hβ j)
  have hσsb : ∀ n j t, IsBehavStrategy F j (σs n j t) := fun n j =>
    (isBehavioral_sqProfile G (σs n) j).mp (by rw [hσs n j]; exact (hcm n).1 j)
  obtain ⟨θ0⟩ := sq_nonempty_profiles G
  have hidx : ∀ {j : N} {h : List X}, j ∈ F.players h → ∃ r : ℕ, (sqMovers F h)[r]? = some j := by
    intro j h hj
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem ((mem_sqMovers F).mpr hj)
    exact ⟨r, List.getElem?_eq_some_iff.mpr ⟨hr, e⟩⟩
  have hmk : ∀ j (t : Θ j) h x r, h ++ [x] ∈ F.form.H → (sqMovers F h)[r]? = some j →
      MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r) :=
    fun j t h x r hx hr => (movesAt_sq_iff G).mpr ⟨_, h, x, r, hx, hr, rfl⟩
  have hval : ∀ (τ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (t : Θ j) (h : List X) (x : X)
      (r : ℕ) (hj : (sqMovers F h)[r]? = some j)
      (hm : MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r)) (b : B j),
      sqProfile G τ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) = τ j t h b := by
    intro τ j t h x r hj hm b
    have e := behavAt_sqProfile G τ hj hm b
    rw [update_self] at e
    exact e
  -- the trembles give every available component positive probability
  have hσspos : ∀ n j (t : Θ j) h x, h ++ [x] ∈ F.form.H → j ∈ F.players h →
      0 < σs n j t h (F.comp j x) := by
    intro n j t h x hx hj
    obtain ⟨r, hr⟩ := hidx hj
    have hm := hmk j t h x r hx hr
    have hc := (hcm n).2 j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, F.comp j x⟩))
      ((mem_actionsAt_sq G hx hr hm).mpr ⟨F.comp j x, ⟨x, hx, rfl⟩, rfl⟩)
    rw [← hσs n j, hval _ j t h x r hr hm] at hc
    exact hc
  have hL : ∀ n j t h, h ∈ F.form.H → 0 < typeLikelihood F (σs n) j t h :=
    fun n j t => sqTypeLikelihood_pos (σs n) j t fun h x hx hj => hσspos n j t h x hx hj
  have hWpos : ∀ n j h, h ∈ F.form.H → 0 < ∑ t, sqTypeWeight G (σs n) j h t :=
    fun n j h hh => sum_sqTypeWeight_pos G (σs n) fun t => hL n j t h hh
  -- the trembles converge to `σ` at every component that matters
  have hσconv : ∀ j (t : Θ j) h x (b : B j), h ++ [x] ∈ F.form.H → j ∈ F.players h →
      Tendsto (fun n => σs n j t h b) atTop (𝓝 (σ j t h b)) := by
    intro j t h x b hx hj
    obtain ⟨r, hr⟩ := hidx hj
    have hm := hmk j t h x r hx hr
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((sqForm G).infoOf hm)) (Sum.inr (Sum.inl ⟨j, b⟩))
    have e : β j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) = σ j t h b := by
      rw [← hσβ j, hval _ j t h x r hr hm]
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval _ j t h x r hr hm]
  -- a convergent subsequence of the posteriors
  have hνK : ∀ n, sqTypePosterior G (σs n) ∈ Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List X => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1 := fun n =>
    Set.mem_univ_pi.mpr fun j => Set.mem_univ_pi.mpr fun h => Set.mem_univ_pi.mpr fun t =>
      sqTypePosterior_mem_Icc G (σs n) (hσsb n) j h t
  have hK : IsCompact (Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List X => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  obtain ⟨ν', hν'K, φ, hφ, hconv⟩ := hK.tendsto_subseq hνK
  have hco : ∀ j h t, Tendsto (fun n => sqTypePosterior G (σs (φ n)) j h t) atTop
      (𝓝 (ν' j h t)) :=
    fun j h t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv j) h) t
  have hν'01 : ∀ j h t, ν' j h t ∈ Set.Icc (0 : ℝ) 1 := fun j h t =>
    Set.mem_univ_pi.mp (Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hν'K j) h) t
  have hν'sum : ∀ j h, h ∈ F.form.H → ∑ t, ν' j h t = 1 := by
    intro j h hh
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun t _ => hco j h t) ?_
    exact tendsto_const_nhds.congr fun n =>
      (sum_sqTypePosterior G (σs (φ n)) hh (hWpos _ j h hh)).symm
  -- the SE beliefs are the beliefs `sqBelief G σ ν'`
  have hprod : ∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ ν' i S l := by
    intro i S l hl
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp (movesAt_of_mem S hl)
    have hm : MovesAt (sqForm G).base i (sqPos F θ h x r) := movesAt_of_mem S hl
    have hS : (sqForm G).infoOf hm = S := infoOf_eq_of_mem S hl
    subst hS
    have hbel' := (hbel i _ _ hl).comp hφ.tendsto_atTop
    have hlimP : Tendsto (fun n => (∏ j ∈ Finset.univ.erase i,
        sqTypePosterior G (σs (φ n)) j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σs (φ n) k (θ k) h (F.comp k x)).prod) atTop
        (𝓝 ((∏ j ∈ Finset.univ.erase i, ν' j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod)) :=
      (tendsto_finsetProd _ fun j _ => hco j h (θ j)).mul (tendsto_list_prod _ fun k hk =>
        (hσconv k (θ k) h x (F.comp k x) hx
          ((mem_sqMovers F).mp (List.mem_of_mem_take hk))).comp hφ.tendsto_atTop)
    rw [sqBelief_sqPos]
    refine tendsto_nhds_unique hbel' (hlimP.congr fun n => ?_)
    change _ = bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
      (βs (φ n)) i ((sqForm G).infoOf hm) (sqPos F θ h x r)
    rw [hprofs (φ n), ← sqBelief_sqPos G (σs (φ n)) (sqTypePosterior G (σs (φ n)))
      ((sqForm G).infoOf hm)]
    exact sqBelief_eq_bayes_of_mem G hfin (σs (φ n)) (hσsb (φ n)) _
      (fun h' hh' _ j t => sqTypePosterior_of_mem G _ hh' t) hm
      (infoReach_pos_sq G hfin (σs (φ n)) (hσspos (φ n)) hx hi hm) hl
  -- correct initial beliefs
  have hinit : ∀ i, ν' i [] = G.prior i := by
    intro i
    funext t
    refine tendsto_nhds_unique (hco i [] t) ?_
    exact tendsto_const_nhds.congr fun n => by rw [sqTypePosterior_nil]
  refine ⟨σ, hσβ, ν', fun j h hh => ⟨fun t => (hν'01 j h t).1, hν'sum j h hh⟩, hprod,
    fun i S θ h x r hl => by rw [hprod i S _ hl, sqBelief_sqPos], ?_, ?_⟩
  · -- the book's product formula, as the marginal of the beliefs on the type profiles
    intro i S θ h x r hx hi hl θ' hθ'
    have hm : MovesAt (sqForm G).base i (sqPos F θ h x r) := movesAt_of_mem S hl
    have hS : (sqForm G).infoOf hm = S := infoOf_eq_of_mem S hl
    subst hS
    rw [Finset.sum_congr rfl fun l hl' =>
      hprod i _ l ((mem_infoFinset _).mp (Finset.mem_filter.mp hl').1)]
    convert sum_sqBelief_type G hfin σ hσb ν' hx hi hm hθ'
  refine
    { behav := hσb
      beliefs := fun j h hn => ⟨fun t => (hν'01 j h t).1, hν'sum j h hn.1⟩
      seqRational := ?_
      correctInitial := hinit
      actionDetermined := ?_
      bayes := ?_ }
  · -- sequential rationality, from that of the sequential equilibrium
    intro h hn i hi t s hs
    obtain ⟨x, hx⟩ := hn.2
    obtain ⟨r, hr⟩ := hidx hi
    have hm := hmk i t h x r hx hr
    have hβ' : (sqForm G).IsBehavioral i (sqProfile G (update σ i fun _ => s) i) :=
      (isBehavioral_sqProfile G _ i).mpr fun _ => by rw [update_self]; exact hs
    have hcongr : ∀ β'' : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ,
        condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β'' μ
          ((sqForm G).infoOf hm) i =
        condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β''
          (sqBelief G σ ν') ((sqForm G).infoOf hm) i :=
      fun β'' => condExpPayoff_congr_sq G hfin β'' _ (fun l hl => hprod i _ l hl) i
    have key := hSR i ((sqForm G).infoOf hm) _ hβ'
    rw [hprof, hcongr, hcongr, condExpPayoff_sq_dev G hfin σ _ ν' hr hm,
      condExpPayoff_sq G hfin σ ν' hr hm] at key
    simp only [update_self] at key
    exact key
  · -- action-determined beliefs
    intro h a ha
    refine ⟨fun i hi => ?_, fun i hi a' ha' e => ?_⟩
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i h t).congr fun n => by rw [sqTypePosterior_append_of_not G _ ha hi]
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i (h ++ [a']) t).congr fun n => by
        rw [sqTypePosterior_append_congr G _ ha ha' hi e]
  · -- Bayesian updating
    intro h a ha i hi ⟨t0, ht0μ, ht0σ⟩ t'
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [a] ha
    have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨a, ha⟩
    have hconvσ : ∀ t, Tendsto (fun n => σs (φ n) i t h (F.comp i a)) atTop
        (𝓝 (σ i t h (F.comp i a))) :=
      fun t => (hσconv i t h a (F.comp i a) ha hi).comp hφ.tendsto_atTop
    have hden : 0 < ∑ t, σ i t h (F.comp i a) * ν' i h t :=
      Finset.sum_pos' (fun t _ => mul_nonneg ((hσb i t h hn hi).1 _) (hν'01 i h t).1)
        ⟨t0, Finset.mem_univ _, mul_pos ht0σ ht0μ⟩
    refine tendsto_nhds_unique (hco i (h ++ [a]) t') ?_
    refine (((hconvσ t').mul (hco i h t')).div (tendsto_finsetSum _ fun t _ =>
      (hconvσ t).mul (hco i h t)) hden.ne').congr fun n => ?_
    exact (sqTypePosterior_append G _ ha hi (hWpos _ i h hh) t').symm

open Classical in
/-- **Exercise 234.2** (O&R, p. 234), for a general game form `Γ`. "Prove the proposition":
Proposition 234.1, with the main difficulty that the beliefs of the sequential equilibrium are
reproduced by common independent beliefs `µ'ⱼ(h)` about the players' types (together with the
earlier movers' strategies at `h`, inside the block of simultaneous moves at `h`). -/
theorem exercise_234_2_general
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List X → B j → ℝ, (∀ i, sqProfile G σ i = β i) ∧
      ∃ μ' : (j : N) → List X → Θ j → ℝ,
        (∀ j h, h ∈ F.form.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          sqPos F θ h x r ∈ S.1 →
          μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) *
            (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          h ++ [x] ∈ F.form.H →
          (sqMovers F h)[r]? = some i → sqPos F θ h x r ∈ S.1 →
          ∀ θ' : (j : N) → Θ j, θ' i = θ i →
            ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) S.1).filter
              (fun l => sqHead l = some θ'), μ i S l =
              ∏ j ∈ Finset.univ.erase i, μ' j h (θ' j)) ∧
        IsPBE G hfin σ μ' :=
  proposition_234_1_general G hfin hSE

/-- **Claim** (O&R, §12.3, p. 234), for a general game form `Γ`. Every sequential equilibrium
`(β, µ)` of the (sequentialised) extensive game associated with a finite Bayesian extensive game
with observable actions is equivalent to a perfect Bayesian equilibrium `((σᵢ), (µ'ᵢ))`: the
same behaviour (`βᵢ(I(θᵢ, h, r)) = σᵢ(θᵢ)(h)`) and the same beliefs (`µ` agrees on every
information set with the beliefs `sqBelief G σ µ'` induced by the PBE, claim 12.3.c). -/
theorem claim_12_3_i_general {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ (σ : (j : N) → Θ j → List X → B j → ℝ) (μ' : (j : N) → List X → Θ j → ℝ),
      IsPBE G hfin σ μ' ∧ sqProfile G σ = β ∧
        ∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l := by
  obtain ⟨σ, hσ, μ', -, hμ, -, -, hP⟩ := proposition_234_1_general G hfin hSE
  exact ⟨σ, μ', hP, funext hσ, hμ⟩

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The general associated game agrees with the one-mover associated game

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, pp. 231-234. For a
Bayesian extensive game with observable actions whose game form has one mover per history
(`G : BEGOA E.toSimultaneous Θ`, `|P(h)| = 1`), the sequentialised associated game `sqForm G`
of `ORPerfectBayesian.AssociatedGeneral` and O&R's associated game `assocForm G` of
`ORPerfectBayesian.Associated` describe the same game: the block of moves at `h` has one move,
followed by a deterministic (Dirac) assembly step of chance.

* `sqMovers_toSimultaneous` (`P(h)` is listed as `[P(h)]`), `sqHist_toSimultaneous_append`.
* The embedding `sqOfAssoc E` of the histories (`sqOfAssoc_assocHist`, `sqOfAssoc_mem`,
  `sqOfAssoc_injOn`), terminal histories (`isFiniteTerminal_sqOfAssoc_iff`,
  `sq_termSet_eq_image`), movers (`movesAt_sqOfAssoc_iff`); every other nonempty history of
  `sqForm G` is an assembly node with a Dirac chance move (`sq_mem_cases_toSimultaneous`).
* Information sets: `image_info_sqOfAssoc`, the bijection `sqInfoOfAssoc`
  (`sqInfoOfAssoc_bijective`, `sqInfoEquivAssoc`).
* Payoffs, strategies, beliefs: `liftPayoff_sqOfAssoc`, `sqProfile_sqInfoOfAssoc`,
  `sqBelief_sqOfAssoc`; outcomes and conditional expected payoffs: `behavOutcome_sqOfAssoc`,
  `condExpPayoff_sqOfAssoc`. `sq_agrees_assoc` collects them.
* The general results specialise: `isWeakPBE_of_isPBE_toSimultaneous`,
  `proposition_234_1_general_toSimultaneous`.
* Arbitrary assessments: `sqBehOfAssoc`/`assocBehOfSq` (strategies), `sqBelOfAssoc` (beliefs)
  transport behavioral strategies, completely mixed profiles, belief systems, path
  probabilities, outcomes, Bayes beliefs and conditional expected payoffs
  (`condExpPayoff_sqBehOfAssoc`); `isSeqEquilibrium_assoc_iff_sq`: `(β, µ)` is a sequential
  equilibrium of `assocForm G` iff its transport is one of `sqForm G`. Hence O&R's
  Proposition 234.1 for one mover per history (`proposition_234_1`) is a corollary of the
  general one (`proposition_234_1_of_general`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*} [Fintype N] {E : ExtensiveGameForm N A}

/-! ### One mover per history -/

/-- With one mover per history, the movers at `h` are the list `[P(h)]`. -/
theorem sqMovers_toSimultaneous (h : List A) : sqMovers E.toSimultaneous h = [E.player h] := by
  classical
  have e : movers E.toSimultaneous h = {E.player h} := by
    ext j
    rw [mem_movers, Finset.mem_singleton]
    rfl
  rw [sqMovers, e, Finset.toList_singleton]

theorem sqBlock_toSimultaneous (h : List A) (x : A) :
    (sqBlock E.toSimultaneous h x : List (SqAct Θ A fun _ => A)) =
      [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
  rw [sqBlock_eq, sqMovers_toSimultaneous]
  rfl

/-- With one mover per history, the move `x` after `h` is played as `P(h)`'s choice of `x`
followed by the assembly step recording `x`. -/
theorem sqHist_toSimultaneous_append (θ : (i : N) → Θ i) (h : List A) (x : A) :
    sqHist E.toSimultaneous θ (h ++ [x]) =
      sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩), Sum.inr (Sum.inr x)] := by
  rw [sqHist_append, sqBlock_toSimultaneous]
  simp

theorem sqPos_one_toSimultaneous (θ : (i : N) → Θ i) (h : List A) (x : A) :
    sqPos E.toSimultaneous θ h x 1 =
      sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
  rw [sqPos, sqBlock_toSimultaneous]
  rfl

theorem sqMovers_toSimultaneous_getElem_opt {h : List A} {r : ℕ} {i : N}
    (hr : (sqMovers E.toSimultaneous h)[r]? = some i) : r = 0 ∧ E.player h = i := by
  rw [sqMovers_toSimultaneous] at hr
  rcases r with _ | r
  · exact ⟨rfl, Option.some_injective _ hr⟩
  · simp at hr

theorem sqMovers_toSimultaneous_zero (h : List A) :
    (sqMovers E.toSimultaneous h)[0]? = some (E.player h) := by
  rw [sqMovers_toSimultaneous]
  rfl

/-! ### The embedding of the histories -/

variable (E) in
/-- The embedding of the histories of O&R's associated game into the sequentialised one:
`(θ, h) ↦ sqHist θ h` (and `∅ ↦ ∅`). -/
noncomputable def sqOfAssoc : List (AssocAct Θ A) → List (SqAct Θ A fun _ => A)
  | Sum.inl θ :: t => sqHist E.toSimultaneous θ (t.filterMap Sum.getRight?)
  | _ => []

theorem sqOfAssoc_nil : sqOfAssoc E ([] : List (AssocAct Θ A)) = [] := rfl

theorem sqOfAssoc_assocHist (θ : (i : N) → Θ i) (h : List A) :
    sqOfAssoc E (assocHist θ h) = sqHist E.toSimultaneous θ h := by
  change sqHist E.toSimultaneous θ ((h.map Sum.inr).filterMap Sum.getRight?) = _
  rw [filterMap_getRight_map]

/-- `sqOfAssoc` maps histories to histories. -/
theorem sqOfAssoc_mem {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    sqOfAssoc E l ∈ (sqExt Θ E.toSimultaneous).H := by
  rcases hl with rfl | ⟨θ, h, hh, rfl⟩
  · exact Or.inl rfl
  · rw [sqOfAssoc_assocHist]
    exact (sqHist_mem _).mpr hh

/-- `sqOfAssoc` is injective on the histories. -/
theorem sqOfAssoc_injOn : Set.InjOn (sqOfAssoc E) (assocExt Θ E).H := by
  rintro l (rfl | ⟨θ, h, -, rfl⟩) l' (rfl | ⟨θ', h', -, rfl⟩) e
  · rfl
  · rw [sqOfAssoc_nil, sqOfAssoc_assocHist] at e
    simp [sqHist] at e
  · rw [sqOfAssoc_nil, sqOfAssoc_assocHist] at e
    simp [sqHist] at e
  · rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist, sqHist_inj] at e
    rw [e.1, e.2]

/-- `sqOfAssoc` maps terminal histories to terminal histories (and only those). -/
theorem isFiniteTerminal_sqOfAssoc_iff {θ : (i : N) → Θ i} {h : List A} :
    (sqExt Θ E.toSimultaneous).IsFiniteTerminal (sqOfAssoc E (assocHist θ h)) ↔
      (assocExt Θ E).IsFiniteTerminal (assocHist θ h) := by
  rw [sqOfAssoc_assocHist, sq_isFiniteTerminal_iff, assoc_isFiniteTerminal_iff]
  rfl

variable [DecidableEq N] [∀ i, Fintype (Θ i)] (G : BEGOA E.toSimultaneous Θ)

/-- Every terminal history of `sqForm G` is the image of a terminal history of `assocForm G`. -/
theorem sq_isFiniteTerminal_sqOfAssoc {l : List (SqAct Θ A fun _ => A)}
    (hl : (sqForm G).base.form.IsFiniteTerminal l) :
    ∃ l', (assocForm G).base.form.IsFiniteTerminal l' ∧ l = sqOfAssoc E l' := by
  obtain ⟨θ, z, hz, rfl⟩ := sq_isFiniteTerminal_cases G hl
  exact ⟨assocHist θ z, assoc_isFiniteTerminal_iff.mpr hz, (sqOfAssoc_assocHist θ z).symm⟩

/-- Player `i` moves after `(θ, h)` in `assocForm G` iff she moves after `sqHist θ h` in
`sqForm G`. -/
theorem movesAt_sqOfAssoc_iff {i : N} {θ : (j : N) → Θ j} {h : List A} :
    MovesAt (sqForm G).base i (sqOfAssoc E (assocHist θ h)) ↔
      MovesAt (assocForm G).base i (assocHist θ h) := by
  rw [sqOfAssoc_assocHist]
  constructor
  · intro hm
    obtain ⟨θ', h', x, r, hx, hr, e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨rfl, hp⟩ := sqMovers_toSimultaneous_getElem_opt hr
    rw [sqPos_zero, sqHist_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, E.isNonterminal_iff.mpr ⟨x, hx⟩, hp⟩
  · intro hm
    obtain ⟨θ', h', e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    obtain ⟨x, hx⟩ := E.isNonterminal_iff.mp hn
    refine (movesAt_sq_iff G).mpr ⟨θ, h, x, 0, hx, ?_, (sqPos_zero _ θ h x).symm⟩
    rw [sqMovers_toSimultaneous_zero, hp]

theorem movesAt_sqOfAssoc {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) : MovesAt (sqForm G).base i (sqOfAssoc E l) := by
  obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
  exact (movesAt_sqOfAssoc_iff G).mpr hm

/-- Every nonempty history of `sqForm G` is the image `sqOfAssoc (θ, h)` of a history of
`assocForm G`, or an assembly node `sqHist θ h ++ [P(h)'s choice of x]` at which chance records
`x` with probability one. -/
theorem sq_mem_cases_toSimultaneous {l : List (SqAct Θ A fun _ => A)}
    (hl : l ∈ (sqForm G).base.form.H) :
    l = [] ∨ (∃ θ h, h ∈ E.H ∧ l = sqOfAssoc E (assocHist θ h)) ∨
      ∃ θ h x, h ++ [x] ∈ E.H ∧
        l = sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] ∧
        ∃ hc : (sqForm G).base.IsChanceHistory l,
          (sqForm G).base.chance l hc = PMF.pure (Sum.inr (Sum.inr x)) := by
  rcases hl with rfl | ⟨θ, h, hh, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨θ, h, hh, (sqOfAssoc_assocHist θ h).symm⟩)
  · rw [sqMovers_toSimultaneous, List.length_singleton] at hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · refine Or.inr (Or.inl ⟨θ, h, E.mem_of_append_mem h [x] hx, ?_⟩)
      rw [sqPos_zero, sqOfAssoc_assocHist]
    · refine Or.inr (Or.inr ⟨θ, h, x, hx, sqPos_one_toSimultaneous θ h x, ?_⟩)
      have e : sqPos E.toSimultaneous θ h x 1 =
          sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x := by
        rw [sqPos_one_toSimultaneous, sqBlock_toSimultaneous]
      rw [e]
      have hc : (sqBase G).IsChanceHistory
          (sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x) :=
        (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
      exact ⟨hc, sqBase_chance_assembly G hx hc⟩

/-- Chance's draw of types at `∅` is the same in both games. -/
theorem sq_chance_nil_eq_assoc (hc : (sqForm G).base.IsChanceHistory [])
    (hc' : (assocForm G).base.IsChanceHistory []) (θ : (i : N) → Θ i) :
    (sqForm G).base.chance [] hc (Sum.inl θ) = (assocForm G).base.chance [] hc' (Sum.inl θ) := by
  exact (sqBase_chance_nil G hc θ).trans (assocBase_chance G hc' θ).symm

/-! ### Information sets -/

/-- The image of the information set `I(θᵢ, h)` of `assocForm G` is the information set
`I(θᵢ, h, 0)` of `sqForm G`. -/
theorem image_info_sqOfAssoc {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) :
    sqOfAssoc E '' (assocForm G).info l = (sqForm G).info (sqOfAssoc E l) := by
  obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨x, hx⟩ := E.isNonterminal_iff.mp hn
  rw [info_assocHist, Set.image_image, sqOfAssoc_assocHist θ h,
    ← sqPos_zero E.toSimultaneous θ h x, info_sqPos G (sqMovers_toSimultaneous_zero h)]
  ext l'
  simp only [Set.mem_image, sqOfAssoc_assocHist, sqPos_zero]
  constructor
  · rintro ⟨θ', hθ', rfl⟩
    exact ⟨θ', x, hx, hθ', rfl⟩
  · rintro ⟨θ', x', -, hθ', rfl⟩
    exact ⟨θ', hθ', rfl⟩

/-- The information set of `sqForm G` corresponding to an information set of `assocForm G`: its
image under `sqOfAssoc`. -/
noncomputable def sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i) : (sqForm G).InfoSet i :=
  ⟨sqOfAssoc E '' S.1, by
    obtain ⟨l, hm, e⟩ := S.2
    refine ⟨sqOfAssoc E l, movesAt_sqOfAssoc G hm, ?_⟩
    rw [← e, image_info_sqOfAssoc G hm]⟩

theorem sqInfoOfAssoc_val {i : N} (S : (assocForm G).InfoSet i) :
    (sqInfoOfAssoc G S).1 = sqOfAssoc E '' S.1 := rfl

theorem sqInfoOfAssoc_infoOf {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) :
    sqInfoOfAssoc G ((assocForm G).infoOf hm) = (sqForm G).infoOf (movesAt_sqOfAssoc G hm) :=
  Subtype.ext (image_info_sqOfAssoc G hm)

/-- The information set `I(θᵢ, h)` corresponds to `I(θᵢ, h, 0)`, the information set of
`sqPos θ h x 0 = sqHist θ h` (for any `x ∈ A(h)`). -/
theorem sqInfoOfAssoc_infoOf_sqPos {i : N} {θ : (j : N) → Θ j} {h : List A} {x : A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x 0)) :
    sqInfoOfAssoc G ((assocForm G).infoOf hm) = (sqForm G).infoOf hm' := by
  rw [sqInfoOfAssoc_infoOf]
  exact Subtype.ext (by
    change (sqForm G).info (sqOfAssoc E (assocHist θ h)) =
      (sqForm G).info (sqPos E.toSimultaneous θ h x 0)
    rw [sqOfAssoc_assocHist, sqPos_zero])

theorem mem_sqInfoOfAssoc_iff {i : N} (S : (assocForm G).InfoSet i) {l : List (AssocAct Θ A)}
    (hl : l ∈ (assocExt Θ E).H) : sqOfAssoc E l ∈ (sqInfoOfAssoc G S).1 ↔ l ∈ S.1 := by
  refine ⟨fun ⟨l', hl', e⟩ => ?_, fun h => Set.mem_image_of_mem _ h⟩
  rw [← sqOfAssoc_injOn (movesAt_of_mem S hl').1.1 hl e]
  exact hl'

/-- The information sets of player `i` in the two games correspond bijectively. -/
theorem sqInfoOfAssoc_bijective (i : N) : Bijective (sqInfoOfAssoc G (i := i)) := by
  refine ⟨fun S S' e => ?_, fun T => ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, l ∈ S.1 := by
      obtain ⟨l, hm, e'⟩ := S.2
      exact ⟨l, e' ▸ (assocForm G).mem_info i l hm⟩
    have h1 : sqOfAssoc E l ∈ (sqInfoOfAssoc G S').1 := e ▸ Set.mem_image_of_mem _ hl
    obtain ⟨l', hl', e2⟩ := h1
    obtain rfl := sqOfAssoc_injOn (movesAt_of_mem S' hl').1.1 (movesAt_of_mem S hl).1.1 e2
    exact (infoOf_eq_of_mem S hl).symm.trans (infoOf_eq_of_mem S' hl')
  · obtain ⟨g, hg, rfl⟩ := exists_eq_infoOf T
    obtain ⟨θ, h, x, r, hx, hr, rfl⟩ := (movesAt_sq_iff G).mp hg
    obtain ⟨rfl, hp⟩ := sqMovers_toSimultaneous_getElem_opt hr
    have hm : MovesAt (assocForm G).base i (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, E.isNonterminal_iff.mpr ⟨x, hx⟩, hp⟩
    exact ⟨_, sqInfoOfAssoc_infoOf_sqPos G hm hg⟩

/-- The bijection between the information sets of `i` in `assocForm G` and in `sqForm G`. -/
noncomputable def sqInfoEquivAssoc (i : N) : (assocForm G).InfoSet i ≃ (sqForm G).InfoSet i :=
  Equiv.ofBijective _ (sqInfoOfAssoc_bijective G i)

/-! ### Payoffs, strategies and beliefs -/

/-- The payoffs agree on corresponding terminal histories. -/
theorem liftPayoff_sqOfAssoc (j : N) {θ : (i : N) → Θ i} {z : List A}
    (hz : E.IsFiniteTerminal z) :
    (sqForm G).base.liftPayoff (sqPayoff G j) (sqOfAssoc E (assocHist θ z)) =
      (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z) := by
  rw [sqOfAssoc_assocHist, liftPayoff_sq G j hz, liftPayoff_assoc G j hz]

/-- At the corresponding information set, `sqProfile G σ` gives the component `x` of the mover
`i` the probability `assocProfile G σ` gives `x`. -/
theorem sqProfile_sqInfoOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (x : A) :
    sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) =
      assocProfile G σ i S (Sum.inr x) := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm']
  have h1 := behavAt_sqProfile G σ hk hm' x
  have h2 := behavAt_assocBehav G σ hm x
  unfold ImperfectGameForm.behavAt at h1 h2
  rw [h1]
  exact h2.symm

/-- Both profiles vanish off the mover's own actions. -/
theorem sqProfile_sqInfoOfAssoc_zero (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) :
    (∀ θ, sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inl θ) = 0 ∧
      assocProfile G σ i S (Sum.inl θ) = 0) ∧
    (∀ x, sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inr x)) = 0) ∧
    ∀ k x, k ≠ i → sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨k, x⟩)) = 0 := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun k x hk => ?_⟩
  simp [sqProfile, hk]

/-- The beliefs agree: at `sqHist θ h` the belief `sqBelief G σ µ` is the product
`∏_{j ≠ i} µⱼ(h)(θⱼ)` of `prodBelief G µ` (the trailing product of components is empty). -/
theorem sqBelief_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} (T : (sqForm G).InfoSet i)
    (S : (assocForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List A) :
    sqBelief G σ μ i T (sqOfAssoc E (assocHist θ h)) = prodBelief G μ i S (assocHist θ h) := by
  have e := sqBelief_sqHist_append G σ μ T θ h []
  simp only [List.map_nil, List.append_nil, List.prod_nil, mul_one] at e
  rw [sqOfAssoc_assocHist, e, prodBelief_assocHist]

/-! ### Outcomes and conditional expected payoffs -/

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

omit [Fintype A] in
/-- The terminal histories of `sqForm G` are the images of those of `assocForm G`. -/
theorem sq_termSet_eq_image :
    (sqForm G).termSet (sq_finite G hfin) =
      ((assocForm G).termSet (assoc_finite G hfin)).image (sqOfAssoc E) := by
  rw [sq_termSet G hfin, assoc_termSet G hfin, Finset.image_image]
  refine Finset.image_congr fun p _ => ?_
  exact (sqOfAssoc_assocHist p.1 p.2).symm

/-- The probability of `(θ, h)` under `assocProfile G σ` is the probability of `sqHist θ h`
under `sqProfile G σ` (both `∏ᵢ pᵢ(θᵢ) · P(h | σ(θ))`). -/
theorem behavOutcome_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i)
    {h : List A} (hh : h ∈ E.H) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqOfAssoc E (assocHist θ h)) =
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (assocHist θ h) := by
  rw [sqOfAssoc_assocHist, behavOutcome_sq G hfin σ θ h hh, behavOutcome_assoc G hfin σ θ h hh]

/-- The conditional expected payoffs at corresponding information sets agree (both are type
`θᵢ`'s expected payoff `typePayoff` at `h`). -/
theorem condExpPayoff_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} (S : (assocForm G).InfoSet i) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqBelief G σ μ) (sqInfoOfAssoc G S) i =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (prodBelief G μ) S i := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm', condExpPayoff_sq G hfin σ μ hk hm',
    condExpPayoff_assoc G hfin σ μ hm]

/-- **The general associated game reduces to O&R's one-mover associated game when
`|P(h)| = 1`** (O&R, §12.3, pp. 231-234). For `G : BEGOA E.toSimultaneous Θ`: the movers at
`h` are `[P(h)]`; `sqOfAssoc` embeds the histories of `assocForm G` into those of `sqForm G`
(injectively, terminal onto terminal, movers to movers), every other nonempty history of
`sqForm G` being an assembly node with a Dirac chance move; it maps every information set onto
an information set (a bijection of the information sets of each player); payoffs, the profiles
`sqProfile G σ`/`assocProfile G σ`, the beliefs `sqBelief G σ µ`/`prodBelief G µ`, the
probabilities of histories and the conditional expected payoffs correspond. -/
theorem sq_agrees_assoc :
    (∀ h : List A, sqMovers E.toSimultaneous h = [E.player h]) ∧
    (∀ (θ : (i : N) → Θ i) (h : List A),
      sqOfAssoc E (assocHist θ h) = sqHist E.toSimultaneous θ h) ∧
    (∀ l, l ∈ (assocForm G).base.form.H → sqOfAssoc E l ∈ (sqForm G).base.form.H) ∧
    Set.InjOn (sqOfAssoc E) (assocForm G).base.form.H ∧
    (sqForm G).termSet (sq_finite G hfin) =
      ((assocForm G).termSet (assoc_finite G hfin)).image (sqOfAssoc E) ∧
    (∀ i (θ : (j : N) → Θ j) h, MovesAt (sqForm G).base i (sqOfAssoc E (assocHist θ h)) ↔
      MovesAt (assocForm G).base i (assocHist θ h)) ∧
    (∀ l, l ∈ (sqForm G).base.form.H → l = [] ∨
      (∃ θ h, h ∈ E.H ∧ l = sqOfAssoc E (assocHist θ h)) ∨
      ∃ θ h x, h ++ [x] ∈ E.H ∧
        l = sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] ∧
        ∃ hc : (sqForm G).base.IsChanceHistory l,
          (sqForm G).base.chance l hc = PMF.pure (Sum.inr (Sum.inr x))) ∧
    (∀ i l, MovesAt (assocForm G).base i l →
      sqOfAssoc E '' (assocForm G).info l = (sqForm G).info (sqOfAssoc E l)) ∧
    (∀ i, Bijective (sqInfoOfAssoc G (i := i))) ∧
    (∀ j (θ : (i : N) → Θ i) z, E.IsFiniteTerminal z →
      (sqForm G).base.liftPayoff (sqPayoff G j) (sqOfAssoc E (assocHist θ z)) =
        (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z)) ∧
    (∀ σ i (S : (assocForm G).InfoSet i) x,
      sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) =
        assocProfile G σ i S (Sum.inr x)) ∧
    (∀ σ μ i (S : (assocForm G).InfoSet i) θ h,
      sqBelief G σ μ i (sqInfoOfAssoc G S) (sqOfAssoc E (assocHist θ h)) =
        prodBelief G μ i S (assocHist θ h)) ∧
    (∀ σ θ h, h ∈ E.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqOfAssoc E (assocHist θ h)) =
        (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h)) ∧
    ∀ σ μ i (S : (assocForm G).InfoSet i),
      condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqBelief G σ μ) (sqInfoOfAssoc G S) i =
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (prodBelief G μ) S i :=
  ⟨sqMovers_toSimultaneous, sqOfAssoc_assocHist, fun _ hl => sqOfAssoc_mem hl,
    sqOfAssoc_injOn, sq_termSet_eq_image G hfin, fun _ _ _ => movesAt_sqOfAssoc_iff G,
    fun _ hl => sq_mem_cases_toSimultaneous G hl, fun _ _ hm => image_info_sqOfAssoc G hm,
    sqInfoOfAssoc_bijective G, fun j _ _ hz => liftPayoff_sqOfAssoc G j hz,
    fun σ _ S x => sqProfile_sqInfoOfAssoc G σ S x,
    fun σ μ _ S θ h => sqBelief_sqOfAssoc G σ μ _ S θ h,
    fun σ θ _ hh => behavOutcome_sqOfAssoc G hfin σ θ hh,
    fun σ μ _ S => condExpPayoff_sqOfAssoc G hfin σ μ S⟩

/-! ### The general results specialise -/

set_option synthInstance.maxSize 256 in
/-- With one mover per history, a perfect Bayesian equilibrium `((σᵢ), (µᵢ))` (Definition
232.1) gives a weak perfect Bayesian equilibrium (MWG Definition 9.C.3) both of the
sequentialised associated game, with `(sqProfile G σ, sqBelief G σ µ)`
(`isWeakPBE_of_isPBE_general`), and of O&R's associated game, with
`(assocProfile G σ, prodBelief G µ)` (`isWeakPBE_of_isPBE`); the two assessments correspond
(`sq_agrees_assoc`). -/
theorem isWeakPBE_of_isPBE_toSimultaneous {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    MWG.DynamicGames.IsWeakPBE
      ((sqForm G).toMWG (sq_finite G hfin) (sq_h0 G) (sqPayoff G))
      (fun j => (sqForm G).toMWGBeh (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G σ j))
      (toMWGBelief (sqForm G) (sqBelief G σ μ)) ∧
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  ⟨isWeakPBE_of_isPBE_general G hfin hP, isWeakPBE_of_isPBE G hfin hP⟩

/-- **Proposition 234.1** (O&R, p. 234), the general version specialised to one mover per
history. If `(β, µ)` is a sequential equilibrium of the sequentialised associated game
`sqForm G` of `G : BEGOA E.toSimultaneous Θ`, then there are type-indexed strategies `σ` and
common beliefs `µ'` (probability measures) such that `((σᵢ), (µ'ᵢ))` is a perfect Bayesian
equilibrium, `β` gives the action `x` at the information set corresponding to `I(θᵢ, h)` the
probability `assocProfile G σ` gives it, and the beliefs at the images `sqHist θ h` of the
histories `(θ, h)` are `prodBelief G µ'` (`∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`). -/
theorem proposition_234_1_general_toSimultaneous
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ A (fun _ => A) → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ A fun _ => A) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ,
      (∀ i (S : (assocForm G).InfoSet i) x,
        β i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) = assocProfile G σ i S (Sum.inr x)) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i), ∀ l ∈ S.1,
          μ i (sqInfoOfAssoc G S) (sqOfAssoc E l) = prodBelief G μ' i S l) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨σ, hσ, μ', hμ', hbel, -, -, hP⟩ := proposition_234_1_general G hfin hSE
  refine ⟨σ, fun i S x => ?_, μ', hμ', fun i S l hl => ?_, hP⟩
  · rw [← hσ i, sqProfile_sqInfoOfAssoc]
  · obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp (movesAt_of_mem S hl)
    rw [hbel i _ _ (Set.mem_image_of_mem _ hl), sqBelief_sqOfAssoc G σ μ' _ S θ h]

/-! ### Transport of assessments; sequential equilibria agree -/

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Every history of an information set of `assocForm G` is a `(θ, h)` with `h ∈ H`. -/
theorem assocHist_of_mem {i : N} (S : (assocForm G).InfoSet i) {l : List (AssocAct Θ A)}
    (hl : l ∈ S.1) : ∃ θ h, h ∈ E.H ∧ l = assocHist θ h := by
  obtain ⟨θ, h, rfl, hn, -⟩ := (movesAt_assoc_iff G).mp (movesAt_of_mem S hl)
  exact ⟨θ, h, hn.1, rfl⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem inl_not_mem_actionsAt_assoc {i : N} (S : (assocForm G).InfoSet i)
    (θ : (j : N) → Θ j) : (Sum.inl θ : AssocAct Θ A) ∉ (assocForm G).actionsAt S.1 := by
  obtain ⟨θ', h, hm, rfl, -, -⟩ := exists_infoSet_assoc G S
  intro ha
  obtain ⟨x, e, -⟩ := (mem_actionsAt_assoc G hm).mp ha
  exact Sum.inl_ne_inr e

omit [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A]
  [∀ i, DecidableEq (Θ i)] in
theorem sqComp_inj {k k' : N} {x x' : A} :
    (Sum.inr (Sum.inl ⟨k, x⟩) : SqAct Θ A fun _ => A) = Sum.inr (Sum.inl ⟨k', x'⟩) ↔
      k = k' ∧ x = x' := by
  constructor
  · intro e
    have e' := congrArg (fun a : SqAct Θ A (fun _ => A) =>
      Sum.elim (fun _ => none) (Sum.elim (fun e => some (e.1, e.2)) fun _ => none) a) e
    simpa using e'
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The actions at the information set corresponding to `I(θᵢ, h)` are the choices
`⟨i, x⟩` of the actions `x ∈ A(I(θᵢ, h))`. -/
theorem mem_actionsAt_sqInfoOfAssoc_iff {i : N} (S : (assocForm G).InfoSet i)
    (a : SqAct Θ A fun _ => A) :
    a ∈ (sqForm G).actionsAt (sqInfoOfAssoc G S).1 ↔
      ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧ a = Sum.inr (Sum.inl ⟨i, x⟩) := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm', mem_actionsAt_sq G hx0 hk hm']
  change _ ↔ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt ((assocForm G).info (assocHist θ h)) ∧ _
  constructor
  · rintro ⟨b, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨a', (mem_actionsAt_assoc G hm).mpr ⟨a', rfl, ha'⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', e, hx'⟩ := (mem_actionsAt_assoc G hm).mp hx
    obtain rfl := Sum.inr_injective e
    exact ⟨x, ⟨x, hx', rfl⟩, rfl⟩

/-- A strategy of player `i` in `assocForm G` as a strategy in `sqForm G`: at the information
set corresponding to `S`, the component `⟨i, x⟩` gets the probability `bᵢ(S)(x)`, every other
action probability `0`. -/
noncomputable def sqBehOfAssoc {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ) :
    (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ :=
  fun T a => Sum.elim (fun _ => 0) (Sum.elim (fun e => if e.1 = i then
    b ((sqInfoEquivAssoc G i).symm T) (Sum.inr e.2) else 0) (fun _ => 0)) a

/-- A strategy of player `i` in `sqForm G` as a strategy in `assocForm G`. -/
noncomputable def assocBehOfSq {i : N} (b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ) :
    (assocForm G).InfoSet i → AssocAct Θ A → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (fun x => b (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩))) a

/-- The history `(θ, h)` of `assocForm G` read from a history of `sqForm G` (the left inverse of
`sqOfAssoc` on the histories). -/
def assocOfSq (l : List (SqAct Θ A fun _ => A)) : List (AssocAct Θ A) :=
  match sqHead l with
  | some θ => assocHist θ (sqX l)
  | none => []

/-- A belief system of `assocForm G` as one of `sqForm G`. -/
noncomputable def sqBelOfAssoc (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) :
    (j : N) → (sqForm G).InfoSet j → List (SqAct Θ A fun _ => A) → ℝ :=
  fun j T l => μ j ((sqInfoEquivAssoc G j).symm T) (assocOfSq l)

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqInfoEquivAssoc_symm_apply {i : N} (S : (assocForm G).InfoSet i) :
    (sqInfoEquivAssoc G i).symm (sqInfoOfAssoc G S) = S :=
  (sqInfoEquivAssoc G i).symm_apply_apply S

omit [DecidableEq N] [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A]
  [∀ i, DecidableEq (Θ i)] in
theorem assocOfSq_sqOfAssoc {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    assocOfSq (sqOfAssoc E l) = l := by
  rcases hl with rfl | ⟨θ, h, -, rfl⟩
  · rfl
  · rw [sqOfAssoc_assocHist]
    have e1 : sqHead (sqHist E.toSimultaneous θ h) = some θ := rfl
    simp only [assocOfSq, e1, sqX_sqHist]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_self {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (S : (assocForm G).InfoSet i) (x : A) :
    sqBehOfAssoc G b (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) = b S (Sum.inr x) := by
  simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl, ↓reduceIte, sqInfoEquivAssoc_symm_apply]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_ne {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (T : (sqForm G).InfoSet i) {k : N} (hk : k ≠ i) (x : A) :
    sqBehOfAssoc G b T (Sum.inr (Sum.inl ⟨k, x⟩)) = 0 := by
  simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl, hk, ↓reduceIte]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBelOfAssoc_sqOfAssoc
    (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) {j : N}
    (S : (assocForm G).InfoSet j) {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    sqBelOfAssoc G μ j (sqInfoOfAssoc G S) (sqOfAssoc E l) = μ j S l := by
  simp only [sqBelOfAssoc, sqInfoEquivAssoc_symm_apply, assocOfSq_sqOfAssoc hl]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_update (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ) (i : N)
    (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ) :
    update (fun j => sqBehOfAssoc G (β j)) i (sqBehOfAssoc G b) =
      fun j => sqBehOfAssoc G (update β i b j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The transport of a behavioral strategy is a behavioral strategy. -/
theorem isBehavioral_sqBehOfAssoc {i : N} {b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ}
    (hb : (assocForm G).IsBehavioral i b) : (sqForm G).IsBehavioral i (sqBehOfAssoc G b) := by
  intro T
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
  have hS := hb S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · rcases a with θ | (⟨k, x⟩ | x)
    · exact le_rfl
    · by_cases hk : k = i
      · subst hk
        rw [sqBehOfAssoc_self]
        exact hS.1 _
      · rw [sqBehOfAssoc_ne G b _ hk]
    · exact le_rfl
  · rcases a with θ | (⟨k, x⟩ | x)
    · rfl
    · by_cases hk : k = i
      · subst hk
        rw [sqBehOfAssoc_self]
        exact hS.2.1 _ fun hx => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S _).mpr ⟨x, hx, rfl⟩)
      · exact sqBehOfAssoc_ne G b _ hk x
    · rfl
  · rw [sum_sqAct _ i (fun _ => rfl) (fun _ => rfl) fun k x hk => sqBehOfAssoc_ne G b _ hk x,
      ← hS.2.2, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun θ _ => hS.2.1 _ (inl_not_mem_actionsAt_assoc G S θ), zero_add]
    exact Finset.sum_congr rfl fun x _ => sqBehOfAssoc_self G b S x

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The transport of a behavioral strategy of `sqForm G` is a behavioral strategy. -/
theorem isBehavioral_assocBehOfSq {i : N}
    {b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ}
    (hb : (sqForm G).IsBehavioral i b) : (assocForm G).IsBehavioral i (assocBehOfSq G b) := by
  intro S
  have hT := hb (sqInfoOfAssoc G S)
  have hoff : ∀ a, (¬ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧
      a = Sum.inr (Sum.inl ⟨i, x⟩)) → b (sqInfoOfAssoc G S) a = 0 := fun a ha =>
    hT.2.1 a fun h => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S a).mp h)
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · rcases a with θ | x
    · exact le_rfl
    · exact hT.1 _
  · rcases a with θ | x
    · rfl
    · refine hoff _ fun ⟨x', hx', e⟩ => ha ?_
      rw [(sqComp_inj.mp e).2]
      exact hx'
  · rw [Fintype.sum_sum_type, ← hT.2.2,
      sum_sqAct _ i (fun θ => hoff _ (by rintro ⟨x, -, e⟩; exact Sum.inl_ne_inr e))
        (fun x => hoff _ (by rintro ⟨x', -, e⟩; simp at e))
        (fun k x hk => hoff _ (by rintro ⟨x', -, e⟩; exact hk (sqComp_inj.mp e).1))]
    simp only [assocBehOfSq, Sum.elim_inl, Finset.sum_const_zero, zero_add, Sum.elim_inr]

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Transporting a behavioral strategy of `sqForm G` back and forth gives it back. -/
theorem sqBehOfAssoc_assocBehOfSq {i : N}
    {b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ}
    (hb : (sqForm G).IsBehavioral i b) : sqBehOfAssoc G (assocBehOfSq G b) = b := by
  funext T a
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
  have hoff : ∀ a, (¬ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧
      a = Sum.inr (Sum.inl ⟨i, x⟩)) → b (sqInfoOfAssoc G S) a = 0 := fun a ha =>
    (hb _).2.1 a fun h => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S a).mp h)
  rcases a with θ | (⟨k, x⟩ | x)
  · exact (hoff _ (by rintro ⟨x, -, e⟩; exact Sum.inl_ne_inr e)).symm
  · by_cases hk : k = i
    · subst hk
      rw [sqBehOfAssoc_self]
      rfl
    · rw [sqBehOfAssoc_ne G _ _ hk]
      exact (hoff _ (by rintro ⟨x', -, e⟩; exact hk (sqComp_inj.mp e).1)).symm
  · exact (hoff _ (by rintro ⟨x', -, e⟩; simp at e)).symm

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Transporting a strategy of `assocForm G` that vanishes on the draws of types back and
forth gives it back. -/
theorem assocBehOfSq_sqBehOfAssoc {i : N} {b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ}
    (hb : ∀ S θ, b S (Sum.inl θ) = 0) : assocBehOfSq G (sqBehOfAssoc G b) = b := by
  funext S a
  rcases a with θ | x
  · exact (hb S θ).symm
  · exact sqBehOfAssoc_self G b S x

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isCompletelyMixed_sqBehOfAssoc
    {α : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    (h : IsCompletelyMixed (assocForm G) α) :
    IsCompletelyMixed (sqForm G) fun j => sqBehOfAssoc G (α j) := by
  refine ⟨fun j => isBehavioral_sqBehOfAssoc G (h.1 j), fun j T a ha => ?_⟩
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
  obtain ⟨x, hx, rfl⟩ := (mem_actionsAt_sqInfoOfAssoc_iff G S a).mp ha
  change 0 < sqBehOfAssoc G (α j) _ _
  rw [sqBehOfAssoc_self]
  exact h.2 j S _ hx

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isCompletelyMixed_assocBehOfSq
    {β : (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    (h : IsCompletelyMixed (sqForm G) β) :
    IsCompletelyMixed (assocForm G) fun j => assocBehOfSq G (β j) := by
  refine ⟨fun j => isBehavioral_assocBehOfSq G (h.1 j), fun j S a ha => ?_⟩
  rcases a with θ | x
  · exact absurd ha (inl_not_mem_actionsAt_assoc G S θ)
  · exact h.2 j _ _ ((mem_actionsAt_sqInfoOfAssoc_iff G S _).mpr ⟨x, ha, rfl⟩)

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem tendsto_sqBehOfAssoc {βs : ℕ → (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    (h : Filter.Tendsto βs Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n j => sqBehOfAssoc G (βs n j)) Filter.atTop
      (nhds fun j => sqBehOfAssoc G (β j)) := by
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro T
  rw [tendsto_pi_nhds]
  intro a
  rcases a with θ | (⟨k, x⟩ | x)
  · exact tendsto_const_nhds
  · simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _) _
    · exact tendsto_const_nhds
  · exact tendsto_const_nhds

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem tendsto_assocBehOfSq
    {βs : ℕ → (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    {β : (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    (h : Filter.Tendsto βs Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n j => assocBehOfSq G (βs n j)) Filter.atTop
      (nhds fun j => assocBehOfSq G (β j)) := by
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro S
  rw [tendsto_pi_nhds]
  intro a
  rcases a with θ | x
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _) _

omit [Fintype A] in
/-- The histories of the information set corresponding to `S`, as a finite set. -/
theorem infoFinset_sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i) :
    infoFinset (sqForm G) (sq_finite G hfin) (sqInfoOfAssoc G S).1 =
      (infoFinset (assocForm G) (assoc_finite G hfin) S.1).image (sqOfAssoc E) := by
  ext l'
  rw [mem_infoFinset, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (mem_infoFinset S).mpr hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (mem_infoFinset S).mp hl, rfl⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sum_infoFinset_sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i)
    (f : List (SqAct Θ A fun _ => A) → ℝ) :
    ∑ l' ∈ infoFinset (sqForm G) (sq_finite G hfin) (sqInfoOfAssoc G S).1, f l' =
      ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin) S.1, f (sqOfAssoc E l) := by
  classical
  rw [infoFinset_sqInfoOfAssoc G hfin, Finset.sum_image fun l hl l' hl' e =>
    sqOfAssoc_injOn (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1
      (movesAt_of_mem S ((mem_infoFinset S).mp hl')).1.1 e]

/-- The probability of the moves from `(θ, h)` to `(θ, (h, y))` under `β` equals that of the
moves from `sqHist θ h` to `sqHist θ (h, y)` under the transported profile. -/
theorem pathProb_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (θ : (i : N) → Θ i) (h : List A) :
    ∀ y, h ++ y ∈ E.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun j => sqBehOfAssoc G (β j)) (sqOfAssoc E (assocHist θ h))
          (sqOfAssoc E (assocHist θ (h ++ y))) =
        pathProb (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β
          (assocHist θ h) (assocHist θ (h ++ y)) := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, pathProb_self, pathProb_self]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : h ++ y ∈ E.H := E.mem_of_append_mem _ [x] hy
    have hn : E.IsNonterminal (h ++ y) := E.isNonterminal_iff.mpr ⟨x, hy⟩
    have hm : MovesAt (assocForm G).base (E.player (h ++ y)) (assocHist θ (h ++ y)) :=
      (movesAt_assoc_iff G).mpr ⟨θ, _, rfl, hn, rfl⟩
    have hm' := movesAt_sqOfAssoc G hm
    have hpre : assocHist θ h <+: assocHist θ (h ++ y) :=
      assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩
    have hpre' : sqOfAssoc E (assocHist θ h) <+: sqOfAssoc E (assocHist θ (h ++ y)) := by
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist]
      exact sqHist_prefix _ θ h y
    set L := sqHist E.toSimultaneous θ (h ++ y) ++ sqBlock E.toSimultaneous (h ++ y) x with hL
    have e : sqOfAssoc E (assocHist θ (h ++ y) ++ [Sum.inr x]) = L ++ [Sum.inr (Sum.inr x)] := by
      rw [assocHist_append, sqOfAssoc_assocHist, sqHist_append]
    have hc : (sqForm G).base.IsChanceHistory L :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, _, x, hy, rfl⟩)
    have hch : ((sqForm G).base.chance L hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hy hc]
      simp
    have hpreL : sqOfAssoc E (assocHist θ h) <+: L := by
      rw [hL, sqOfAssoc_assocHist]
      exact (sqHist_prefix _ θ h y).trans (List.prefix_append _ _)
    have eL : L = sqOfAssoc E (assocHist θ (h ++ y)) ++
        [Sum.inr (Sum.inl ⟨E.player (h ++ y), x⟩)] := by
      rw [hL, sqBlock_toSimultaneous, sqOfAssoc_assocHist]
    rw [← List.append_assoc, ← assocHist_append, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      ← ih hy', e, pathProb_append_chance _ _ _ _ _ hpreL hc, hch, mul_one, eL,
      pathProb_append_movesAt _ _ _ _ _ hpre' hm']
    congr 1
    unfold ImperfectGameForm.behavAt
    rw [← sqInfoOfAssoc_infoOf G hm, sqBehOfAssoc_self]

/-- The probability of `(θ, h)` under `β` equals that of `sqHist θ h` under the transported
profile. -/
theorem behavOutcome_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (θ : (i : N) → Θ i) :
    ∀ h, h ∈ E.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun j => sqBehOfAssoc G (β j)) (sqOfAssoc E (assocHist θ h)) =
        (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β
          (assocHist θ h) := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (sqForm G).base.IsChanceHistory [] := (isChanceHistory_sq_iff G).mpr (Or.inl rfl)
    have hc' : (assocForm G).base.IsChanceHistory [] := (isChanceHistory_assoc_iff G).mpr rfl
    rw [sqOfAssoc_assocHist, sqHist_nil, assocHist_nil,
      (sqForm G).behavOutcome_append_chance _ _ _ _ hc,
      (assocForm G).behavOutcome_append_chance _ _ _ _ hc', ImperfectGameForm.behavOutcome_nil,
      ImperfectGameForm.behavOutcome_nil, sq_chance_nil_eq_assoc G hc hc']
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    have hm : MovesAt (assocForm G).base (E.player h) (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, rfl⟩
    have hm' := movesAt_sqOfAssoc G hm
    set L := sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x with hL
    have e : sqOfAssoc E (assocHist θ (h ++ [x])) = L ++ [Sum.inr (Sum.inr x)] := by
      rw [sqOfAssoc_assocHist, sqHist_append]
    have hc : (sqForm G).base.IsChanceHistory L :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
    have hch : ((sqForm G).base.chance L hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hx hc]
      simp
    have eL : L = sqOfAssoc E (assocHist θ h) ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
      rw [hL, sqBlock_toSimultaneous, sqOfAssoc_assocHist]
    rw [e, (sqForm G).behavOutcome_append_chance _ _ _ _ hc, hch, mul_one, eL,
      (sqForm G).behavOutcome_append_movesAt _ _ _ _ hm', ih hh, ← assocHist_append,
      (assocForm G).behavOutcome_append_movesAt _ _ _ _ hm]
    congr 1
    unfold ImperfectGameForm.behavAt
    rw [← sqInfoOfAssoc_infoOf G hm, sqBehOfAssoc_self]

/-- The Bayes beliefs agree at corresponding histories. -/
theorem bayesBeliefs_sqBehOfAssoc (α : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    {j : N} (S : (assocForm G).InfoSet j) {l : List (AssocAct Θ A)} (hl : l ∈ S.1) :
    bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun k => sqBehOfAssoc G (α k)) j (sqInfoOfAssoc G S) (sqOfAssoc E l) =
      bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) α j S l := by
  obtain ⟨θ, h, hh, rfl⟩ := assocHist_of_mem G S hl
  simp only [bayesBeliefs]
  rw [behavOutcome_sqBehOfAssoc G hfin α θ h hh, sum_infoFinset_sqInfoOfAssoc G hfin]
  congr 1
  refine Finset.sum_congr rfl fun l' hl' => ?_
  obtain ⟨θ', h', hh', rfl⟩ := assocHist_of_mem G S ((mem_infoFinset S).mp hl')
  exact behavOutcome_sqBehOfAssoc G hfin α θ' h' hh'

/-- The conditional expected payoffs of the transported assessment at the corresponding
information sets agree with those of `(β, µ)`. -/
theorem condExpPayoff_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (j : N) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun k => sqBehOfAssoc G (β k)) (sqBelOfAssoc G μ) (sqInfoOfAssoc G S) j =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ S j := by
  have hNA := (assoc_hasPerfectRecall G).noAbsentMindedness
  have hNA' := (sq_hasPerfectRecall G).noAbsentMindedness
  unfold condExpPayoff
  rw [sq_termSet_eq_image G hfin, Finset.sum_image fun z hz z' hz' e => sqOfAssoc_injOn
    (((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz).1
    (((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz').1 e]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := ((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz
  obtain ⟨θ', z', rfl⟩ : ∃ θ' z', z = assocHist θ' z' := by
    rcases hzT.1 with rfl | ⟨θ', z', -, rfl⟩
    · obtain ⟨a, ha⟩ := (assoc_h0 G).2
      exact absurd ha (hzT.2 a)
    · exact ⟨θ', z', rfl⟩
  have hz' : E.IsFiniteTerminal z' := assoc_isFiniteTerminal_iff.mp hzT
  rw [liftPayoff_sqOfAssoc G j hz']
  congr 1
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hmemS : ∀ θ'', assocHist θ'' h ∈ ((assocForm G).infoOf hm).1 ↔ θ'' i = θ i := by
    intro θ''
    change _ ∈ (assocForm G).info (assocHist θ h) ↔ _
    rw [mem_info_assoc, hp]
  by_cases hc : θ' i = θ i ∧ h <+: z'
  · obtain ⟨hθ, y, rfl⟩ := hc
    have hmem := (hmemS θ').mpr hθ
    have hmem' : sqOfAssoc E (assocHist θ' h) ∈
        (sqInfoOfAssoc G ((assocForm G).infoOf hm)).1 := Set.mem_image_of_mem _ hmem
    have hpre' : sqOfAssoc E (assocHist θ' h) <+: sqOfAssoc E (assocHist θ' (h ++ y)) := by
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist]
      exact sqHist_prefix _ θ' h y
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ hmem
      (assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩),
      condOutcome_of_prefix _ _ _ _ hNA' _ _ _ hmem' hpre',
      sqBelOfAssoc_sqOfAssoc G μ _ (movesAt_of_mem _ hmem).1.1,
      pathProb_sqBehOfAssoc G hfin β θ' h y hz'.1]
  · refine (condOutcome_of_no_prefix _ _ _ _ _ _ _ ?_).trans
      (condOutcome_of_no_prefix _ _ _ _ _ _ _ ?_).symm
    · rintro l' ⟨l, hl, rfl⟩ hpre
      obtain ⟨θ'', h'', -, rfl⟩ := assocHist_of_mem G _ hl
      have hθ'' := hl
      change assocHist θ'' h'' ∈ (assocForm G).info (assocHist θ h) at hθ''
      rw [info_assocHist, hp] at hθ''
      obtain ⟨θ₃, hθ₃, e⟩ := hθ''
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist, ← sqPos_zero _ θ₃ h x0] at hpre
      obtain ⟨rfl, hpz⟩ := sqPos_prefix_sqHist _ hpre
      exact hc ⟨hθ₃, hpz⟩
    · intro l hl hpre
      change l ∈ (assocForm G).info (assocHist θ h) at hl
      rw [info_assocHist, hp] at hl
      obtain ⟨θ'', hθ'', rfl⟩ := hl
      obtain ⟨rfl, hpz⟩ := assocHist_prefix_iff.mp hpre
      exact hc ⟨hθ'', hpz⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isBeliefs_sqBelOfAssoc
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hμ : IsBeliefs (assocForm G) (assoc_finite G hfin) μ) :
    IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelOfAssoc G μ) := by
  classical
  intro j T
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
  refine ⟨fun l' hl' => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := hl'
    rw [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
    exact (hμ j S).1 l hl
  · rw [sum_infoFinset_sqInfoOfAssoc G hfin, ← (hμ j S).2]
    exact Finset.sum_congr rfl fun l hl =>
      sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1

/-- **Sequential equilibria of the two associated games agree** (O&R, §12.3, p. 234, one mover
per history). An assessment `(β, µ)` of O&R's associated game `assocForm G` is a sequential
equilibrium (Definition 225.1) iff its transport `(sqBehOfAssoc β, sqBelOfAssoc µ)` is a
sequential equilibrium of the sequentialised associated game `sqForm G` (for `β` vanishing on
the draws of types, as every behavioral strategy does). -/
theorem isSeqEquilibrium_assoc_iff_sq
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hb0 : ∀ j S θ, β j S (Sum.inl θ) = 0) :
    IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ ↔
      IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun j => sqBehOfAssoc G (β j)) (sqBelOfAssoc G μ) := by
  constructor
  · rintro ⟨⟨hβ, hμ⟩, hSR, βs, hcm, hlim, hbel⟩
    refine ⟨⟨fun j => isBehavioral_sqBehOfAssoc G (hβ j), isBeliefs_sqBelOfAssoc G hfin hμ⟩,
      fun i T b' hb' => ?_, fun n j => sqBehOfAssoc G (βs n j),
      fun n => isCompletelyMixed_sqBehOfAssoc G (hcm n), tendsto_sqBehOfAssoc G hlim,
      fun j T l' hl' => ?_⟩
    · obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
      rw [← sqBehOfAssoc_assocBehOfSq G hb', sqBehOfAssoc_update, condExpPayoff_sqBehOfAssoc G hfin,
        condExpPayoff_sqBehOfAssoc G hfin]
      exact hSR i S _ (isBehavioral_assocBehOfSq G hb')
    · obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
      obtain ⟨l, hl, rfl⟩ := hl'
      have e : (fun n => bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun k => sqBehOfAssoc G (βs n k)) j (sqInfoOfAssoc G S) (sqOfAssoc E l)) =
          fun n => bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
            (assocPayoff G) (βs n) j S l :=
        funext fun n => bayesBeliefs_sqBehOfAssoc G hfin (βs n) S hl
      rw [e, sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
      exact hbel j S l hl
  · rintro ⟨⟨hβ, hμ⟩, hSR, βs, hcm, hlim, hbel⟩
    have hβa : ∀ j, (assocForm G).IsBehavioral j (β j) := fun j => by
      have := isBehavioral_assocBehOfSq G (hβ j)
      rwa [assocBehOfSq_sqBehOfAssoc G (hb0 j)] at this
    have hμa : IsBeliefs (assocForm G) (assoc_finite G hfin) μ := by
      intro j S
      refine ⟨fun l hl => ?_, ?_⟩
      · have := (hμ j (sqInfoOfAssoc G S)).1 _ (Set.mem_image_of_mem _ hl)
        rwa [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1] at this
      · rw [← (hμ j (sqInfoOfAssoc G S)).2, sum_infoFinset_sqInfoOfAssoc G hfin]
        exact Finset.sum_congr rfl fun l hl =>
          (sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1).symm
    refine ⟨⟨hβa, hμa⟩, fun i S b hb => ?_, fun n j => assocBehOfSq G (βs n j),
      fun n => isCompletelyMixed_assocBehOfSq G (hcm n), ?_, fun j S l hl => ?_⟩
    · have := hSR i (sqInfoOfAssoc G S) _ (isBehavioral_sqBehOfAssoc G hb)
      rwa [sqBehOfAssoc_update, condExpPayoff_sqBehOfAssoc G hfin,
        condExpPayoff_sqBehOfAssoc G hfin] at this
    · have := tendsto_assocBehOfSq G hlim
      rwa [show (fun j => assocBehOfSq G (sqBehOfAssoc G (β j))) = β from
        funext fun j => assocBehOfSq_sqBehOfAssoc G (hb0 j)] at this
    · have e : ∀ n, bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
          (assocPayoff G) (fun k => assocBehOfSq G (βs n k)) j S l =
          bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (βs n) j
            (sqInfoOfAssoc G S) (sqOfAssoc E l) := by
        intro n
        have e2 : (fun k => sqBehOfAssoc G (assocBehOfSq G (βs n k))) = βs n :=
          funext fun k => sqBehOfAssoc_assocBehOfSq G ((hcm n).1 k)
        rw [← bayesBeliefs_sqBehOfAssoc G hfin _ S hl, e2]
      rw [funext e, ← sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
      exact hbel j _ _ (Set.mem_image_of_mem _ hl)

/-- **Proposition 234.1** (O&R, p. 234), one mover per history, obtained from the general
version `proposition_234_1_general` through `isSeqEquilibrium_assoc_iff_sq`: the conclusion of
`proposition_234_1`. If `(β, µ)` is a sequential equilibrium of the associated game, there are
`σ` and common beliefs `µ'` (probability measures) with `β = assocBehav G σ`,
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`, and `((σᵢ), (µ'ᵢ))` a perfect Bayesian
equilibrium. -/
theorem proposition_234_1_of_general
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' := by
  have hβ := hSE.1.1
  have hb0 : ∀ j S θ, β j S (Sum.inl θ) = 0 := fun j S θ =>
    (hβ j S).2.1 _ (inl_not_mem_actionsAt_assoc G S θ)
  obtain ⟨σ, hσ, μ', hμ', hbel, hP⟩ := proposition_234_1_general_toSimultaneous G hfin
    ((isSeqEquilibrium_assoc_iff_sq G hfin hb0).mp hSE)
  refine ⟨σ, fun i => funext fun S => funext fun a => ?_, μ', hμ', fun i S θ h hm => ?_, hP⟩
  · rcases a with θ | x
    · exact (hb0 i S θ).symm
    · have e := hσ i S x
      rw [sqBehOfAssoc_self] at e
      exact e.symm
  · have e := hbel i S _ hm
    rwa [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hm).1.1, prodBelief_assocHist] at e

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 234.3: a perfect Bayesian equilibrium that is not a sequential equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, pp. 234-235 (Example
234.3, Figure 235.1), with the claims around it (claims 12.3.j and 12.3.k).

* **Tools** used by this module and by `ORPerfectBayesian.NoReversal` and
  `ORPerfectBayesian.Bargaining`: expected payoffs in two-player games
  (`typePayoff_fin_two_zero`, `typePayoff_fin_two_one`, type profiles `prof2`), pure deviations
  at one history (`isBehavStrategy_pureAt`), and three facts about the associated game:
  a consistent assessment `(β, µ')` with `β` given by `σ` comes from trembles `σⁿ → σ` whose type
  posteriors give the beliefs in the limit (`consistent_assoc_extract`); conversely such
  trembles make `(β, ∏ µⱼ)` consistent (`isConsistent_assoc_of`); and a perfect Bayesian
  equilibrium is sequentially rational in the associated game (`isSeqRational_of_isPBE`), so
  with such trembles it is a sequential equilibrium (`isSeqEquilibrium_of_isPBE`).
* **Example 234.3.** The game form of Figure 235.1 (`form234`; `Out = 0`, `C = 1`, `L = 2`,
  `M = 3`, `R = 4`, player 2's two unlabelled actions `0`, `1`), three equally likely types
  `x, y, z` of player 1 and arbitrary payoffs (`G234 u`). The profile `σ234` (the arrows of the
  figure) with the beliefs `µ234` satisfies all conditions of Definition 232.1 except possibly
  sequential rationality, whatever the payoffs (`example_234_3_a_iff`); for the payoffs `u234` it
  is a PBE (`example_234_3_a`). For every payoff function the associated assessment is not
  consistent (`example_234_3_b`: Bayes' rule at `I₂ᴸ` forces `cⁿₓ/cⁿ_y → 0`, at `I₂ᴹ`
  `cⁿ_y/cⁿₓ → 0`), so it is not a sequential equilibrium: the converse of Proposition 234.1 fails
  (`example_234_3_c`, `claim_12_3_j`, `claim_12_3_k`).
* **Claim 12.3.k, the other half.** Each of the two off-path beliefs is attainable on its own:
  with explicit trembles `tr234 q εₙ` (`εₙ = 1/(n + 3)`) the beliefs of `µ234` changed only at
  `I₂ᴹ` (to `y`) and those changed only at `I₂ᴸ` (to `x`) are both consistent with the behavior
  of `σ234`, for every payoff function (`claim_12_3_k_separate`).

## Departures

* "May (depending on the payoffs) be a perfect Bayesian equilibrium" is formalised as: whatever
  the payoffs, the pair meets every condition except sequential rationality, and for some payoffs
  it is a PBE. At `(C)` Bayesian updating forces `µ₁(C)` to put probability `1` on `z` (only `z`
  chooses `C`); the book does not state `µ₁(∅)`, `µ₁(C)`, `µ₁(Out)`.
* "Not consistent" is proved for every belief system that agrees with `µ234` at the two
  histories `(y, C, L)` and `(x, C, M)` (the only beliefs the book's argument uses).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Two-player tools -/

/-- The type profile `(a, b)` of a two-player game. -/
def prof2 {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : (j : Fin 2) → Θ j :=
  (piFinTwoEquiv Θ).symm (a, b)

theorem prof2_zero {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : prof2 a b 0 = a := by
  simp [prof2]

theorem prof2_one {Θ : Fin 2 → Type*} (a : Θ 0) (b : Θ 1) : prof2 a b 1 = b := by
  simp [prof2]

theorem sum_prof2 {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)] (f : ((j : Fin 2) → Θ j) → ℝ) :
    ∑ θ, f θ = ∑ a : Θ 0, ∑ b : Θ 1, f (prof2 a b) :=
  sum_types_fin_two f

variable {X : Type*} {B : Fin 2 → Type*} {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]
  {F : SimultaneousGameForm (Fin 2) X B}

/-- Player 1's (`0`) expected payoff in a two-player game. -/
theorem typePayoff_fin_two_zero (G : BEGOA F Θ) (hfin : F.form.H.Finite)
    (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (μ : (j : Fin 2) → List X → Θ j → ℝ)
    (s : List X → B 0 → ℝ) (t : Θ 0) (h : List X) :
    typePayoff G hfin σ μ 0 s t h = ∑ b : Θ 1, μ 1 h b *
      expectFrom F hfin (devProfile σ (prof2 t b) 0 s) h (G.payoff 0 (prof2 t b)) := by
  classical
  unfold typePayoff
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [sum_prof2, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [othersWeight, prof2_zero, prof2_one, he]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [othersWeight, prof2_zero, ha]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Player 2's (`1`) expected payoff in a two-player game. -/
theorem typePayoff_fin_two_one (G : BEGOA F Θ) (hfin : F.form.H.Finite)
    (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (μ : (j : Fin 2) → List X → Θ j → ℝ)
    (s : List X → B 1 → ℝ) (w : Θ 1) (h : List X) :
    typePayoff G hfin σ μ 1 s w h = ∑ a : Θ 0, μ 0 h a *
      expectFrom F hfin (devProfile σ (prof2 a w) 1 s) h (G.payoff 1 (prof2 a w)) := by
  classical
  unfold typePayoff
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [sum_prof2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [othersWeight, prof2_zero, prof2_one, he]
  · intro b _ hb
    simp [othersWeight, prof2_one, hb]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

omit [∀ i, Fintype (Θ i)] in
theorem dev_zero_zero (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 0 → ℝ) : devProfile σ θ 0 s 0 = s :=
  devProfile_self σ θ 0 s

omit [∀ i, Fintype (Θ i)] in
theorem dev_zero_one (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 0 → ℝ) : devProfile σ θ 0 s 1 = σ 1 (θ 1) :=
  devProfile_of_ne σ θ s (by decide)

omit [∀ i, Fintype (Θ i)] in
theorem dev_one_one (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 1 → ℝ) : devProfile σ θ 1 s 1 = s :=
  devProfile_self σ θ 1 s

omit [∀ i, Fintype (Θ i)] in
theorem dev_one_zero (σ : (j : Fin 2) → Θ j → List X → B j → ℝ) (θ : (j : Fin 2) → Θ j)
    (s : List X → B 1 → ℝ) : devProfile σ θ 1 s 0 = σ 0 (θ 0) :=
  devProfile_of_ne σ θ s (by decide)

/-- Replacing a behavioral strategy by a pure action `a ∈ Aᵢ(h₀)` at one history `h₀` gives a
behavioral strategy. -/
theorem isBehavStrategy_pureAt {N : Type*} {B : N → Type*} [∀ j, Fintype (B j)]
    [DecidableEq X] {F : SimultaneousGameForm N X B} {i : N} [DecidableEq (B i)]
    {s : List X → B i → ℝ} (hs : IsBehavStrategy F i s) (h₀ : List X) {a : B i}
    (ha : a ∈ F.actionSetOf i h₀) :
    IsBehavStrategy F i fun h b => if h = h₀ then (if b = a then 1 else 0) else s h b := by
  intro h hn hi
  by_cases e : h = h₀
  · subst e
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · simp only [↓reduceIte]
      split_ifs <;> norm_num
    · have hba : b ≠ a := fun e => hb (e ▸ ha)
      simp [hba]
    · simp
  · simp only [e, ↓reduceIte]
    exact hs h hn hi
end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Consistency and sequential rationality in the associated game -/

variable {N A : Type*} {Θ : N → Type*} {E : ExtensiveGameForm N A} [Fintype N] [DecidableEq N]
  [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)]
  (G : BEGOA E.toSimultaneous Θ) (hfin : E.H.Finite)

/-- **Consistency, unpacked.** If `(β, µ')`, with `β` given by the type-indexed profile `σ`, is a
consistent assessment of the associated game, then there are type-indexed trembles `σⁿ`
(behavioral, positive on every available action) converging to `σ` where the players move, such
that at every history `(θ, h)` of every information set `I(θᵢ, h)` the product of the type
posteriors `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` (the Bayes belief of `σⁿ`) tends to `µ'(I(θᵢ, h))(θ, h)`. -/
theorem consistent_assoc_extract {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ' : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hc : IsConsistentAssessment (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
      (assocPayoff G) (assocProfile G σ) μ') :
    ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      (∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t)) ∧
      (∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
        0 < σs n j t h x) ∧
      (∀ j (t : Θ j) h x, E.IsNonterminal h → E.player h = j →
        Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x))) ∧
      ∀ i (θ : (j : N) → Θ j) h (hm : MovesAt (assocForm G).base i (assocHist θ h)),
        Tendsto (fun n => ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ j)) atTop
          (𝓝 (μ' i ((assocForm G).infoOf hm) (assocHist θ h))) := by
  obtain ⟨βs, hcm, hlim, hbel⟩ := hc
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List A → A → ℝ, assocBehav G τ j = βs n j :=
    fun n j => exists_assocBehav G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List A → A → ℝ,
      ∀ n j, assocBehav G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprofs : ∀ n, βs n = assocProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
  have hσsb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t) := fun n j =>
    (isBehavioral_assocBehav G (σs n) j).mp (by rw [hσs n j]; exact (hcm n).1 j)
  obtain ⟨θ0⟩ := nonempty_profiles G
  have hmk : ∀ j (t : Θ j) h, E.IsNonterminal h → E.player h = j →
      MovesAt (assocForm G).base j (assocHist (update θ0 j t) h) :=
    fun j t h hn hp => (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hp⟩
  have hval : ∀ (τ : (k : N) → Θ k → List A → A → ℝ) (j : N) (t : Θ j) (h : List A) (x : A)
      (hm : MovesAt (assocForm G).base j (assocHist (update θ0 j t) h)),
      assocBehav G τ j ((assocForm G).infoOf hm) (Sum.inr x) = τ j t h x := by
    intro τ j t h x hm
    have e := behavAt_assocBehav G τ hm x
    rw [update_self] at e
    exact e
  have hσspos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x := by
    intro n j t h x hn hp hx
    have hm := hmk j t h hn hp
    have hc := (hcm n).2 j ((assocForm G).infoOf hm) (Sum.inr x)
      ((mem_actionsAt_assoc G hm).mpr ⟨x, rfl, hx⟩)
    rw [← hσs n j, hval] at hc
    exact hc
  have hL : ∀ n j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous (σs n) j t h :=
    fun n j t => typeLikelihood_pos (σs n) j t fun h x hn hp hx => hσspos n j t h x hn hp hx
  refine ⟨σs, hσsb, hσspos, fun j t h x hn hp => ?_, fun i θ h hm => ?_⟩
  · have hm := hmk j t h hn hp
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((assocForm G).infoOf hm)) (Sum.inr x)
    have e : assocProfile G σ j ((assocForm G).infoOf hm) (Sum.inr x) = σ j t h x :=
      hval σ j t h x hm
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval]
  · have hmem : assocHist θ h ∈ ((assocForm G).infoOf hm).1 := (assocForm G).mem_info i _ hm
    have key : ∀ n, ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ j) =
        bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (βs n) i ((assocForm G).infoOf hm) (assocHist θ h) := by
      intro n
      rw [hprofs n, ← prodBelief_assocHist G (typePosterior G (σs n)) ((assocForm G).infoOf hm)]
      exact prodBelief_eq_bayes G hfin (σs n) (hσsb n) (typePosterior G (σs n))
        (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
        (infoReach_pos_assoc G hfin (σs n) (hL n) hm) rfl
    exact (hbel i _ _ hmem).congr fun n => (key n).symm

/-- **Consistency from trembles.** If type-indexed trembles `σⁿ` (behavioral, positive on every
available action) converge to `σ` and their type posteriors converge to the common beliefs
`µⱼ(h)` at every nonterminal history, then the assessment `(β, ∏ µⱼ)` of the associated game
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) is consistent (Definition 224.2). -/
theorem isConsistent_assoc_of {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (σs : ℕ → (j : N) → Θ j → List A → A → ℝ)
    (hb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t))
    (hpos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x)
    (hconv : ∀ j t h x, Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)))
    (hpost : ∀ j h t, E.IsNonterminal h →
      Tendsto (fun n => typePosterior G (σs n) j h t) atTop (𝓝 (μ j h t))) :
    IsConsistentAssessment (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) := by
  have hL : ∀ n j t h, h ∈ E.H → 0 < typeLikelihood E.toSimultaneous (σs n) j t h :=
    fun n j t => typeLikelihood_pos (σs n) j t fun h x hn hp hx => hpos n j t h x hn hp hx
  refine ⟨fun n => assocProfile G (σs n), fun n => ⟨fun j =>
    (isBehavioral_assocBehav G _ j).mpr (hb n j), fun j S a ha => ?_⟩, ?_, ?_⟩
  · obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨x, rfl, hx⟩ := (mem_actionsAt_assoc G hm).mp ha
    have e := behavAt_assocBehav G (σs n) hm x
    unfold ImperfectGameForm.behavAt at e
    change 0 < assocBehav G (σs n) j ((assocForm G).infoOf hm) (Sum.inr x)
    rw [e]
    exact hpos n j (θ j) h x hn hp hx
  · rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro S
    rw [tendsto_pi_nhds]
    intro a
    rcases a with θ' | x
    · exact tendsto_const_nhds
    · exact hconv j _ _ x
  · intro i S l hl
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    have hl' : l ∈ (assocForm G).info (assocHist θ h) := hl
    rw [info_assocHist] at hl'
    obtain ⟨θ', hθ', rfl⟩ := hl'
    have hθ'' : θ' i = θ i := by
      have h1 : θ' (E.player h) = θ (E.player h) := hθ'
      rw [hp] at h1
      exact h1
    rw [prodBelief_assocHist]
    have key : ∀ n, ∏ j ∈ Finset.univ.erase i, typePosterior G (σs n) j h (θ' j) =
        bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G (σs n)) i ((assocForm G).infoOf hm) (assocHist θ' h) := by
      intro n
      rw [← prodBelief_assocHist G (typePosterior G (σs n)) ((assocForm G).infoOf hm)]
      exact prodBelief_eq_bayes G hfin (σs n) (hb n) (typePosterior G (σs n))
        (fun h' hh' _ j t => typePosterior_of_mem G _ hh' t) hm
        (infoReach_pos_assoc G hfin (σs n) (hL n) hm) hθ''
    exact (tendsto_finsetProd _ fun j _ => hpost j h (θ' j) hn).congr key

/-- **A perfect Bayesian equilibrium is sequentially rational in the associated game**: with the
beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)`, the profile `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` is sequentially rational
(Definition 224.1), because at `I(θᵢ, h)` every behavioral strategy of `i` of the associated
game gives type `θᵢ` the payoff of a strategy of `Γ` (`condExpPayoff_assoc`). -/
theorem isSeqRational_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    IsSeqRational (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) := by
  intro i S β' hβ'
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨τ, hτ⟩ := exists_assocBehav G β' hβ'
  have hupd : update (assocProfile G σ) i β' = assocProfile G (update σ i (τ i)) := by
    funext j
    by_cases hj : j = i
    · rw [hj, update_self, ← hτ]
      change assocBehav G τ i = assocBehav G (update σ i (τ i)) i
      unfold assocBehav
      rw [update_self]
    · rw [update_of_ne hj]
      change assocBehav G σ j = assocBehav G (update σ i (τ i)) j
      unfold assocBehav
      rw [update_of_ne hj]
  rw [hupd, condExpPayoff_assoc G hfin _ μ hm, condExpPayoff_assoc G hfin σ μ hm,
    typePayoff_update_self, update_self]
  have hs : IsBehavStrategy E.toSimultaneous i (τ i (θ i)) :=
    (isBehavioral_assocBehav G τ i).mp (by rw [hτ]; exact hβ') (θ i)
  exact hP.seqRational h hn i ((mem_players_toSimultaneous E).mpr hp.symm) (θ i) _ hs

/-- **A perfect Bayesian equilibrium supported by trembles is a sequential equilibrium**: if
`(σ, µ)` is a PBE and trembles `σⁿ → σ` have type posteriors converging to `µ` at the nonterminal
histories, then `(β, ∏ µⱼ)` is a sequential equilibrium of the associated game. -/
theorem isSeqEquilibrium_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ)
    (σs : ℕ → (j : N) → Θ j → List A → A → ℝ)
    (hb : ∀ n j t, IsBehavStrategy E.toSimultaneous j (σs n j t))
    (hpos : ∀ n j (t : Θ j) h x, E.IsNonterminal h → E.player h = j → h ++ [x] ∈ E.H →
      0 < σs n j t h x)
    (hconv : ∀ j t h x, Tendsto (fun n => σs n j t h x) atTop (𝓝 (σ j t h x)))
    (hpost : ∀ j h t, E.IsNonterminal h →
      Tendsto (fun n => typePosterior G (σs n) j h t) atTop (𝓝 (μ j h t))) :
    IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
      (assocProfile G σ) (prodBelief G μ) :=
  ⟨⟨fun j => (isBehavioral_assocBehav G σ j).mpr (hP.behav j),
    isBeliefs_prodBelief G hfin μ fun j h hn => hP.beliefs j h hn⟩,
    isSeqRational_of_isPBE G hfin hP, isConsistent_assoc_of G hfin σs hb hpos hconv hpost⟩

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-! ### Example 234.3 -/

/-- The histories of the game form of Figure 235.1 (O&R, p. 235), without the chance move
(the types of player 1): `Out = 0`, `C = 1`, `L = 2`, `M = 3`, `R = 4`; after `(C, K)` player 2
chooses one of two (unlabelled) actions `0`, `1`. -/
def hist234 : List (List (Fin 5)) :=
  [[], [0], [1], [1, 2], [1, 3], [1, 4], [1, 2, 0], [1, 2, 1], [1, 3, 0], [1, 3, 1], [1, 4, 0],
    [1, 4, 1]]

/-- The game form of Figure 235.1: player 1 (`0`) moves at `∅` and `(C)`, player 2 (`1`) after
`(C, K)`. -/
abbrev form234 : ExtensiveGameForm (Fin 2) (Fin 5) :=
  ExtensiveGameForm.ofList hist234 (by decide) (by decide) fun h => if h.length = 2 then 1 else 0

theorem mem234 {h : List (Fin 5)} : h ∈ form234.H ↔ h ∈ hist234 :=
  ExtensiveGameForm.mem_ofList

theorem fin234 : form234.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

theorem p234_nil : (if ([] : List (Fin 5)).length = 2 then (1 : Fin 2) else 0) = 0 := rfl

theorem p234_one : (if [(1 : Fin 5)].length = 2 then (1 : Fin 2) else 0) = 0 := rfl

theorem p234_two (k : Fin 5) : (if [1, k].length = 2 then (1 : Fin 2) else 0) = 1 := rfl

theorem nt234 {h : List (Fin 5)} (hh : h ∈ hist234) (a : Fin 5) (ha : h ++ [a] ∈ hist234) :
    form234.toSimultaneous.form.IsNonterminal h :=
  ⟨mem234.mpr hh, a, mem234.mpr ha⟩

theorem exp234_term {z : List (Fin 5)} (hz : z ∈ hist234 ∧ ∀ a : Fin 5, z ++ [a] ∉ hist234)
    (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s z g = g z :=
  expectFrom_of_terminal _ _ _ ⟨mem234.mpr hz.1, fun a ha => hz.2 a (mem234.mp ha)⟩ g

theorem exp234_out {z : List (Fin 5)} (hz : z ∉ hist234)
    (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s z g = 0 :=
  expectFrom_of_not_mem _ _ _ (fun h => hz (mem234.mp h)) g

/-- Expected values after `(C, K)`. -/
theorem exp234_k (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ)
    (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    expectFrom form234.toSimultaneous fin234 s [1, k] g =
      s 1 [1, k] 0 * g [1, k, 0] + s 1 [1, k] 1 * g [1, k, 1] := by
  rcases hk with rfl | rfl | rfl <;>
  · rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 0 (by decide)), Fin.sum_univ_five]
    simp (disch := decide) only [moveProb_toSimultaneous, p234_two, List.cons_append,
      List.nil_append, exp234_term, exp234_out, mul_zero, add_zero]

/-- Expected values after `(C)`. -/
theorem exp234_1 (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s [1] g =
      s 0 [1] 2 * (s 1 [1, 2] 0 * g [1, 2, 0] + s 1 [1, 2] 1 * g [1, 2, 1]) +
      s 0 [1] 3 * (s 1 [1, 3] 0 * g [1, 3, 0] + s 1 [1, 3] 1 * g [1, 3, 1]) +
      s 0 [1] 4 * (s 1 [1, 4] 0 * g [1, 4, 0] + s 1 [1, 4] 1 * g [1, 4, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 2 (by decide)), Fin.sum_univ_five]
  simp (disch := decide) only [moveProb_toSimultaneous, p234_one, List.cons_append,
    List.nil_append, exp234_out, mul_zero, zero_add]
  rw [exp234_k s g 2 (by decide), exp234_k s g 3 (by decide), exp234_k s g 4 (by decide)]

/-- Expected values at the start. -/
theorem exp234_0 (s : (j : Fin 2) → List (Fin 5) → Fin 5 → ℝ) (g : List (Fin 5) → ℝ) :
    expectFrom form234.toSimultaneous fin234 s [] g =
      s 0 [] 0 * g [0] + s 0 [] 1 * (
      s 0 [1] 2 * (s 1 [1, 2] 0 * g [1, 2, 0] + s 1 [1, 2] 1 * g [1, 2, 1]) +
      s 0 [1] 3 * (s 1 [1, 3] 0 * g [1, 3, 0] + s 1 [1, 3] 1 * g [1, 3, 1]) +
      s 0 [1] 4 * (s 1 [1, 4] 0 * g [1, 4, 0] + s 1 [1, 4] 1 * g [1, 4, 1])) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt234 (by decide) 0 (by decide)), Fin.sum_univ_five]
  simp (disch := decide) only [moveProb_toSimultaneous, p234_nil, List.nil_append,
    exp234_term, exp234_out, mul_zero, add_zero]
  rw [exp234_1]

/-- One more move in Figure 235.1. -/
theorem append234 {h : List (Fin 5)} {a : Fin 5} (ha : h ++ [a] ∈ form234.H) :
    (h = [] ∧ (a = 0 ∨ a = 1)) ∨ (h = [1] ∧ (a = 2 ∨ a = 3 ∨ a = 4)) ∨
      ((h = [1, 2] ∨ h = [1, 3] ∨ h = [1, 4]) ∧ (a = 0 ∨ a = 1)) := by
  rw [mem234] at ha
  rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  all_goals simp [hist234] at ha ⊢
  all_goals tauto

theorem nonterminal234 {h : List (Fin 5)} :
    form234.toSimultaneous.form.IsNonterminal h ↔
      h = [] ∨ h = [1] ∨ h = [1, 2] ∨ h = [1, 3] ∨ h = [1, 4] := by
  constructor
  · rintro ⟨-, a, ha⟩
    rcases append234 ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h3 | h3 | h3, -⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact nt234 (by decide) 0 (by decide)
    · exact nt234 (by decide) 2 (by decide)
    all_goals exact nt234 (by decide) 0 (by decide)

/-- The types of Example 234.3: player 1 has three types `x = 0`, `y = 1`, `z = 2`, player 2
one. -/
abbrev T234 : Fin 2 → Type := fun i => Fin (if i = 0 then 3 else 1)

/-- Type `x`. -/
def tx : T234 0 := ⟨0, by decide⟩
/-- Type `y`. -/
def ty : T234 0 := ⟨1, by decide⟩
/-- Type `z`. -/
def tz : T234 0 := ⟨2, by decide⟩
/-- Player 2's type. -/
def w0 : T234 1 := ⟨0, by decide⟩

theorem T234_0_cases (t : T234 0) : t = tx ∨ t = ty ∨ t = tz := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 3 := by simpa using htv
  interval_cases tv
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem T234_1_eq (t : T234 1) : t = w0 := by
  obtain ⟨tv, htv⟩ := t
  have : tv < 1 := by simpa using htv
  interval_cases tv
  rfl

theorem sum_T234_0 (f : T234 0 → ℝ) : ∑ a, f a = f tx + f ty + f tz :=
  Fin.sum_univ_three f

theorem sum_T234_1 (f : T234 1 → ℝ) : ∑ a, f a = f w0 :=
  Fin.sum_univ_one f

/-- The priors of Example 234.3: player 1's types are equally likely. -/
noncomputable def prior234 : (i : Fin 2) → T234 i → ℝ := fun i _ => if i = 0 then 1 / 3 else 1

theorem prior234_pos : ∀ i t, 0 < prior234 i t := by
  intro i t
  unfold prior234
  split_ifs <;> norm_num

theorem prior234_sum : ∀ i, ∑ t, prior234 i t = 1 := by
  intro i
  unfold prior234
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> norm_num

/-- **Example 234.3** (O&R, pp. 234-235). The Bayesian extensive games with observable actions
with the structure of Figure 235.1: game form `form234`, three equally likely types of
player 1, one type of player 2, and arbitrary payoffs `u`. -/
noncomputable def G234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    BEGOA form234.toSimultaneous T234 where
  prior := prior234
  prior_pos := prior234_pos
  prior_sum := prior234_sum
  payoff := u

/-- Player 1's strategy: type `x` chooses `(Out, L)`, type `y` chooses `(Out, M)`, type `z`
chooses `(C, R)` (the arrows of Figure 235.1). -/
def s234 (t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if (a : ℕ) = (if t = 2 then 1 else 0) then 1 else 0
  | [1], a => if (a : ℕ) = t + 2 then 1 else 0
  | _, _ => 0

/-- Player 2's strategy: action `0` after every `(C, K)`. -/
def r234 : List (Fin 5) → Fin 5 → ℝ
  | [1, _], a => if a = 0 then 1 else 0
  | _, _ => 0

/-- The strategy profile of Example 234.3. -/
def σ234 : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ :=
  fun j t h => if j = 0 then s234 t h else r234 h

/-- Player 2's belief that player 1 is of type `t`: the prior at `∅`; `x` or `y` with
probability `1/2` each after `Out`; `z` after `C`; `y` after `(C, L)`, `x` after `(C, M)`, `z`
after `(C, R)`. -/
noncomputable def bel234 : List (Fin 5) → ℕ → ℝ
  | [], _ => 1 / 3
  | [0], t => if t = 2 then 0 else 1 / 2
  | 1 :: 2 :: _, t => if t = 1 then 1 else 0
  | 1 :: 3 :: _, t => if t = 0 then 1 else 0
  | _, t => if t = 2 then 1 else 0

/-- The beliefs of Example 234.3. -/
noncomputable def μ234 : (j : Fin 2) → List (Fin 5) → T234 j → ℝ :=
  fun j h t => if j = 0 then bel234 h t else 1

/-- Payoffs for which the profile is a PBE: player 1 gets `1` from `Out`, type `z` gets `2`
from `(C, R)`, everything else gives `0`. -/
def pay234 (t : ℕ) : List (Fin 5) → ℝ
  | [0] => 1
  | [1, 4, _] => if t = 2 then 2 else 0
  | _ => 0

/-- The payoff functions `u` with `pay234` for player 1 and `0` for player 2. -/
def u234 : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ :=
  fun i θ z => if i = 0 then pay234 (θ 0) z else 0

theorem behav234 : ∀ i t, IsBehavStrategy form234.toSimultaneous i (σ234 i t) := by
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp [σ234, s234, tx, ty, tz]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp_all [σ234, s234, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases T234_0_cases t with rfl | rfl | rfl <;> simp [σ234, s234, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp [σ234, s234, tx, ty, tz]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases T234_0_cases t with rfl | rfl | rfl <;> fin_cases b <;>
        simp_all [σ234, s234, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases T234_0_cases t with rfl | rfl | rfl <;> simp [σ234, s234, tx, ty, tz]
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · fin_cases b <;> simp [σ234, r234]
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      fin_cases b <;> simp_all [σ234, r234, hist234]
    · rw [Fin.sum_univ_five]
      simp [σ234, r234]

/-- Player 1's expected payoffs in Example 234.3 with the payoffs `u234`, at `∅`. -/
theorem tp234_nil (s : List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePayoff (G234 u234) fin234 σ234 μ234 0 s t [] =
      s [] 0 + s [] 1 * (s [1] 4 * (if (t : ℕ) = 2 then 2 else 0)) := by
  rw [typePayoff_fin_two_zero, sum_T234_1, exp234_0]
  simp [μ234, dev_zero_zero, dev_zero_one, σ234, r234, G234, u234, pay234, prof2_zero]

/-- Player 1's expected payoffs in Example 234.3 with the payoffs `u234`, after `(C)`. -/
theorem tp234_one (s : List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePayoff (G234 u234) fin234 σ234 μ234 0 s t [1] =
      s [1] 4 * (if (t : ℕ) = 2 then 2 else 0) := by
  rw [typePayoff_fin_two_zero, sum_T234_1, exp234_1]
  simp [μ234, dev_zero_zero, dev_zero_one, σ234, r234, G234, u234, pay234, prof2_zero]

/-- Player 2's payoffs are zero. -/
theorem tp234_two (s : List (Fin 5) → Fin 5 → ℝ) (w : T234 1) (h : List (Fin 5)) :
    typePayoff (G234 u234) fin234 σ234 μ234 1 s w h = 0 := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : (G234 u234).payoff 1 (prof2 a w) = fun _ => 0 := by
    funext z
    simp [G234, u234]
  rw [this]
  simp [expectFrom]

/-- Player 2's beliefs about player 2's own (single) type are `1`. -/
theorem μ234_one (h : List (Fin 5)) (t : T234 1) : μ234 1 h t = 1 := by
  simp [μ234]

/-- The beliefs of Example 234.3 are probability measures. -/
theorem beliefs234 : ∀ i h, form234.toSimultaneous.form.IsNonterminal h →
    (∀ t, 0 ≤ μ234 i h t) ∧ ∑ t, μ234 i h t = 1 := by
  intro i h hh
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨fun t => ?_, ?_⟩
    · rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl <;>
        rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [μ234, bel234, tx, ty, tz]
    · rw [sum_T234_0]
      rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [μ234, bel234, tx, ty, tz]
  · exact ⟨fun t => by rw [μ234_one]; norm_num, by rw [sum_T234_1, μ234_one]⟩

/-- Correct initial beliefs (for every payoff function). -/
theorem init234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ i, μ234 i [] = (G234 u).prior i := by
  intro i
  funext t
  rcases fin_two_cases i with rfl | rfl <;> simp [μ234, bel234, G234, prior234]

/-- **Example 234.3** (O&R, pp. 234-235): the beliefs satisfy the condition of action-determined
beliefs. -/
theorem adb234 : ∀ (h : List (Fin 5)) (a : Fin 5), h ++ [a] ∈ form234.toSimultaneous.form.H →
    (∀ i, i ∉ form234.toSimultaneous.players h → μ234 i (h ++ [a]) = μ234 i h) ∧
    ∀ i ∈ form234.toSimultaneous.players h, ∀ a', h ++ [a'] ∈ form234.toSimultaneous.form.H →
      form234.toSimultaneous.comp i a = form234.toSimultaneous.comp i a' →
        μ234 i (h ++ [a]) = μ234 i (h ++ [a']) := by
  intro h a ha
  refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
  · rw [mem_players_toSimultaneous] at hi
    rcases append234 ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hk, ha0⟩
    · rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · funext t
        simp [μ234]
    · rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · funext t
        simp [μ234]
    · rcases hk with rfl | rfl | rfl <;> rcases fin_two_cases i with rfl | rfl
      all_goals first
        | exact absurd rfl hi
        | (funext t; rcases ha0 with rfl | rfl <;> simp [μ234, bel234])
  · have e' : a = a' := e
    rw [e']

/-- **Example 234.3** (O&R, pp. 234-235): the beliefs satisfy Bayesian updating (the beliefs
after `(C, L)` and `(C, M)` are unconstrained: no type with positive probability chooses `L`
or `M` after `(C)`). -/
theorem bu234 : ∀ (h : List (Fin 5)) (a : Fin 5), h ++ [a] ∈ form234.toSimultaneous.form.H →
    ∀ i ∈ form234.toSimultaneous.players h,
      (∃ t, 0 < μ234 i h t ∧ 0 < σ234 i t h (form234.toSimultaneous.comp i a)) → ∀ t',
        μ234 i (h ++ [a]) t' = σ234 i t' h (form234.toSimultaneous.comp i a) * μ234 i h t' /
          ∑ t, σ234 i t h (form234.toSimultaneous.comp i a) * μ234 i h t := by
  intro h a ha i hi hex t'
  rw [mem_players_toSimultaneous] at hi
  rcases append234 ha with ⟨rfl, ha0⟩ | ⟨rfl, ha0⟩ | ⟨hk, -⟩
  · have hi0 : i = 0 := hi
    subst hi0
    rw [sum_T234_0]
    rcases ha0 with rfl | rfl <;> rcases T234_0_cases t' with rfl | rfl | rfl <;>
      norm_num [μ234, bel234, σ234, s234, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, ht0μ, ht0σ⟩ := hex
    rw [sum_T234_0]
    rcases ha0 with rfl | rfl | rfl <;> rcases T234_0_cases t0 with rfl | rfl | rfl <;>
      rcases T234_0_cases t' with rfl | rfl | rfl <;> revert ht0μ ht0σ <;>
      norm_num [μ234, bel234, σ234, s234, tx, ty, tz]
  · have hi1 : i = 1 := by rcases hk with rfl | rfl | rfl <;> exact hi
    subst hi1
    obtain ⟨t0, -, ht0σ⟩ := hex
    rw [sum_T234_1, T234_1_eq t', μ234_one, μ234_one, mul_one]
    rw [T234_1_eq t0] at ht0σ
    exact (div_self ht0σ.ne').symm

/-- **Example 234.3** (O&R, pp. 234-235). Whatever the payoffs `u`, the profile `σ234` with the
beliefs `µ234` satisfies all conditions of Definition 232.1 except possibly sequential
rationality (in particular action-determined beliefs and Bayesian updating): it is a perfect
Bayesian equilibrium iff it is sequentially rational, i.e. "depending on the payoffs". -/
theorem example_234_3_a_iff (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    IsPBE (G234 u) fin234 σ234 μ234 ↔
      ∀ h, form234.toSimultaneous.form.IsNonterminal h →
        ∀ i ∈ form234.toSimultaneous.players h, ∀ (t : T234 i) (s : List (Fin 5) → Fin 5 → ℝ),
          IsBehavStrategy form234.toSimultaneous i s →
            typePayoff (G234 u) fin234 σ234 μ234 i s t h ≤
              typePayoff (G234 u) fin234 σ234 μ234 i (σ234 i t) t h :=
  ⟨fun hP => hP.seqRational, fun hSR => ⟨behav234, beliefs234, hSR, init234 u, adb234, bu234⟩⟩

/-- **Example 234.3** (O&R, pp. 234-235), part (a). With the payoffs `u234` (player 1 gets `1`
from `Out` and type `z` gets `2` from `(C, R)`; all other payoffs `0`), `σ234` with the beliefs
`µ234` (player 2 is sure of `y` after `(C, L)`, of `x` after `(C, M)`, of `z` after `(C, R)`) is
a perfect Bayesian equilibrium. -/
theorem example_234_3_a : IsPBE (G234 u234) fin234 σ234 μ234 := by
  refine (example_234_3_a_iff u234).mpr fun h hh i hi t s hs => ?_
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hh with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨hs0, -, hs1⟩ := hs [] hh rfl
    rw [Fin.sum_univ_five] at hs1
    have hn1 : form234.toSimultaneous.form.IsNonterminal [1] := nt234 (by decide) 2 (by decide)
    obtain ⟨hs0', -, hs1'⟩ := hs [1] hn1 rfl
    rw [Fin.sum_univ_five] at hs1'
    have h4 : s [1] 4 ≤ 1 := by linarith [hs0' 0, hs0' 1, hs0' 2, hs0' 3]
    have hm : s [] 1 * s [1] 4 ≤ s [] 1 := mul_le_of_le_one_right (hs0 1) h4
    rw [tp234_nil, tp234_nil]
    rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [σ234, s234, tx, ty, tz] <;>
      nlinarith [hs0 0, hs0 1, hs0 2, hs0 3, hs0 4, hs0' 4]
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨hs0, -, hs1⟩ := hs [1] hh rfl
    rw [Fin.sum_univ_five] at hs1
    rw [tp234_one, tp234_one]
    rcases T234_0_cases t with rfl | rfl | rfl <;> norm_num [σ234, s234, tx, ty, tz]
    nlinarith [hs0 0, hs0 1, hs0 2, hs0 3, hs0 4]
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    rw [tp234_two, tp234_two]

/-- **Example 234.3** (O&R, pp. 234-235): the profile and beliefs as printed. Type `x` chooses
`(Out, L)`, `y` chooses `(Out, M)`, `z` chooses `(C, R)`; player 2 assigns probability `1` to
`y` after `(C, L)`, to `x` after `(C, M)` and to `z` after `(C, R)`; and the histories `(C, L)`,
`(C, M)` have probability zero under `σ₁` (every type's likelihood is `0`). -/
theorem example_234_3_profile :
    (σ234 0 tx [] 0 = 1 ∧ σ234 0 tx [1] 2 = 1) ∧ (σ234 0 ty [] 0 = 1 ∧ σ234 0 ty [1] 3 = 1) ∧
    (σ234 0 tz [] 1 = 1 ∧ σ234 0 tz [1] 4 = 1) ∧
    μ234 0 [1, 2] ty = 1 ∧ μ234 0 [1, 3] tx = 1 ∧ μ234 0 [1, 4] tz = 1 ∧
    ∀ t, typeLikelihood form234.toSimultaneous σ234 0 t [1, 2] = 0 ∧
      typeLikelihood form234.toSimultaneous σ234 0 t [1, 3] = 0 := by
  refine ⟨by norm_num [σ234, s234, tx], by norm_num [σ234, s234, ty],
    by norm_num [σ234, s234, tz], by norm_num [μ234, bel234, ty], by norm_num [μ234, bel234, tx],
    by norm_num [μ234, bel234, tz], fun t => ?_⟩
  rcases T234_0_cases t with rfl | rfl | rfl <;>
    simp [typeLikelihood, likeFrom, σ234, s234, tx, ty, tz]


/-! ### Example 234.3 (b), (c): the associated assessment is not consistent -/

/-- `(θ, h)` lies in its own information set. -/
theorem mem234_info {u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ}
    {θ : (j : Fin 2) → T234 j} {h : List (Fin 5)}
    (hm : MovesAt (assocForm (G234 u)).base 1 (assocHist θ h)) :
    assocHist θ h ∈ ((assocForm (G234 u)).infoOf hm).1 :=
  (assocForm (G234 u)).mem_info 1 _ hm

/-- The likelihood of `(C, K)` for type `t` of player 1. -/
theorem like234 (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (t : T234 0)
    (k : Fin 5) :
    typeLikelihood form234.toSimultaneous σ' 0 t [1, k] = σ' 0 t [] 1 * σ' 0 t [1] k := by
  simp [typeLikelihood, likeFrom]

/-- The posterior of type `t` after `(C, K)`, `K = L, M, R`. -/
theorem post234 (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (k : Fin 5)
    (hk : k = 2 ∨ k = 3 ∨ k = 4) (t : T234 0) :
    typePosterior (G234 u) σ' 0 [1, k] t = σ' 0 t [] 1 * σ' 0 t [1] k /
      (σ' 0 tx [] 1 * σ' 0 tx [1] k + σ' 0 ty [] 1 * σ' 0 ty [1] k +
        σ' 0 tz [] 1 * σ' 0 tz [1] k) := by
  have hmem : [1, k] ∈ form234.H := mem234.mpr (by rcases hk with rfl | rfl | rfl <;> decide)
  rw [typePosterior_of_mem _ _ hmem, sum_T234_0]
  simp only [typeWeight, like234]
  have hp : ∀ t, (G234 u).prior 0 t = 1 / 3 := fun t => by simp [G234, prior234]
  rw [hp, hp, hp, hp, ← mul_add, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]

/-- **Example 234.3** (O&R, p. 235), part (b). Whatever the payoffs `u`, no assessment of the
associated game with the behavioral profile of `σ234` and beliefs that put probability `1` on
`(y, C, L)` at `I₂ᴸ` and on `(x, C, M)` at `I₂ᴹ` is consistent: along trembles `βⁿ → β`, Bayes'
rule at `I₂ᴸ` gives `cⁿₓℓⁿₓ < cⁿ_yℓⁿ_y` eventually (so `cⁿₓ/cⁿ_y → 0` as `ℓⁿₓ → 1`) and at `I₂ᴹ`
`cⁿ_ymⁿ_y < cⁿₓmⁿₓ` (so `cⁿ_y/cⁿₓ → 0`), a contradiction. -/
theorem example_234_3_b (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (μ' : (j : Fin 2) → (assocForm (G234 u)).InfoSet j → List (AssocAct T234 (Fin 5)) → ℝ)
    (hL : ∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 ty w0) [1, 2] ∈ S.1 →
      μ' 1 S (assocHist (prof2 ty w0) [1, 2]) = 1)
    (hM : ∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 tx w0) [1, 3] ∈ S.1 →
      μ' 1 S (assocHist (prof2 tx w0) [1, 3]) = 1) :
    ¬ IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
      (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234) μ' := by
  intro hc
  obtain ⟨σs, hb, hpos, hconv, hpost⟩ := consistent_assoc_extract (G234 u) fin234 hc
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hn2 : form234.IsNonterminal [1, 2] := nt234 (by decide) 0 (by decide)
  have hn3 : form234.IsNonterminal [1, 3] := nt234 (by decide) 0 (by decide)
  have hn1 : form234.IsNonterminal [1] := nt234 (by decide) 2 (by decide)
  have hn0 : form234.IsNonterminal [] := nt234 (by decide) 1 (by decide)
  have hmL : MovesAt (assocForm (G234 u)).base 1 (assocHist (prof2 ty w0) [1, 2]) :=
    (movesAt_assoc_iff _).mpr ⟨_, _, rfl, hn2, rfl⟩
  have hmM : MovesAt (assocForm (G234 u)).base 1 (assocHist (prof2 tx w0) [1, 3]) :=
    (movesAt_assoc_iff _).mpr ⟨_, _, rfl, hn3, rfl⟩
  have tL := hpost 1 _ _ hmL
  have tM := hpost 1 _ _ hmM
  rw [hL _ (mem234_info hmL)] at tL
  rw [hM _ (mem234_info hmM)] at tM
  simp only [he, Finset.prod_singleton, prof2_zero, post234 u _ 2 (by decide),
    post234 u _ 3 (by decide)] at tL tM
  have tlx := hconv 0 tx [1] 2 hn1 rfl
  have tmy := hconv 0 ty [1] 3 hn1 rfl
  have tmx := hconv 0 tx [1] 3 hn1 rfl
  have e1 : σ234 0 tx [1] 2 = 1 := by norm_num [σ234, s234, tx]
  have e2 : σ234 0 ty [1] 3 = 1 := by norm_num [σ234, s234, ty]
  have e3 : σ234 0 tx [1] 3 = 0 := by norm_num [σ234, s234, tx]
  rw [e1] at tlx
  rw [e2] at tmy
  rw [e3] at tmx
  obtain ⟨n, h1, h2, h3, h4, h5⟩ :=
    ((tL.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tM.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tlx.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    ((tmy.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (tmx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))))).exists
  have hc : ∀ t, 0 < σs n 0 t [] 1 := fun t => hpos n 0 t [] 1 hn0 rfl (mem234.mpr (by decide))
  have hl : ∀ t (k : Fin 5), k = 2 ∨ k = 3 ∨ k = 4 → 0 < σs n 0 t [1] k := by
    intro t k hk
    exact hpos n 0 t [1] k hn1 rfl (mem234.mpr (by rcases hk with rfl | rfl | rfl <;> decide))
  have hly : σs n 0 ty [1] 2 ≤ 1 := by
    obtain ⟨h0, -, h1⟩ := hb n 0 ty [1] hn1 rfl
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => σs n 0 ty [1] a) (fun a _ => h0 a)
      (Finset.mem_univ _)
  have hcx := hc tx
  have hcy := hc ty
  have hcz := hc tz
  have hlx := hl tx 2 (by decide)
  have hlz := hl tz 2 (by decide)
  have hmz := hl tz 3 (by decide)
  have hmy' := hl ty 3 (by decide)
  have hmx' := hl tx 3 (by decide)
  have hly' := hl ty 2 (by decide)
  have hDL : 0 < σs n 0 tx [] 1 * σs n 0 tx [1] 2 + σs n 0 ty [] 1 * σs n 0 ty [1] 2 +
      σs n 0 tz [] 1 * σs n 0 tz [1] 2 := by positivity
  have hDM : 0 < σs n 0 tx [] 1 * σs n 0 tx [1] 3 + σs n 0 ty [] 1 * σs n 0 ty [1] 3 +
      σs n 0 tz [] 1 * σs n 0 tz [1] 3 := by positivity
  rw [lt_div_iff₀ hDL] at h1
  rw [lt_div_iff₀ hDM] at h2
  have A : σs n 0 tx [] 1 * σs n 0 tx [1] 2 < σs n 0 ty [] 1 * σs n 0 ty [1] 2 := by
    nlinarith [mul_pos hcz hlz]
  have B : σs n 0 ty [] 1 * σs n 0 ty [1] 3 < σs n 0 tx [] 1 * σs n 0 tx [1] 3 := by
    nlinarith [mul_pos hcz hmz]
  have C1 : σs n 0 tx [] 1 / 2 < σs n 0 tx [] 1 * σs n 0 tx [1] 2 := by nlinarith
  have C2 : σs n 0 ty [] 1 * σs n 0 ty [1] 2 ≤ σs n 0 ty [] 1 :=
    mul_le_of_le_one_right hcy.le hly
  have C3 : σs n 0 ty [] 1 / 2 < σs n 0 ty [] 1 * σs n 0 ty [1] 3 := by nlinarith
  have C4 : σs n 0 tx [] 1 * σs n 0 tx [1] 3 < σs n 0 tx [] 1 / 4 := by nlinarith
  linarith

/-- **Example 234.3** (O&R, pp. 234-235), part (c): the converse of Proposition 234.1 fails. The
pair `(σ234, µ234)` is a perfect Bayesian equilibrium of `G234 u234`, but no assessment of the
associated game with the behavior of `σ234` and the beliefs `∏ µ234` (on every information
set) is a sequential equilibrium. -/
theorem example_234_3_c :
    IsPBE (G234 u234) fin234 σ234 μ234 ∧
      ∀ μ' : (j : Fin 2) → (assocForm (G234 u234)).InfoSet j →
          List (AssocAct T234 (Fin 5)) → ℝ,
        (∀ i (S : (assocForm (G234 u234)).InfoSet i), ∀ l ∈ S.1,
          μ' i S l = prodBelief (G234 u234) μ234 i S l) →
        ¬ IsSeqEquilibrium (assocForm (G234 u234)) (assoc_finite (G234 u234) fin234)
          (assoc_h0 (G234 u234)) (assocPayoff (G234 u234)) (assocProfile (G234 u234) σ234) μ' := by
  refine ⟨example_234_3_a, fun μ' hμ' hSE => example_234_3_b u234 μ' (fun S hS => ?_)
    (fun S hS => ?_) hSE.2.2⟩
  all_goals
    rw [hμ' 1 S _ hS, prodBelief_assocHist]
    have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [he, Finset.prod_singleton, prof2_zero]
    norm_num [μ234, bel234, tx, ty]

/-- **Claim** (O&R, §12.3, p. 234), formal part: even for Bayesian extensive games with
observable actions, perfect Bayesian equilibrium and sequential equilibrium are not equivalent:
the game `G234 u234` has a PBE whose associated assessment is not a sequential equilibrium. -/
theorem claim_12_3_j :
    ∃ (σ : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ)
      (μ : (j : Fin 2) → List (Fin 5) → T234 j → ℝ),
      IsPBE (G234 u234) fin234 σ μ ∧
        ¬ IsSeqEquilibrium (assocForm (G234 u234)) (assoc_finite (G234 u234) fin234)
          (assoc_h0 (G234 u234)) (assocPayoff (G234 u234)) (assocProfile (G234 u234) σ)
          (prodBelief (G234 u234) μ) :=
  ⟨σ234, μ234, example_234_3_c.1, example_234_3_c.2 _ fun _ _ _ _ => rfl⟩

/-- **Claim** (O&R, §12.3, p. 235). Sequential equilibrium requires the beliefs of player 2 at
the two unreached information sets `I₂ᴸ`, `I₂ᴹ` to come from the same sequence of perturbed
strategies of player 1; perfect Bayesian equilibrium does not. Formally: in Example 234.3 the
histories `(C, L)`, `(C, M)` have probability zero, the PBE `(σ234, µ234)` puts probability `1`
on `y` after `(C, L)` and on `x` after `(C, M)`, and for every payoff function no sequence of
trembles produces both beliefs. -/
theorem claim_12_3_k :
    (IsPBE (G234 u234) fin234 σ234 μ234 ∧ μ234 0 [1, 2] ty = 1 ∧ μ234 0 [1, 3] tx = 1 ∧
      ∀ t, typeLikelihood form234.toSimultaneous σ234 0 t [1, 2] = 0 ∧
        typeLikelihood form234.toSimultaneous σ234 0 t [1, 3] = 0) ∧
    ∀ (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
      (μ' : (j : Fin 2) → (assocForm (G234 u)).InfoSet j → List (AssocAct T234 (Fin 5)) → ℝ),
      (∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 ty w0) [1, 2] ∈ S.1 →
        μ' 1 S (assocHist (prof2 ty w0) [1, 2]) = 1) →
      (∀ S : (assocForm (G234 u)).InfoSet 1, assocHist (prof2 tx w0) [1, 3] ∈ S.1 →
        μ' 1 S (assocHist (prof2 tx w0) [1, 3]) = 1) →
      ¬ IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234) μ' :=
  ⟨⟨example_234_3_a, example_234_3_profile.2.2.2.1, example_234_3_profile.2.2.2.2.1,
    example_234_3_profile.2.2.2.2.2.2⟩, example_234_3_b⟩

/-! ### Claim 12.3.k: each off-path belief separately comes from trembles -/

/-- The tremble size `εₙ = 1 / (n + 3)` used for claim 12.3.k. -/
noncomputable def eps234 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)

theorem eps234_pos (n : ℕ) : 0 < eps234 n := by
  unfold eps234
  positivity

theorem eps234_le (n : ℕ) : eps234 n ≤ 1 / 3 := by
  unfold eps234
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem eps234_tendsto : Tendsto eps234 atTop (𝓝 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
    fun n => ?_
  simp only [Function.comp_apply, eps234]
  push_cast
  ring_nf

/-- Coefficient of `ε` in player 1's trembles. Type `q` (`x = 0` or `y = 1`) chooses `C` with
probability `ε³`, the other of `x`, `y` with probability `ε`, and `z` chooses `Out` with
probability `ε`; after `(C)` types `x` and `y` take each of their two unchosen actions with
probability `ε`. -/
def k234d1 (q t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if t = 2 then (if a = 0 then 1 else if a = 1 then -1 else 0)
      else if t = q then 0 else (if a = 0 then -1 else if a = 1 then 1 else 0)
  | [1], a => if t = 2 then 0 else if (a : ℕ) = t + 2 then -2 else if 2 ≤ (a : ℕ) then 1 else 0
  | _, _ => 0

/-- Coefficient of `ε³` in player 1's trembles: type `q` chooses `C` with probability `ε³`, and
type `z` takes `L` and `M` with probability `ε³` each. -/
def k234d3 (q t : ℕ) : List (Fin 5) → Fin 5 → ℝ
  | [], a => if t = q then (if a = 0 then -1 else if a = 1 then 1 else 0) else 0
  | [1], a => if t = 2 then (if a = 4 then -2 else if 2 ≤ (a : ℕ) then 1 else 0) else 0
  | _, _ => 0

/-- Coefficient of `ε` in player 2's trembles: action `1` with probability `ε`. -/
def k234d2 : List (Fin 5) → Fin 5 → ℝ
  | [1, _], a => if a = 0 then -1 else if a = 1 then 1 else 0
  | _, _ => 0

/-- The trembles of claim 12.3.k: `σ234 + ε d₁ + ε³ d₃`. With `q = 0` (type `x` trembles to `C`
with probability `ε³`, type `y` with probability `ε`) the posterior after `(C, L)` and after
`(C, M)` tends to `y`; with `q = 1` (roles of `x` and `y` exchanged) both tend to `x`. -/
noncomputable def tr234 (q : ℕ) (e : ℝ) : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ :=
  fun j t h a => σ234 j t h a + e * (if j = 0 then k234d1 q t h a else k234d2 h a) +
    e ^ 3 * (if j = 0 then k234d3 q t h a else 0)

theorem tr234_xL (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 2 = 1 - 2 * e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
  ring
theorem tr234_xM (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 3 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_xR (q : ℕ) (e : ℝ) : tr234 q e 0 tx [1] 4 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yL (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 2 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_yM (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 3 = 1 - 2 * e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
  ring
theorem tr234_yR (q : ℕ) (e : ℝ) : tr234 q e 0 ty [1] 4 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_zL (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 2 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
theorem tr234_zM (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 3 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
theorem tr234_zR (q : ℕ) (e : ℝ) : tr234 q e 0 tz [1] 4 = 1 - 2 * e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tz]
  ring
theorem tr234_xC0 (e : ℝ) : tr234 0 e 0 tx [] 1 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yC0 (e : ℝ) : tr234 0 e 0 ty [] 1 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_xC1 (e : ℝ) : tr234 1 e 0 tx [] 1 = e := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, tx]
theorem tr234_yC1 (e : ℝ) : tr234 1 e 0 ty [] 1 = e ^ 3 := by
  norm_num [tr234, σ234, s234, k234d1, k234d3, ty]
theorem tr234_zC (q : ℕ) (hq : q = 0 ∨ q = 1) (e : ℝ) : tr234 q e 0 tz [] 1 = 1 - e := by
  rcases hq with rfl | rfl <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tz] <;> ring

/-- The trembles are behavioral strategies for `0 < ε ≤ 1/3`. -/
theorem tr234_behav (q : ℕ) (hq : q = 0 ∨ q = 1) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3) :
    ∀ i t, IsBehavStrategy form234.toSimultaneous i (tr234 q e i t) := by
  have e3 : e ^ 3 ≤ e := by nlinarith [mul_pos he0 he0]
  have e3p : 0 < e ^ 3 := by positivity
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;>
        nlinarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> simp_all [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz]
  · have hi0 : i = 0 := hi
    subst hi0
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;>
        nlinarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        fin_cases b <;> simp_all [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz, hist234]
    · rw [Fin.sum_univ_five]
      rcases hq with rfl | rfl <;> rcases T234_0_cases t with rfl | rfl | rfl <;>
        norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;> ring
  all_goals
    have hi1 : i = 1 := hi
    subst hi1
    refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
    · fin_cases b <;> norm_num [tr234, σ234, r234, k234d2] <;> linarith
    · rw [mem_actionSetOf_toSimultaneous, mem234] at hb
      fin_cases b <;> simp_all [tr234, σ234, r234, k234d2, hist234]
    · rw [Fin.sum_univ_five]
      norm_num [tr234, σ234, r234, k234d2]

/-- The trembles put positive probability on every available action for `0 < ε ≤ 1/3`. -/
theorem tr234_pos (q : ℕ) (hq : q = 0 ∨ q = 1) {e : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 3) :
    ∀ j (t : T234 j) h x, form234.IsNonterminal h → form234.player h = j →
      h ++ [x] ∈ form234.H → 0 < tr234 q e j t h x := by
  have e3 : e ^ 3 ≤ e := by nlinarith [mul_pos he0 he0]
  have e3p : 0 < e ^ 3 := by positivity
  intro j t h x _ hp hx
  rcases append234 hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ | ⟨hk, hx0⟩
  · have hj : j = 0 := by rw [← hp]; rfl
    subst hj
    rcases hx0 with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases T234_0_cases t with rfl | rfl | rfl <;>
      norm_num [tr234, σ234, s234, k234d1, k234d3, tx, ty, tz] <;> nlinarith
  · have hj : j = 0 := by rw [← hp]; rfl
    subst hj
    rcases T234_0_cases t with rfl | rfl | rfl <;> rcases hx0 with rfl | rfl | rfl <;>
      simp only [tr234_xL, tr234_xM, tr234_xR, tr234_yL, tr234_yM, tr234_yR, tr234_zL,
        tr234_zM, tr234_zR] <;> nlinarith
  · have hj : j = 1 := by rcases hk with rfl | rfl | rfl <;> (rw [← hp]; rfl)
    subst hj
    rcases hk with rfl | rfl | rfl <;> rcases hx0 with rfl | rfl <;>
      norm_num [tr234, σ234, r234, k234d2] <;> linarith

/-- The trembles converge to `σ234`. -/
theorem tr234_conv (q : ℕ) : ∀ j t h x,
    Tendsto (fun n => tr234 q (eps234 n) j t h x) atTop (𝓝 (σ234 j t h x)) := by
  intro j t h x
  have := ((tendsto_const_nhds (x := σ234 j t h x)).add
    (eps234_tendsto.mul_const (if j = 0 then k234d1 q t h x else k234d2 h x))).add
    ((eps234_tendsto.pow 3).mul_const (if j = 0 then k234d3 q t h x else 0))
  rw [zero_mul, add_zero, zero_pow (by norm_num), zero_mul, add_zero] at this
  exact this

/-- The posterior of type `t` after `(C)`. -/
theorem post234_one (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ)
    (σ' : (j : Fin 2) → T234 j → List (Fin 5) → Fin 5 → ℝ) (t : T234 0) :
    typePosterior (G234 u) σ' 0 [1] t =
      σ' 0 t [] 1 / (σ' 0 tx [] 1 + σ' 0 ty [] 1 + σ' 0 tz [] 1) := by
  have hmem : [1] ∈ form234.H := mem234.mpr (by decide)
  rw [typePosterior_of_mem _ _ hmem, sum_T234_0]
  have hl : ∀ t, typeLikelihood form234.toSimultaneous σ' 0 t [1] = σ' 0 t [] 1 := by
    intro t
    simp [typeLikelihood, likeFrom]
  simp only [typeWeight, hl]
  have hp : ∀ t, (G234 u).prior 0 t = 1 / 3 := fun t => by simp [G234, prior234]
  rw [hp, hp, hp, hp, ← mul_add, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]

/-- Limits of three posteriors `wₓ / (wₓ + w_y + w_z)` when every weight has the common factor
`εₙᵏ > 0` and the cofactors converge to limits with a nonzero sum. -/
theorem tendsto_post3 {e : ℕ → ℝ} {X0 Y0 Z0 : ℝ} (k : ℕ) (he : ∀ n, 0 < e n)
    (wx wy wz X Y Z : ℕ → ℝ)
    (hx : ∀ n, wx n = e n ^ k * X n) (hy : ∀ n, wy n = e n ^ k * Y n)
    (hz : ∀ n, wz n = e n ^ k * Z n) (hX : Tendsto X atTop (𝓝 X0))
    (hY : Tendsto Y atTop (𝓝 Y0)) (hZ : Tendsto Z atTop (𝓝 Z0)) (h0 : X0 + Y0 + Z0 ≠ 0) :
    Tendsto (fun n => wx n / (wx n + wy n + wz n)) atTop (𝓝 (X0 / (X0 + Y0 + Z0))) ∧
    Tendsto (fun n => wy n / (wx n + wy n + wz n)) atTop (𝓝 (Y0 / (X0 + Y0 + Z0))) ∧
    Tendsto (fun n => wz n / (wx n + wy n + wz n)) atTop (𝓝 (Z0 / (X0 + Y0 + Z0))) := by
  have hS := (hX.add hY).add hZ
  have key : ∀ n, wx n + wy n + wz n = e n ^ k * (X n + Y n + Z n) := by
    intro n
    rw [hx, hy, hz]
    ring
  have hne : ∀ n, e n ^ k ≠ 0 := fun n => (pow_pos (he n) k).ne'
  refine ⟨(hX.div hS h0).congr fun n => ?_, (hY.div hS h0).congr fun n => ?_,
    (hZ.div hS h0).congr fun n => ?_⟩
  · rw [key n, hx n, mul_div_mul_left _ _ (hne n)]
    rfl
  · rw [key n, hy n, mul_div_mul_left _ _ (hne n)]
    rfl
  · rw [key n, hz n, mul_div_mul_left _ _ (hne n)]
    rfl

/-- Player 1's beliefs of Example 234.3 changed at the single history `(C, K)` to certainty of
type `s`: `µ234' 3 1` (certainty of `y` at `I₂ᴹ`) and `µ234' 2 0` (certainty of `x` at
`I₂ᴸ`). -/
noncomputable def μ234' (k : Fin 5) (s : ℕ) : (j : Fin 2) → List (Fin 5) → T234 j → ℝ :=
  fun j h t => if j = 0 ∧ h = [1, k] then (if (t : ℕ) = s then 1 else 0) else μ234 j h t

/-- Player 2's posterior about player 2's single type is `1`. -/
theorem tr234_post_two (q : ℕ) (hq : q = 0 ∨ q = 1)
    (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) (h : List (Fin 5))
    (hh : h ∈ form234.H) (t : T234 1) (n : ℕ) :
    typePosterior (G234 u) (tr234 q (eps234 n)) 1 h t = 1 := by
  have hL : ∀ t', 0 < typeLikelihood form234.toSimultaneous (tr234 q (eps234 n)) 1 t' h :=
    fun t' => typeLikelihood_pos _ 1 t'
      (fun h' x hn' hp hx => tr234_pos q hq (eps234_pos n) (eps234_le n) 1 t' h' x hn' hp hx)
      h hh
  have hs := sum_typePosterior (G234 u) _ hh (sum_typeWeight_pos (G234 u) _ hL)
  rw [sum_T234_1, ← T234_1_eq t] at hs
  exact hs

/-- The posteriors along the trembles `tr234 0` converge to `µ234' 3 1`. -/
theorem tr234_post_L (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ j h t, form234.IsNonterminal h →
      Tendsto (fun n => typePosterior (G234 u) (tr234 0 (eps234 n)) j h t) atTop
        (𝓝 (μ234' 3 1 j h t)) := by
  intro j h t hn
  have hC := tr234_zC 0 (Or.inl rfl)
  have he := eps234_tendsto
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
    · have e : (G234 u).prior 0 t = μ234' 3 1 0 [] t := by
        simp [G234, prior234, μ234', μ234, bel234]
      simp only [typePosterior_nil, e]
      exact tendsto_const_nhds
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1) (fun n => tr234 0 (eps234 n) 0 ty [] 1)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1) (fun n => eps234 n ^ 3) eps234
        (fun n => 1 - eps234 n) (fun n => by simp [tr234_xC0]) (fun n => by simp [tr234_yC0])
        (fun n => by simp [hC]) (he.pow 3) he (tendsto_const_nhds.sub he) (by norm_num)
      simp only [post234_one]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 2 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 2)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 2)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 2)
        (fun n => eps234 n * (1 - 2 * eps234 n)) (fun _ => 1)
        (fun n => (1 - eps234 n) * eps234 n)
        (fun n => by simp only [tr234_xC0, tr234_xL]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yL]; ring)
        (fun n => by simp only [hC, tr234_zL]; ring)
        (he.mul (tendsto_const_nhds.sub (he.const_mul 2))) tendsto_const_nhds
        ((tendsto_const_nhds.sub he).mul he) (by norm_num)
      simp only [post234 u _ 2 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 1 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 3)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 3)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 3)
        (fun n => eps234 n ^ 3) (fun n => 1 - 2 * eps234 n)
        (fun n => (1 - eps234 n) * eps234 n ^ 2)
        (fun n => by simp only [tr234_xC0, tr234_xM]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yM]; ring)
        (fun n => by simp only [hC, tr234_zM]; ring)
        (he.pow 3) (tendsto_const_nhds.sub (he.const_mul 2))
        ((tendsto_const_nhds.sub he).mul (he.pow 2)) (by norm_num)
      simp only [post234 u _ 3 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 0 (eps234 n) 0 tx [] 1 * tr234 0 (eps234 n) 0 tx [1] 4)
        (fun n => tr234 0 (eps234 n) 0 ty [] 1 * tr234 0 (eps234 n) 0 ty [1] 4)
        (fun n => tr234 0 (eps234 n) 0 tz [] 1 * tr234 0 (eps234 n) 0 tz [1] 4)
        (fun n => eps234 n ^ 4) (fun n => eps234 n ^ 2)
        (fun n => (1 - eps234 n) * (1 - 2 * eps234 n ^ 3))
        (fun n => by simp only [tr234_xC0, tr234_xR]; ring)
        (fun n => by simp only [tr234_yC0, tr234_yR]; ring)
        (fun n => by simp only [hC, tr234_zR]; ring)
        (he.pow 4) (he.pow 2)
        ((tendsto_const_nhds.sub he).mul (tendsto_const_nhds.sub ((he.pow 3).const_mul 2)))
        (by norm_num)
      simp only [post234 u _ 4 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
  · simp only [tr234_post_two 0 (Or.inl rfl) u h hn.1 t]
    rw [show μ234' 3 1 1 h t = 1 by simp [μ234', μ234]]
    exact tendsto_const_nhds

/-- The posteriors along the trembles `tr234 1` converge to `µ234' 2 0`. -/
theorem tr234_post_M (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ∀ j h t, form234.IsNonterminal h →
      Tendsto (fun n => typePosterior (G234 u) (tr234 1 (eps234 n)) j h t) atTop
        (𝓝 (μ234' 2 0 j h t)) := by
  intro j h t hn
  have hC := tr234_zC 1 (Or.inr rfl)
  have he := eps234_tendsto
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal234.mp hn with rfl | rfl | rfl | rfl | rfl
    · have e : (G234 u).prior 0 t = μ234' 2 0 0 [] t := by
        simp [G234, prior234, μ234', μ234, bel234]
      simp only [typePosterior_nil, e]
      exact tendsto_const_nhds
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1) (fun n => tr234 1 (eps234 n) 0 ty [] 1)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1) eps234 (fun n => eps234 n ^ 3)
        (fun n => 1 - eps234 n) (fun n => by simp [tr234_xC1]) (fun n => by simp [tr234_yC1])
        (fun n => by simp [hC]) he (he.pow 3) (tendsto_const_nhds.sub he) (by norm_num)
      simp only [post234_one]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 1 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 2)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 2)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 2)
        (fun n => 1 - 2 * eps234 n) (fun n => eps234 n ^ 3)
        (fun n => (1 - eps234 n) * eps234 n ^ 2)
        (fun n => by simp only [tr234_xC1, tr234_xL]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yL]; ring)
        (fun n => by simp only [hC, tr234_zL]; ring)
        (tendsto_const_nhds.sub (he.const_mul 2)) (he.pow 3)
        ((tendsto_const_nhds.sub he).mul (he.pow 2)) (by norm_num)
      simp only [post234 u _ 2 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 2 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 3)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 3)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 3)
        (fun _ => 1) (fun n => eps234 n * (1 - 2 * eps234 n))
        (fun n => (1 - eps234 n) * eps234 n)
        (fun n => by simp only [tr234_xC1, tr234_xM]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yM]; ring)
        (fun n => by simp only [hC, tr234_zM]; ring)
        tendsto_const_nhds (he.mul (tendsto_const_nhds.sub (he.const_mul 2)))
        ((tendsto_const_nhds.sub he).mul he) (by norm_num)
      simp only [post234 u _ 3 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
    · obtain ⟨hX, hY, hZ⟩ := tendsto_post3 0 eps234_pos
        (fun n => tr234 1 (eps234 n) 0 tx [] 1 * tr234 1 (eps234 n) 0 tx [1] 4)
        (fun n => tr234 1 (eps234 n) 0 ty [] 1 * tr234 1 (eps234 n) 0 ty [1] 4)
        (fun n => tr234 1 (eps234 n) 0 tz [] 1 * tr234 1 (eps234 n) 0 tz [1] 4)
        (fun n => eps234 n ^ 2) (fun n => eps234 n ^ 4)
        (fun n => (1 - eps234 n) * (1 - 2 * eps234 n ^ 3))
        (fun n => by simp only [tr234_xC1, tr234_xR]; ring)
        (fun n => by simp only [tr234_yC1, tr234_yR]; ring)
        (fun n => by simp only [hC, tr234_zR]; ring)
        (he.pow 2) (he.pow 4)
        ((tendsto_const_nhds.sub he).mul (tendsto_const_nhds.sub ((he.pow 3).const_mul 2)))
        (by norm_num)
      simp only [post234 u _ 4 (by decide)]
      rcases T234_0_cases t with rfl | rfl | rfl
      · convert hX using 2
        norm_num [μ234', μ234, bel234, tx]
      · convert hY using 2
        norm_num [μ234', μ234, bel234, ty]
      · convert hZ using 2
        norm_num [μ234', μ234, bel234, tz]
  · simp only [tr234_post_two 1 (Or.inr rfl) u h hn.1 t]
    rw [show μ234' 2 0 1 h t = 1 by simp [μ234', μ234]]
    exact tendsto_const_nhds

/-- **Claim** (O&R, §12.3, p. 235), the other half: PBE "imposes no such restriction", because
each of the two off-path beliefs of Example 234.3 separately comes from perturbed strategies.
Whatever the payoffs `u`: with the trembles `tr234 0 εₙ` (`x` trembles to `C` with probability
`εₙ³`, `y` with `εₙ`) the assessment with the behavior of `σ234` and the beliefs `µ234' 3 1`
(those of `µ234`, so certainty of `y` at `I₂ᴸ`, except certainty of `y` at `I₂ᴹ`) is consistent;
with `tr234 1 εₙ` (roles of `x`, `y` exchanged) the beliefs `µ234' 2 0` (those of `µ234`, so
certainty of `x` at `I₂ᴹ`, except certainty of `x` at `I₂ᴸ`) are consistent. -/
theorem claim_12_3_k_separate (u : Fin 2 → ((i : Fin 2) → T234 i) → List (Fin 5) → ℝ) :
    ((∀ j h, h ≠ [1, 3] → μ234' 3 1 j h = μ234 j h) ∧ μ234' 3 1 0 [1, 3] ty = 1 ∧
      IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234)
        (prodBelief (G234 u) (μ234' 3 1))) ∧
    ((∀ j h, h ≠ [1, 2] → μ234' 2 0 j h = μ234 j h) ∧ μ234' 2 0 0 [1, 2] tx = 1 ∧
      IsConsistentAssessment (assocForm (G234 u)) (assoc_finite (G234 u) fin234)
        (assoc_h0 (G234 u)) (assocPayoff (G234 u)) (assocProfile (G234 u) σ234)
        (prodBelief (G234 u) (μ234' 2 0))) := by
  refine ⟨⟨fun j h hh => ?_, by norm_num [μ234', ty], ?_⟩,
    ⟨fun j h hh => ?_, by norm_num [μ234', tx], ?_⟩⟩
  · funext t
    simp [μ234', hh]
  · exact isConsistent_assoc_of (G234 u) fin234 (fun n => tr234 0 (eps234 n))
      (fun n => tr234_behav 0 (Or.inl rfl) (eps234_pos n) (eps234_le n))
      (fun n => tr234_pos 0 (Or.inl rfl) (eps234_pos n) (eps234_le n)) (tr234_conv 0)
      (tr234_post_L u)
  · funext t
    simp [μ234', hh]
  · exact isConsistent_assoc_of (G234 u) fin234 (fun n => tr234 1 (eps234 n))
      (fun n => tr234_behav 1 (Or.inr rfl) (eps234_pos n) (eps234_le n))
      (fun n => tr234_pos 1 (Or.inr rfl) (eps234_pos n) (eps234_le n)) (tr234_conv 1)
      (tr234_post_M u)

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 236.1: no perfect Bayesian equilibrium satisfies "no reversal"

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 236: the refinement
of perfect Bayesian equilibrium in which a type, once excluded, is never considered again (claim
12.3.l), Example 236.1 (Figure 236.1) and the claims that no perfect Bayesian equilibrium of
that game satisfies the refinement (claim 12.3.m) and that in every sequential equilibrium player
2 is sure of `r` at `I¹` but gives `ℓ` positive probability at `I²` (the caption, claim 12.3.n).

* `form236`, `G236`: the game of Figure 236.1 (chance's move is player 1's type `ℓ` or `r`,
  each with probability `1/2`; `X = 0`, `C = 1`); `exp236_*`, `tp236_*`: expected payoffs.
* `example_236_1_pbe`: in EVERY perfect Bayesian equilibrium, player 1 chooses `C` after `r`
  and `X` after `(r, C, C)`, player 2 chooses `C` at `I¹` and `X` with probability at least
  `4/5` at `I²`, player 1 chooses `X` after `ℓ`; player 2's belief at `I¹` puts probability `1`
  on `r` and at `I²` probability at least `1/11` on `ℓ`.
* `example_236_1`: the same for every sequential equilibrium of the associated game (through
  Proposition 234.1); sequential equilibria exist (`example_236_1_exists`).
* `NoReversal`, `IsPBENoReversal`, `claim_12_3_l`; `claim_12_3_m`: the game has perfect Bayesian
  equilibria and none of them satisfies no-reversal; `claim_12_3_n`: the caption.

## Departures

* The paragraph before the example claims that no PERFECT BAYESIAN equilibrium satisfies the
  refinement, while the example argues about sequential equilibria only. Both are proved
  (`example_236_1_pbe` for PBE; `example_236_1` for SE).
* The book's reason for "player 1 chooses `X` after `ℓ`" (if `q = β₂(I²)(C) > 1/5` then `ℓ`
  chooses `C`) does not cover all cases; the proof here argues: if `q > 0` then `ℓ` chooses `C`
  after `(ℓ, C, C)`, so if `ℓ` had positive probability at `I¹` Bayesian updating would make
  player 2 sure of `ℓ` at `I²`, where `X` is then strictly better, contradicting `q > 0`; if
  `q = 0` then `C` gives `ℓ` nothing. The bound `1/11` (player 2 is willing to choose `X` at
  `I²` iff `µ(ℓ) ≥ 1/11`) makes "positive probability" quantitative.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

/-! ### Example 236.1 -/

/-- The histories of Figure 236.1 (O&R, p. 236), without the chance move (player 1's type
`ℓ` or `r`): `X = 0`, `C = 1`. -/
def hist236 : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- The game form of Figure 236.1: player 1 (`0`) moves at `∅` and `(C, C)`, player 2 (`1`) at
`(C)` (information set `I¹`) and `(C, C, C)` (information set `I²`). -/
abbrev form236 : ExtensiveGameForm (Fin 2) (Fin 2) :=
  ExtensiveGameForm.ofList hist236 (by decide) (by decide)
    fun h => if h.length % 2 = 0 then 0 else 1

theorem mem236 {h : List (Fin 2)} : h ∈ form236.H ↔ h ∈ hist236 :=
  ExtensiveGameForm.mem_ofList

theorem fin236 : form236.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

theorem p236_a : (if ([] : List (Fin 2)).length % 2 = 0 then (0 : Fin 2) else 1) = 0 := rfl

theorem p236_b : (if [(1 : Fin 2)].length % 2 = 0 then (0 : Fin 2) else 1) = 1 := rfl

theorem p236_c : (if [(1 : Fin 2), 1].length % 2 = 0 then (0 : Fin 2) else 1) = 0 := rfl

theorem p236_d : (if [(1 : Fin 2), 1, 1].length % 2 = 0 then (0 : Fin 2) else 1) = 1 := rfl

theorem nt236 {h : List (Fin 2)} (hh : h ∈ hist236) (a : Fin 2) (ha : h ++ [a] ∈ hist236) :
    form236.toSimultaneous.form.IsNonterminal h :=
  ⟨mem236.mpr hh, a, mem236.mpr ha⟩

theorem exp236_term {z : List (Fin 2)} (hz : z ∈ hist236 ∧ ∀ a : Fin 2, z ++ [a] ∉ hist236)
    (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s z g = g z :=
  expectFrom_of_terminal _ _ _ ⟨mem236.mpr hz.1, fun a ha => hz.2 a (mem236.mp ha)⟩ g

/-- Expected values at `I²`. -/
theorem exp236_3 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1, 1, 1] g =
      s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1] := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_d, List.cons_append,
    List.nil_append, exp236_term]

/-- Expected values after `(C, C)`. -/
theorem exp236_2 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1, 1] g =
      s 0 [1, 1] 0 * g [1, 1, 0] +
        s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_c, List.cons_append,
    List.nil_append, exp236_term]
  rw [exp236_3]

/-- Expected values at `I¹`. -/
theorem exp236_1 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1] g =
      s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * (s 0 [1, 1] 0 * g [1, 1, 0] +
        s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1])) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_b, List.cons_append,
    List.nil_append, exp236_term]
  rw [exp236_2]

/-- Expected values at the start. -/
theorem exp236_0 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [] g =
      s 0 [] 0 * g [0] + s 0 [] 1 * (s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * (s 0 [1, 1] 0 *
        g [1, 1, 0] + s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] +
          s 1 [1, 1, 1] 1 * g [1, 1, 1, 1]))) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_a, List.nil_append, exp236_term]
  rw [exp236_1]

/-- The payoffs of Figure 236.1: `pay236 i t z` is player `i`'s payoff at the terminal history
`z` when chance chose `ℓ` (`t = 0`) or `r` (`t = 1`). -/
def pay236 (i : Fin 2) (t : ℕ) : List (Fin 2) → ℝ
  | [0] => if t = 0 then 2 else 0
  | [1, 0] => if t = 0 then 0 else (if i = 0 then 1 else 0)
  | [1, 1, 0] => if t = 0 then 0 else 5
  | [1, 1, 1, 0] => if t = 0 then 0 else 1
  | [1, 1, 1, 1] => if t = 0 then (if i = 0 then 10 else -10) else 2
  | _ => 0

/-- **Example 236.1** (O&R, p. 236): the game of Figure 236.1 as a Bayesian extensive game with
observable actions (chance's move is player 1's type, `ℓ = 0` or `r = 1`, each with probability
`1/2`; player 2 has one type). -/
noncomputable def G236 : BEGOA form236.toSimultaneous exTypes where
  prior := exPrior
  prior_pos := exPrior_pos
  prior_sum := exPrior_sum
  payoff i θ z := pay236 i (θ 0) z

/-- Type `ℓ`. -/
def tl : exTypes 0 := ⟨0, by decide⟩
/-- Type `r`. -/
def tr : exTypes 0 := ⟨1, by decide⟩
/-- Player 2's type. -/
def wu : exTypes 1 := ⟨0, by decide⟩

theorem tl_val : (tl : ℕ) = 0 := rfl

theorem tr_val : (tr : ℕ) = 1 := rfl

theorem sum_ex0 (f : exTypes 0 → ℝ) : ∑ a, f a = f tl + f tr := sum_exTypes0 f

theorem sum_ex1 (f : exTypes 1 → ℝ) : ∑ a, f a = f wu := sum_exTypes1 f

theorem ex0_cases (t : exTypes 0) : t = tl ∨ t = tr := exTypes0_cases t

theorem ex1_eq (t : exTypes 1) : t = wu := exTypes1_eq t

variable (σ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ)
  (μ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ)

/-- Player 1's payoff at `∅` in Figure 236.1. -/
theorem tp236_nil (s : List (Fin 2) → Fin 2 → ℝ) (t : exTypes 0) :
    typePayoff G236 fin236 σ μ 0 s t [] =
      μ 1 [] wu * (s [] 0 * pay236 0 t [0] + s [] 1 * (σ 1 wu [1] 0 * pay236 0 t [1, 0] +
        σ 1 wu [1] 1 * (s [1, 1] 0 * pay236 0 t [1, 1, 0] + s [1, 1] 1 *
          (σ 1 wu [1, 1, 1] 0 * pay236 0 t [1, 1, 1, 0] +
            σ 1 wu [1, 1, 1] 1 * pay236 0 t [1, 1, 1, 1])))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, exp236_0]
  simp only [dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, G236]

/-- Player 1's payoff after `(C, C)` in Figure 236.1. -/
theorem tp236_cc (s : List (Fin 2) → Fin 2 → ℝ) (t : exTypes 0) :
    typePayoff G236 fin236 σ μ 0 s t [1, 1] =
      μ 1 [1, 1] wu * (s [1, 1] 0 * pay236 0 t [1, 1, 0] + s [1, 1] 1 *
          (σ 1 wu [1, 1, 1] 0 * pay236 0 t [1, 1, 1, 0] +
            σ 1 wu [1, 1, 1] 1 * pay236 0 t [1, 1, 1, 1])) := by
  rw [typePayoff_fin_two_zero, sum_ex1, exp236_2]
  simp only [dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, G236]

/-- Player 2's payoff at `I¹` in Figure 236.1. -/
theorem tp236_c (s : List (Fin 2) → Fin 2 → ℝ) :
    typePayoff G236 fin236 σ μ 1 s wu [1] =
      μ 0 [1] tl * (s [1] 0 * pay236 1 tl [1, 0] + s [1] 1 * (σ 0 tl [1, 1] 0 *
        pay236 1 tl [1, 1, 0] + σ 0 tl [1, 1] 1 * (s [1, 1, 1] 0 * pay236 1 tl [1, 1, 1, 0] +
          s [1, 1, 1] 1 * pay236 1 tl [1, 1, 1, 1]))) +
      μ 0 [1] tr * (s [1] 0 * pay236 1 tr [1, 0] + s [1] 1 * (σ 0 tr [1, 1] 0 *
        pay236 1 tr [1, 1, 0] + σ 0 tr [1, 1] 1 * (s [1, 1, 1] 0 * pay236 1 tr [1, 1, 1, 0] +
          s [1, 1, 1] 1 * pay236 1 tr [1, 1, 1, 1]))) := by
  rw [typePayoff_fin_two_one, sum_ex0, exp236_1, exp236_1]
  simp only [dev_one_one, dev_one_zero, prof2_zero, G236]

/-- Player 2's payoff at `I²` in Figure 236.1. -/
theorem tp236_ccc (s : List (Fin 2) → Fin 2 → ℝ) :
    typePayoff G236 fin236 σ μ 1 s wu [1, 1, 1] =
      μ 0 [1, 1, 1] tl * (s [1, 1, 1] 0 * pay236 1 tl [1, 1, 1, 0] +
        s [1, 1, 1] 1 * pay236 1 tl [1, 1, 1, 1]) +
      μ 0 [1, 1, 1] tr * (s [1, 1, 1] 0 * pay236 1 tr [1, 1, 1, 0] +
        s [1, 1, 1] 1 * pay236 1 tr [1, 1, 1, 1]) := by
  rw [typePayoff_fin_two_one, sum_ex0, exp236_3, exp236_3]
  simp only [dev_one_one, prof2_zero, G236]

theorem n236_0 : form236.toSimultaneous.form.IsNonterminal [] := nt236 (by decide) 0 (by decide)
theorem n236_1 : form236.toSimultaneous.form.IsNonterminal [1] :=
  nt236 (by decide) 0 (by decide)
theorem n236_2 : form236.toSimultaneous.form.IsNonterminal [1, 1] :=
  nt236 (by decide) 0 (by decide)
theorem n236_3 : form236.toSimultaneous.form.IsNonterminal [1, 1, 1] :=
  nt236 (by decide) 0 (by decide)

omit σ μ in
theorem mem236_act {h : List (Fin 2)} (a : Fin 2) (ha : h ++ [a] ∈ hist236)
    (i : Fin 2) : a ∈ form236.toSimultaneous.actionSetOf i h :=
  (mem_actionSetOf_toSimultaneous form236).mpr (mem236.mpr ha)

variable {σ μ}

/-- Behavioral strategies in Figure 236.1 (two actions after every nonterminal history). -/
theorem bh236 (hP : IsPBE G236 fin236 σ μ) (i : Fin 2) (t : exTypes i) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) (hp : form236.player h = i) :
    0 ≤ σ i t h 0 ∧ 0 ≤ σ i t h 1 ∧ σ i t h 0 + σ i t h 1 = 1 := by
  obtain ⟨h0, -, h1⟩ := hP.behav i t h hn hp.symm
  rw [Fin.sum_univ_two] at h1
  exact ⟨h0 0, h0 1, h1⟩

/-- Player 2 has one type: the beliefs about him are `1`. -/
theorem m1_236 (hP : IsPBE G236 fin236 σ μ) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) : μ 1 h wu = 1 := by
  have := (hP.beliefs 1 h hn).2
  rwa [sum_ex1] at this

/-- The beliefs about player 1 are probabilities. -/
theorem ma236 (hP : IsPBE G236 fin236 σ μ) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) :
    0 ≤ μ 0 h tl ∧ 0 ≤ μ 0 h tr ∧ μ 0 h tl + μ 0 h tr = 1 := by
  obtain ⟨h0, h1⟩ := hP.beliefs 0 h hn
  rw [sum_ex0] at h1
  exact ⟨h0 _, h0 _, h1⟩

/-- Step 1: type `r` chooses `X` after `(r, C, C)` (`5` against at most `2`). -/
theorem pbe236_r_cc (hP : IsPBE G236 fin236 σ μ) : σ 0 tr [1, 1] 1 = 0 := by
  obtain ⟨-, cr2, sr2⟩ := bh236 hP 0 tr n236_2 rfl
  obtain ⟨q0, q1, sq⟩ := bh236 hP 1 wu n236_3 rfl
  have S1 := hP.seqRational [1, 1] n236_2 0 rfl tr _
    (isBehavStrategy_pureAt (hP.behav 0 tr) [1, 1] (mem236_act 0 (by decide) 0))
  rw [tp236_cc, tp236_cc, m1_236 hP n236_2] at S1
  simp only [Fin.isValue, ↓reduceIte, pay236, ↓dreduceIte, tr_val, one_ne_zero, one_mul, mul_one,
    zero_mul, add_zero] at S1
  have h2 : σ 0 tr [1, 1] 1 * (σ 1 wu [1, 1, 1] 0 + σ 1 wu [1, 1, 1] 1 * 2) ≤
      σ 0 tr [1, 1] 1 * 2 := mul_le_mul_of_nonneg_left (by linarith) cr2
  nlinarith

/-- Step 2: type `r` chooses `C` at the start (`C` gives at least `1`, `X` gives `0`). -/
theorem pbe236_r_nil (hP : IsPBE G236 fin236 σ μ) : σ 0 tr [] 1 = 1 := by
  obtain ⟨xr0, cr0, sr0⟩ := bh236 hP 0 tr n236_0 rfl
  obtain ⟨p0, p1, sp⟩ := bh236 hP 1 wu n236_1 rfl
  have hcr2 := pbe236_r_cc hP
  have hxr2 : σ 0 tr [1, 1] 0 = 1 := by
    obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
    linarith
  have S2 := hP.seqRational [] n236_0 0 rfl tr _
    (isBehavStrategy_pureAt (hP.behav 0 tr) [] (mem236_act 1 (by decide) 0))
  rw [tp236_nil, tp236_nil, m1_236 hP n236_0] at S2
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, pay236, ↓dreduceIte, tr_val, one_ne_zero,
    mul_zero, mul_one, reduceCtorEq, hxr2, one_mul, hcr2, zero_mul, add_zero, zero_add] at S2
  have hW : 1 ≤ σ 1 wu [1] 0 + σ 1 wu [1] 1 * 5 := by linarith
  have hc1 : σ 0 tr [] 1 ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hW (sub_nonneg.2 hc1)]

/-- Step 3: after `(ℓ, C, C)`, if player 2 chooses `C` at `I²` with positive probability then
type `ℓ` chooses `C` (`10 q` against `0`). -/
theorem pbe236_l_cc (hP : IsPBE G236 fin236 σ μ) :
    σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 = σ 1 wu [1, 1, 1] 1 := by
  obtain ⟨xl2, cl2, sl2⟩ := bh236 hP 0 tl n236_2 rfl
  obtain ⟨-, q1, -⟩ := bh236 hP 1 wu n236_3 rfl
  have S3 := hP.seqRational [1, 1] n236_2 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [1, 1] (mem236_act 1 (by decide) 0))
  rw [tp236_cc, tp236_cc, m1_236 hP n236_2] at S3
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, pay236, ↓dreduceIte, tl_val, mul_zero, zero_add,
    one_mul] at S3
  have : σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 ≤ σ 1 wu [1, 1, 1] 1 :=
    mul_le_of_le_one_left q1 (by linarith)
  nlinarith

/-- Step 4: type `ℓ`'s two comparisons at the start (`X` gives `2`, `C` gives `10 p q`). -/
theorem pbe236_l_nil (hP : IsPBE G236 fin236 σ μ) :
    2 ≤ 2 * σ 0 tl [] 0 + 10 * (σ 0 tl [] 1 * σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) ∧
      10 * (σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) ≤
        2 * σ 0 tl [] 0 + 10 * (σ 0 tl [] 1 * σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) := by
  have hq := pbe236_l_cc hP
  have S4a := hP.seqRational [] n236_0 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [] (mem236_act 0 (by decide) 0))
  have S4b := hP.seqRational [] n236_0 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [] (mem236_act 1 (by decide) 0))
  rw [tp236_nil, tp236_nil, m1_236 hP n236_0] at S4a S4b
  simp only [↓reduceIte, Fin.isValue, pay236, ↓dreduceIte, tl_val, one_mul, one_ne_zero, mul_zero,
    reduceCtorEq, zero_add, zero_mul, add_zero, zero_ne_one] at S4a S4b
  have hK : σ 0 tl [] 1 * σ 1 wu [1] 1 *
      (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 - σ 1 wu [1, 1, 1] 1) = 0 := by
    rw [hq, sub_self, mul_zero]
  have hK' : σ 1 wu [1] 1 * (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 - σ 1 wu [1, 1, 1] 1) = 0 := by
    rw [hq, sub_self, mul_zero]
  exact ⟨by linarith, by linarith⟩

/-- Step 5: Bayesian updating after `(C)` (type `r` chooses `C`):
`µ(ℓ | C) = c_ℓ / (c_ℓ + 1)`. -/
theorem pbe236_bayes1 (hP : IsPBE G236 fin236 σ μ) :
    μ 0 [1] tl * (σ 0 tl [] 1 + 1) = σ 0 tl [] 1 := by
  obtain ⟨-, cl0, -⟩ := bh236 hP 0 tl n236_0 rfl
  have hcr0 := pbe236_r_nil hP
  have hinit : μ 0 [] = exPrior 0 := hP.correctInitial 0
  have hl0 : μ 0 [] tl = 1 / 2 := by rw [hinit]; simp [exPrior]
  have hr0 : μ 0 [] tr = 1 / 2 := by rw [hinit]; simp [exPrior]
  have hcomp : ∀ a : Fin 2, form236.toSimultaneous.comp 0 a = a := fun _ => rfl
  have hr0pos : 0 < μ 0 [] tr := by rw [hr0]; norm_num
  have hσr : 0 < σ 0 tr [] (form236.toSimultaneous.comp 0 1) := by rw [hcomp, hcr0]; norm_num
  have S5 := hP.bayes [] 1 (mem236.mpr (by decide)) 0 rfl ⟨tr, hr0pos, hσr⟩ tl
  rw [sum_ex0, hcomp, hl0, hr0, hcr0] at S5
  have e : μ 0 [1] tl = σ 0 tl [] 1 * (1 / 2) / (σ 0 tl [] 1 * (1 / 2) + 1 * (1 / 2)) := S5
  have hden : 0 < σ 0 tl [] 1 * (1 / 2) + 1 * (1 / 2) := by linarith
  rw [e, div_mul_eq_mul_div, div_eq_iff hden.ne']
  ring

/-- Step 6: player 2's comparisons at `I²` (`X` gives `1 - m`, `C` gives `2 - 12 m`, where `m`
is the probability of `ℓ`). -/
theorem pbe236_I2 (hP : IsPBE G236 fin236 σ μ) :
    0 ≤ σ 1 wu [1, 1, 1] 1 * (1 - 11 * μ 0 [1, 1, 1] tl) ∧
      (1 - 11 * μ 0 [1, 1, 1] tl) * (1 - σ 1 wu [1, 1, 1] 1) ≤ 0 := by
  obtain ⟨-, -, sq⟩ := bh236 hP 1 wu n236_3 rfl
  obtain ⟨-, -, sm⟩ := ma236 hP n236_3
  have S8a := hP.seqRational [1, 1, 1] n236_3 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1, 1, 1] (mem236_act 0 (by decide) 1))
  have S8b := hP.seqRational [1, 1, 1] n236_3 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1, 1, 1] (mem236_act 1 (by decide) 1))
  rw [tp236_ccc, tp236_ccc] at S8a S8b
  simp only [Fin.isValue, ↓reduceIte, pay236, ↓dreduceIte, tl_val, mul_zero, one_ne_zero, mul_neg,
    zero_mul, neg_zero, add_zero, tr_val, mul_one, zero_add, le_neg_add_iff_add_le, zero_ne_one,
    one_mul] at S8a S8b
  have hr : μ 0 [1, 1, 1] tr = 1 - μ 0 [1, 1, 1] tl := by linarith
  have hq0 : σ 1 wu [1, 1, 1] 0 = 1 - σ 1 wu [1, 1, 1] 1 := by linarith
  rw [hr, hq0] at S8a S8b
  exact ⟨by linarith, by linarith⟩

/-- Step 7: player 2's comparison at `I¹` (`X` gives `0`, `C` gives
`5 µ(r) - 10 µ(ℓ) c_ℓ q`, type `r` choosing `X` after `(r, C, C)`). -/
theorem pbe236_I1 (hP : IsPBE G236 fin236 σ μ) :
    (1 - σ 1 wu [1] 1) *
      (5 * μ 0 [1] tr - 10 * (μ 0 [1] tl * (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1))) ≤ 0 := by
  have hcr2 := pbe236_r_cc hP
  have hxr2 : σ 0 tr [1, 1] 0 = 1 := by
    obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
    linarith
  obtain ⟨-, -, sp⟩ := bh236 hP 1 wu n236_1 rfl
  have S9 := hP.seqRational [1] n236_1 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1] (mem236_act 1 (by decide) 1))
  rw [tp236_c, tp236_c] at S9
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, pay236, ↓dreduceIte, tl_val, mul_zero,
    List.cons.injEq, reduceCtorEq, and_false, one_ne_zero, mul_neg, zero_add, one_mul, tr_val, hxr2,
    hcr2, mul_one, zero_mul, add_zero, le_neg_add_iff_add_le] at S9
  linarith

/-- Step 8: if type `ℓ` has positive probability at `I¹` and chooses `C` after `(ℓ, C, C)`,
Bayesian updating makes player 2 sure of `ℓ` at `I²`. -/
theorem pbe236_bayes2 (hP : IsPBE G236 fin236 σ μ) (hapos : 0 < μ 0 [1] tl)
    (hcl2 : σ 0 tl [1, 1] 1 = 1) : μ 0 [1, 1, 1] tl = 1 := by
  have hcr2 := pbe236_r_cc hP
  have hcomp : ∀ a : Fin 2, form236.toSimultaneous.comp 0 a = a := fun _ => rfl
  have S6 : μ 0 [1, 1] = μ 0 [1] :=
    (hP.actionDetermined [1] 1 (mem236.mpr (by decide))).1 0 (by
      rw [mem_players_toSimultaneous]; decide)
  have hl11 : 0 < μ 0 [1, 1] tl := by rw [S6]; exact hapos
  have hσl : 0 < σ 0 tl [1, 1] (form236.toSimultaneous.comp 0 1) := by
    rw [hcomp, hcl2]; norm_num
  have S7 := hP.bayes [1, 1] 1 (mem236.mpr (by decide)) 0 rfl ⟨tl, hl11, hσl⟩ tl
  rw [sum_ex0, S6, hcomp, hcl2, hcr2] at S7
  have e : μ 0 [1, 1, 1] tl = 1 * μ 0 [1] tl / (1 * μ 0 [1] tl + 0 * μ 0 [1] tr) := S7
  rw [e, zero_mul, add_zero, div_self (mul_ne_zero one_ne_zero hapos.ne')]

/-- **Example 236.1** (O&R, p. 236), for perfect Bayesian equilibria. In every PBE of the game
of Figure 236.1: player 1 chooses `C` after `r`; `X` after `(r, C, C)`; player 2 chooses `C` at
`I¹`; `X` with probability at least `4/5` at `I²`; player 1 chooses `X` after `ℓ`; player 2's
belief at `I¹` puts probability `1` on `r`, and at `I²` probability at least `1/11` on `ℓ`. -/
theorem example_236_1_pbe (hP : IsPBE G236 fin236 σ μ) :
    σ 0 tr [] 1 = 1 ∧ σ 0 tr [1, 1] 0 = 1 ∧ σ 1 wu [1] 1 = 1 ∧ 4 / 5 ≤ σ 1 wu [1, 1, 1] 0 ∧
      σ 0 tl [] 0 = 1 ∧ μ 0 [1] tr = 1 ∧ 1 / 11 ≤ μ 0 [1, 1, 1] tl := by
  obtain ⟨-, cl0, sl0⟩ := bh236 hP 0 tl n236_0 rfl
  obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
  obtain ⟨p0, p1, sp⟩ := bh236 hP 1 wu n236_1 rfl
  obtain ⟨q0, q1, sq⟩ := bh236 hP 1 wu n236_3 rfl
  obtain ⟨a0, -, sa⟩ := ma236 hP n236_1
  have hcr2 := pbe236_r_cc hP
  have hcr0 := pbe236_r_nil hP
  have hq := pbe236_l_cc hP
  obtain ⟨L4a, L4b⟩ := pbe236_l_nil hP
  have ha := pbe236_bayes1 hP
  obtain ⟨L6a, L6b⟩ := pbe236_I2 hP
  have L7 := pbe236_I1 hP
  have hcl0 : σ 0 tl [] 1 = 0 := by
    by_cases hqpos : 0 < σ 1 wu [1, 1, 1] 1
    · have hcl2 : σ 0 tl [1, 1] 1 = 1 :=
        mul_right_cancel₀ hqpos.ne' (hq.trans (one_mul _).symm)
      by_contra hne
      have hcl0pos : 0 < σ 0 tl [] 1 := lt_of_le_of_ne cl0 (Ne.symm hne)
      have hapos : 0 < μ 0 [1] tl := by nlinarith
      have hm1 := pbe236_bayes2 hP hapos hcl2
      rw [hm1] at L6a
      linarith
    · have hq0 : σ 1 wu [1, 1, 1] 1 = 0 := le_antisymm (not_lt.mp hqpos) q1
      rw [hq0] at L4a
      linarith
  have hal : μ 0 [1] tl = 0 := by
    rw [hcl0] at ha
    linarith
  have har : μ 0 [1] tr = 1 := by linarith
  have hp1 : σ 1 wu [1] 1 = 1 := by
    rw [hal, har] at L7
    linarith
  have hxl0 : σ 0 tl [] 0 = 1 := by linarith
  have hq15 : σ 1 wu [1, 1, 1] 1 ≤ 1 / 5 := by
    rw [hcl0, hp1, hxl0] at L4b
    linarith
  have hm : 1 / 11 ≤ μ 0 [1, 1, 1] tl := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 11 * μ 0 [1, 1, 1] tl)
      (by linarith : (0 : ℝ) < 1 - σ 1 wu [1, 1, 1] 1)]
  exact ⟨hcr0, by linarith, hp1, by linarith, hxl0, har, hm⟩

/-! ### Sequential equilibria -/

/-- Sequential equilibria of the associated game of Figure 236.1 exist (project 11's existence
theorem, `claim_12_2_k`; the associated game has perfect recall and chance has full support),
and hence (Proposition 234.1) so do perfect Bayesian equilibria. -/
theorem example_236_1_exists :
    (∃ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) ∧ ∃ σ μ, IsPBE G236 fin236 σ μ := by
  obtain ⟨β, μ, hSE⟩ := claim_12_2_k (assocForm G236) (assoc_finite G236 fin236)
    (assoc_h0 G236) (assocPayoff G236) (assoc_hasPerfectRecall G236)
    (assoc_chanceFullSupport G236)
  obtain ⟨σ, -, μ', -, -, hP⟩ := proposition_234_1 G236 fin236 hSE
  exact ⟨⟨β, μ, hSE⟩, σ, μ', hP⟩

/-- **Example 236.1** (O&R, p. 236). In every sequential equilibrium `(β, µ)` of the game of
Figure 236.1 (the associated game of `G236`): for the type-indexed strategies `σ` of `β`
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) player 1 chooses `C` after `r` and `X` after `(r, C, C)`, player 2
chooses `C` at `I¹` and `X` with probability at least `4/5` at `I²`, player 1 chooses `X` after
`ℓ`; player 2's belief at `I¹` assigns probability `1` to `(r, C)` and at `I²` probability at
least `1/11` to `(ℓ, C, C, C)`. -/
theorem example_236_1 {β : (j : Fin 2) → (assocForm G236).InfoSet j → AssocAct exTypes (Fin 2) → ℝ}
    {μ : (j : Fin 2) → (assocForm G236).InfoSet j → List (AssocAct exTypes (Fin 2)) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) :
    (∀ σ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ,
      (∀ i, assocBehav G236 σ i = β i) →
        σ 0 tr [] 1 = 1 ∧ σ 0 tr [1, 1] 0 = 1 ∧ σ 1 wu [1] 1 = 1 ∧
          4 / 5 ≤ σ 1 wu [1, 1, 1] 0 ∧ σ 0 tl [] 0 = 1) ∧
    (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tr wu) [1] ∈ S.1 →
      μ 1 S (assocHist (prof2 tr wu) [1]) = 1) ∧
    (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tl wu) [1, 1, 1] ∈ S.1 →
      1 / 11 ≤ μ 1 S (assocHist (prof2 tl wu) [1, 1, 1])) := by
  obtain ⟨σ0, hσ0, μ', -, hμ, hP⟩ := proposition_234_1 G236 fin236 hSE
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := example_236_1_pbe hP
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨fun σ hσ => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · have hag : ∀ i t h, form236.IsNonterminal h → form236.player h = i →
        σ i t h = σ0 i t h := fun i =>
      (assocBehav_eq_iff G236 σ σ0 i).mp ((hσ i).trans (hσ0 i).symm)
    rw [hag 0 tr [] n236_0 rfl, hag 0 tr [1, 1] n236_2 rfl, hag 1 wu [1] n236_1 rfl,
      hag 1 wu [1, 1, 1] n236_3 rfl, hag 0 tl [] n236_0 rfl]
    exact ⟨h1, h2, h3, h4, h5⟩
  · rw [hμ 1 S _ _ hS, he, Finset.prod_singleton, prof2_zero]
    exact h6
  · rw [hμ 1 S _ _ hS, he, Finset.prod_singleton, prof2_zero]
    exact h7

/-! ### The "no reversal" refinement -/

/-- **Claim** (O&R, §12.3, p. 236), definition. The common beliefs `µ` *never reverse a type
exclusion*: if at some (nonterminal) history `h` the players other than `i` conclude that `i`
is certainly not of type `θᵢ` (`µᵢ(h)(θᵢ) = 0`), then `µᵢ(h')(θᵢ) = 0` at every later
(nonterminal) history `h'`. -/
def NoReversal {N X : Type*} {B : N → Type*} {Θ : N → Type*} (F : SimultaneousGameForm N X B)
    (μ : (j : N) → List X → Θ j → ℝ) : Prop :=
  ∀ i (t : Θ i) h h', F.form.IsNonterminal h → F.form.IsNonterminal h' → h <+: h' →
    μ i h t = 0 → μ i h' t = 0

/-- The refinement of perfect Bayesian equilibrium by "no reversal" (O&R, p. 236; used in
Osborne and Rubinstein (1990, pp. 96-97)). -/
def IsPBENoReversal {N X : Type*} {B : N → Type*} {Θ : N → Type*} [Fintype N] [DecidableEq N]
    [∀ j, Fintype (B j)] [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)
    (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (μ : (j : N) → List X → Θ j → ℝ) : Prop :=
  IsPBE G hfin σ μ ∧ NoReversal F μ

/-- **Claim** (O&R, §12.3, p. 236). The refined notion: a perfect Bayesian equilibrium in which,
once the players other than `i` conclude that `i` is certainly not of type `θᵢ`, they never
subsequently reverse this conclusion. -/
theorem claim_12_3_l {N X : Type*} {B : N → Type*} {Θ : N → Type*} [Fintype N] [DecidableEq N]
    [∀ j, Fintype (B j)] [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)
    (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (μ : (j : N) → List X → Θ j → ℝ) :
    IsPBENoReversal G hfin σ μ ↔ IsPBE G hfin σ μ ∧
      ∀ i (t : Θ i) h h', F.form.IsNonterminal h → F.form.IsNonterminal h' → h <+: h' →
        μ i h t = 0 → μ i h' t = 0 :=
  Iff.rfl

/-- **Claim** (O&R, §12.3, p. 236). There are games in which no perfect Bayesian equilibrium
satisfies the no-reversal refinement: the game of Figure 236.1 has perfect Bayesian
equilibria, and in every one of them player 2 assigns probability `0` to type `ℓ` (the
history `(ℓ, C)`) at `I¹` but positive probability to `ℓ` (the history `(ℓ, C, C, C)`) at the
later information set `I²`. -/
theorem claim_12_3_m :
    (∃ σ μ, IsPBE G236 fin236 σ μ) ∧
      ∀ σ μ, IsPBE G236 fin236 σ μ →
        μ 0 [1] tl = 0 ∧ 0 < μ 0 [1, 1, 1] tl ∧ ¬ IsPBENoReversal G236 fin236 σ μ := by
  refine ⟨example_236_1_exists.2, fun σ μ hP => ?_⟩
  obtain ⟨-, -, -, -, -, h6, h7⟩ := example_236_1_pbe hP
  have hs := (hP.beliefs 0 [1] n236_1).2
  rw [sum_ex0, h6] at hs
  have h0 : μ 0 [1] tl = 0 := by linarith
  have hpos : 0 < μ 0 [1, 1, 1] tl := lt_of_lt_of_le (by norm_num) h7
  refine ⟨h0, hpos, fun ⟨_, hNR⟩ => ?_⟩
  have := hNR 0 tl [1] [1, 1, 1] n236_1 n236_3 ⟨[1, 1], rfl⟩ h0
  linarith

/-- **Claim** (O&R, §12.3, p. 236, caption of Figure 236.1). In all sequential equilibria of the
game of Figure 236.1 (which exist), player 2 believes at his first information set `I¹` that
chance chose `r` with certainty, but believes at his second information set `I²` that there is
a positive probability that chance chose `ℓ`. -/
theorem claim_12_3_n :
    (∃ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) ∧
    ∀ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ →
      (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tr wu) [1] ∈ S.1 →
        μ 1 S (assocHist (prof2 tr wu) [1]) = 1) ∧
      (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tl wu) [1, 1, 1] ∈ S.1 →
        0 < μ 1 S (assocHist (prof2 tl wu) [1, 1, 1])) := by
  refine ⟨example_236_1_exists.1, fun β μ hSE => ⟨(example_236_1 hSE).2.1, fun S hS => ?_⟩⟩
  exact lt_of_lt_of_le (by norm_num) ((example_236_1 hSE).2.2 S hS)

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 237.1: two-period bargaining with one-sided information

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 237, Exercise 237.1.
Player 1 owns an item whose value to her is `0` or `3` (equally likely, known to her); its value
to player 2 is player 1's value plus `2`. Player 1 offers a price, player 2 accepts or rejects;
after a rejection player 1 makes a second offer, which player 2 accepts or rejects. With no
sale player 1 keeps the item (payoff its value) and player 2 gets `0`; a sale at price `p` gives
player 1 `p` and player 2 his value minus `p`. The offers form a finite set containing `2` and
`5`. Claim: there is a sequential equilibrium in pure strategies in which there is no deal when
player 1's value is `3`, and the item is sold at the price `2` in the first period when her value
is `0`.

* The game form `barForm O` (offers `O`, a finite type with prices `price : O → ℝ`; actions
  `O ⊕ Bool`, `true` = accept), the game `barGame price` (types `0` and `1` of player 1, values
  `0` and `3`), expected payoffs `tpB_*`.
* The equilibrium (`barProf price o2 o5 0 0 0`, beliefs `barμ o5`): type `0` offers `2` in both
  periods, type `3` offers `5` in both periods; player 2 accepts exactly the prices at most `2`;
  player 2 believes that player 1's value is `3` exactly when every offer so far was `5`.
  `bar_isPBE`: it is a perfect Bayesian equilibrium; `bar_isSE`: the associated assessment is a
  sequential equilibrium, along the trembles `barProf price o2 o5 εₙ εₙ³ εₙ` (type `0` trembles
  with probability `εₙ`, type `3` with `εₙ³`, player 2 with `εₙ`).
* `exercise_237_1`: the sequential equilibrium is pure, type `0` sells at `2` in the first
  period, type `3` never sells; `exercise_237_1_finset` restates it for a finite set of prices
  `P ⊆ ℝ` with `2, 5 ∈ P`.

## Departures

* The offer set is any finite type `O` with a price map (two offers may have the same price);
  `exercise_237_1_finset` is the book's "finite set of possible offers including `2` and `5`".
* No discounting (the book states none). Player 2 rejects the price `5` although he is then
  indifferent (he is sure that player 1's value is `3`); the equilibrium needs this when no
  price above `5` is available.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {O : Type*}

/-! ### The game form -/

/-- The game form of Exercise 237.1: histories `∅`, `(o)`, `(o, b)`, `(o, false, o')`,
`(o, false, o', b)` (offers `o`, `o'`, answers `b`, `true` = accept); player 1 (`0`) offers at
`∅` and `(o, false)`, player 2 (`1`) answers at `(o)` and `(o, false, o')`. -/
def barForm (O : Type*) : ExtensiveGameForm (Fin 2) (O ⊕ Bool) where
  H := {h | h = [] ∨ (∃ o, h = [Sum.inl o]) ∨ (∃ o b, h = [Sum.inl o, Sum.inr b]) ∨
    (∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o']) ∨
    ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    have hp : h ∈ (h ++ h').inits := (List.mem_inits _ _).mpr (List.prefix_append h h')
    rcases hm with hm | ⟨o, hm⟩ | ⟨o, b, hm⟩ | ⟨o, o', hm⟩ | ⟨o, o', b, hm⟩ <;>
      rw [hm] at hp <;>
      simp only [List.inits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp
    all_goals rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
  player h := match h with
    | [_] => 1
    | [_, _, _] => 1
    | _ => 0

theorem mem_bar {h : List (O ⊕ Bool)} :
    h ∈ (barForm O).H ↔ h = [] ∨ (∃ o, h = [Sum.inl o]) ∨ (∃ o b, h = [Sum.inl o, Sum.inr b]) ∨
      (∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o']) ∨
      ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b] :=
  Iff.rfl

theorem bar_finite [Finite O] : (barForm O).H.Finite := by
  refine ((Set.finite_singleton ([] : List (O ⊕ Bool))).union
    ((Set.finite_range fun o : O => [Sum.inl o]).union
      ((Set.finite_range fun p : O × Bool => [Sum.inl p.1, Sum.inr p.2]).union
        ((Set.finite_range fun p : O × O => [Sum.inl p.1, Sum.inr false, Sum.inl p.2]).union
          (Set.finite_range fun p : O × O × Bool =>
            [Sum.inl p.1, Sum.inr false, Sum.inl p.2.1, Sum.inr p.2.2]))))).subset ?_
  rintro h (rfl | ⟨o, rfl⟩ | ⟨o, b, rfl⟩ | ⟨o, o', rfl⟩ | ⟨o, o', b, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨o, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(o, b), rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(o, o'), rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(o, o', b), rfl⟩)))

theorem bp0 : (barForm O).player [] = 0 := rfl

theorem bp1 (x : O ⊕ Bool) : (barForm O).player [x] = 1 := rfl

theorem bp2 (x y : O ⊕ Bool) : (barForm O).player [x, y] = 0 := rfl

theorem bp3 (x y z : O ⊕ Bool) : (barForm O).player [x, y, z] = 1 := rfl

theorem bnt0 (o : O) : (barForm O).IsNonterminal [] :=
  ⟨Or.inl rfl, Sum.inl o, Or.inr (Or.inl ⟨o, rfl⟩)⟩

theorem bnt1 (o : O) : (barForm O).IsNonterminal [Sum.inl o] :=
  ⟨Or.inr (Or.inl ⟨o, rfl⟩), Sum.inr true, Or.inr (Or.inr (Or.inl ⟨o, true, rfl⟩))⟩

theorem bnt2 (o o' : O) : (barForm O).IsNonterminal [Sum.inl o, Sum.inr false] :=
  ⟨Or.inr (Or.inr (Or.inl ⟨o, false, rfl⟩)), Sum.inl o',
    Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩)))⟩

theorem bnt3 (o o' : O) : (barForm O).IsNonterminal [Sum.inl o, Sum.inr false, Sum.inl o'] :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩))), Sum.inr true,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', true, rfl⟩)))⟩

theorem bterm2 (o : O) : (barForm O).IsFiniteTerminal [Sum.inl o, Sum.inr true] :=
  ⟨Or.inr (Or.inr (Or.inl ⟨o, true, rfl⟩)), fun a ha => by simp [mem_bar] at ha⟩

theorem bterm4 (o o' : O) (b : Bool) :
    (barForm O).IsFiniteTerminal [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr b] :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', b, rfl⟩))), fun a ha => by simp [mem_bar] at ha⟩

theorem bnot0 (b : Bool) : [Sum.inr b] ∉ (barForm O).H := by simp [mem_bar]

theorem bnot1 (o o' : O) : [Sum.inl o, Sum.inl o'] ∉ (barForm O).H := by simp [mem_bar]

theorem bnot2 (o : O) (b : Bool) : [Sum.inl o, Sum.inr false, Sum.inr b] ∉ (barForm O).H := by
  simp [mem_bar]

theorem bnot3 (o o' o'' : O) :
    [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inl o''] ∉ (barForm O).H := by
  simp [mem_bar]

/-- The nonterminal histories. -/
theorem nonterminal_bar [Nonempty O] {h : List (O ⊕ Bool)} :
    (barForm O).IsNonterminal h ↔ h = [] ∨ (∃ o, h = [Sum.inl o]) ∨
      (∃ o, h = [Sum.inl o, Sum.inr false]) ∨
        ∃ o o', h = [Sum.inl o, Sum.inr false, Sum.inl o'] := by
  obtain ⟨o0⟩ := ‹Nonempty O›
  constructor
  · rintro ⟨hh, a, ha⟩
    rcases hh with rfl | ⟨o, rfl⟩ | ⟨o, b, rfl⟩ | ⟨o, o', rfl⟩ | ⟨o, o', b, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨o, rfl⟩)
    · cases b
      · exact Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))
      · simp [mem_bar] at ha
    · exact Or.inr (Or.inr (Or.inr ⟨o, o', rfl⟩))
    · simp [mem_bar] at ha
  · rintro (rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩)
    · exact bnt0 o0
    · exact bnt1 o
    · exact bnt2 o o0
    · exact bnt3 o o'

/-- One more move in the bargaining game. -/
theorem bar_append {h : List (O ⊕ Bool)} {a : O ⊕ Bool} (ha : h ++ [a] ∈ (barForm O).H) :
    (h = [] ∧ ∃ o, a = Sum.inl o) ∨ (∃ o b, h = [Sum.inl o] ∧ a = Sum.inr b) ∨
      (∃ o o', h = [Sum.inl o, Sum.inr false] ∧ a = Sum.inl o') ∨
      ∃ o o' b, h = [Sum.inl o, Sum.inr false, Sum.inl o'] ∧ a = Sum.inr b := by
  have hd : ∀ L : List (O ⊕ Bool), h ++ [a] = L → h = L.dropLast ∧ some a = L.getLast? := by
    rintro L rfl
    simp
  rcases ha with e | ⟨o, e⟩ | ⟨o, b, e⟩ | ⟨o, o', e⟩ | ⟨o, o', b, e⟩
  · simp at e
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_singleton, List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inl ⟨h1, o, h2⟩
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inl ⟨o, b, h1, h2⟩)
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inr (Or.inl ⟨o, o', h1, h2⟩))
  · obtain ⟨h1, h2⟩ := hd _ e
    simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.getLast?_cons_cons,
      List.getLast?_singleton, Option.some.injEq] at h1 h2
    exact Or.inr (Or.inr (Or.inr ⟨o, o', b, h1, h2⟩))

/-! ### Expected values -/

variable [Fintype O] [DecidableEq O]

omit [Fintype O] [DecidableEq O] in
theorem expB3 [Finite O] (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) (o o' : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false, Sum.inl o'] g =
      s 1 [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr true) *
          g [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] +
        s 1 [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr false) *
          g [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] := by
  have := Fintype.ofFinite O
  rw [expectFrom_of_nonterminal _ _ _ (bnt3 o o'), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp3, List.cons_append, List.nil_append]
  rw [Finset.sum_eq_zero fun o'' _ => by
      rw [expectFrom_of_not_mem _ _ _ (bnot3 o o' o''), mul_zero], zero_add,
    expectFrom_of_terminal _ _ _ (bterm4 o o' true),
    expectFrom_of_terminal _ _ _ (bterm4 o o' false)]

omit [DecidableEq O] in
theorem expB2 (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ) (g : List (O ⊕ Bool) → ℝ)
    (o : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false] g =
      ∑ o', s 0 [Sum.inl o, Sum.inr false] (Sum.inl o') *
        expectFrom (barForm O).toSimultaneous bar_finite s
          [Sum.inl o, Sum.inr false, Sum.inl o'] g := by
  rw [expectFrom_of_nonterminal _ _ _ (bnt2 o o), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp2, List.cons_append, List.nil_append]
  rw [expectFrom_of_not_mem _ _ _ (bnot2 o true), expectFrom_of_not_mem _ _ _ (bnot2 o false)]
  simp only [mul_zero, add_zero]

omit [Fintype O] [DecidableEq O] in
theorem expB1 [Finite O] (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) (o : O) :
    expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o] g =
      s 1 [Sum.inl o] (Sum.inr true) * g [Sum.inl o, Sum.inr true] +
        s 1 [Sum.inl o] (Sum.inr false) *
          expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o, Sum.inr false] g := by
  have := Fintype.ofFinite O
  rw [expectFrom_of_nonterminal _ _ _ (bnt1 o), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp1, List.cons_append, List.nil_append]
  rw [Finset.sum_eq_zero fun o' _ => by rw [expectFrom_of_not_mem _ _ _ (bnot1 o o'), mul_zero],
    zero_add, expectFrom_of_terminal _ _ _ (bterm2 o)]

omit [DecidableEq O] in
theorem expB0 (o0 : O) (s : (j : Fin 2) → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (g : List (O ⊕ Bool) → ℝ) :
    expectFrom (barForm O).toSimultaneous bar_finite s [] g =
      ∑ o, s 0 [] (Sum.inl o) *
        expectFrom (barForm O).toSimultaneous bar_finite s [Sum.inl o] g := by
  rw [expectFrom_of_nonterminal _ _ _ (bnt0 o0), Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [moveProb_toSimultaneous, bp0, List.nil_append]
  rw [expectFrom_of_not_mem _ _ _ (bnot0 true), expectFrom_of_not_mem _ _ _ (bnot0 false)]
  simp only [mul_zero, add_zero]

/-! ### The game, the equilibrium and the trembles -/

/-- The payoffs of Exercise 237.1 when player 1's value is `v`: a sale at price `p` gives
player 1 `p` and player 2 `v + 2 - p`; no sale gives player 1 `v` and player 2 `0`. -/
def barPay (price : O → ℝ) (i : Fin 2) (v : ℝ) : List (O ⊕ Bool) → ℝ
  | [Sum.inl o, Sum.inr true] => if i = 0 then price o else v + 2 - price o
  | [Sum.inl _, Sum.inr false, Sum.inl o', Sum.inr true] =>
    if i = 0 then price o' else v + 2 - price o'
  | [Sum.inl _, Sum.inr false, Sum.inl _, Sum.inr false] => if i = 0 then v else 0
  | _ => 0

/-- **Exercise 237.1** (O&R, p. 237): the bargaining game as a Bayesian extensive game with
observable actions. Player 1's types `0` and `1` (values `0` and `3`) are equally likely; player
2 has one type. -/
noncomputable def barGame (price : O → ℝ) : BEGOA (barForm O).toSimultaneous exTypes where
  prior := exPrior
  prior_pos := exPrior_pos
  prior_sum := exPrior_sum
  payoff i θ z := barPay price i (3 * ((θ 0 : ℕ) : ℝ)) z

omit [Fintype O] [DecidableEq O] in
theorem barGame_payoff (price : O → ℝ) (i : Fin 2) (θ : (j : Fin 2) → exTypes j)
    (z : List (O ⊕ Bool)) : (barGame price).payoff i θ z = barPay price i (3 * ((θ 0 : ℕ) : ℝ)) z :=
  rfl

/-- Player 2's acceptance rule: accept exactly the prices at most `2`. -/
noncomputable def accOf (p : ℝ) : ℝ := if p ≤ 2 then 1 else 0

/-- The probability that player 2 accepts the last offer of `h`. -/
noncomputable def barAcc (price : O → ℝ) : List (O ⊕ Bool) → ℝ
  | [Sum.inl o] => accOf (price o)
  | [_, _, Sum.inl o] => accOf (price o)
  | _ => 0

/-- The offer of type `t`: `o2` (price `2`) for value `0`, `o5` (price `5`) for value `3`. -/
def barOffer (o2 o5 : O) (t : ℕ) : O := if t = 0 then o2 else o5

/-- Player 1's (trembling) offers: type `t` offers `barOffer t` except with probability
`e_t`, spread uniformly over all offers (`e₀ = e0`, `e₃ = e1`). -/
noncomputable def barSellerP (o2 o5 : O) (e0 e1 : ℝ) (t : ℕ) : O ⊕ Bool → ℝ
  | Sum.inl o => (1 - (if t = 0 then e0 else e1)) * (if o = barOffer o2 o5 t then 1 else 0) +
      (if t = 0 then e0 else e1) / Fintype.card O
  | Sum.inr _ => 0

/-- Player 2's (trembling) answers: accept with probability `(1 - ε) · acc + ε / 2`. -/
noncomputable def barBuyerP (price : O → ℝ) (ε : ℝ) (h : List (O ⊕ Bool)) : O ⊕ Bool → ℝ
  | Sum.inl _ => 0
  | Sum.inr true => (1 - ε) * barAcc price h + ε / 2
  | Sum.inr false => (1 - ε) * (1 - barAcc price h) + ε / 2

/-- The profiles of Exercise 237.1: `barProf price o2 o5 0 0 0` is the equilibrium, the other
parameters give trembles. -/
noncomputable def barProf (price : O → ℝ) (o2 o5 : O) (e0 e1 ε : ℝ) :
    (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ :=
  fun j t h => if j = 0 then barSellerP o2 o5 e0 e1 t else barBuyerP price ε h

/-- `isFive o5 a`: `a` is not an offer other than `o5`. -/
def isFive (o5 : O) : O ⊕ Bool → Bool
  | Sum.inl o => decide (o = o5)
  | Sum.inr _ => true

/-- Player 2's belief that player 1's value is `3` (type `1`): `1/2` at the start, then `1` if
every offer so far was `o5` and `0` otherwise (as a function of the type `t ∈ {0, 1}`). -/
noncomputable def barBel (o5 : O) (h : List (O ⊕ Bool)) (t : ℕ) : ℝ :=
  if h = [] then 1 / 2 else if h.all (isFive o5) then (t : ℝ) else 1 - (t : ℝ)

/-- The beliefs of the equilibrium. -/
noncomputable def barμ (o5 : O) : (j : Fin 2) → List (O ⊕ Bool) → exTypes j → ℝ :=
  fun j h t => if j = 0 then barBel o5 h t else 1

variable (price : O → ℝ) (o2 o5 : O)

theorem prof_zero (e0 e1 ε : ℝ) (t : exTypes 0) (h : List (O ⊕ Bool)) :
    barProf price o2 o5 e0 e1 ε 0 t h = barSellerP o2 o5 e0 e1 t := rfl

theorem prof_one (e0 e1 ε : ℝ) (w : exTypes 1) (h : List (O ⊕ Bool)) :
    barProf price o2 o5 e0 e1 ε 1 w h = barBuyerP price ε h := rfl

omit [Fintype O] in
theorem barμ_one (h : List (O ⊕ Bool)) (w : exTypes 1) : barμ o5 1 h w = 1 := rfl

omit [Fintype O] in
theorem barμ_zero (h : List (O ⊕ Bool)) (t : exTypes 0) : barμ o5 0 h t = barBel o5 h t := rfl

omit [Fintype O] [DecidableEq O] in
theorem barAcc_one (o : O) : barAcc price [Sum.inl o] = accOf (price o) := rfl

omit [Fintype O] [DecidableEq O] in
theorem barAcc_three (o o' : O) :
    barAcc price [Sum.inl o, Sum.inr false, Sum.inl o'] = accOf (price o') := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_true (ε : ℝ) (h : List (O ⊕ Bool)) :
    barBuyerP price ε h (Sum.inr true) = (1 - ε) * barAcc price h + ε / 2 := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_false (ε : ℝ) (h : List (O ⊕ Bool)) :
    barBuyerP price ε h (Sum.inr false) = (1 - ε) * (1 - barAcc price h) + ε / 2 := rfl

omit [Fintype O] [DecidableEq O] in
theorem buyer_inl (ε : ℝ) (h : List (O ⊕ Bool)) (o : O) :
    barBuyerP price ε h (Sum.inl o) = 0 := rfl

theorem seller_inr (e0 e1 : ℝ) (t : ℕ) (b : Bool) : barSellerP o2 o5 e0 e1 t (Sum.inr b) = 0 :=
  rfl

theorem seller_inl (e0 e1 : ℝ) (t : ℕ) (o : O) :
    barSellerP o2 o5 e0 e1 t (Sum.inl o) =
      (1 - (if t = 0 then e0 else e1)) * (if o = barOffer o2 o5 t then 1 else 0) +
        (if t = 0 then e0 else e1) / Fintype.card O := rfl

/-- The equilibrium offers. -/
theorem seller_inl_zero (t : ℕ) (o : O) :
    barSellerP o2 o5 0 0 t (Sum.inl o) = if o = barOffer o2 o5 t then 1 else 0 := by
  rw [seller_inl]
  split_ifs <;> simp

omit [Fintype O] [DecidableEq O] in
theorem bpay0_one (v : ℝ) (o : O) : barPay price 0 v [Sum.inl o, Sum.inr true] = price o := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay0_two (v : ℝ) (o o' : O) :
    barPay price 0 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] = price o' := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay0_none (v : ℝ) (o o' : O) :
    barPay price 0 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] = v := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_one (v : ℝ) (o : O) :
    barPay price 1 v [Sum.inl o, Sum.inr true] = v + 2 - price o := rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_two (v : ℝ) (o o' : O) :
    barPay price 1 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr true] = v + 2 - price o' :=
  rfl

omit [Fintype O] [DecidableEq O] in
theorem bpay1_none (v : ℝ) (o o' : O) :
    barPay price 1 v [Sum.inl o, Sum.inr false, Sum.inl o', Sum.inr false] = 0 := rfl

/-! ### Expected payoffs against the equilibrium -/

/-- Player 1's payoff at the start against player 2's acceptance rule. -/
theorem tpB_nil (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (t : exTypes 0) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0 s t [] =
      ∑ o, s [] (Sum.inl o) * (accOf (price o) * price o + (1 - accOf (price o)) *
        ∑ o', s [Sum.inl o, Sum.inr false] (Sum.inl o') * (accOf (price o') * price o' +
          (1 - accOf (price o')) * (3 * ((t : ℕ) : ℝ)))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, expB0 o2]
  simp only [expB1, expB2, expB3, dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, prof_one,
    buyer_true, buyer_false, barAcc_one, barAcc_three, barGame_payoff, bpay0_one, bpay0_two,
    bpay0_none, barμ_one, one_mul, sub_zero, zero_div, add_zero]

/-- Player 1's payoff in the second period against player 2's acceptance rule. -/
theorem tpB_two (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (t : exTypes 0) (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0 s t
        [Sum.inl o, Sum.inr false] =
      ∑ o', s [Sum.inl o, Sum.inr false] (Sum.inl o') * (accOf (price o') * price o' +
          (1 - accOf (price o')) * (3 * ((t : ℕ) : ℝ))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, expB2]
  simp only [expB3, dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, prof_one,
    buyer_true, buyer_false, barAcc_three, barGame_payoff, bpay0_two, bpay0_none, barμ_one,
    one_mul, sub_zero, zero_div, add_zero]

/-- Against the equilibrium offers, player 2's second-period answer never matters: type `t`'s
equilibrium price is `3t + 2`. -/
theorem barCont (h2 : price o2 = 2) (h5 : price o5 = 5) (a : exTypes 0) (f : O → ℝ) :
    ∑ o', barSellerP o2 o5 0 0 a (Sum.inl o') * (f o' * (3 * ((a : ℕ) : ℝ) + 2 - price o')) =
      0 := by
  simp only [seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases a with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5]

/-- Player 2's payoff after the first offer `o`. -/
theorem tpB_one (h2 : price o2 = 2) (h5 : price o5 = 5) (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 1 s wu
        [Sum.inl o] =
      ∑ a : exTypes 0, barBel o5 [Sum.inl o] a *
        (s [Sum.inl o] (Sum.inr true) * (3 * ((a : ℕ) : ℝ) + 2 - price o)) := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expB1, expB2]
  simp only [expB3, dev_one_one, dev_one_zero, prof2_zero, prof_zero, barGame_payoff,
    bpay1_one, bpay1_two, bpay1_none, barμ_zero, mul_zero, add_zero]
  rw [barCont price o2 o5 h2 h5 a fun o' => s [Sum.inl o, Sum.inr false, Sum.inl o']
    (Sum.inr true), mul_zero, add_zero]

/-- Player 2's payoff after the second offer `o'`. -/
theorem tpB_three (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ) (o o' : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 1 s wu
        [Sum.inl o, Sum.inr false, Sum.inl o'] =
      ∑ a : exTypes 0, barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] a *
        (s [Sum.inl o, Sum.inr false, Sum.inl o'] (Sum.inr true) *
          (3 * ((a : ℕ) : ℝ) + 2 - price o')) := by
  rw [typePayoff_fin_two_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expB3]
  simp only [dev_one_one, prof2_zero, barGame_payoff, bpay1_two, bpay1_none, barμ_zero,
    mul_zero, add_zero]

/-! ### The perfect Bayesian equilibrium -/

/-- A convex combination of numbers at most `M` is at most `M`. -/
theorem sum_mul_le_of_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (M : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hf : ∀ i, f i ≤ M) : ∑ i, w i * f i ≤ M :=
  calc ∑ i, w i * f i ≤ ∑ i, w i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

/-- Against the acceptance rule, an offer gives at most `M ≥ 2` if rejection gives at most
`M`. -/
theorem accOf_le (p y M : ℝ) (hM : 2 ≤ M) (hy : y ≤ M) : accOf p * p + (1 - accOf p) * y ≤ M := by
  unfold accOf
  split_ifs with hp <;> linarith

/-- The acceptance rule is optimal for player 2 when he is sure of the value `0`. -/
theorem accOf_opt (p x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x * (2 - p) ≤ accOf p * (2 - p) := by
  unfold accOf
  split_ifs with hp
  · nlinarith
  · nlinarith

omit [DecidableEq O] in
/-- Player 1's offers in a behavioral strategy: probabilities summing to `1` over the offers
(she cannot answer). -/
theorem seller_weights {s : List (O ⊕ Bool) → O ⊕ Bool → ℝ}
    (hs : IsBehavStrategy (barForm O).toSimultaneous 0 s) {h : List (O ⊕ Bool)}
    (hn : (barForm O).IsNonterminal h) (hp : (barForm O).player h = 0)
    (hinr : ∀ b, h ++ [Sum.inr b] ∉ (barForm O).H) :
    (∀ o, 0 ≤ s h (Sum.inl o)) ∧ ∑ o, s h (Sum.inl o) = 1 := by
  obtain ⟨h0, hz, h1⟩ := hs h hn hp.symm
  rw [Fintype.sum_sum_type] at h1
  have hb : ∑ b : Bool, s h (Sum.inr b) = 0 := Finset.sum_eq_zero fun b _ =>
    hz _ fun hb => hinr b ((mem_actionSetOf_toSimultaneous _).mp hb)
  exact ⟨fun o => h0 _, by linarith⟩

omit [DecidableEq O] in
/-- Player 2's answers in a behavioral strategy. -/
theorem buyer_weights {s : List (O ⊕ Bool) → O ⊕ Bool → ℝ}
    (hs : IsBehavStrategy (barForm O).toSimultaneous 1 s) {h : List (O ⊕ Bool)}
    (hn : (barForm O).IsNonterminal h) (hp : (barForm O).player h = 1)
    (hinl : ∀ o, h ++ [Sum.inl o] ∉ (barForm O).H) :
    0 ≤ s h (Sum.inr true) ∧ s h (Sum.inr true) ≤ 1 := by
  obtain ⟨h0, hz, h1⟩ := hs h hn hp.symm
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h1
  have ha : ∑ o, s h (Sum.inl o) = 0 := Finset.sum_eq_zero fun o _ =>
    hz _ fun hb => hinl o ((mem_actionSetOf_toSimultaneous _).mp hb)
  exact ⟨h0 _, by linarith [h0 (Sum.inr false)]⟩

theorem accOf_nonneg (p : ℝ) : 0 ≤ accOf p := by
  unfold accOf
  split_ifs <;> norm_num

theorem accOf_le_one (p : ℝ) : accOf p ≤ 1 := by
  unfold accOf
  split_ifs <;> norm_num

omit [Fintype O] [DecidableEq O] in
theorem barAcc_mem (h : List (O ⊕ Bool)) : 0 ≤ barAcc price h ∧ barAcc price h ≤ 1 := by
  unfold barAcc
  split
  · exact ⟨accOf_nonneg _, accOf_le_one _⟩
  · exact ⟨accOf_nonneg _, accOf_le_one _⟩
  · norm_num

omit [Fintype O] [DecidableEq O] in
theorem bar_ne (h2 : price o2 = 2) (h5 : price o5 = 5) : o2 ≠ o5 := by
  intro e
  rw [e, h5] at h2
  norm_num at h2

omit [Fintype O] in
theorem barBel_nonneg (h : List (O ⊕ Bool)) (t : exTypes 0) : 0 ≤ barBel o5 h t := by
  rcases ex0_cases t with rfl | rfl <;> unfold barBel <;> split_ifs <;> norm_num [tl_val, tr_val]

omit [Fintype O] in
theorem barBel_sum (h : List (O ⊕ Bool)) : barBel o5 h tl + barBel o5 h tr = 1 := by
  unfold barBel
  split_ifs <;> norm_num [tl_val, tr_val]

/-- The equilibrium value of type `t` at the start: `2` for value `0`, `3` for value `3`. -/
theorem tpB_nil_eq (h2 : price o2 = 2) (h5 : price o5 = 5) (t : exTypes 0) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0
        (barProf price o2 o5 0 0 0 0 t) t [] = if (t : ℕ) = 0 then 2 else 3 := by
  rw [tpB_nil]
  simp only [prof_zero, seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases t with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5, accOf]

/-- The equilibrium value of type `t` in the second period. -/
theorem tpB_two_eq (h2 : price o2 = 2) (h5 : price o5 = 5) (t : exTypes 0) (o : O) :
    typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) 0
        (barProf price o2 o5 0 0 0 0 t) t [Sum.inl o, Sum.inr false] =
      if (t : ℕ) = 0 then 2 else 3 := by
  rw [tpB_two]
  simp only [prof_zero, seller_inl_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases ex0_cases t with rfl | rfl <;> norm_num [barOffer, tl_val, tr_val, h2, h5, accOf]

omit [DecidableEq O] in
/-- The bound for player 1: against the acceptance rule, type `t` gets at most `2` (value `0`)
or `3` (value `3`) from every strategy. -/
theorem seller_bound (t : exTypes 0) (w : O → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) :
    ∑ o, w o * (accOf (price o) * price o + (1 - accOf (price o)) * (3 * ((t : ℕ) : ℝ))) ≤
      if (t : ℕ) = 0 then 2 else 3 := by
  refine sum_mul_le_of_le w _ _ hw hw1 fun o => accOf_le _ _ _ ?_ ?_
  · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]
  · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]

/-- Sequential rationality of the equilibrium. -/
theorem bar_sr (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ h, (barForm O).toSimultaneous.form.IsNonterminal h →
      ∀ i ∈ (barForm O).toSimultaneous.players h, ∀ (t : exTypes i)
        (s : List (O ⊕ Bool) → O ⊕ Bool → ℝ), IsBehavStrategy (barForm O).toSimultaneous i s →
          typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) i s t h ≤
            typePayoff (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) i
              (barProf price o2 o5 0 0 0 i t) t h := by
  have : Nonempty O := ⟨o2⟩
  have h25 := bar_ne price o2 o5 h2 h5
  intro h hn i hi t s hs
  rw [mem_players_toSimultaneous] at hi
  rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    rw [tpB_nil_eq price o2 o5 h2 h5, tpB_nil]
    obtain ⟨hw, hw1⟩ := seller_weights hs (bnt0 o2) rfl fun b => bnot0 b
    refine sum_mul_le_of_le _ _ _ hw hw1 fun o => accOf_le _ _ _ ?_ ?_
    · rcases ex0_cases t with rfl | rfl <;> norm_num [tl_val, tr_val]
    · obtain ⟨hw', hw1'⟩ := seller_weights hs (bnt2 o o2) rfl fun b => bnot2 o b
      exact seller_bound price t _ hw' hw1'
  · have hi1 : i = 1 := hi
    subst hi1
    rw [ex1_eq t, tpB_one price o2 o5 h2 h5, tpB_one price o2 o5 h2 h5, sum_ex0, sum_ex0]
    obtain ⟨hs0, hs1⟩ := buyer_weights hs (bnt1 o) rfl fun o' => bnot1 o o'
    simp only [prof_one, buyer_true, barAcc_one, sub_zero, one_mul, zero_div, add_zero]
    by_cases ho : o = o5
    · subst o
      norm_num [barBel, isFive, tl_val, tr_val, h5]
    · have e1 : barBel o5 [Sum.inl o] tl = 1 := by simp [barBel, isFive, ho, tl_val]
      have e2 : barBel o5 [Sum.inl o] tr = 0 := by simp [barBel, isFive, ho, tr_val]
      rw [e1, e2]
      simp only [tl_val, Nat.cast_zero, mul_zero, zero_add, one_mul, zero_mul, add_zero]
      exact accOf_opt _ _ hs0 hs1
  · have hi0 : i = 0 := hi
    subst hi0
    rw [tpB_two_eq price o2 o5 h2 h5, tpB_two]
    obtain ⟨hw, hw1⟩ := seller_weights hs (bnt2 o o2) rfl fun b => bnot2 o b
    exact seller_bound price t _ hw hw1
  · have hi1 : i = 1 := hi
    subst hi1
    rw [ex1_eq t, tpB_three, tpB_three, sum_ex0, sum_ex0]
    obtain ⟨hs0, hs1⟩ := buyer_weights hs (bnt3 o o') rfl fun o'' => bnot3 o o' o''
    simp only [prof_one, buyer_true, barAcc_three, sub_zero, one_mul, zero_div, add_zero]
    by_cases ho : o = o5 ∧ o' = o5
    · obtain ⟨ho1, ho2⟩ := ho
      subst o o'
      norm_num [barBel, isFive, tl_val, tr_val, h5]
    · have e1 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] tl = 1 := by
        simp only [barBel, tl_val]
        simp_all [isFive]
      have e2 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] tr = 0 := by
        simp only [barBel, tr_val]
        simp_all [isFive]
      rw [e1, e2]
      simp only [tl_val, Nat.cast_zero, mul_zero, zero_add, one_mul, zero_mul, add_zero]
      exact accOf_opt _ _ hs0 hs1

/-- The profiles `barProf` are behavioral strategies (for tremble sizes in `[0, 1]`). -/
theorem barProf_behav (e0 e1 ε : ℝ) (he0 : 0 ≤ e0 ∧ e0 ≤ 1) (he1 : 0 ≤ e1 ∧ e1 ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) :
    ∀ i t, IsBehavStrategy (barForm O).toSimultaneous i (barProf price o2 o5 e0 e1 ε i t) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  intro i t h hn hi
  rw [mem_players_toSimultaneous] at hi
  have hseller : ∀ t : exTypes 0, (∀ b, 0 ≤ barSellerP o2 o5 e0 e1 t b) ∧
      ∑ b, barSellerP o2 o5 e0 e1 t b = 1 := by
    intro t
    have he : 0 ≤ (if (t : ℕ) = 0 then e0 else e1) ∧ (if (t : ℕ) = 0 then e0 else e1) ≤ 1 := by
      rcases ex0_cases t with rfl | rfl
      · simpa [tl_val] using he0
      · simpa [tr_val] using he1
    refine ⟨fun b => ?_, ?_⟩
    · rcases b with o | b
      · rw [seller_inl]
        refine add_nonneg (mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl))
          (div_nonneg he.1 hk.le)
      · rw [seller_inr]
    · rw [Fintype.sum_sum_type]
      simp only [seller_inl, seller_inr, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have : (Fintype.card O : ℝ) * ((if (t : ℕ) = 0 then e0 else e1) / Fintype.card O) =
          if (t : ℕ) = 0 then e0 else e1 := by
        field_simp
      rw [this]
      ring
  have hbuyer : ∀ h, (∀ b, 0 ≤ barBuyerP price ε h b) ∧ ∑ b, barBuyerP price ε h b = 1 := by
    intro h
    obtain ⟨ha0, ha1⟩ := barAcc_mem price h
    refine ⟨fun b => ?_, ?_⟩
    · rcases b with o | b
      · rw [buyer_inl]
      · cases b
        · rw [buyer_false]
          exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        · rw [buyer_true]
          exact add_nonneg (mul_nonneg (by linarith) ha0) (by linarith)
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [buyer_inl, buyer_true, buyer_false, Finset.sum_const_zero, zero_add]
      ring
  rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨h0, h1⟩ := hseller t
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O) (h := []) (i := 0)).mpr
        (Or.inr (Or.inl ⟨o', rfl⟩))) hb
    · exact seller_inr o2 o5 e0 e1 t b
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨h0, h1⟩ := hbuyer [Sum.inl o]
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact buyer_inl price ε [Sum.inl o] o'
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O) (h := [Sum.inl o]) (i := 1)).mpr
        (Or.inr (Or.inr (Or.inl ⟨o, b, rfl⟩)))) hb
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨h0, h1⟩ := hseller t
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o' | b
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O)
        (h := [Sum.inl o, Sum.inr false]) (i := 0)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩))))) hb
    · exact seller_inr o2 o5 e0 e1 t b
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨h0, h1⟩ := hbuyer [Sum.inl o, Sum.inr false, Sum.inl o']
    refine ⟨fun b => h0 b, fun b hb => ?_, h1⟩
    rcases b with o'' | b
    · exact buyer_inl price ε [Sum.inl o, Sum.inr false, Sum.inl o'] o''
    · exact absurd ((mem_actionSetOf_toSimultaneous (barForm O)
        (h := [Sum.inl o, Sum.inr false, Sum.inl o']) (i := 1)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, o', b, rfl⟩))))) hb

omit [Fintype O] in
/-- The beliefs of the equilibrium are probabilities. -/
theorem bar_beliefs : ∀ i h, (barForm O).toSimultaneous.form.IsNonterminal h →
    (∀ t, 0 ≤ barμ o5 i h t) ∧ ∑ t, barμ o5 i h t = 1 := by
  intro i h _
  rcases fin_two_cases i with rfl | rfl
  · exact ⟨fun t => barBel_nonneg o5 h t, by rw [sum_ex0]; exact barBel_sum o5 h⟩
  · exact ⟨fun t => by rw [barμ_one]; norm_num, by rw [sum_ex1, barμ_one]⟩

omit [Fintype O] in
/-- Action-determined beliefs: player 2's answers do not change the beliefs about player 1. -/
theorem bar_adb : ∀ (h : List (O ⊕ Bool)) (a : O ⊕ Bool),
    h ++ [a] ∈ (barForm O).toSimultaneous.form.H →
    (∀ i, i ∉ (barForm O).toSimultaneous.players h → barμ o5 i (h ++ [a]) = barμ o5 i h) ∧
    ∀ i ∈ (barForm O).toSimultaneous.players h, ∀ a',
      h ++ [a'] ∈ (barForm O).toSimultaneous.form.H →
      (barForm O).toSimultaneous.comp i a = (barForm O).toSimultaneous.comp i a' →
        barμ o5 i (h ++ [a]) = barμ o5 i (h ++ [a']) := by
  intro h a ha
  refine ⟨fun i hi => ?_, fun i _ a' _ e => ?_⟩
  · rw [mem_players_toSimultaneous] at hi
    rcases bar_append ha with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
        ⟨o, o', b, rfl, rfl⟩ <;> rcases fin_two_cases i with rfl | rfl
    all_goals first
      | exact absurd rfl hi
      | (funext t; simp [barμ, barBel, isFive])
  · have e' : a = a' := e
    rw [e']

/-- Bayesian updating. -/
theorem bar_bu (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ (h : List (O ⊕ Bool)) (a : O ⊕ Bool), h ++ [a] ∈ (barForm O).toSimultaneous.form.H →
      ∀ i ∈ (barForm O).toSimultaneous.players h,
        (∃ t, 0 < barμ o5 i h t ∧
          0 < barProf price o2 o5 0 0 0 i t h ((barForm O).toSimultaneous.comp i a)) → ∀ t',
          barμ o5 i (h ++ [a]) t' =
            barProf price o2 o5 0 0 0 i t' h ((barForm O).toSimultaneous.comp i a) *
                barμ o5 i h t' /
              ∑ t, barProf price o2 o5 0 0 0 i t h ((barForm O).toSimultaneous.comp i a) *
                barμ o5 i h t := by
  have h25 := bar_ne price o2 o5 h2 h5
  intro h a ha i hi hex t'
  rw [mem_players_toSimultaneous] at hi
  simp only at hex ⊢
  rcases bar_append ha with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
      ⟨o, o', b, rfl, rfl⟩
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex0]
    simp only [prof_zero, seller_inl_zero, barμ_zero] at ht0 ⊢
    have ho : o = o2 ∨ o = o5 := by
      rcases ex0_cases t0 with rfl | rfl <;> simp only [barOffer, tl_val, tr_val] at ht0 <;>
        split_ifs at ht0 with hc <;> simp_all
    rcases ho with rfl | rfl <;> rcases ex0_cases t' with rfl | rfl <;>
      simp [barBel, isFive, barOffer, tl_val, tr_val, h25, h25.symm]
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex1, ex1_eq t', barμ_one, barμ_one, mul_one]
    rw [ex1_eq t0] at ht0
    exact (div_self ht0.ne').symm
  · have hi0 : i = 0 := hi
    subst hi0
    obtain ⟨t0, ht0μ, ht0⟩ := hex
    rw [sum_ex0]
    simp only [prof_zero, seller_inl_zero, barμ_zero] at ht0μ ht0 ⊢
    by_cases ho : o = o5
    · subst o
      have ht0r : t0 = tr := by
        rcases ex0_cases t0 with rfl | rfl
        · simp [barBel, isFive, tl_val] at ht0μ
        · rfl
      subst ht0r
      have ho' : o' = o5 := by
        by_contra hc
        simp [barOffer, tr_val, hc] at ht0
      subst o'
      rcases ex0_cases t' with rfl | rfl <;>
        simp [barBel, isFive, barOffer, tl_val, tr_val, h25.symm]
    · have ht0l : t0 = tl := by
        rcases ex0_cases t0 with rfl | rfl
        · rfl
        · simp [barBel, isFive, tr_val, ho] at ht0μ
      subst ht0l
      have ho' : o' = o2 := by
        by_contra hc
        simp [barOffer, tl_val, hc] at ht0
      subst o'
      rcases ex0_cases t' with rfl | rfl <;>
        simp [barBel, isFive, barOffer, tl_val, tr_val, h25, ho]
  · have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨t0, -, ht0⟩ := hex
    rw [sum_ex1, ex1_eq t', barμ_one, barμ_one, mul_one]
    rw [ex1_eq t0] at ht0
    exact (div_self ht0.ne').symm

/-- **Exercise 237.1** (O&R, p. 237): the profile and beliefs form a perfect Bayesian
equilibrium (Definition 232.1). -/
theorem bar_isPBE (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsPBE (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) :=
  { behav := barProf_behav price o2 o5 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    beliefs := bar_beliefs o5
    seqRational := bar_sr price o2 o5 h2 h5
    correctInitial := fun i => by
      funext t
      rcases fin_two_cases i with rfl | rfl
      · simp [barμ, barBel, barGame, exPrior]
      · simp [barμ, barGame, exPrior]
    actionDetermined := bar_adb o5
    bayes := bar_bu price o2 o5 h2 h5 }

/-! ### Consistency -/

/-- The tremble sizes `εₙ = 1 / (2(n + 1))`. -/
noncomputable def barEps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

theorem barEps_pos (n : ℕ) : 0 < barEps n := by
  unfold barEps
  positivity

theorem barEps_le (n : ℕ) : barEps n ≤ 1 / 2 := by
  unfold barEps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

theorem barEps_tendsto : Tendsto barEps atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this
  exact this

/-- A ratio `a / (a + b)` tends to `1` and `b / (a + b)` to `0` when `b ≤ cₙ a` with `cₙ → 0`. -/
theorem tendsto_ratio {a b c : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 ≤ b n)
    (hbc : ∀ n, b n ≤ c n * a n) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => a n / (a n + b n)) atTop (𝓝 1) ∧
      Tendsto (fun n => b n / (a n + b n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => b n / (a n + b n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => div_nonneg (hb n) (add_pos_of_pos_of_nonneg (ha n) (hb n)).le) fun n => ?_
    calc b n / (a n + b n) ≤ b n / a n :=
          div_le_div_of_nonneg_left (hb n) (ha n) (le_add_of_nonneg_right (hb n))
      _ ≤ c n := (div_le_iff₀ (ha n)).mpr (hbc n)
  refine ⟨?_, h0⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr fun n => ?_
  have hpos : 0 < a n + b n := add_pos_of_pos_of_nonneg (ha n) (hb n)
  field_simp
  ring

/-- The trembles. -/
noncomputable def barTr (n : ℕ) : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ :=
  barProf price o2 o5 (barEps n) (barEps n ^ 3) (barEps n)

omit [Fintype O] [DecidableEq O] in
/-- The posterior about player 1 in the bargaining game: `L(t) / (L(0) + L(3))`. -/
theorem post_bar (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    {h : List (O ⊕ Bool)} (hh : h ∈ (barForm O).H) (t : exTypes 0) :
    typePosterior (barGame price) σ' 0 h t =
      typeLikelihood (barForm O).toSimultaneous σ' 0 t h /
        (typeLikelihood (barForm O).toSimultaneous σ' 0 tl h +
          typeLikelihood (barForm O).toSimultaneous σ' 0 tr h) := by
  rw [typePosterior_of_mem _ _ hh, sum_ex0]
  simp only [typeWeight]
  have hp : ∀ t, (barGame price).prior 0 t = 1 / 2 := fun t => by simp [barGame, exPrior]
  rw [hp, hp, hp, ← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

omit [Fintype O] [DecidableEq O] in
theorem like_bar1 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o] = σ' 0 t [] (Sum.inl o) := by
  simp [typeLikelihood, likeFrom, bp0]

omit [Fintype O] [DecidableEq O] in
theorem like_bar2 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o, Sum.inr false] =
      σ' 0 t [] (Sum.inl o) := by
  simp [typeLikelihood, likeFrom, bp0, bp1]

omit [Fintype O] [DecidableEq O] in
theorem like_bar3 (σ' : (j : Fin 2) → exTypes j → List (O ⊕ Bool) → O ⊕ Bool → ℝ)
    (t : exTypes 0) (o o' : O) :
    typeLikelihood (barForm O).toSimultaneous σ' 0 t [Sum.inl o, Sum.inr false, Sum.inl o'] =
      σ' 0 t [] (Sum.inl o) * σ' 0 t [Sum.inl o, Sum.inr false] (Sum.inl o') := by
  simp [typeLikelihood, likeFrom, bp0, bp1, bp2]

theorem seller_pos (e0 e1 : ℝ) (he0 : 0 < e0 ∧ e0 ≤ 1) (he1 : 0 < e1 ∧ e1 ≤ 1) (t : ℕ) (o : O) :
    0 < barSellerP o2 o5 e0 e1 t (Sum.inl o) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < (if t = 0 then e0 else e1) ∧ (if t = 0 then e0 else e1) ≤ 1 := by
    split_ifs
    exacts [he0, he1]
  rw [seller_inl]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl))
    (div_pos he.1 hk)

omit [Fintype O] [DecidableEq O] in
theorem buyer_pos (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (h : List (O ⊕ Bool)) (b : Bool) :
    0 < barBuyerP price ε h (Sum.inr b) := by
  obtain ⟨ha0, ha1⟩ := barAcc_mem price h
  cases b
  · rw [buyer_false]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [buyer_true]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha0) (by linarith)

theorem barEps_cube (n : ℕ) : 0 < barEps n ^ 3 ∧ barEps n ^ 3 ≤ 1 := by
  have h0 := barEps_pos n
  have h1 := barEps_le n
  refine ⟨pow_pos h0 3, ?_⟩
  calc barEps n ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0.le (by linarith) 3
    _ = 1 := one_pow 3

/-- The trembles give every available action positive probability. -/
theorem bar_pos (n : ℕ) : ∀ (j : Fin 2) (t : exTypes j) (h : List (O ⊕ Bool)) (x : O ⊕ Bool),
    (barForm O).IsNonterminal h → (barForm O).player h = j → h ++ [x] ∈ (barForm O).H →
      0 < barTr price o2 o5 n j t h x := by
  intro j t h x _ hp hx
  have hε : 0 < barEps n ∧ barEps n ≤ 1 := ⟨barEps_pos n, by linarith [barEps_le n]⟩
  rcases bar_append hx with ⟨rfl, o, rfl⟩ | ⟨o, b, rfl, rfl⟩ | ⟨o, o', rfl, rfl⟩ |
      ⟨o, o', b, rfl, rfl⟩
  · have hj : j = 0 := hp.symm
    subst hj
    exact seller_pos o2 o5 _ _ hε (barEps_cube n) t o
  · have hj : j = 1 := hp.symm
    subst hj
    exact buyer_pos price _ hε _ b
  · have hj : j = 0 := hp.symm
    subst hj
    exact seller_pos o2 o5 _ _ hε (barEps_cube n) t o'
  · have hj : j = 1 := hp.symm
    subst hj
    exact buyer_pos price _ hε _ b

/-- The trembles converge to the equilibrium. -/
theorem bar_conv : ∀ (j : Fin 2) (t : exTypes j) (h : List (O ⊕ Bool)) (x : O ⊕ Bool),
    Tendsto (fun n => barTr price o2 o5 n j t h x) atTop
      (𝓝 (barProf price o2 o5 0 0 0 j t h x)) := by
  intro j t h x
  rcases fin_two_cases j with rfl | rfl
  · simp only [barTr, prof_zero]
    rcases x with o | b
    · simp only [seller_inl]
      have he : Tendsto (fun n => if (t : ℕ) = 0 then barEps n else barEps n ^ 3) atTop
          (𝓝 (if (t : ℕ) = 0 then 0 else 0)) := by
        rcases ex0_cases t with rfl | rfl
        · simpa [tl_val] using barEps_tendsto
        · simpa [tr_val] using barEps_tendsto.pow 3
      exact ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.div_const _)
    · simp only [seller_inr]
      exact tendsto_const_nhds
  · simp only [barTr, prof_one]
    rcases x with o | b
    · simp only [buyer_inl]
      exact tendsto_const_nhds
    · cases b
      · simp only [buyer_false]
        exact ((tendsto_const_nhds.sub barEps_tendsto).mul tendsto_const_nhds).add
          (barEps_tendsto.div_const 2)
      · simp only [buyer_true]
        exact ((tendsto_const_nhds.sub barEps_tendsto).mul tendsto_const_nhds).add
          (barEps_tendsto.div_const 2)

theorem barS0 (n : ℕ) (o : O) :
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) =
      (1 - barEps n) * (if o = o2 then 1 else 0) + barEps n / Fintype.card O := by
  simp [seller_inl, barOffer]

theorem barS1 (n : ℕ) (o : O) :
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) =
      (1 - barEps n ^ 3) * (if o = o5 then 1 else 0) + barEps n ^ 3 / Fintype.card O := by
  simp [seller_inl, barOffer]

/-- The bounds on the trembling offers used for the limits of the posteriors. -/
theorem barS_bounds (h2 : price o2 = 2) (h5 : price o5 = 5) (n : ℕ) :
    (∀ o, barEps n / Fintype.card O ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) ∧
    (∀ o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o)) ∧
    (∀ o, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) ≤ 1) ∧
    (∀ o, o ≠ o5 → barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) =
      barEps n ^ 3 / Fintype.card O) ∧
    1 / 2 ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) ∧
    barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5) = barEps n / Fintype.card O := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have h0 := barEps_pos n
  have h1 := barEps_le n
  have hc : barEps n ^ 3 ≤ 1 / 8 := by
    calc barEps n ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ h0.le h1 3
      _ = 1 / 8 := by norm_num
  have hc0 : 0 < barEps n ^ 3 := pow_pos h0 3
  have hdiv : barEps n ^ 3 / Fintype.card O ≤ barEps n ^ 3 := div_le_self hc0.le hk
  have h25 := bar_ne price o2 o5 h2 h5
  refine ⟨fun o => ?_, fun o => seller_pos o2 o5 _ _ ⟨h0, by linarith⟩ (barEps_cube n) 1 o,
    fun o => ?_, fun o ho => ?_, ?_, ?_⟩
  · rw [barS0]
    have : 0 ≤ (1 - barEps n) * (if o = o2 then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) (ite_nonneg zero_le_one le_rfl)
    linarith
  · rw [barS1]
    split_ifs <;> nlinarith
  · rw [barS1]
    simp [ho]
  · rw [barS1]
    simp only [↓reduceIte, mul_one]
    have : 0 ≤ barEps n ^ 3 / Fintype.card O := div_nonneg hc0.le (Nat.cast_nonneg _)
    linarith
  · rw [barS0]
    simp [h25.symm]

theorem tendsto_pow_barEps (m : ℕ) (c : ℝ) (hm : 0 < m) :
    Tendsto (fun n => c * barEps n ^ m) atTop (𝓝 0) := by
  have := (barEps_tendsto.pow m).const_mul c
  rwa [zero_pow hm.ne', mul_zero] at this

/-- The limits of the posteriors after one offer. -/
theorem lim_one (h2 : price o2 = 2) (h5 : price o5 = 5) (o : O) :
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o))) atTop
      (𝓝 (barBel o5 [Sum.inl o] 0)) ∧
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o))) atTop
      (𝓝 (barBel o5 [Sum.inl o] 1)) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have hB := barS_bounds price o2 o5 h2 h5
  have hL0 : ∀ n o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
    fun n o => lt_of_lt_of_le (div_pos (barEps_pos n) (by linarith)) ((hB n).1 o)
  by_cases ho : o = o5
  · subst ho
    have e0 : barBel o [Sum.inl o] 0 = 0 := by simp [barBel, isFive]
    have e1 : barBel o [Sum.inl o] 1 = 1 := by simp [barBel, isFive]
    rw [e0, e1]
    obtain ⟨t1, t0⟩ := tendsto_ratio (a := fun n => barSellerP o2 o (barEps n) (barEps n ^ 3) 1
      (Sum.inl o)) (b := fun n => barSellerP o2 o (barEps n) (barEps n ^ 3) 0 (Sum.inl o))
      (c := fun n => 2 * barEps n ^ 1) (fun n => (hB n).2.1 o) (fun n => (hL0 n o).le)
      (fun n => by
        rw [(hB n).2.2.2.2.2, pow_one]
        have h1 := (hB n).2.2.2.2.1
        have hdiv : barEps n / Fintype.card O ≤ barEps n := div_le_self (barEps_pos n).le hk
        nlinarith [barEps_pos n]) (tendsto_pow_barEps 1 2 one_pos)
    exact ⟨t0.congr fun n => by rw [add_comm], t1.congr fun n => by rw [add_comm]⟩
  · have e0 : barBel o5 [Sum.inl o] 0 = 1 := by simp [barBel, isFive, ho]
    have e1 : barBel o5 [Sum.inl o] 1 = 0 := by simp [barBel, isFive, ho]
    rw [e0, e1]
    exact tendsto_ratio (fun n => hL0 n o) (fun n => ((hB n).2.1 o).le)
      (c := fun n => 1 * barEps n ^ 2) (fun n => by
        rw [(hB n).2.2.2.1 o ho]
        have := (hB n).1 o
        calc barEps n ^ 3 / Fintype.card O = 1 * barEps n ^ 2 * (barEps n / Fintype.card O) := by
              ring
          _ ≤ 1 * barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
              mul_le_mul_of_nonneg_left this (by positivity))
      (tendsto_pow_barEps 2 1 two_pos)

/-- The limits of the posteriors after two offers. -/
theorem lim_three (h2 : price o2 = 2) (h5 : price o5 = 5) (o o' : O) :
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o'))) atTop
      (𝓝 (barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 0)) ∧
    Tendsto (fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o') /
        (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o') +
          barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o'))) atTop
      (𝓝 (barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 1)) := by
  have : Nonempty O := ⟨o2⟩
  have hk : (1 : ℝ) ≤ Fintype.card O := Nat.one_le_cast.mpr Fintype.card_pos
  have hB := barS_bounds price o2 o5 h2 h5
  have hL0 : ∀ n o, 0 < barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) :=
    fun n o => lt_of_lt_of_le (div_pos (barEps_pos n) (by linarith)) ((hB n).1 o)
  by_cases hb : o = o5 ∧ o' = o5
  · obtain ⟨hb1, hb2⟩ := hb
    subst o o'
    have e0 : barBel o5 [Sum.inl o5, Sum.inr false, Sum.inl o5] 0 = 0 := by simp [barBel, isFive]
    have e1 : barBel o5 [Sum.inl o5, Sum.inr false, Sum.inl o5] 1 = 1 := by simp [barBel, isFive]
    rw [e0, e1]
    obtain ⟨t1, t0⟩ := tendsto_ratio
      (a := fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5))
      (b := fun n => barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o5))
      (c := fun n => 4 * barEps n ^ 2)
      (fun n => mul_pos ((hB n).2.1 o5) ((hB n).2.1 o5))
      (fun n => (mul_pos (hL0 n o5) (hL0 n o5)).le)
      (fun n => by
        rw [(hB n).2.2.2.2.2]
        have h1 := (hB n).2.2.2.2.1
        have hdiv : barEps n / Fintype.card O ≤ barEps n := div_le_self (barEps_pos n).le hk
        have hq : (1 / 4 : ℝ) ≤ barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o5) := by nlinarith
        have hd0 : 0 ≤ barEps n / Fintype.card O := div_nonneg (barEps_pos n).le (Nat.cast_nonneg _)
        nlinarith [barEps_pos n, mul_le_mul hdiv hdiv hd0 (barEps_pos n).le])
      (tendsto_pow_barEps 2 4 two_pos)
    exact ⟨t0.congr fun n => by rw [add_comm], t1.congr fun n => by rw [add_comm]⟩
  · have e0 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 0 = 1 := by
      simp only [barBel]
      simp_all [isFive]
    have e1 : barBel o5 [Sum.inl o, Sum.inr false, Sum.inl o'] 1 = 0 := by
      simp only [barBel]
      simp_all [isFive]
    rw [e0, e1]
    have key : ∀ n, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o) *
        barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl o') ≤
        (Fintype.card O * barEps n ^ 1) *
          (barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o) *
            barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) := by
      intro n
      have hε := barEps_pos n
      have hk0 : (0 : ℝ) < Fintype.card O := by linarith
      have hsmall : ∀ x, x ≠ o5 → barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤
          barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl x) := by
        intro x hx
        rw [(hB n).2.2.2.1 x hx]
        calc barEps n ^ 3 / Fintype.card O = barEps n ^ 2 * (barEps n / Fintype.card O) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hB n).1 x) (by positivity)
      have hbig : ∀ x, barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤
          Fintype.card O / barEps n * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl x) := by
        intro x
        calc barSellerP o2 o5 (barEps n) (barEps n ^ 3) 1 (Sum.inl x) ≤ 1 := (hB n).2.2.1 x
          _ = Fintype.card O / barEps n * (barEps n / Fintype.card O) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hB n).1 x) (div_nonneg (Nat.cast_nonneg _) hε.le)
      have hid : ∀ u v : ℝ, barEps n ^ 2 * u * (Fintype.card O / barEps n * v) =
          Fintype.card O * barEps n ^ 1 * (u * v) := by
        intro u v
        field_simp
      by_cases hx : o = o5
      · have hy : o' ≠ o5 := fun hy => hb ⟨hx, hy⟩
        calc _ ≤ (Fintype.card O / barEps n *
              barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) *
              (barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) :=
              mul_le_mul (hbig o) (hsmall o' hy) ((hB n).2.1 o').le 
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hε.le) (hL0 n o).le)
          _ = _ := by rw [← hid]; ring
      · calc _ ≤ (barEps n ^ 2 * barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o)) *
              (Fintype.card O / barEps n *
                barSellerP o2 o5 (barEps n) (barEps n ^ 3) 0 (Sum.inl o')) :=
              mul_le_mul (hsmall o hx) (hbig o') ((hB n).2.1 o').le 
                (mul_nonneg (by positivity) (hL0 n o).le)
          _ = _ := hid _ _
    exact tendsto_ratio (fun n => mul_pos (hL0 n o) (hL0 n o'))
      (fun n => (mul_pos ((hB n).2.1 o) ((hB n).2.1 o')).le) key
      (tendsto_pow_barEps 1 _ one_pos)

/-- The posteriors of the trembles converge to the equilibrium beliefs. -/
theorem bar_post (h2 : price o2 = 2) (h5 : price o5 = 5) :
    ∀ (j : Fin 2) (h : List (O ⊕ Bool)) (t : exTypes j), (barForm O).IsNonterminal h →
      Tendsto (fun n => typePosterior (barGame price) (barTr price o2 o5 n) j h t) atTop
        (𝓝 (barμ o5 j h t)) := by
  have : Nonempty O := ⟨o2⟩
  intro j h t hn
  rcases fin_two_cases j with rfl | rfl
  · rcases nonterminal_bar.mp hn with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, o', rfl⟩
    · simp only [typePosterior_nil]
      have e : (barGame price).prior 0 t = barμ o5 0 [] t := by
        simp [barGame, exPrior, barμ, barBel]
      rw [e]
      exact tendsto_const_nhds
    · have hmem : [Sum.inl o] ∈ (barForm O).H := Or.inr (Or.inl ⟨o, rfl⟩)
      simp only [post_bar price _ hmem, like_bar1, barTr, prof_zero, barμ_zero]
      obtain ⟨l0, l1⟩ := lim_one price o2 o5 h2 h5 o
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
    · have hmem : [Sum.inl o, Sum.inr false] ∈ (barForm O).H :=
        Or.inr (Or.inr (Or.inl ⟨o, false, rfl⟩))
      have hb : ∀ t, barBel o5 [Sum.inl o, Sum.inr false] t = barBel o5 [Sum.inl o] t := by
        intro t
        simp [barBel, isFive]
      simp only [post_bar price _ hmem, like_bar2, barTr, prof_zero, barμ_zero, hb]
      obtain ⟨l0, l1⟩ := lim_one price o2 o5 h2 h5 o
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
    · have hmem : [Sum.inl o, Sum.inr false, Sum.inl o'] ∈ (barForm O).H :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨o, o', rfl⟩)))
      simp only [post_bar price _ hmem, like_bar3, barTr, prof_zero, barμ_zero]
      obtain ⟨l0, l1⟩ := lim_three price o2 o5 h2 h5 o o'
      rcases ex0_cases t with rfl | rfl
      · simpa only [tl_val, tr_val] using l0
      · simpa only [tl_val, tr_val] using l1
  · have hh : h ∈ (barForm O).H := hn.1
    have hone : ∀ n, typePosterior (barGame price) (barTr price o2 o5 n) 1 h t = 1 := by
      intro n
      have hL : ∀ t', 0 < typeLikelihood (barForm O).toSimultaneous (barTr price o2 o5 n) 1 t' h :=
        fun t' => typeLikelihood_pos (barTr price o2 o5 n) 1 t'
          (fun h' x hn' hp hx => bar_pos price o2 o5 n 1 t' h' x hn' hp hx) h hh
      have hs := sum_typePosterior (barGame price) (barTr price o2 o5 n) hh
        (sum_typeWeight_pos (barGame price) _ hL)
      rw [sum_ex1, ← ex1_eq t] at hs
      exact hs
    simp only [hone, barμ_one]
    exact tendsto_const_nhds

/-- **Exercise 237.1** (O&R, p. 237): the associated assessment of the equilibrium is a
sequential equilibrium (Definition 225.1) of the extensive game associated with the bargaining
game. -/
theorem bar_isSE (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsSeqEquilibrium (assocForm (barGame price)) (assoc_finite (barGame price) bar_finite)
      (assoc_h0 (barGame price)) (assocPayoff (barGame price))
      (assocProfile (barGame price) (barProf price o2 o5 0 0 0))
      (prodBelief (barGame price) (barμ o5)) :=
  isSeqEquilibrium_of_isPBE (barGame price) bar_finite (bar_isPBE price o2 o5 h2 h5)
    (barTr price o2 o5)
    (fun n => barProf_behav price o2 o5 _ _ _ ⟨(barEps_pos n).le, by linarith [barEps_le n]⟩
      ⟨(barEps_cube n).1.le, (barEps_cube n).2⟩ ⟨(barEps_pos n).le, by linarith [barEps_le n]⟩)
    (bar_pos price o2 o5) (bar_conv price o2 o5) (bar_post price o2 o5 h2 h5)

omit [Fintype O] [DecidableEq O] in
theorem barAcc_01 (h : List (O ⊕ Bool)) : barAcc price h = 0 ∨ barAcc price h = 1 := by
  unfold barAcc accOf
  split
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

/-- **Exercise 237.1** (O&R, p. 237). For every finite set of offers containing the prices `2`
(offer `o2`) and `5` (offer `o5`): the profile `barProf price o2 o5 0 0 0` with the beliefs
`barμ o5` gives a sequential equilibrium of the associated game (and is a perfect Bayesian
equilibrium); it is in pure strategies; when player 1's value is `0` the item is sold at the
price `2` in the first period (the terminal history `(o2, accept)` has probability `1`); when
her value is `3` there is no deal (the terminal history `(o5, reject, o5, reject)` has
probability `1`). -/
theorem exercise_237_1 (h2 : price o2 = 2) (h5 : price o5 = 5) :
    IsSeqEquilibrium (assocForm (barGame price)) (assoc_finite (barGame price) bar_finite)
      (assoc_h0 (barGame price)) (assocPayoff (barGame price))
      (assocProfile (barGame price) (barProf price o2 o5 0 0 0))
      (prodBelief (barGame price) (barμ o5)) ∧
    IsPBE (barGame price) bar_finite (barProf price o2 o5 0 0 0) (barμ o5) ∧
    (∀ j t h a, barProf price o2 o5 0 0 0 j t h a = 0 ∨ barProf price o2 o5 0 0 0 j t h a = 1) ∧
    outcomeAt (barForm O).toSimultaneous (fun j => barProf price o2 o5 0 0 0 j (prof2 tl wu j))
      [] [Sum.inl o2, Sum.inr true] = 1 ∧
    outcomeAt (barForm O).toSimultaneous (fun j => barProf price o2 o5 0 0 0 j (prof2 tr wu j))
      [] [Sum.inl o5, Sum.inr false, Sum.inl o5, Sum.inr false] = 1 := by
  have h25 := bar_ne price o2 o5 h2 h5
  refine ⟨bar_isSE price o2 o5 h2 h5, bar_isPBE price o2 o5 h2 h5, fun j t h a => ?_, ?_, ?_⟩
  · rcases fin_two_cases j with rfl | rfl
    · rw [prof_zero]
      rcases a with o | b
      · rw [seller_inl_zero]
        by_cases hc : o = barOffer o2 o5 t <;> simp [hc]
      · rw [seller_inr]
        simp
    · rw [prof_one]
      rcases a with o | b
      · rw [buyer_inl]
        simp
      · rcases barAcc_01 price h with e | e <;> cases b <;>
          simp [buyer_true, buyer_false, e]
  · have e := outcomeAt_append (barForm O).toSimultaneous
      (fun j => barProf price o2 o5 0 0 0 j (prof2 tl wu j)) [] [Sum.inl o2, Sum.inr true]
    rw [List.nil_append] at e
    rw [e]
    simp only [stepsProb_cons, stepsProb_nil, moveProb_toSimultaneous, bp0, bp1,
      List.nil_append, prof2_zero, prof2_one, prof_zero, prof_one, seller_inl_zero, buyer_true,
      barAcc_one]
    norm_num [barOffer, tl_val, h2, accOf]
  · have e := outcomeAt_append (barForm O).toSimultaneous
      (fun j => barProf price o2 o5 0 0 0 j (prof2 tr wu j)) []
      [Sum.inl o5, Sum.inr false, Sum.inl o5, Sum.inr false]
    rw [List.nil_append] at e
    rw [e]
    simp only [stepsProb_cons, stepsProb_nil, moveProb_toSimultaneous, bp0, bp1, bp2, bp3,
      List.nil_append, List.cons_append, prof2_zero, prof2_one, prof_zero, prof_one,
      seller_inl_zero, buyer_false, barAcc_one, barAcc_three]
    norm_num [barOffer, tr_val, h5, accOf]

/-- **Exercise 237.1** (O&R, p. 237), for a finite set `P` of prices containing `2` and `5`:
there is a sequential equilibrium in pure strategies in which there is no deal when player 1's
value is `3` and the item is sold at the price `2` in the first period when her value is `0`. -/
theorem exercise_237_1_finset (P : Finset ℝ) (h2 : (2 : ℝ) ∈ P)
    (h5 : (5 : ℝ) ∈ P) :
    ∃ (σ : (j : Fin 2) → exTypes j → List (P ⊕ Bool) → P ⊕ Bool → ℝ)
      (μ : (j : Fin 2) → List (P ⊕ Bool) → exTypes j → ℝ),
      IsSeqEquilibrium
        (assocForm (barGame (fun p : P => (p : ℝ))))
        (assoc_finite _ bar_finite)
        (assoc_h0 _) (assocPayoff _)
        (assocProfile _ σ) (prodBelief _ μ) ∧
      (∀ j t h a, σ j t h a = 0 ∨ σ j t h a = 1) ∧
      outcomeAt (barForm P).toSimultaneous
        (fun j => σ j (prof2 tl wu j))
        [] [Sum.inl ⟨2, h2⟩, Sum.inr true] = 1 ∧
      outcomeAt (barForm P).toSimultaneous
        (fun j => σ j (prof2 tr wu j))
        [] [Sum.inl ⟨5, h5⟩, Sum.inr false, Sum.inl ⟨5, h5⟩, Sum.inr false] = 1 := by
  obtain ⟨hSE, -, hpure, hl, hr⟩ :=
    exercise_237_1 (fun p : P => (p : ℝ)) ⟨2, h2⟩ ⟨5, h5⟩ rfl rfl
  exact ⟨_, _, hSE, hpure, hl, hr⟩

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Spence's model of education (Examples 237.2 and 246.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1 (pp. 237-238: the
Spence motivation, claim 12.3.r, and Example 237.2) and §12.4 (p. 246: Example 246.1).

* **The receiver's best response** (`claim_12_3_r`, `claim_12_3_r_general`): the expected
  value of `−(w − θ₁)²` under a belief is maximised exactly at `w = E(θ₁)`.
* **The game.** `SpenceGame` (types `θᴸ < θᴴ` with probabilities `pᴸ, pᴴ`, `Valid`), the worker's
  payoff `w − e/θ` (`workerPay`), the employer's `−(w − θ)²` (`empPay`). Education is a
  continuum, so Definition 232.1 (stated for finite games) is specialised by hand:
  `IsSpencePBE eS wS μ` (pure strategies `eS`, `wS`, beliefs `μ(e)` = probability of `θᴴ`) is
  sequential rationality of both players, beliefs that are probabilities and Bayesian updating
  on the path; correct initial and action-determined beliefs hold by construction. The
  agreement with Definition 232.1 on finite discretisations is in `ORPerfectBayesian.SpenceSE`.
* **Bridge to MWG 13.C** (`isSpencePBE_iff`): a PBE is a wage schedule `w(e) = E_µ(θ₁)` and a
  reduced-form PBE (`IsPBERed`) of MWG's model `spenceMWG θᴸ θᴴ pᴸ` (Tirole 11's instance of
  MWG's `SigModel`: `c(e, θ) = e/θ`, `r = 0`, `λ = pᴴ`); also a PBE of MWG's two-firm game
  (`isSpencePBE_iff_mwg`).
* **Example 237.2.** Pooling (`example_237_2_pooling`: `e*` is a pooling level iff
  `e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, through MWG's `pooling_interval` via Tirole's `claim_11_6_o_mwg`; the wage
  is `w*`; the book's supporting beliefs), separating (`example_237_2_separating`: `eᴸ = 0` and
  `eᴴ ∈ [θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]`, through `separating_interval` via `claim_11_6_m_mwg`; the
  book's inequalities; the book's beliefs; existence) and the classification
  `example_237_2_classify`.
* **Example 246.1.** `FailsIntuitive`: some education level `e` is worse for type `θᴸ` than
  her equilibrium payoff even at the wage `θᴴ`, and better for `θᴴ` at the wage `θᴴ` (the book's
  argument). (a) every pooling PBE fails it; (b) a separating PBE with
  `θᴴ − eᴴ/θᴸ < θᴸ` fails it; (c) every PBE that survives is separating with `eᴸ = 0`,
  `eᴴ = θᴸ(θᴴ − θᴸ)`, and the least-cost separating PBE of Example 237.2 survives. Bridge:
  `FailsIntuitive` is MWG's intuitive criterion (13.AA.4) (`failsIntuitive_iff_violatesIC`),
  so (c) also follows from MWG's `education_IC_unique`
  (`example_246_1_c_mwg`); MWG's reasonable-belief versions `refined_separating` and
  `pooling_eliminated` give `example_246_1_b_mwg` and `example_246_1_a_mwg`.

## Departures

* O&R leave `e ≥ 0` and `θᴸ > 0` implicit (needed for `w − e/θ`); `Valid` assumes them.
* Sequential rationality of the worker is checked against pure deviations: with a continuum of
  messages O&R's behavioral strategies are not defined (§6.2 lotteries are finite); against any
  finitely supported mixture the expected payoff is a convex combination of pure ones.
* Relation to Tirole 11 (`spence`, `claim_11_6_k`): Tirole's worker demands `(e, w)` and a passive
  firm accepts or rejects (accepts iff `w ≤ E(θ₁ | e, w)`, `claim_11_6_k_BR`); O&R's employer sets
  the wage with payoff `−(w − θ₁)²` (best reply `w = E(θ₁ | e)`, `claim_12_3_r`). The extensive
  forms differ but the reduced forms coincide: both are MWG's `IsPBERed` for `spenceMWG`, which is
  how the thresholds `spS = θᴸ(θᴴ − θᴸ)`, `spR = θᴴ(θᴴ − θᴸ)`, `spV` are shared.
-/

namespace OR.PerfectBayesian

open MWG.AdverseSelection TIO.GameTheoryManual

/-! ### Claim 12.3.r: the receiver's best response -/

/-- The variance decomposition `∑ µ(t)(w − x(t))² = (w − E x)² + ∑ µ(t)(E x − x(t))²` for a
probability `µ` on a finite set. -/
theorem spence_sum_sq {T : Type*} [Fintype T] (μ x : T → ℝ) (hμ : ∑ t, μ t = 1) (w : ℝ) :
    ∑ t, μ t * (w - x t) ^ 2 =
      (w - ∑ t, μ t * x t) ^ 2 + ∑ t, μ t * ((∑ s, μ s * x s) - x t) ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t, μ t * x t := ⟨_, rfl⟩
  rw [← hE]
  have h0 : ∑ t, μ t * (E - x t) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, hE, sub_self]
  have hterm : ∀ t, μ t * (w - x t) ^ 2 =
      μ t * (w - E) ^ 2 + μ t * (E - x t) ^ 2 + 2 * (w - E) * (μ t * (E - x t)) :=
    fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hμ, ← Finset.mul_sum, h0]
  ring

/-- **Claim** (O&R, §12.3.1, pp. 237-238), general form. For a probability `µ` on finitely many
values `x(t)` of `θ₁`, the expected payoff `E_µ[−(w − θ₁)²]` of the employer is maximised exactly
at `w = E_µ(θ₁)`: `w₀` is a best response iff `w₀ = ∑ µ(t) x(t)`. -/
theorem claim_12_3_r_general {T : Type*} [Fintype T] (μ x : T → ℝ) (hμ : ∑ t, μ t = 1)
    (w₀ : ℝ) :
    (∀ w, ∑ t, μ t * (-(w - x t) ^ 2) ≤ ∑ t, μ t * (-(w₀ - x t) ^ 2)) ↔
      w₀ = ∑ t, μ t * x t := by
  have key : ∀ w, ∑ t, μ t * (-(w - x t) ^ 2) =
      -((w - ∑ t, μ t * x t) ^ 2 + ∑ t, μ t * ((∑ s, μ s * x s) - x t) ^ 2) := by
    intro w
    rw [← spence_sum_sq μ x hμ w, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  constructor
  · intro h
    have h1 := h (∑ t, μ t * x t)
    rw [key, key, sub_self] at h1
    have h2 : (w₀ - ∑ t, μ t * x t) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  · rintro rfl w
    rw [key, key, sub_self]
    nlinarith [sq_nonneg (w - ∑ t, μ t * x t)]

/-! ### The game -/

/-- **Example 237.2** (O&R, pp. 237-238). The data of Spence's model of education: the worker's
talents `θᴸ` and `θᴴ` and their probabilities `pᴸ` and `pᴴ`. -/
structure SpenceGame where
  /-- The low talent `θᴸ`. -/
  θL : ℝ
  /-- The high talent `θᴴ`. -/
  θH : ℝ
  /-- The probability `pᴸ` of `θᴸ`. -/
  pL : ℝ
  /-- The probability `pᴴ` of `θᴴ`. -/
  pH : ℝ

namespace SpenceGame

/-- **Example 237.2** (O&R, pp. 237-238). The assumptions: `0 < θᴸ < θᴴ` (`θᴸ > 0` is implicit in
the payoff `w − e/θ`) and a prior with full support (Definition 231.1). -/
structure Valid (D : SpenceGame) : Prop where
  θL_pos : 0 < D.θL
  lt : D.θL < D.θH
  pL_pos : 0 < D.pL
  pH_pos : 0 < D.pH
  sum : D.pL + D.pH = 1

/-- The talent of type `b` (`true` = `θᴴ`). -/
def θ (D : SpenceGame) (b : Bool) : ℝ := if b then D.θH else D.θL

/-- The prior probability of type `b`. -/
def prior (D : SpenceGame) (b : Bool) : ℝ := if b then D.pH else D.pL

/-- **Example 237.2** (O&R, p. 238). The worker's payoff `w − e/θ` when she is of type `b`,
obtains education `e` and is paid `w`. -/
noncomputable def workerPay (D : SpenceGame) (b : Bool) (e w : ℝ) : ℝ := w - e / D.θ b

/-- **Example 237.2** (O&R, p. 238). The employer's payoff `−(w − θ₁)²`. -/
def empPay (D : SpenceGame) (b : Bool) (w : ℝ) : ℝ := -(w - D.θ b) ^ 2

/-- The employer's expected payoff from the wage `w` when she believes the worker is of type
`θᴴ` with probability `m`. -/
def expPay (D : SpenceGame) (m w : ℝ) : ℝ := m * D.empPay true w + (1 - m) * D.empPay false w

/-- The expected talent `E_m(θ₁) = mθᴴ + (1 − m)θᴸ` under the belief `m`. -/
def mean (D : SpenceGame) (m : ℝ) : ℝ := m * D.θH + (1 - m) * D.θL

/-- **Example 237.2** (O&R, p. 238). The pooling wage `w* = pᴴθᴴ + pᴸθᴸ`. -/
def wStar (D : SpenceGame) : ℝ := D.pH * D.θH + D.pL * D.θL

/-- The model as MWG's education signaling model (Section 13.C), in Tirole 11's instance
`spenceMWG`: `c(e, θ) = e/θ`, no home production (`r = 0`), `λ = 1 − pᴸ`. -/
noncomputable def toMWG (D : SpenceGame) : SigModel := spenceMWG D.θL D.θH D.pL

/-- An instance: `θᴸ = 1`, `θᴴ = 2`, `pᴸ = pᴴ = 1/2`. -/
noncomputable def ex : SpenceGame := ⟨1, 2, 1 / 2, 1 / 2⟩

theorem ex_valid : ex.Valid := ⟨by norm_num [ex], by norm_num [ex], by norm_num [ex],
  by norm_num [ex], by norm_num [ex]⟩

variable {D : SpenceGame}

theorem θ_true (D : SpenceGame) : D.θ true = D.θH := rfl
theorem θ_false (D : SpenceGame) : D.θ false = D.θL := rfl

theorem Valid.θH_pos (hD : D.Valid) : 0 < D.θH := hD.θL_pos.trans hD.lt

theorem Valid.θ_pos (hD : D.Valid) (b : Bool) : 0 < D.θ b := by
  cases b
  · exact hD.θL_pos
  · exact hD.θH_pos

theorem Valid.pL_lt (hD : D.Valid) : D.pL < 1 := by linarith [hD.pH_pos, hD.sum]

theorem Valid.toMWG_valid (hD : D.Valid) : D.toMWG.Valid :=
  spenceMWG_valid hD.θL_pos hD.lt hD.pL_pos hD.pL_lt

theorem toMWG_expProd (D : SpenceGame) (m : ℝ) : D.toMWG.expProd m = D.mean m := rfl
theorem toMWG_θL (D : SpenceGame) : D.toMWG.θL = D.θL := rfl
theorem toMWG_θH (D : SpenceGame) : D.toMWG.θH = D.θH := rfl
theorem toMWG_lam (D : SpenceGame) : D.toMWG.lam = 1 - D.pL := rfl
theorem toMWG_r (D : SpenceGame) : D.toMWG.r = 0 := rfl
theorem toMWG_c (D : SpenceGame) (e t : ℝ) : D.toMWG.c e t = e / t := rfl
theorem toMWG_θ (D : SpenceGame) (b : Bool) : D.toMWG.θ b = D.θ b := by
  cases b <;> rfl

/-- `θᴸ ≤ E_m(θ₁) ≤ θᴴ` for `m ∈ [0, 1]`. -/
theorem Valid.mean_mem (hD : D.Valid) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    D.θL ≤ D.mean m ∧ D.mean m ≤ D.θH := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  unfold mean
  constructor <;> nlinarith

theorem mean_one (D : SpenceGame) : D.mean 1 = D.θH := by simp [mean]
theorem mean_zero (D : SpenceGame) : D.mean 0 = D.θL := by simp [mean]

theorem Valid.mean_pH (hD : D.Valid) : D.mean D.pH = D.wStar := by
  unfold mean wStar
  rw [show 1 - D.pH = D.pL by linarith [hD.sum]]

/-- `θᴸ < w* < θᴴ`; precisely `θᴴ − w* = pᴸ(θᴴ − θᴸ)` and `w* − θᴸ = pᴴ(θᴴ − θᴸ)`. -/
theorem Valid.wStar_gaps (hD : D.Valid) :
    D.θH - D.wStar = D.pL * (D.θH - D.θL) ∧ D.wStar - D.θL = D.pH * (D.θH - D.θL) := by
  unfold wStar
  constructor
  · linear_combination (-D.θH) * hD.sum
  · linear_combination D.θL * hD.sum

/-- The employer's expected payoff is `−(w − E_m(θ₁))² − m(1 − m)(θᴴ − θᴸ)²`. -/
theorem expPay_eq (D : SpenceGame) (m w : ℝ) :
    D.expPay m w = -(w - D.mean m) ^ 2 - m * (1 - m) * (D.θH - D.θL) ^ 2 := by
  simp only [expPay, empPay, θ_true, θ_false, mean]
  ring

/-- **Claim** (O&R, §12.3.1, pp. 237-238). The employer's payoff `−(w − θ₁)²` "the expectation
of which is maximized when `w = E(θ₁)`": under the belief `m` (probability of `θᴴ`), `w₀` is a
best response iff `w₀ = E_m(θ₁)` (for every real `m`). -/
theorem bestResponse_iff (D : SpenceGame) (m w₀ : ℝ) :
    (∀ w, D.expPay m w ≤ D.expPay m w₀) ↔ w₀ = D.mean m := by
  constructor
  · intro h
    have h1 := h (D.mean m)
    rw [expPay_eq, expPay_eq, sub_self] at h1
    have h2 : (w₀ - D.mean m) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  · rintro rfl w
    rw [expPay_eq, expPay_eq, sub_self]
    nlinarith [sq_nonneg (w - D.mean m)]

/-- **Claim** (O&R, §12.3.1, p. 237), the competing-employers story: the expected payoff of a
wage `w` is maximal at the mean, and `E_m(θ₁) = ∑ µ(θ) θ` in the general form. -/
theorem mean_eq_sum (D : SpenceGame) (m : ℝ) :
    D.mean m = ∑ b : Bool, (if b then m else 1 - m) * D.θ b := by
  simp [mean, θ_true, θ_false]

/-! ### Perfect Bayesian equilibrium of the Spence game -/

open Classical in
/-- **Example 237.2** with **Definition 232.1** (O&R, pp. 232-233, 237-238), specialised to
pure strategies of the Spence game. The worker's education `eS(θ)`, the employer's wage `wS(e)`
after education `e` and her belief `µ(e)` that the worker is of type `θᴴ` form a perfect Bayesian
equilibrium if
* educations are `≥ 0` and beliefs are probabilities;
* **sequential rationality**: each type's education is optimal against `wS`, and after every
  `e ≥ 0` the wage `wS(e)` maximises the employer's expected payoff under `µ(e)`;
* **Bayesian updating**: after an education chosen by some type,
  `µ(e)(pᴸ[eS(θᴸ) = e] + pᴴ[eS(θᴴ) = e]) = pᴴ[eS(θᴴ) = e]`.
Correct initial beliefs (`µ(∅)` = prior) and action-determined beliefs (the belief after
`(e, w)` is the belief after `e`) hold by construction of the representation. -/
structure IsSpencePBE (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) (μ : ℝ → ℝ) : Prop where
  educ_nonneg : ∀ b, 0 ≤ eS b
  belief : ∀ e, 0 ≤ μ e ∧ μ e ≤ 1
  sender : ∀ b e, 0 ≤ e → D.workerPay b e (wS e) ≤ D.workerPay b (eS b) (wS (eS b))
  receiver : ∀ e, 0 ≤ e → ∀ w, D.expPay (μ e) w ≤ D.expPay (μ e) (wS e)
  bayes : ∀ e, (∃ b, eS b = e) →
    μ e * ((if eS false = e then D.pL else 0) + (if eS true = e then D.pH else 0)) =
      if eS true = e then D.pH else 0

/-- MWG's reduced payoff `max(E_µ θ, 0) − e/θ` is `E_µ θ − e/θ`. -/
theorem Valid.redPay_eq (hD : D.Valid) {μ : ℝ → ℝ} {e : ℝ} (hμ : 0 ≤ μ e ∧ μ e ≤ 1)
    (b : Bool) : D.toMWG.redPay μ b e = D.mean (μ e) - e / D.θ b := by
  unfold SigModel.redPay
  rw [toMWG_expProd, toMWG_r, max_eq_left (hD.θL_pos.le.trans (hD.mean_mem hμ.1 hμ.2).1),
    toMWG_θ, toMWG_c]

open Classical in
/-- Bayesian updating in O&R's form is MWG's `BayesOnPath` (p. 452). -/
theorem Valid.bayes_iff (hD : D.Valid) {eS : Bool → ℝ} {μ : ℝ → ℝ} :
    (∀ e, (∃ b, eS b = e) →
      μ e * ((if eS false = e then D.pL else 0) + (if eS true = e then D.pH else 0)) =
        if eS true = e then D.pH else 0) ↔ D.toMWG.BayesOnPath eS μ := by
  have hL := hD.pL_pos
  have hH := hD.pH_pos
  have hs := hD.sum
  constructor
  · intro h
    refine ⟨fun hne => ⟨?_, ?_⟩, fun heq => ?_⟩
    · have h1 := h (eS true) ⟨true, rfl⟩
      simp only [hne, ↓reduceIte, zero_add] at h1
      have h2 : (μ (eS true) - 1) * D.pH = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · linarith
    · have h1 := h (eS false) ⟨false, rfl⟩
      simp only [Ne.symm hne, ↓reduceIte, add_zero] at h1
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact h3
      · linarith
    · have h1 := h (eS true) ⟨true, rfl⟩
      simp only [heq, ↓reduceIte, hs, mul_one] at h1
      rw [toMWG_lam, h1]
      linarith
  · rintro ⟨h1, h2⟩ e ⟨b, rfl⟩
    by_cases hne : eS false = eS true
    · have h3 : μ (eS true) = 1 - D.pL := h2 hne
      cases b
      · simp only [hne, ↓reduceIte, hs, mul_one, h3]
        linarith
      · simp only [hne, ↓reduceIte, hs, mul_one, h3]
        linarith
    · obtain ⟨hT, hF⟩ := h1 hne
      cases b
      · simp only [Ne.symm hne, ↓reduceIte, hF, zero_mul]
      · simp only [hne, ↓reduceIte, hT, one_mul, zero_add]

/-- **Bridge to MWG** (MWG, Section 13.C, pp. 452-453). `(eS, wS, µ)` is a PBE of the Spence game
iff the wage after every `e ≥ 0` is the expected talent `E_{µ(e)}(θ₁)` and `(eS, µ)` is a
reduced-form PBE (`IsPBERed`) of MWG's education model `spenceMWG θᴸ θᴴ pᴸ`. -/
theorem Valid.isSpencePBE_iff (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ} :
    D.IsSpencePBE eS wS μ ↔ (∀ e, 0 ≤ e → wS e = D.mean (μ e)) ∧ D.toMWG.IsPBERed eS μ := by
  constructor
  · intro h
    have hw : ∀ e, 0 ≤ e → wS e = D.mean (μ e) := fun e he =>
      (bestResponse_iff D _ _).mp (h.receiver e he)
    refine ⟨hw, h.educ_nonneg, h.belief, fun b e he => ?_, hD.bayes_iff.mp h.bayes⟩
    rw [hD.redPay_eq (h.belief e), hD.redPay_eq (h.belief _), ← hw e he,
      ← hw _ (h.educ_nonneg b)]
    exact h.sender b e he
  · rintro ⟨hw, h0, hμ, hopt, hB⟩
    refine ⟨h0, hμ, fun b e he => ?_, fun e he => ?_, hD.bayes_iff.mpr hB⟩
    · have h1 := hopt b e he
      rw [hD.redPay_eq (hμ e), hD.redPay_eq (hμ _), ← hw e he, ← hw _ (h0 b)] at h1
      exact h1
    · exact (bestResponse_iff D _ _).mpr (hw e he)

/-- Strategies `eS` and beliefs `µ` are part of a PBE of the Spence game iff they form a
reduced-form PBE of MWG's model (the wage is then `E_µ(θ₁)`). -/
theorem Valid.exists_isSpencePBE_iff (hD : D.Valid) (eS : Bool → ℝ) (μ : ℝ → ℝ) :
    (∃ wS, D.IsSpencePBE eS wS μ) ↔ D.toMWG.IsPBERed eS μ :=
  ⟨fun ⟨_, h⟩ => (hD.isSpencePBE_iff.mp h).2,
    fun h => ⟨fun e => D.mean (μ e), hD.isSpencePBE_iff.mpr ⟨fun _ _ => rfl, h⟩⟩⟩

/-- **Bridge to MWG** (MWG, Section 13.C, p. 452): the strategies and beliefs of a PBE of O&R's
one-employer game are those of a PBE of MWG's game with two Bertrand firms, and conversely. -/
theorem Valid.isSpencePBE_iff_mwg (hD : D.Valid) (eS : Bool → ℝ) (μ : ℝ → ℝ) :
    (∃ wS, D.IsSpencePBE eS wS μ) ↔ ∃ wO, D.toMWG.IsPBE eS μ wO :=
  (hD.exists_isSpencePBE_iff eS μ).trans (hD.toMWG_valid.exists_isPBE_iff eS μ).symm

end SpenceGame

open SpenceGame

variable {D : SpenceGame}

/-- **Claim** (O&R, §12.3.1, pp. 237-238). The employer's payoff `−(w − θ₁)²`, "the expectation
of which is maximized when `w = E(θ₁)`": under the belief `m` (probability of `θᴴ`), `w₀` is a
best response iff `w₀ = E_m(θ₁) = mθᴴ + (1 − m)θᴸ` (for every real `m`), the expectation of
`θ₁` (`mean_eq_sum`; `claim_12_3_r_general` for any finite type set). -/
theorem claim_12_3_r (D : SpenceGame) (m w₀ : ℝ) :
    (∀ w, D.expPay m w ≤ D.expPay m w₀) ↔ w₀ = D.mean m :=
  bestResponse_iff D m w₀

/-! ### Example 237.2: pooling equilibria -/

/-- **Example 237.2** (O&R, p. 238), pooling wage: in a pooling PBE (`eᴸ = eᴴ = e*`) the wage is
`w* = pᴴθᴴ + pᴸθᴸ`. -/
theorem example_237_2_pooling_wage (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true) :
    μ (eS true) = D.pH ∧ wS (eS true) = D.wStar := by
  have hB := (hD.bayes_iff.mp h.bayes).2 hpool
  rw [toMWG_lam, show 1 - D.pL = D.pH by linarith [hD.sum]] at hB
  refine ⟨hB, ?_⟩
  rw [(hD.isSpencePBE_iff.mp h).1 _ (h.educ_nonneg true), hB, hD.mean_pH]

/-- **Example 237.2** (O&R, p. 238), pooling equilibria: both types choosing `e* ≥ 0` is (the
education strategy of) a PBE iff `e* ≤ θᴸpᴴ(θᴴ − θᴸ)`. Through MWG's `pooling_interval` (via
Tirole's `claim_11_6_o_mwg`, `spV θᴸ θᴴ pᴸ = θᴸpᴴ(θᴴ − θᴸ)`). -/
theorem example_237_2_pooling (hD : D.Valid) {e : ℝ} (he : 0 ≤ e) :
    (∃ wS μ, D.IsSpencePBE (fun _ => e) wS μ) ↔ e ≤ D.θL * D.pH * (D.θH - D.θL) := by
  have hV : spV D.θL D.θH D.pL = D.θL * D.pH * (D.θH - D.θL) := by
    unfold spV spMean
    linear_combination (-(D.θL * (D.θH - D.θL))) * hD.sum
  rw [← hV, ← claim_11_6_o_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt he]
  constructor
  · rintro ⟨wS, μ, h⟩
    exact ⟨μ, (hD.exists_isSpencePBE_iff _ μ).mp ⟨wS, h⟩⟩
  · rintro ⟨μ, h⟩
    obtain ⟨wS, h'⟩ := (hD.exists_isSpencePBE_iff _ μ).mpr h
    exact ⟨wS, μ, h'⟩

/-- **Example 237.2** (O&R, p. 238), the book's derivation: the pooling condition
`θᴸ ≤ w* − e*/θᴸ` (type `θᴸ`'s most profitable deviation is `e = 0`) is equivalent to
`e* ≤ θᴸpᴴ(θᴴ − θᴸ)`. -/
theorem example_237_2_pooling_ineq (hD : D.Valid) (e : ℝ) :
    D.θL ≤ D.wStar - e / D.θL ↔ e ≤ D.θL * D.pH * (D.θH - D.θL) := by
  have hg := hD.wStar_gaps.2
  have h1 : D.θL ≤ D.wStar - e / D.θL ↔ e / D.θL ≤ D.wStar - D.θL := by
    constructor <;> intro h <;> linarith
  rw [h1, div_le_iff₀ hD.θL_pos, hg]
  constructor <;> intro h <;> linarith

/-- **Example 237.2** (O&R, p. 238), the supporting beliefs: if `0 ≤ e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, then
both types choosing `e*`, the wage `w*` after `e*` and `w(e) = θᴸ` after every `e ≠ e*` (the
employer believes every deviation comes from type `θᴸ`) is a PBE. -/
theorem example_237_2_pooling_support (hD : D.Valid) {e : ℝ} (he : 0 ≤ e)
    (hb : e ≤ D.θL * D.pH * (D.θH - D.θL)) :
    D.IsSpencePBE (fun _ => e) (fun x => if x = e then D.wStar else D.θL)
      (fun x => if x = e then D.pH else 0) := by
  classical
  have hL := (example_237_2_pooling_ineq hD e).mpr hb
  have hθ := hD.θ_pos
  refine ⟨fun _ => he, fun x => ?_, fun b x hx => ?_, fun x _ => ?_, fun x ⟨_, hx⟩ => ?_⟩
  · split_ifs
    · exact ⟨hD.pH_pos.le, by linarith [hD.pL_pos, hD.sum]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · unfold workerPay
    by_cases hxe : x = e
    · rw [hxe]
    · simp only [hxe, ↓reduceIte]
      have h1 : 0 ≤ x / D.θ b := div_nonneg hx (hθ b).le
      have h2 : e / D.θ b ≤ e / D.θL := by
        cases b
        · exact le_rfl
        · exact div_le_div_of_nonneg_left he hD.θL_pos hD.lt.le
      linarith
  · refine (bestResponse_iff D _ _).mpr ?_
    by_cases hxe : x = e
    · simp only [hxe, ↓reduceIte, hD.mean_pH]
    · simp only [hxe, ↓reduceIte, mean_zero]
  · subst hx
    simp only [↓reduceIte, hD.sum, mul_one]

/-! ### Example 237.2: separating equilibria -/

/-- **Example 237.2** (O&R, p. 238), separating equilibria: in a PBE in which the types choose
different educations, `eᴸ = 0` (MWG's Lemma 13.C.2), the wages are `θᴸ` and `θᴴ` (Lemma 13.C.1),
and neither type wants to mimic the other: `θᴸ ≥ θᴴ − eᴴ/θᴸ` and `θᴴ − eᴴ/θᴴ ≥ θᴸ`. -/
theorem example_237_2_separating_facts (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true) :
    eS false = 0 ∧ wS (eS false) = D.θL ∧ wS (eS true) = D.θH ∧
      D.θH - eS true / D.θL ≤ D.θL ∧ D.θL ≤ D.θH - eS true / D.θH := by
  obtain ⟨hw, hred⟩ := hD.isSpencePBE_iff.mp h
  have h0 := SigModel.lemma_13_C_2 hD.toMWG_valid hred hsep
  obtain ⟨hT, hF⟩ := hred.2.2.2.1 hsep
  have hwL : wS (eS false) = D.θL := by rw [hw _ (h.educ_nonneg false), hF, mean_zero]
  have hwH : wS (eS true) = D.θH := by rw [hw _ (h.educ_nonneg true), hT, mean_one]
  have hsL := h.sender false (eS true) (h.educ_nonneg true)
  have hsH := h.sender true 0 le_rfl
  simp only [workerPay, hwL, hwH, θ_true, θ_false] at hsL hsH
  rw [h0, zero_div, sub_zero] at hsL
  rw [zero_div, sub_zero] at hsH
  have hw0 : D.θL ≤ wS 0 := by
    rw [hw 0 le_rfl]
    exact (hD.mean_mem (h.belief 0).1 (h.belief 0).2).1
  exact ⟨h0, hwL, hwH, hsL, by linarith⟩

/-- **Example 237.2** (O&R, p. 238): the two no-mimicking inequalities `θᴸ ≥ θᴴ − eᴴ/θᴸ` and
`θᴴ − eᴴ/θᴴ ≥ θᴸ` are equivalent to `θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`. -/
theorem example_237_2_separating_ineqs (hD : D.Valid) (eH : ℝ) :
    (D.θH - eH / D.θL ≤ D.θL ∧ D.θL ≤ D.θH - eH / D.θH) ↔
      D.θL * (D.θH - D.θL) ≤ eH ∧ eH ≤ D.θH * (D.θH - D.θL) := by
  have h1 : D.θH - eH / D.θL ≤ D.θL ↔ D.θL * (D.θH - D.θL) ≤ eH := by
    have e1 : D.θH - eH / D.θL ≤ D.θL ↔ D.θH - D.θL ≤ eH / D.θL := by
      constructor <;> intro h <;> linarith
    rw [e1, le_div_iff₀ hD.θL_pos]
    constructor <;> intro h <;> linarith
  have h2 : D.θL ≤ D.θH - eH / D.θH ↔ eH ≤ D.θH * (D.θH - D.θL) := by
    have e1 : D.θL ≤ D.θH - eH / D.θH ↔ eH / D.θH ≤ D.θH - D.θL := by
      constructor <;> intro h <;> linarith
    rw [e1, div_le_iff₀ hD.θH_pos]
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- **Example 237.2** (O&R, p. 238), separating equilibria: `eᴸ = 0`, `eᴴ ≥ 0` separate in some
PBE iff `θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`. Through MWG's `separating_interval` (via Tirole's
`claim_11_6_m_mwg`). -/
theorem example_237_2_separating (hD : D.Valid) {eH : ℝ} (he : 0 ≤ eH) :
    ((∃ wS μ, D.IsSpencePBE (fun b => if b then eH else 0) wS μ) ∧ eH ≠ 0) ↔
      D.θL * (D.θH - D.θL) ≤ eH ∧ eH ≤ D.θH * (D.θH - D.θL) := by
  rw [show D.θL * (D.θH - D.θL) = spS D.θL D.θH from rfl,
    show D.θH * (D.θH - D.θL) = spR D.θL D.θH from rfl,
    ← claim_11_6_m_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt he]
  have hsep : SigModel.Separating (fun b : Bool => if b then eH else 0) ↔ eH ≠ 0 := by
    simp only [SigModel.Separating, Bool.false_eq_true, ↓reduceIte]
    exact ne_comm
  rw [hsep]
  constructor
  · rintro ⟨⟨wS, μ, h⟩, hne⟩
    exact ⟨μ, (hD.exists_isSpencePBE_iff _ μ).mp ⟨wS, h⟩, hne⟩
  · rintro ⟨μ, h, hne⟩
    obtain ⟨wS, h'⟩ := (hD.exists_isSpencePBE_iff _ μ).mpr h
    exact ⟨⟨wS, μ, h'⟩, hne⟩

/-- **Example 237.2** (O&R, p. 238), the supporting beliefs: for `eᴴ` in
`[θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]`, the messages `eᴸ = 0`, `eᴴ` with the wage `θᴴ` after `eᴴ` and `θᴸ`
after every other education ("any action other than `eᴴ` leads the employer to conclude that the
worker's type is `θᴸ`") form a PBE. -/
theorem example_237_2_separating_support (hD : D.Valid) {eH : ℝ}
    (h1 : D.θL * (D.θH - D.θL) ≤ eH) (h2 : eH ≤ D.θH * (D.θH - D.θL)) :
    D.IsSpencePBE (fun b => if b then eH else 0) (fun x => if x = eH then D.θH else D.θL)
      (fun x => if x = eH then 1 else 0) := by
  classical
  obtain ⟨hL, hH⟩ := (example_237_2_separating_ineqs hD eH).mpr ⟨h1, h2⟩
  have hpos : 0 < eH := lt_of_lt_of_le (mul_pos hD.θL_pos (by linarith [hD.lt])) h1
  have hne : (0 : ℝ) ≠ eH := hpos.ne
  have hθ := hD.θ_pos
  refine ⟨fun b => ?_, fun x => ?_, fun b x hx => ?_, fun x _ => ?_, fun x ⟨b, hx⟩ => ?_⟩
  · cases b
    · exact le_rfl
    · exact hpos.le
  · split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hx' : 0 ≤ x / D.θ b := div_nonneg hx (hθ b).le
    cases b
    · simp only [workerPay, Bool.false_eq_true, ↓reduceIte, hne, zero_div, sub_zero, θ_false]
      by_cases hxe : x = eH
      · simp only [hxe, ↓reduceIte]
        exact hL
      · simp only [hxe, ↓reduceIte]
        simp only [θ_false] at hx'
        linarith
    · simp only [workerPay, ↓reduceIte, θ_true]
      by_cases hxe : x = eH
      · simp only [hxe, ↓reduceIte, le_refl]
      · simp only [hxe, ↓reduceIte]
        simp only [θ_true] at hx'
        linarith
  · refine (bestResponse_iff D _ _).mpr ?_
    by_cases hxe : x = eH
    · simp only [hxe, ↓reduceIte, mean_one]
    · simp only [hxe, ↓reduceIte, mean_zero]
  · subst hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hne, Ne.symm hne, zero_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, hne, zero_add, one_mul]

/-- **Example 237.2** (O&R, p. 238): "a separating equilibrium thus always exists" (the interval
is nonempty since `θᴴ > θᴸ`). -/
theorem example_237_2_separating_exists (hD : D.Valid) :
    ∃ eH wS μ, eH ≠ 0 ∧ D.IsSpencePBE (fun b => if b then eH else 0) wS μ := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  refine ⟨D.θL * (D.θH - D.θL), _, _, (mul_pos hD.θL_pos hg).ne',
    example_237_2_separating_support hD le_rfl ?_⟩
  exact mul_le_mul_of_nonneg_right hD.lt.le hg.le

/-- **Example 237.2** (O&R, p. 238): "this game has two types of perfect Bayesian equilibrium":
in every pure PBE either both types choose the same `e* ≤ θᴸpᴴ(θᴴ − θᴸ)` and are paid `w*`, or
`eᴸ = 0`, `eᴴ ∈ [θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]` and the wages are `θᴸ` and `θᴴ`. -/
theorem example_237_2_classify (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) :
    (eS false = eS true ∧ eS true ≤ D.θL * D.pH * (D.θH - D.θL) ∧ wS (eS true) = D.wStar) ∨
      (eS false = 0 ∧ D.θL * (D.θH - D.θL) ≤ eS true ∧ eS true ≤ D.θH * (D.θH - D.θL) ∧
        wS (eS false) = D.θL ∧ wS (eS true) = D.θH) := by
  by_cases hpool : eS false = eS true
  · refine Or.inl ⟨hpool, ?_, (example_237_2_pooling_wage hD h hpool).2⟩
    have hfun : (fun _ : Bool => eS true) = eS := by
      funext b
      cases b
      · exact hpool.symm
      · rfl
    exact (example_237_2_pooling hD (h.educ_nonneg true)).mp ⟨wS, μ, hfun ▸ h⟩
  · obtain ⟨h0, hwL, hwH, hL, hH⟩ := example_237_2_separating_facts hD h hpool
    obtain ⟨h1, h2⟩ := (example_237_2_separating_ineqs hD _).mp ⟨hL, hH⟩
    exact Or.inr ⟨h0, h1, h2, hwL, hwH⟩

namespace SpenceGame

/-! ### Example 246.1: the refinement -/

/-- Type `b`'s equilibrium payoff `w(eS(b)) − eS(b)/θ_b`. -/
noncomputable def eqPayoff (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) (b : Bool) : ℝ :=
  D.workerPay b (eS b) (wS (eS b))

/-- **Example 246.1** (O&R, p. 246), the argument "like those in the previous example" (the
intuitive criterion of Cho and Kreps): an equilibrium is eliminated if some education `e ≥ 0`
leaves type `θᴸ` worse off than in the equilibrium even if she is paid `θᴴ`, while type `θᴴ` is
better off if paid `θᴴ` (the employer should then attribute `e` to `θᴴ` and pay `θᴴ`). -/
def FailsIntuitive (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) : Prop :=
  ∃ e, 0 ≤ e ∧ D.θH - e / D.θL < D.eqPayoff eS wS false ∧
    D.eqPayoff eS wS true < D.θH - e / D.θH

end SpenceGame

/-- **Example 246.1** (O&R, p. 246), (a), the deviation: for a pooling PBE at `e*` (wage `w*`),
`e` satisfies `w* − e*/θᴸ > θᴴ − e/θᴸ` and `w* − e*/θᴴ < θᴴ − e/θᴴ` iff
`e* + θᴸ(θᴴ − w*) < e < e* + θᴴ(θᴴ − w*)`; this interval is nonempty ("such a value of `e`
clearly exists") and lies above `e*`. -/
theorem example_246_1_a_interval (hD : D.Valid) (e0 e : ℝ) :
    (D.wStar - e0 / D.θL > D.θH - e / D.θL ∧ D.wStar - e0 / D.θH < D.θH - e / D.θH) ↔
      e0 + D.θL * (D.θH - D.wStar) < e ∧ e < e0 + D.θH * (D.θH - D.wStar) := by
  have hL : D.wStar - e0 / D.θL > D.θH - e / D.θL ↔ e0 + D.θL * (D.θH - D.wStar) < e := by
    have e1 : D.wStar - e0 / D.θL > D.θH - e / D.θL ↔ D.θH - D.wStar < (e - e0) / D.θL := by
      rw [sub_div]
      constructor <;> intro h <;> linarith
    rw [e1, lt_div_iff₀ hD.θL_pos]
    constructor <;> intro h <;> linarith
  have hH : D.wStar - e0 / D.θH < D.θH - e / D.θH ↔ e < e0 + D.θH * (D.θH - D.wStar) := by
    have e1 : D.wStar - e0 / D.θH < D.θH - e / D.θH ↔ (e - e0) / D.θH < D.θH - D.wStar := by
      rw [sub_div]
      constructor <;> intro h <;> linarith
    rw [e1, div_lt_iff₀ hD.θH_pos]
    constructor <;> intro h <;> linarith
  rw [hL, hH]

/-- **Example 246.1** (O&R, p. 246), (a): every pooling PBE (`eᴸ = eᴴ = e*`, wage `w*`) is
eliminated: there is `e > e*` with `w* − e*/θᴸ > θᴴ − e/θᴸ` and `w* − e*/θᴴ < θᴴ − e/θᴴ`, so the
equilibrium fails the test. -/
theorem example_246_1_a (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true) :
    (∃ e, eS true < e ∧ D.wStar - eS true / D.θL > D.θH - e / D.θL ∧
      D.wStar - eS true / D.θH < D.θH - e / D.θH) ∧ D.FailsIntuitive eS wS := by
  have hw := (example_237_2_pooling_wage hD h hpool).2
  have hgap : 0 < D.θH - D.wStar := by
    rw [hD.wStar_gaps.1]
    exact mul_pos hD.pL_pos (by linarith [hD.lt])
  set e := eS true + (D.θL + D.θH) / 2 * (D.θH - D.wStar) with he
  have hin : eS true + D.θL * (D.θH - D.wStar) < e ∧ e < eS true + D.θH * (D.θH - D.wStar) := by
    constructor <;> nlinarith [hD.lt]
  have hboth := (example_246_1_a_interval hD (eS true) e).mpr hin
  have hlt : eS true < e := by nlinarith [hD.θL_pos]
  refine ⟨⟨e, hlt, hboth⟩, e, (h.educ_nonneg true).trans hlt.le, ?_, ?_⟩
  · simp only [eqPayoff, workerPay, hpool, hw, θ_false]
    exact hboth.1
  · simp only [eqPayoff, workerPay, hw, θ_true]
    exact hboth.2

/-- **Example 246.1** (O&R, p. 246), (b): in a separating PBE `eᴸ = 0` and
`θᴴ − eᴴ/θᴸ ≤ θᴸ`; if the inequality is strict, type `θᴴ` can deviate to a slightly smaller
education that type `θᴸ` would not choose whatever the wage, so the equilibrium fails the test. -/
theorem example_246_1_b (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true) :
    eS false = 0 ∧ D.θH - eS true / D.θL ≤ D.θL ∧
      (D.θH - eS true / D.θL < D.θL → D.FailsIntuitive eS wS) := by
  obtain ⟨h0, hwL, hwH, hL, -⟩ := example_237_2_separating_facts hD h hsep
  refine ⟨h0, hL, fun hlt => ?_⟩
  set et := D.θL * (D.θH - D.θL) with het
  have hgt : et < eS true := by
    have : D.θH - D.θL < eS true / D.θL := by linarith
    rw [lt_div_iff₀ hD.θL_pos] at this
    rw [het]
    linarith
  have het0 : 0 ≤ et := mul_nonneg hD.θL_pos.le (by linarith [hD.lt])
  refine ⟨(et + eS true) / 2, by linarith, ?_, ?_⟩
  · simp only [eqPayoff, workerPay, θ_false]
    rw [hwL, h0, zero_div, sub_zero]
    have : D.θH - D.θL < (et + eS true) / 2 / D.θL := by
      rw [lt_div_iff₀ hD.θL_pos, het]
      linarith
    linarith
  · simp only [eqPayoff, workerPay, hwH, θ_true]
    have : (et + eS true) / 2 / D.θH < eS true / D.θH :=
      div_lt_div_of_pos_right (by linarith) hD.θH_pos
    linarith

/-- **Example 246.1** (O&R, p. 246), (c): "in all sequential equilibria that survive this
argument" the types separate, `eᴸ = 0` and `θᴴ − eᴴ/θᴸ = θᴸ`, i.e. `eᴴ = θᴸ(θᴴ − θᴸ)`. -/
theorem example_246_1_c (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hn : ¬ D.FailsIntuitive eS wS) :
    eS false ≠ eS true ∧ eS false = 0 ∧ D.θH - eS true / D.θL = D.θL ∧
      eS true = D.θL * (D.θH - D.θL) := by
  have hsep : eS false ≠ eS true := fun hpool => hn (example_246_1_a hD h hpool).2
  obtain ⟨h0, hle, hstrict⟩ := example_246_1_b hD h hsep
  have heq : D.θH - eS true / D.θL = D.θL :=
    le_antisymm hle (not_lt.mp fun hlt => hn (hstrict hlt))
  refine ⟨hsep, h0, heq, ?_⟩
  have : eS true / D.θL = D.θH - D.θL := by linarith
  rw [div_eq_iff hD.θL_pos.ne'] at this
  rw [this]
  ring

/-- **Example 246.1** (O&R, p. 246), (c), existence: the least-cost separating PBE
(`eᴴ = θᴸ(θᴴ − θᴸ)`, with the beliefs of Example 237.2) survives the argument. -/
theorem example_246_1_c_exists (hD : D.Valid) :
    D.IsSpencePBE (fun b => if b then D.θL * (D.θH - D.θL) else 0)
        (fun x => if x = D.θL * (D.θH - D.θL) then D.θH else D.θL)
        (fun x => if x = D.θL * (D.θH - D.θL) then 1 else 0) ∧
      ¬ D.FailsIntuitive (fun b => if b then D.θL * (D.θH - D.θL) else 0)
        (fun x => if x = D.θL * (D.θH - D.θL) then D.θH else D.θL) := by
  classical
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  refine ⟨example_237_2_separating_support hD le_rfl
    (mul_le_mul_of_nonneg_right hD.lt.le hg.le), ?_⟩
  rintro ⟨e, he, hL, hH⟩
  simp only [eqPayoff, workerPay, Bool.false_eq_true, ↓reduceIte, θ_false, θ_true] at hL hH
  have hne : (0 : ℝ) ≠ D.θL * (D.θH - D.θL) := (mul_pos hD.θL_pos hg).ne
  simp only [hne, ↓reduceIte, zero_div, sub_zero] at hL
  have h1 : D.θH - D.θL < e / D.θL := by linarith
  rw [lt_div_iff₀ hD.θL_pos] at h1
  have h2 : e / D.θH < D.θL * (D.θH - D.θL) / D.θH := by linarith
  have h3 := (div_lt_div_iff_of_pos_right hD.θH_pos).mp h2
  linarith

/-! ### Example 246.1 through MWG's intuitive criterion -/

/-- Each type gets at least `θᴸ` in a PBE (education `0` earns at least `θᴸ`). -/
theorem eqPayoff_ge (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (b : Bool) : D.θL ≤ D.eqPayoff eS wS b := by
  have h1 := h.sender b 0 le_rfl
  have h2 := (bestResponse_iff D _ _).mp (h.receiver 0 le_rfl)
  have h3 := (hD.mean_mem (h.belief 0).1 (h.belief 0).2).1
  simp only [workerPay, zero_div, sub_zero] at h1
  unfold eqPayoff workerPay
  linarith

/-- MWG's equilibrium payoffs `eqPay` (Appendix A) are the worker's equilibrium payoffs. -/
theorem SpenceGame.Valid.eqPay_eq (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (b : Bool) : D.toMWG.eqPay eS μ b = D.eqPayoff eS wS b := by
  unfold SigModel.eqPay eqPayoff workerPay
  rw [hD.redPay_eq (h.belief _), (hD.isSpencePBE_iff.mp h).1 _ (h.educ_nonneg b)]

/-- **Example 246.1** (O&R, p. 246), bridge to MWG (Appendix A, (13.AA.4), p. 471): for a PBE,
the book's test fails iff MWG's intuitive criterion is violated in the education game. -/
theorem failsIntuitive_iff_violatesIC (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) :
    D.FailsIntuitive eS wS ↔ D.toMWG.ViolatesICEd (D.toMWG.eqPay eS μ) := by
  have hM := hD.toMWG_valid
  have hpay : D.toMWG.eqPay eS μ = D.eqPayoff eS wS := funext fun b => hD.eqPay_eq h b
  rw [hpay]
  have hmax : ∀ m ∈ Set.Icc (0 : ℝ) 1, max (D.toMWG.expProd m) D.toMWG.r ≤ D.θH :=
    fun m hm => by
      rw [toMWG_expProd, toMWG_r]
      exact max_le (hD.mean_mem hm.1 hm.2).2 hD.θH_pos.le
  constructor
  · rintro ⟨e, he, hL, hH⟩
    refine SigModel.violates_of_high hM he (fun m hm => ?_) ?_
    · rw [toMWG_θ, toMWG_c, θ_false]
      linarith [hmax m hm]
    · rw [toMWG_c, toMWG_θH]
      exact hH
  · rintro ⟨b, e, he, hv⟩
    have hge := eqPayoff_ge hD h
    by_cases hF : false ∈ D.toMWG.icSetEd (D.eqPayoff eS wS) e
    · have h1 := hv 0 ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 (lt_irrefl _), fun _ => hF⟩
      rw [toMWG_expProd, toMWG_r, mean_zero, max_eq_left hD.θL_pos.le, toMWG_θ, toMWG_c] at h1
      have := div_nonneg he (hD.θ_pos b).le
      linarith [hge b]
    · have hne : (D.toMWG.notEqDomEd (D.eqPayoff eS wS) e).Nonempty := by
        by_contra hne
        apply hF
        simp only [SigModel.icSetEd, hne, ↓reduceIte, Set.mem_univ]
      have hset : D.toMWG.icSetEd (D.eqPayoff eS wS) e =
          D.toMWG.notEqDomEd (D.eqPayoff eS wS) e := by
        simp only [SigModel.icSetEd, hne, ↓reduceIte]
      rw [hset] at hF
      have hdom : D.toMWG.EqDomEd (D.eqPayoff eS wS) e false := by
        by_contra hd
        exact hF hd
      have hT : true ∈ D.toMWG.icSetEd (D.eqPayoff eS wS) e := by
        obtain ⟨b', hb'⟩ := hne
        cases b'
        · exact absurd hb' (hset ▸ hF)
        · rw [hset]
          exact hb'
      have h1 := hv 1 ⟨⟨zero_le_one, le_rfl⟩, fun _ => hT, fun h0 => absurd h0 (lt_irrefl _)⟩
      have hdom1 := hdom 1 ⟨zero_le_one, le_rfl⟩
      rw [toMWG_expProd, toMWG_r, mean_one, max_eq_left hD.θH_pos.le, toMWG_θ,
        toMWG_c] at h1 hdom1
      rw [θ_false] at hdom1
      cases b
      · rw [θ_false] at h1
        linarith
      · exact ⟨e, he, hdom1, h1⟩

/-- **Example 246.1** (O&R, p. 246), (c) obtained through MWG: every PBE that survives the test
is the least-cost separating equilibrium (MWG's `education_IC_unique`, p. 471, with
`c(e, θ) = e/θ`, `r = 0`, `ẽ = θᴸ(θᴴ − θᴸ)`). -/
theorem example_246_1_c_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hn : ¬ D.FailsIntuitive eS wS) :
    eS false ≠ eS true ∧ eS false = 0 ∧ eS true = D.θL * (D.θH - D.θL) := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  have hunb : ∀ K, ∃ e, 0 ≤ e ∧ K ≤ D.toMWG.c e D.toMWG.θL := fun K =>
    ⟨|K| * D.θL, mul_nonneg (abs_nonneg K) hD.θL_pos.le, by
      rw [toMWG_c, toMWG_θL, mul_div_assoc, div_self hD.θL_pos.ne', mul_one]
      exact le_abs_self K⟩
  have hcet : D.toMWG.c (D.θL * (D.θH - D.θL)) D.toMWG.θL = D.toMWG.θH - D.toMWG.θL := by
    rw [toMWG_c, toMWG_θL, toMWG_θH, mul_div_cancel_left₀ _ hD.θL_pos.ne']
  exact SigModel.education_IC_unique hD.toMWG_valid rfl hunb
    (mul_nonneg hD.θL_pos.le hg.le) hcet (hD.isSpencePBE_iff.mp h).2
    (fun hv => hn ((failsIntuitive_iff_violatesIC hD h).mpr hv))

/-- **Example 246.1** (O&R, p. 246), (b) under MWG's reasonable beliefs (p. 458,
`refined_separating`, via Tirole's `claim_11_6_n_mwg`): in a separating PBE in which every
education above `θᴸ(θᴴ − θᴸ)` is attributed to `θᴴ`, `eᴴ = θᴸ(θᴴ − θᴸ)`. -/
theorem example_246_1_b_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true)
    (hμ : ∀ x, D.θL * (D.θH - D.θL) < x → μ x = 1) : eS true = D.θL * (D.θH - D.θL) :=
  claim_11_6_n_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt (hD.isSpencePBE_iff.mp h).2 hsep hμ

/-- **Example 246.1** (O&R, p. 246), (a) under MWG's reasonable beliefs (p. 458,
`pooling_eliminated`): in a pooling PBE in which every education above `θᴸ(θᴴ − θᴸ)` is
attributed to `θᴴ`, type `θᴴ` gets at least `θᴴ − θᴸ(θᴴ − θᴸ)/θᴴ`. (Unlike O&R's test, which is
relative to the equilibrium payoffs, this belief restriction eliminates pooling only when
`w* − e*/θᴴ` is below that bound.) -/
theorem example_246_1_a_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true)
    (hμ : ∀ x, D.θL * (D.θH - D.θL) < x → μ x = 1) :
    D.θH - D.θL * (D.θH - D.θL) / D.θH ≤ D.eqPayoff eS wS true := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  have hfun : (fun _ : Bool => eS true) = eS := by
    funext b
    cases b
    · exact hpool.symm
    · rfl
  have hred := (hD.isSpencePBE_iff.mp h).2
  rw [← hfun] at hred
  have := SigModel.pooling_eliminated hD.toMWG_valid (mul_nonneg hD.θL_pos.le hg.le) hred hμ
  rw [toMWG_c, toMWG_θH, hD.redPay_eq (h.belief _), ← (hD.isSpencePBE_iff.mp h).1 _
    (h.educ_nonneg true)] at this
  exact this

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Spence's model on a finite grid: Definition 232.1 and Exercise 238.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1, pp. 237-238
(Example 237.2 and Exercise 238.1).

Sequential equilibrium (Definitions 224.2 and 225.1) is defined only for finite games, and
Definition 232.1 (`IsPBE`) only for finite game forms, while Spence's game has a continuum of
educations and wages. We therefore discretise: finitely many education levels `Ed` (values
`ev`) and wages `Wg` (values `wv`).

* `gridGame D hD ev wv`: the discretised Spence game as a signaling game (`sigBEGOA`, two types
  of the worker, `tl` = `θᴸ` and `tr` = `θᴴ`, one type of the employer). `IsGridPBE` states the
  conditions of `IsSpencePBE` on the grid, and `grid_isPBE_iff` proves that, for pure strategies,
  they are exactly Definition 232.1 (`IsPBE`) for `gridGame` (through `sig_isPBE_iff`).
* `isGridPBE_of_isSpencePBE`: a PBE of the continuum game restricts to a PBE of every grid that
  contains its educations and the wages it pays on the grid.
* `grid_isSE`: a pure PBE of the grid game whose beliefs after educations chosen by no type are
  "type `θᴸ`" is a sequential equilibrium of the associated extensive game (Definition 225.1),
  along trembles in which type `θᴸ` and the employer tremble with probability `εₙ`, type `θᴴ`
  with `εₙ²` (uniformly over the alternatives): `isSeqEquilibrium_of_isPBE`.
* **Exercise 238.1** (`exercise_238_1`, `exercise_238_1_pooling`,
  `exercise_238_1_separating`, an instance `exercise_238_1_ex` on `exGrid`): the pooling and
  separating PBE of Example 237.2 (whose off-path beliefs are "type `θᴸ`") are sequential
  equilibria of every finite discretisation containing their education levels and wages.

## Departures

* The printed exercise asks for sequential equilibria of the continuum game, where they are
  not defined; we prove the statement on every finite grid containing the equilibrium values
  (docs/corrections.md).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology SpenceGame

/-! ### The discretised game -/

/-- The worker's type `t` as a Boolean (`tr` = `θᴴ` is `true`). -/
def ofT (t : exTypes 0) : Bool := decide ((t : ℕ) = 1)

/-- The worker's type with Boolean label `b`. -/
def toT (b : Bool) : exTypes 0 := if b then tr else tl

theorem ofT_tl : ofT tl = false := rfl

theorem ofT_tr : ofT tr = true := rfl

theorem ofT_toT (b : Bool) : ofT (toT b) = b := by
  cases b <;> rfl

/-- The priors of the discretised game: `pᴸ`, `pᴴ` for the worker, `1` for the employer. -/
noncomputable def spPrior (D : SpenceGame) : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then D.pH else D.pL) else 1

theorem spPrior_tl (D : SpenceGame) : spPrior D 0 tl = D.pL := rfl

theorem spPrior_tr (D : SpenceGame) : spPrior D 0 tr = D.pH := rfl

theorem spPrior_one (D : SpenceGame) (t : exTypes 1) : spPrior D 1 t = 1 := rfl

theorem spPrior_pos {D : SpenceGame} (hD : D.Valid) : ∀ i t, 0 < spPrior D i t := by
  intro i t
  unfold spPrior
  by_cases hi : (i : ℕ) = 0
  · by_cases ht : (t : ℕ) = 1
    · simp only [hi, ht, ↓reduceIte]
      exact hD.pH_pos
    · simp only [hi, ht, ↓reduceIte]
      exact hD.pL_pos
  · simp only [hi, ↓reduceIte]
    exact one_pos

theorem spPrior_sum {D : SpenceGame} (hD : D.Valid) : ∀ i, ∑ t, spPrior D i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, spPrior_tl, spPrior_tr]
    exact hD.sum
  · rw [sum_ex1]
    rfl

variable {Ed Wg : Type*}

/-- The payoffs of the discretised game: the worker's `w − e/θ`, the employer's `−(w − θ)²`. -/
noncomputable def gridU (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    Fin 2 → exTypes 0 → Ed → Wg → ℝ :=
  fun i t m r => if (i : ℕ) = 0 then D.workerPay (ofT t) (ev m) (wv r)
    else D.empPay (ofT t) (wv r)

theorem gridU_zero (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (t : exTypes 0) (m : Ed)
    (r : Wg) : gridU D ev wv 0 t m r = D.workerPay (ofT t) (ev m) (wv r) := rfl

theorem gridU_one (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (t : exTypes 0) (m : Ed)
    (r : Wg) : gridU D ev wv 1 t m r = D.empPay (ofT t) (wv r) := rfl

/-- **Example 237.2** on a grid (O&R, pp. 237-238): the signaling game (claim 12.3.p) in which
the worker chooses an education level in `Ed` (value `ev m`) and the employer a wage in `Wg`
(value `wv r`). -/
noncomputable def gridGame (D : SpenceGame) (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    BEGOA (sigForm Ed Wg).toSimultaneous exTypes :=
  sigBEGOA Ed Wg (spPrior D) (spPrior_pos hD) (spPrior_sum hD) (gridU D ev wv)

theorem gridGame_prior (D : SpenceGame) (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    (gridGame D hD ev wv).prior = spPrior D := rfl

/-- The employer's belief after `m` as a distribution on the worker's types (`µ(m)` on `θᴴ`). -/
def gridBel (μ : Ed → ℝ) : Ed → exTypes 0 → ℝ :=
  fun m t => if (t : ℕ) = 1 then μ m else 1 - μ m

theorem gridBel_tl (μ : Ed → ℝ) (m : Ed) : gridBel μ m tl = 1 - μ m := rfl

theorem gridBel_tr (μ : Ed → ℝ) (m : Ed) : gridBel μ m tr = μ m := rfl

variable [DecidableEq Ed] (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (eS : Bool → Ed)
  (wS : Ed → Wg) (μ : Ed → ℝ) in
/-- **Example 237.2** with **Definition 232.1** (O&R, pp. 232-233, 237-238) on a grid: the
conditions of `IsSpencePBE` with educations in `Ed` and wages in `Wg`. -/
structure SpenceGame.IsGridPBE : Prop where
  belief : ∀ m, 0 ≤ μ m ∧ μ m ≤ 1
  sender : ∀ b m, D.workerPay b (ev m) (wv (wS m)) ≤ D.workerPay b (ev (eS b)) (wv (wS (eS b)))
  receiver : ∀ m r, D.expPay (μ m) (wv r) ≤ D.expPay (μ m) (wv (wS m))
  bayes : ∀ m, (∃ b, eS b = m) →
    μ m * ((if eS false = m then D.pL else 0) + (if eS true = m then D.pH else 0)) =
      if eS true = m then D.pH else 0

theorem expPay_gridBel (D : SpenceGame) (μ : Ed → ℝ) (m : Ed) (w : ℝ) :
    ∑ t, gridBel μ m t * D.empPay (ofT t) w = D.expPay (μ m) w := by
  rw [sum_ex0, gridBel_tl, gridBel_tr, ofT_tl, ofT_tr]
  unfold expPay
  ring

variable [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg]

/-- **Definition 232.1 on the grid** (O&R, pp. 232-233). For pure strategies (the education
`eS(θ)` of each type, the wage `wS(m)` after each education) with the beliefs `µ(m)` after each
education, the conditions `IsGridPBE` are exactly O&R's perfect Bayesian equilibrium (`IsPBE`)
of the discretised Spence game. -/
theorem grid_isPBE_iff {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    (eS : Bool → Ed) (wS : Ed → Wg) (μ : Ed → ℝ) :
    IsPBE (gridGame D hD ev wv) sigForm_finite (sigPure (fun t => eS (ofT t)) wS)
        (sigBel (spPrior D) (gridBel μ)) ↔ D.IsGridPBE ev wv eS wS μ := by
  refine (sig_isPBE_iff (spPrior D) (spPrior_pos hD) (spPrior_sum hD) (gridU D ev wv)
    (fun t => eS (ofT t)) wS (gridBel μ)).trans ?_
  unfold MWG.AdverseSelection.SignalingGame.IsPBE
  constructor
  · rintro ⟨hs, hb, hr⟩
    refine ⟨fun m => ?_, fun b m => ?_, fun m r => ?_, fun m ⟨b, hbm⟩ => ?_⟩
    · obtain ⟨h0, -, -⟩ := (hr m).1
      have h1 := h0 tl
      have h2 := h0 tr
      rw [gridBel_tl] at h1
      rw [gridBel_tr] at h2
      exact ⟨h2, by linarith⟩
    · have h1 := hs (toT b) m
      simp only [toMWG13, gridU_zero, ofT_toT] at h1
      exact h1
    · have h1 := (hr m).2 () r
      simp only [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13, gridU_one,
        update_self] at h1
      rw [expPay_gridBel, expPay_gridBel] at h1
      exact h1
    · have h1 := hb m tr ⟨toT b, by simp only [ofT_toT]; exact hbm⟩
      rw [Finset.sum_filter, sum_ex0] at h1
      by_cases hF : eS false = m <;> by_cases hT : eS true = m <;>
        simp only [hF, hT, ofT_tl, ofT_tr, gridBel_tr, spPrior_tl, spPrior_tr, ↓reduceIte]
          at h1 ⊢ <;> linarith
  · rintro ⟨hμ, hs, hr, hb⟩
    refine ⟨fun t m => ?_, fun a t ⟨t', ht'⟩ => ?_, fun m => ⟨⟨fun t => ?_, ?_,
      fun _ _ => Set.mem_univ _⟩, fun j r => ?_⟩⟩
    · simp only [toMWG13, gridU_zero]
      exact hs (ofT t) m
    · have hB := hb a ⟨ofT t', ht'⟩
      rw [Finset.sum_filter, sum_ex0]
      rcases ex0_cases t with rfl | rfl <;>
        by_cases hF : eS false = a <;> by_cases hT : eS true = a <;>
        simp only [hF, hT, ofT_tl, ofT_tr, gridBel_tl, gridBel_tr, spPrior_tl, spPrior_tr,
          ↓reduceIte] at hB ⊢ <;> linarith [hD.sum]
    · rcases ex0_cases t with rfl | rfl
      · rw [gridBel_tl]
        linarith [(hμ m).2]
      · rw [gridBel_tr]
        exact (hμ m).1
    · rw [sum_ex0, gridBel_tl, gridBel_tr]
      ring
    · cases j
      simp only [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13, gridU_one,
        update_self]
      rw [expPay_gridBel, expPay_gridBel]
      exact hr m r

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Wg] in
/-- **Example 237.2 on a grid**: a PBE of the continuum game (`IsSpencePBE`) restricts to a PBE of
every grid whose education values (`ev`, injective, nonnegative) contain the two educations
chosen and whose wages contain the wage paid after every education of the grid. -/
theorem isGridPBE_of_isSpencePBE {D : SpenceGame} {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m)
    (hinj : Injective ev) (eG : Bool → Ed) (heG : ∀ b, ev (eG b) = eS b) (wG : Ed → Wg)
    (hwG : ∀ m, wv (wG m) = wS (ev m)) : D.IsGridPBE ev wv eG wG fun m => μ (ev m) := by
  refine ⟨fun m => h.belief (ev m), fun b m => ?_, fun m r => ?_, fun m ⟨b, hb⟩ => ?_⟩
  · rw [hwG, hwG, heG]
    exact h.sender b (ev m) (hev m)
  · rw [hwG]
    exact h.receiver (ev m) (hev m) (wv r)
  · have hiff : ∀ b', eG b' = m ↔ eS b' = ev m := fun b' => by
      rw [← heG b']
      exact hinj.eq_iff.symm
    have h1 := h.bayes (ev m) ⟨b, by rw [← heG b, hb]⟩
    by_cases hF : eG false = m <;> by_cases hT : eG true = m
    · have hF' := (hiff false).mp hF
      have hT' := (hiff true).mp hT
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · have hF' := (hiff false).mp hF
      have hT' : ¬ eS true = ev m := fun e => hT ((hiff true).mpr e)
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · have hF' : ¬ eS false = ev m := fun e => hF ((hiff false).mpr e)
      have hT' := (hiff true).mp hT
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · exact absurd hb (by cases b <;> assumption)

/-! ### Trembles -/

/-- The tremble weight: `ε²` for type `θᴴ` of the worker, `ε` for type `θᴸ` and the employer. -/
noncomputable def trW (ε : ℝ) (j : Fin 2) (t : exTypes j) : ℝ :=
  if (t : ℕ) = 1 then ε ^ 2 else ε

theorem trW_tl (ε : ℝ) : trW ε 0 tl = ε := rfl

theorem trW_tr (ε : ℝ) : trW ε 0 tr = ε ^ 2 := rfl

theorem trW_pos {ε : ℝ} (hε : 0 < ε) (j : Fin 2) (t : exTypes j) : 0 < trW ε j t := by
  by_cases ht : (t : ℕ) = 1
  · simp only [trW, ht, ↓reduceIte]
    positivity
  · simp only [trW, ht, ↓reduceIte]
    exact hε

theorem trW_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (j : Fin 2) (t : exTypes j) :
    trW ε j t ≤ 1 := by
  by_cases ht : (t : ℕ) = 1
  · simp only [trW, ht, ↓reduceIte]
    nlinarith
  · simp only [trW, ht, ↓reduceIte]
    exact hε1

theorem trW_tendsto (j : Fin 2) (t : exTypes j) :
    Tendsto (fun n => trW (barEps n) j t) atTop (𝓝 0) := by
  by_cases hc : (t : ℕ) = 1
  · simp only [trW, hc, ↓reduceIte]
    simpa using barEps_tendsto.pow 2
  · simp only [trW, hc, ↓reduceIte]
    exact barEps_tendsto

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The uniform distribution over the worker's educations (`j = 0`) or the employer's wages. -/
noncomputable def trU (j : Fin 2) (x : Ed ⊕ Wg) : ℝ :=
  if (j : ℕ) = 0 then Sum.elim (fun _ => 1 / (Fintype.card Ed : ℝ)) (fun _ => 0) x
  else Sum.elim (fun _ => 0) (fun _ => 1 / (Fintype.card Wg : ℝ)) x

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_zero_inl (m : Ed) :
    trU (Wg := Wg) 0 (Sum.inl m) = 1 / (Fintype.card Ed : ℝ) := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_zero_inr (r : Wg) : trU (Ed := Ed) 0 (Sum.inr r) = 0 := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_one_inl (m : Ed) : trU (Wg := Wg) 1 (Sum.inl m) = 0 := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_one_inr (r : Wg) :
    trU (Ed := Ed) 1 (Sum.inr r) = 1 / (Fintype.card Wg : ℝ) := rfl

/-- A mixture `(1 − d)s + dg` of behavioral strategies is a behavioral strategy. -/
theorem isBehav_mix {N X : Type*} {B : N → Type*} [∀ j, Fintype (B j)]
    {F : SimultaneousGameForm N X B} {i : N} {s g : List X → B i → ℝ}
    (hs : IsBehavStrategy F i s) (hg : IsBehavStrategy F i g) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : IsBehavStrategy F i (fun h b => (1 - d) * s h b + d * g h b) := by
  intro h hn hi
  dsimp only
  obtain ⟨s0, s1, s2⟩ := hs h hn hi
  obtain ⟨g0, g1, g2⟩ := hg h hn hi
  refine ⟨fun b => add_nonneg (mul_nonneg (by linarith) (s0 b)) (mul_nonneg hd0 (g0 b)),
    fun b hb => by rw [s1 b hb, g1 b hb]; ring, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s2, g2]
  ring

omit [DecidableEq Ed] [DecidableEq Wg] in
/-- The uniform trembles are behavioral strategies. -/
theorem trU_behav (j : Fin 2) :
    IsBehavStrategy (sigForm Ed Wg).toSimultaneous j (fun _ x => trU j x) := by
  intro h hn hj
  dsimp only
  rw [mem_players_toSimultaneous] at hj
  have hE : (Fintype.card Ed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW : (Fintype.card Wg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rcases x with m | r
      · rw [trU_zero_inl]
        positivity
      · exact le_of_eq (trU_zero_inr r).symm
    · rcases x with m | r
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩))) hx
      · exact trU_zero_inr r
    · rw [Fintype.sum_sum_type]
      simp only [trU_zero_inl, trU_zero_inr, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hE
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rcases x with m' | r
      · exact le_of_eq (trU_one_inl m').symm
      · rw [trU_one_inr]
        positivity
    · rcases x with m' | r
      · exact trU_one_inl m'
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩))) hx
    · rw [Fintype.sum_sum_type]
      simp only [trU_one_inl, trU_one_inr, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hW

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The trembles `σⁿ = (1 − δₙ)σ + δₙ·uniform` with `δₙ = εₙ²` for type `θᴴ` and `εₙ`
otherwise (`εₙ = barEps n`). -/
noncomputable def gridTr (σ : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ) (n : ℕ) :
    (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ :=
  fun j t h x => (1 - trW (barEps n) j t) * σ j t h x + trW (barEps n) j t * trU j x

theorem gridTr_behav (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (j : Fin 2)
    (t : exTypes j) :
    IsBehavStrategy (sigForm Ed Wg).toSimultaneous j (gridTr (sigPure aS wS) n j t) := by
  exact isBehav_mix (sigPure_behav aS wS j t) (trU_behav j) (trW_pos (barEps_pos n) j t).le
    (trW_le_one (barEps_pos n) (by linarith [barEps_le n]) j t)

theorem gridTr_pos (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (j : Fin 2) (t : exTypes j)
    (h : List (Ed ⊕ Wg)) (x : Ed ⊕ Wg) (hn : (sigForm Ed Wg).IsNonterminal h)
    (hp : (sigForm Ed Wg).player h = j) (hx : h ++ [x] ∈ (sigForm Ed Wg).H) :
    0 < gridTr (sigPure aS wS) n j t h x := by
  have hσ := sigPure_behav aS wS j t h hn ((mem_players_toSimultaneous _).mpr hp.symm)
  have hE : (0 : ℝ) < Fintype.card Ed := Nat.cast_pos.mpr Fintype.card_pos
  have hW : (0 : ℝ) < Fintype.card Wg := Nat.cast_pos.mpr Fintype.card_pos
  have hU : 0 < trU j x := by
    rcases sigForm_append_mem.mp hx with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hp
      subst hp
      rw [trU_zero_inl]
      positivity
    · rw [sigForm_player_cons] at hp
      subst hp
      rw [trU_one_inr]
      positivity
  have hw := trW_pos (barEps_pos n) j t
  have hw1 := trW_le_one (barEps_pos n) (by linarith [barEps_le n]) j t
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hσ.1 x)) (mul_pos hw hU)

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem gridTr_conv (σ : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ)
    (j : Fin 2) (t : exTypes j) (h : List (Ed ⊕ Wg)) (x : Ed ⊕ Wg) :
    Tendsto (fun n => gridTr σ n j t h x) atTop (𝓝 (σ j t h x)) := by
  have hd := trW_tendsto j t
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul
    (tendsto_const_nhds (x := σ j t h x))).add
    (hd.mul (tendsto_const_nhds (x := trU j x)))
  rw [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

omit [Nonempty Ed] [Nonempty Wg] in
/-- The trembled probability of the message `m` for type `t`. -/
theorem gridTr_msg (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (t : exTypes 0) (m : Ed) :
    gridTr (sigPure aS wS) n 0 t [] (Sum.inl m) =
      (1 - trW (barEps n) 0 t) * (if aS t = m then 1 else 0) +
        trW (barEps n) 0 t * (1 / (Fintype.card Ed : ℝ)) := by
  unfold gridTr
  rw [sigPure_zero, trU_zero_inl]
  by_cases hm : aS t = m
  · simp only [hm, ↓reduceIte]
  · have : ¬ (Sum.inl m : Ed ⊕ Wg) = Sum.inl (aS t) := fun e => hm (Sum.inl_injective e).symm
    simp only [hm, this, ↓reduceIte]

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The likelihood of the history `(m)` for type `t` of the worker. -/
theorem grid_like (σ' : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ)
    (t : exTypes 0) (m : Ed) :
    typeLikelihood (sigForm Ed Wg).toSimultaneous σ' 0 t [Sum.inl m] = σ' 0 t [] (Sum.inl m) := by
  have hp : (0 : Fin 2) ∈ (sigForm Ed Wg).toSimultaneous.players [] :=
    (mem_players_toSimultaneous _).mpr rfl
  have h1 := typeLikelihood_append (sigForm Ed Wg).toSimultaneous σ' 0 t [] (Sum.inl m)
  rw [List.nil_append] at h1
  have h0 : typeLikelihood (sigForm Ed Wg).toSimultaneous σ' 0 t [] = 1 := by
    simp only [typeLikelihood, likeFrom]
  rw [h1, h0, one_mul]
  exact ite_eq_left_of_eq_true _ _ (eq_true hp)

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The posterior about the worker after `(m)`: `pₜLₜ / (pᴸL_L + pᴴL_H)`. -/
theorem grid_post {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    (σ' : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ) (m : Ed) (t : exTypes 0) :
    typePosterior (gridGame D hD ev wv) σ' 0 [Sum.inl m] t =
      spPrior D 0 t * σ' 0 t [] (Sum.inl m) /
        (D.pL * σ' 0 tl [] (Sum.inl m) + D.pH * σ' 0 tr [] (Sum.inl m)) := by
  have hmem : [Sum.inl m] ∈ (sigForm Ed Wg).H := Or.inr (Or.inl ⟨m, rfl⟩)
  rw [typePosterior_of_mem _ _ hmem, sum_ex0]
  simp only [typeWeight, grid_like, gridGame_prior, spPrior_tl, spPrior_tr]

/-- A sequence `(1 − dₙ)I + dₙc` with `dₙ → 0` tends to `I`. -/
theorem trem_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (I c : ℝ) :
    Tendsto (fun n => (1 - d n) * I + d n * c) atTop (𝓝 I) := by
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul (tendsto_const_nhds (x := I))).add
    (hd.mul (tendsto_const_nhds (x := c)))
  rw [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

/-- Limits of posteriors `q aₙ / (q aₙ + r bₙ)`. -/
theorem post_lim_L {a b : ℕ → ℝ} {A B q r v : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hne : q * A + r * B ≠ 0) (hv : q * A / (q * A + r * B) = v) :
    Tendsto (fun n => q * a n / (q * a n + r * b n)) atTop (𝓝 v) :=
  hv ▸ (tendsto_const_nhds.mul ha).div ((tendsto_const_nhds.mul ha).add
    (tendsto_const_nhds.mul hb)) hne

/-- Limits of posteriors `r bₙ / (q aₙ + r bₙ)`. -/
theorem post_lim_H {a b : ℕ → ℝ} {A B q r v : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hne : q * A + r * B ≠ 0) (hv : r * B / (q * A + r * B) = v) :
    Tendsto (fun n => r * b n / (q * a n + r * b n)) atTop (𝓝 v) :=
  hv ▸ (tendsto_const_nhds.mul hb).div ((tendsto_const_nhds.mul ha).add
    (tendsto_const_nhds.mul hb)) hne

/-- The posteriors of the trembles converge to the equilibrium beliefs, when every education
chosen by no type is believed to come from type `θᴸ`. -/
theorem grid_post_tendsto {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    {eS : Bool → Ed} {wS : Ed → Wg} {μ : Ed → ℝ} (hP : D.IsGridPBE ev wv eS wS μ)
    (hoff : ∀ m, (∀ b, eS b ≠ m) → μ m = 0) :
    ∀ (j : Fin 2) (h : List (Ed ⊕ Wg)) (t : exTypes j), (sigForm Ed Wg).IsNonterminal h →
      Tendsto (fun n => typePosterior (gridGame D hD ev wv)
        (gridTr (sigPure (fun t => eS (ofT t)) wS) n) j h t) atTop
        (𝓝 (sigBel (spPrior D) (gridBel μ) j h t)) := by
  have hpL := hD.pL_pos
  have hpH := hD.pH_pos
  have hs := hD.sum
  intro j h t hn
  rcases fin_two_cases j with rfl | rfl
  · rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
    · simp only [typePosterior_nil, sigBel_zero_nil]
      exact tendsto_const_nhds
    · rw [sigBel_zero_msg]
      have hε := barEps_tendsto
      have hε2 : Tendsto (fun n => barEps n ^ 2) atTop (𝓝 0) := by
        simpa using barEps_tendsto.pow 2
      simp only [grid_post, gridTr_msg, trW_tl, trW_tr, ofT_tl, ofT_tr]
      set c : ℝ := 1 / (Fintype.card Ed : ℝ) with hc
      have hc0 : 0 < c := by
        rw [hc]
        exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      by_cases hL : eS false = m <;> by_cases hH : eS true = m
      · have hb := hP.bayes m ⟨true, hH⟩
        simp only [hL, hH, ↓reduceIte, hs, mul_one] at hb
        have hne : D.pL * 1 + D.pH * 1 ≠ 0 := by
          rw [mul_one, mul_one, hs]
          exact one_ne_zero
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 1 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tl, hb, mul_one, mul_one, hs, div_one]; linarith)
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 1 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tr, hb, mul_one, mul_one, hs, div_one])
      · have hb := hP.bayes m ⟨false, hL⟩
        simp only [hL, hH, ↓reduceIte, add_zero] at hb
        have hμ : μ m = 0 := by
          rcases mul_eq_zero.mp hb with h0 | h0
          · exact h0
          · linarith
        have hne : D.pL * 1 + D.pH * 0 ≠ 0 := by
          rw [mul_one, mul_zero, add_zero]
          exact hpL.ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 1 c) (trem_tendsto hε2 0 c) hne
            (by rw [gridBel_tl, hμ, mul_one, mul_zero, add_zero, div_self hpL.ne', sub_zero])
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 1 c) (trem_tendsto hε2 0 c) hne
            (by rw [gridBel_tr, hμ, mul_zero, zero_div])
      · have hb := hP.bayes m ⟨true, hH⟩
        simp only [hL, hH, ↓reduceIte, zero_add] at hb
        have hμ : μ m = 1 := by
          have h2 : (μ m - 1) * D.pH = 0 := by linarith
          rcases mul_eq_zero.mp h2 with h3 | h3
          · linarith
          · linarith
        have hne : D.pL * 0 + D.pH * 1 ≠ 0 := by
          rw [mul_one, mul_zero, zero_add]
          exact hpH.ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 0 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tl, hμ, mul_zero, zero_div, sub_self])
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 0 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tr, hμ, mul_one, mul_zero, zero_add, div_self hpH.ne'])
      · have hμ : μ m = 0 := hoff m fun b => by cases b <;> assumption
        have hε0 := barEps_pos
        have hne : D.pL * 1 + D.pH * 0 ≠ 0 := by
          rw [mul_one, mul_zero, add_zero]
          exact hpL.ne'
        have h1 : ∀ n, D.pL * 1 + D.pH * barEps n ≠ 0 := fun n =>
          (show (0 : ℝ) < D.pL * 1 + D.pH * barEps n by nlinarith [hε0 n]).ne'
        have h2 : ∀ n, D.pL * (barEps n * c) + D.pH * (barEps n ^ 2 * c) ≠ 0 := fun n =>
          (show (0 : ℝ) < D.pL * (barEps n * c) + D.pH * (barEps n ^ 2 * c) by
            nlinarith [mul_pos (hε0 n) hc0, mul_pos (pow_pos (hε0 n) 2) hc0]).ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte, mul_zero, zero_add]
          refine Tendsto.congr (fun n => ?_)
            (post_lim_L (a := fun _ => 1) (b := barEps) tendsto_const_nhds hε hne
              (show D.pL * 1 / (D.pL * 1 + D.pH * 0) = gridBel μ m tl by
                rw [gridBel_tl, hμ, mul_one, mul_zero, add_zero, div_self hpL.ne', sub_zero]))
          rw [div_eq_div_iff (h1 n) (h2 n)]
          ring
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte, mul_zero, zero_add]
          refine Tendsto.congr (fun n => ?_)
            (post_lim_H (a := fun _ => 1) (b := barEps) tendsto_const_nhds hε hne
              (show D.pH * 0 / (D.pL * 1 + D.pH * 0) = gridBel μ m tr by
                rw [gridBel_tr, hμ, mul_zero, zero_div]))
          rw [div_eq_div_iff (h1 n) (h2 n)]
          ring
  · have hh : h ∈ (sigForm Ed Wg).H := hn.1
    have hone : ∀ n, typePosterior (gridGame D hD ev wv)
        (gridTr (sigPure (fun t => eS (ofT t)) wS) n) 1 h t = 1 := by
      intro n
      have hL : ∀ t', 0 < typeLikelihood (sigForm Ed Wg).toSimultaneous
          (gridTr (sigPure (fun t => eS (ofT t)) wS) n) 1 t' h :=
        fun t' => typeLikelihood_pos _ 1 t'
          (fun h' x hn' hp hx => gridTr_pos _ wS n 1 t' h' x hn' hp hx) h hh
      have hs1 := sum_typePosterior (gridGame D hD ev wv) _ hh
        (sum_typeWeight_pos (gridGame D hD ev wv) _ hL)
      rw [sum_ex1, ← ex1_eq t] at hs1
      exact hs1
    simp only [hone, sigBel_one, spPrior_one]
    exact tendsto_const_nhds

/-- **A pure PBE of the discretised Spence game is a sequential equilibrium** (Definition 225.1
of the associated game) when every education chosen by no type is believed to come from type
`θᴸ` (as in all the equilibria described in Example 237.2). -/
theorem grid_isSE {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    {eS : Bool → Ed} {wS : Ed → Wg} {μ : Ed → ℝ} (hP : D.IsGridPBE ev wv eS wS μ)
    (hoff : ∀ m, (∀ b, eS b ≠ m) → μ m = 0) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv) (sigPure (fun t => eS (ofT t)) wS))
      (prodBelief (gridGame D hD ev wv) (sigBel (spPrior D) (gridBel μ))) :=
  isSeqEquilibrium_of_isPBE (gridGame D hD ev wv) sigForm_finite
    ((grid_isPBE_iff hD ev wv eS wS μ).mpr hP) (gridTr (sigPure (fun t => eS (ofT t)) wS))
    (fun n j t => gridTr_behav _ wS n j t)
    (fun n j t h x hn hp hx => gridTr_pos _ wS n j t h x hn hp hx)
    (gridTr_conv _) (grid_post_tendsto hD ev wv hP hoff)

/-! ### Exercise 238.1 -/

/-- **Exercise 238.1** (O&R, p. 238), corrected (sequential equilibrium is defined only for
finite games). Let `(eS, wS, µ)` be a PBE of the Spence game in which every education chosen by
no type is attributed to type `θᴸ` (as in all the equilibria of Example 237.2). On every finite
grid of educations (`ev` injective, nonnegative) containing the two educations chosen (`eG`)
and of wages containing the wages paid (`wG`), the restricted profile is a PBE (Definition
232.1) and its assessment is a sequential equilibrium (Definition 225.1) of the associated
extensive game. -/
theorem exercise_238_1 {D : SpenceGame} (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) (hoff : ∀ e, (∀ b, eS b ≠ e) → μ e = 0)
    {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m) (hinj : Injective ev) (eG : Bool → Ed)
    (heG : ∀ b, ev (eG b) = eS b) (wG : Ed → Wg) (hwG : ∀ m, wv (wG m) = wS (ev m)) :
    IsPBE (gridGame D hD ev wv) sigForm_finite (sigPure (fun t => eG (ofT t)) wG)
        (sigBel (spPrior D) (gridBel fun m => μ (ev m))) ∧
      IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
        (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
        (assocPayoff (gridGame D hD ev wv))
        (assocProfile (gridGame D hD ev wv) (sigPure (fun t => eG (ofT t)) wG))
        (prodBelief (gridGame D hD ev wv) (sigBel (spPrior D) (gridBel fun m => μ (ev m)))) := by
  have hP := isGridPBE_of_isSpencePBE h wv hev hinj eG heG wG hwG
  have hoff' : ∀ m, (∀ b, eG b ≠ m) → μ (ev m) = 0 := fun m hm =>
    hoff (ev m) fun b e => hm b (hinj (by rw [heG b, e]))
  exact ⟨(grid_isPBE_iff hD ev wv eG wG _).mpr hP, grid_isSE hD ev wv hP hoff'⟩

/-- **Exercise 238.1** (O&R, p. 238), the pooling equilibria: for `0 ≤ e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, on
every finite grid containing `e*` (education `mS`) and the wages `θᴸ` (`wL`) and `w*` (`wW`), the
pooling profile of Example 237.2 (wage `w*` after `e*`, `θᴸ` otherwise) is a sequential
equilibrium of the associated game. -/
theorem exercise_238_1_pooling {D : SpenceGame} (hD : D.Valid) {e : ℝ} (he : 0 ≤ e)
    (hb : e ≤ D.θL * D.pH * (D.θH - D.θL)) {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m)
    (hinj : Injective ev) (mS : Ed) (hmS : ev mS = e) (wL wW : Wg) (hwL : wv wL = D.θL)
    (hwW : wv wW = D.wStar) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv)
        (sigPure (fun _ => mS) fun m => if m = mS then wW else wL))
      (prodBelief (gridGame D hD ev wv)
        (sigBel (spPrior D) (gridBel fun m => if ev m = e then D.pH else 0))) := by
  refine (exercise_238_1 hD (example_237_2_pooling_support hD he hb) (fun x hx => ?_) wv hev
    hinj (fun _ => mS) (fun _ => hmS) (fun m => if m = mS then wW else wL) (fun m => ?_)).2
  · have hne : x ≠ e := fun hxe => hx true hxe.symm
    simp only [hne, ↓reduceIte]
  · by_cases hm : m = mS
    · simp only [hm, hmS, hwW, ↓reduceIte]
    · have hne : ev m ≠ e := fun hme => hm (hinj (by rw [hme, hmS]))
      simp only [hm, hne, hwL, ↓reduceIte]

/-- **Exercise 238.1** (O&R, p. 238), the separating equilibria: for
`θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`, on every finite grid containing `0` (education `m0`) and `eᴴ`
(`mH`) and the wages `θᴸ` (`wL`) and `θᴴ` (`wH`), the separating profile of Example 237.2 (wage
`θᴴ` after `eᴴ`, `θᴸ` otherwise) is a sequential equilibrium of the associated game. -/
theorem exercise_238_1_separating {D : SpenceGame} (hD : D.Valid) {eH : ℝ}
    (h1 : D.θL * (D.θH - D.θL) ≤ eH) (h2 : eH ≤ D.θH * (D.θH - D.θL)) {ev : Ed → ℝ}
    (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m) (hinj : Injective ev) (m0 mH : Ed) (hm0 : ev m0 = 0)
    (hmH : ev mH = eH) (wL wH : Wg) (hwL : wv wL = D.θL) (hwH : wv wH = D.θH) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv)
        (sigPure (fun t => if ofT t then mH else m0) fun m => if m = mH then wH else wL))
      (prodBelief (gridGame D hD ev wv)
        (sigBel (spPrior D) (gridBel fun m => if ev m = eH then 1 else 0))) := by
  refine (exercise_238_1 hD (example_237_2_separating_support hD h1 h2) (fun x hx => ?_) wv hev
    hinj (fun b => if b then mH else m0) (fun b => ?_) (fun m => if m = mH then wH else wL)
    (fun m => ?_)).2
  · have hne : x ≠ eH := fun hxe => hx true (by simp only [↓reduceIte]; exact hxe.symm)
    simp only [hne, ↓reduceIte]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hm0]
    · simp only [↓reduceIte, hmH]
  · by_cases hm : m = mH
    · simp only [hm, hmH, hwH, ↓reduceIte]
    · have hne : ev m ≠ eH := fun hme => hm (hinj (by rw [hme, hmH]))
      simp only [hm, hne, hwL, ↓reduceIte]

/-- The grid of `exercise_238_1_ex`: educations `{0, 1}` (`false`, `true`) and wages `{1, 2}`
in the game `SpenceGame.ex`. -/
noncomputable def exGrid : BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  gridGame ex ex_valid (fun b : Bool => if b then 1 else 0) (fun b : Bool => if b then 2 else 1)

/-- The least-cost separating profile on `exGrid`: type `θᴸ` chooses education `0`, type `θᴴ`
education `1`; the wage is `2` after `1` and `1` after `0`. -/
def exGridσ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  sigPure (fun t => if ofT t then true else false) fun m => if m = true then true else false

/-- The beliefs on `exGrid`: type `θᴴ` after education `1`, type `θᴸ` after `0`. -/
noncomputable def exGridμ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ :=
  sigBel (spPrior ex) (gridBel fun m => if (if m then (1 : ℝ) else 0) = 1 then 1 else 0)

/-- **Exercise 238.1** (O&R, p. 238), an instance: in `SpenceGame.ex` (`θᴸ = 1`, `θᴴ = 2`,
`pᴸ = pᴴ = 1/2`), on the grid of educations `{0, 1}` and wages `{1, 2}`, the least-cost
separating equilibrium (`eᴴ = 1`) is a sequential equilibrium of the associated game. -/
theorem exercise_238_1_ex :
    IsSeqEquilibrium (assocForm exGrid) (assoc_finite exGrid sigForm_finite) (assoc_h0 exGrid)
      (assocPayoff exGrid) (assocProfile exGrid exGridσ) (prodBelief exGrid exGridμ) :=
  exercise_238_1_separating ex_valid (eH := 1) (by norm_num [ex]) (by norm_num [ex])
    (fun b : Bool => if b then 2 else 1) (fun m => by cases m <;> norm_num)
    (fun a b hab => by cases a <;> cases b <;> first | rfl | norm_num at hab) false true
    (by norm_num) (by norm_num) false true (by norm_num [ex]) (by norm_num [ex])

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The perturbed chain-store game (Example 239.1): definitions and the value recursion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.2 (pp. 238-243).

* **The game** (Example 239.1). The game form is project 05's `chainStoreForm K` (§6.5.1: the
  per-period outcomes are flattened into actions, `Out ↦ [false]`, `(In, c) ↦ [true, c]`,
  `c = true` meaning `C`; `none` is the chain-store, `some k` the book's challenger `k + 1`).
  Types `kwTypes K` (`Θ_CS = Fin 2`, `0` regular, `1` tough; every `Θ_k` a singleton), prior
  `kwPrior` (`p_CS(T) = ε`), payoffs `kwPayoff` (sums of the per-period payoffs `kwEventCS`,
  `kwEventCh`; `kwPay_flatten_cs`, `kwPay_flatten_ch` give the book's formulas on `Q^K`),
  the parameters `KWParams` (`a > 1`, `0 < b < 1`, `0 < ε < 1`), the game `kwGame`.
* **The pair of Example 239.1.** The challengers' belief `kwBelief` (`µ_CS(h)(T)`, updated by
  `kwBelStep`), the regular chain-store's fighting probability `kwFightR`, the challengers'
  probability of `Out` (`kwOut`), the profile `kwσ` and the beliefs `kwμ`.
* **The regular and tough chain-store's continuation values** `kwContR` (before a challenger
  moves) and `kwContQ` (after an entry) under the pair, and the optimality of the prescribed
  responses (`kwContQ_opt`): these are the inductive step of Exercise 243.1, completed in
  `ORPerfectBayesian.ChainStorePBE`.
* **The analysis on pp. 240-243**: `claim_12_3_u` (payoff rankings), `claim_12_3_w`,
  `claim_12_3_aa` (belief transitions), `claim_12_3_x` (the path up to `k*`, with the printed
  parenthetical false for challenger `k* − 1`: `claim_12_3_x_printed_false`), `claim_12_3_y`
  (the fighting probability increases towards the graph), `claim_12_3_ab`, `claim_12_3_ad`
  (the fighting probability is `b` on the graph, below `b` below it, above `b` above it),
  `claim_12_3_ac` (the challenger's mixing makes the regular chain-store indifferent; its
  continuation value on the graph is `1`), `claim_12_3_ae` (the number of periods after the
  first entry is independent of `K` once `K ≥ n̄`; `claim_12_3_ae_printed_false`),
  `claim_12_3_t` (the unique SPE of the chain-store game, project 05's `claim_6_5_e`).

## Departures

* The first challenger to enter on the path, `k*`, is described by `kwIsKStar` (the book's
  "smallest `k` with `ε < b^{K−k+1}`"), indexed by the number `j* = k* − 1` of earlier periods;
  it exists iff `ε < b` (`kw_exists_kstar_iff`), which the book leaves implicit.
* The book's parenthetical on p. 241 (a challenger before `k*` who enters is fought by both
  types and the belief stays `ε`) is false for challenger `k* − 1`; the corrected statement
  holds for challengers `1, …, k* − 2` (`claim_12_3_x`, `claim_12_3_x_printed_false`). The
  challengers before `k*` stay out for sure except challenger `k* − 1` in the knife-edge case
  `ε = b^{K−k*+2}`, and the regular chain-store randomises after the entry of challenger `k*`
  only if `k* < K` (if `k* = K` it cooperates).
* "`K − k*` is independent of the length of the game" holds for `K ≥ n̄`, where
  `n̄ = max{n : bⁿ > ε}` (`claim_12_3_ae`); it is false in general (`claim_12_3_ae_printed_false`).
* "The chain-store's expected payoff 0 regardless of its future actions" (p. 243) is read as
  the regular chain-store's indifference between fighting and cooperating (`claim_12_3_ac`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.StrategicGames

/-! ### Parameters, types and priors -/

/-- The parameters of Example 239.1 (O&R, pp. 239-240): the chain-store's payoff `a > 1` when a
challenger stays out, a challenger's payoff `0 < b < 1` from accommodated entry, and the prior
probability `0 < ε < 1` that the chain-store is tough. -/
structure KWParams where
  /-- The chain-store's payoff in a period in which the challenger stays out. -/
  a : ℝ
  /-- A challenger's payoff from accommodated entry. -/
  b : ℝ
  /-- The prior probability that the chain-store is tough. -/
  ε : ℝ
  one_lt_a : 1 < a
  b_pos : 0 < b
  b_lt_one : b < 1
  ε_pos : 0 < ε
  ε_lt_one : ε < 1

/-- A concrete choice of the parameters: `a = 2`, `b = 1/2`, `ε = 1/10`. -/
noncomputable def kwEx : KWParams where
  a := 2
  b := 1 / 2
  ε := 1 / 10
  one_lt_a := by norm_num
  b_pos := by norm_num
  b_lt_one := by norm_num
  ε_pos := by norm_num
  ε_lt_one := by norm_num

/-- The type sets of Example 239.1: the chain-store (`none`) has the two types `0` (regular)
and `1` (tough), every challenger a single type. -/
abbrev kwTypes (K : ℕ) : Option (Fin K) → Type := fun i => Fin (cond i.isSome 1 2)

/-- The regular type `R` of the chain-store. -/
def kwR (K : ℕ) : kwTypes K none := ⟨0, by simp⟩

/-- The tough type `T` of the chain-store. -/
def kwT (K : ℕ) : kwTypes K none := ⟨1, by simp⟩

/-- The type profile in which the chain-store has type `t`. -/
def kwθ (K : ℕ) (t : kwTypes K none) : (i : Option (Fin K)) → kwTypes K i
  | none => t
  | some _ => ⟨0, by simp⟩

theorem kw_sum_cs (K : ℕ) (f : kwTypes K none → ℝ) : ∑ t, f t = f (kwR K) + f (kwT K) :=
  Fin.sum_univ_two f

theorem kw_sum_ch (K : ℕ) (k : Fin K) (f : kwTypes K (some k) → ℝ) :
    ∑ t, f t = f ⟨0, by simp⟩ :=
  Fin.sum_univ_one f

theorem kw_ch_eq {K : ℕ} {k : Fin K} (t t' : kwTypes K (some k)) : t = t' := by
  have h1 : t.val < 1 := t.isLt
  have h2 : t'.val < 1 := t'.isLt
  exact Fin.ext (by omega)

/-- A type profile is determined by the chain-store's type. -/
theorem kw_prof_ext {K : ℕ} {θ θ' : (i : Option (Fin K)) → kwTypes K i}
    (h : θ none = θ' none) : θ = θ' := by
  funext i
  rcases i with _ | k
  · exact h
  · exact kw_ch_eq _ _

theorem kwθ_none (K : ℕ) (t : kwTypes K none) : kwθ K t none = t := rfl

theorem kw_prof_eq_kwθ {K : ℕ} (θ : (i : Option (Fin K)) → kwTypes K i) :
    θ = kwθ K (θ none) :=
  kw_prof_ext rfl

/-- Type profiles correspond to the chain-store's types. -/
def kwProfEquiv (K : ℕ) : ((i : Option (Fin K)) → kwTypes K i) ≃ kwTypes K none where
  toFun θ := θ none
  invFun t := kwθ K t
  left_inv θ := (kw_prof_eq_kwθ θ).symm
  right_inv _ := rfl

theorem kw_cs_cases {K : ℕ} (t : kwTypes K none) : t = kwR K ∨ t = kwT K := by
  have ht : t.val < 2 := t.isLt
  rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem kwR_val (K : ℕ) : (kwR K).val = 0 := rfl

theorem kwT_val (K : ℕ) : (kwT K).val = 1 := rfl

/-- The prior of Example 239.1: `p_CS(T) = ε`, `p_CS(R) = 1 − ε`. -/
noncomputable def kwPrior (K : ℕ) (P : KWParams) : (i : Option (Fin K)) → kwTypes K i → ℝ :=
  fun i t => if i = none then (if t.val = 1 then P.ε else 1 - P.ε) else 1

/-! ### Payoffs -/

/-- Fold a real quantity along a chain-store history: starting from `init`, the action `x`
taken in the state `st` (project 05's `chainStorePos`) turns `v` into `f st v x`. -/
def kwFold (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool) : ℝ :=
  (h.foldl (fun p x => (chainStoreNext p.1 x, f p.1 p.2 x)) ((0, false), init)).2

theorem kwFold_fst (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool) :
    (h.foldl (fun p x => (chainStoreNext p.1 x, f p.1 p.2 x)) ((0, false), init)).1 =
      chainStorePos h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.foldl_append, chainStorePos_append_singleton, ← ih]
    rfl

theorem kwFold_nil (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) : kwFold f init [] = init := rfl

theorem kwFold_append_singleton (f : ℕ × Bool → ℝ → Bool → ℝ) (init : ℝ) (h : List Bool)
    (x : Bool) : kwFold f init (h ++ [x]) = f (chainStorePos h) (kwFold f init h) x := by
  unfold kwFold
  rw [List.foldl_append, ← kwFold_fst f init h]
  rfl

/-- The regular (`tough = false`) or tough chain-store's payoff from fighting an entrant. -/
noncomputable def kwCostF (tough : Bool) : ℝ := if tough then 0 else -1

/-- The regular or tough chain-store's payoff from accommodating an entrant. -/
noncomputable def kwCostC (tough : Bool) : ℝ := if tough then -1 else 0

/-- The chain-store's payoff from the action `x` taken in the state `st` (O&R, p. 240): `a` when
the challenger stays out, `kwCostC`/`kwCostF` when it responds to an entry. -/
noncomputable def kwEventCS (a : ℝ) (tough : Bool) (st : ℕ × Bool) (x : Bool) : ℝ :=
  if st.2 then (if x then kwCostC tough else kwCostF tough) else (if x then 0 else a)

/-- Challenger `k + 1`'s payoff from the action `x` taken in the state `st` (O&R, p. 239): `b`
after `(In, C)`, `b − 1` after `(In, F)` in its own period. -/
noncomputable def kwEventCh (b : ℝ) (k : ℕ) (st : ℕ × Bool) (x : Bool) : ℝ :=
  if st.1 = k ∧ st.2 = true then (if x then b else b - 1) else 0

/-- Accumulated payoffs along a history. -/
noncomputable def kwPayList (e : ℕ × Bool → Bool → ℝ) (h : List Bool) : ℝ :=
  kwFold (fun st v x => v + e st x) 0 h

theorem kwPayList_nil (e : ℕ × Bool → Bool → ℝ) : kwPayList e [] = 0 := rfl

theorem kwPayList_append_singleton (e : ℕ × Bool → Bool → ℝ) (h : List Bool) (x : Bool) :
    kwPayList e (h ++ [x]) = kwPayList e h + e (chainStorePos h) x :=
  kwFold_append_singleton _ _ _ _

/-- The chain-store's payoff in one period (O&R, p. 240): `a` after `Out`, `0`/`−1` after
`(In, C)` and `−1`/`0` after `(In, F)` for the regular/tough type. -/
noncomputable def kwCityCS (a : ℝ) (tough : Bool) : Option Bool → ℝ
  | none => a
  | some true => kwCostC tough
  | some false => kwCostF tough

/-- A challenger's payoff in its own period (O&R, p. 239): `0` after `Out`, `b` after
`(In, C)`, `b − 1` after `(In, F)`. -/
noncomputable def kwCityCh (b : ℝ) : Option Bool → ℝ
  | none => 0
  | some true => b
  | some false => b - 1

/-- The chain-store's payoff is the sum of its payoffs in the periods (O&R, p. 240). -/
theorem kwPay_flatten_cs (a : ℝ) (tough : Bool) (q : List (Option Bool)) :
    kwPayList (kwEventCS a tough) (chainStoreFlatten q) = (q.map (kwCityCS a tough)).sum := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton, List.map_append, List.sum_append, ← ih]
    cases x with
    | none =>
      rw [chainStoreChunk, kwPayList_append_singleton, chainStorePos_flatten]
      simp [kwEventCS, kwCityCS]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        kwPayList_append_singleton, kwPayList_append_singleton, chainStorePos_flatten_in,
        chainStorePos_flatten]
      cases c <;> simp [kwEventCS, kwCityCS]

/-- Challenger `k + 1`'s payoff is its payoff in period `k + 1` (O&R, p. 239). -/
theorem kwPay_flatten_ch (b : ℝ) (k : ℕ) (q : List (Option Bool)) :
    kwPayList (kwEventCh b k) (chainStoreFlatten q) = kwCityCh b (q.getD k none) := by
  induction q using List.reverseRecOn with
  | nil => simp [kwCityCh, kwPayList_nil, chainStoreFlatten]
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    have hget : (q ++ [x]).getD k none = if k = q.length then x else q.getD k none := by
      rcases lt_trichotomy k q.length with hk | rfl | hk
      · simp [List.getElem?_append_left hk, hk.ne]
      · simp
      · have h1 : (q ++ [x]).length ≤ k := by simp; omega
        simp [List.getElem?_eq_none h1, List.getElem?_eq_none hk.le, hk.ne']
    rw [hget]
    cases x with
    | none =>
      rw [chainStoreChunk, kwPayList_append_singleton, chainStorePos_flatten, ih]
      by_cases hk : k = q.length
      · subst hk
        simp [kwEventCh, kwCityCh]
      · simp [kwEventCh, hk]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        kwPayList_append_singleton, kwPayList_append_singleton, chainStorePos_flatten_in,
        chainStorePos_flatten, ih]
      by_cases hk : k = q.length
      · subst hk
        cases c <;> simp [kwEventCh, kwCityCh]
      · simp [kwEventCh, hk, Ne.symm hk]

/-- The payoff functions of Example 239.1: the chain-store's (type-dependent) sum of its
per-period payoffs, challenger `k + 1`'s (type-independent) payoff in its period. -/
noncomputable def kwPayoff (K : ℕ) (P : KWParams) :
    Option (Fin K) → ((i : Option (Fin K)) → kwTypes K i) → List Bool → ℝ
  | none, θ, z => kwPayList (kwEventCS P.a (decide ((θ none).val = 1))) z
  | some k, _, z => kwPayList (kwEventCh P.b k.val) z

theorem kwPrior_pos (K : ℕ) (P : KWParams) : ∀ i t, 0 < kwPrior K P i t := by
  intro i t
  have := P.ε_pos
  have := P.ε_lt_one
  rcases i with _ | k
  · simp only [kwPrior, ↓reduceIte]
    split_ifs <;> linarith
  · simp [kwPrior]

theorem kwPrior_sum (K : ℕ) (P : KWParams) : ∀ i, ∑ t, kwPrior K P i t = 1 := by
  intro i
  rcases i with _ | k
  · rw [kw_sum_cs]
    simp only [kwPrior, kwR_val, kwT_val, ↓reduceIte]
    norm_num
  · rw [kw_sum_ch]
    simp [kwPrior]

/-- **Example 239.1** (O&R, pp. 239-240). The perturbed chain-store game: the Bayesian extensive
game with observable actions with the chain-store game form of §6.5.1, the types `kwTypes`, the
prior `kwPrior` and the payoffs `kwPayoff`. -/
noncomputable def kwGame (K : ℕ) (P : KWParams) :
    BEGOA (chainStoreForm K).toSimultaneous (kwTypes K) where
  prior := kwPrior K P
  prior_pos := kwPrior_pos K P
  prior_sum := kwPrior_sum K P
  payoff := kwPayoff K P

/-! ### The strategies and beliefs of Example 239.1 -/

/-- `max{b^n, µ}` if `µ > 0`, else `0`: the belief after a fought entry with `n` periods to go. -/
noncomputable def kwUpd (b : ℝ) (n : ℕ) (m : ℝ) : ℝ := if 0 < m then max (b ^ n) m else 0

/-- The challengers' updating of `µ_CS(h)(T)` (O&R, p. 241) when `x` is taken in the state
`st`: unchanged after a challenger's move; after the response to the entry of challenger
`k = st.1 + 1`, `0` after `C` and `max{b^{K−k}, µ}` (or `0` if `µ = 0`) after `F`. -/
noncomputable def kwBelStep (K : ℕ) (b : ℝ) (st : ℕ × Bool) (m : ℝ) (x : Bool) : ℝ :=
  if st.2 then (if x then 0 else kwUpd b (K - (st.1 + 1)) m) else m

/-- `µ_CS(h)(T)`, the challengers' belief that the chain-store is tough after `h`. -/
noncomputable def kwBelief (K : ℕ) (b ε : ℝ) (h : List Bool) : ℝ := kwFold (kwBelStep K b) ε h

/-- The regular chain-store's probability of fighting with `n` periods to go after the current
one and belief `µ` (O&R, pp. 240-241): `0` (`C`) if `n = 0`; `1` (`F`) if `µ ≥ bⁿ`; else
`m_CS`: `(1 − bⁿ)µ / ((1 − µ)bⁿ)`. -/
noncomputable def kwFightR (b : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if n = 0 then 0 else if b ^ n ≤ m then 1 else (1 - b ^ n) * m / ((1 - m) * b ^ n)

/-- The chain-store's probability of fighting: `1` for the tough type. -/
noncomputable def kwFight (b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) : ℝ :=
  if tough then 1 else kwFightR b n m

/-- A challenger's probability of `Out` with `n` periods to go including its own and belief `µ`
(O&R, p. 241): `1` if `µ > bⁿ`, `1/a` (`m_k`) if `µ = bⁿ`, `0` if `µ < bⁿ`. -/
noncomputable def kwOut (a b : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  if b ^ n < m then 1 else if m = b ^ n then 1 / a else 0

/-- The mixed action putting probability `p` on `false` (`Out`, `F`) and `1 − p` on `true`. -/
noncomputable def kwMix (p : ℝ) (x : Bool) : ℝ := if x then 1 - p else p

/-- The profile `(σᵢ)` of Example 239.1 (O&R, pp. 240-241); `σ_CS(θ)(h)` after an entry,
`σ_k(h)` before challenger `k = (chainStorePos h).1 + 1` moves. -/
noncomputable def kwσ (K : ℕ) (P : KWParams) :
    (i : Option (Fin K)) → kwTypes K i → List Bool → Bool → ℝ :=
  fun i t h => if i = none then
      kwMix (kwFight P.b (decide (t.val = 1)) (K - ((chainStorePos h).1 + 1))
        (kwBelief K P.b P.ε h))
    else kwMix (kwOut P.a P.b (K - (chainStorePos h).1) (kwBelief K P.b P.ε h))

/-- The beliefs `(µᵢ)` of Example 239.1: `µ_CS(h)(T) = kwBelief`, and the challengers' (trivial)
singleton beliefs. -/
noncomputable def kwμ (K : ℕ) (P : KWParams) :
    (i : Option (Fin K)) → List Bool → kwTypes K i → ℝ :=
  fun i h t => if i = none then
      (if t.val = 1 then kwBelief K P.b P.ε h else 1 - kwBelief K P.b P.ε h) else 1

/-! ### Basic facts -/


variable (P : KWParams)

theorem KWParams.a_pos : 0 < P.a := lt_trans zero_lt_one P.one_lt_a

theorem KWParams.bpow_pos (n : ℕ) : 0 < P.b ^ n := pow_pos P.b_pos n

theorem KWParams.bpow_le_one (n : ℕ) : P.b ^ n ≤ 1 := pow_le_one₀ P.b_pos.le P.b_lt_one.le

theorem KWParams.bpow_succ_lt (n : ℕ) : P.b ^ (n + 1) < P.b ^ n := by
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (P.bpow_pos n) P.b_lt_one

/-- `bⁿ` is strictly decreasing in `n`. -/
theorem KWParams.bpow_lt {m n : ℕ} (h : m < n) : P.b ^ n < P.b ^ m :=
  lt_of_le_of_lt (pow_le_pow_of_le_one P.b_pos.le P.b_lt_one.le h) (P.bpow_succ_lt m)

theorem KWParams.bpow_le {m n : ℕ} (h : m ≤ n) : P.b ^ n ≤ P.b ^ m :=
  pow_le_pow_of_le_one P.b_pos.le P.b_lt_one.le h

theorem KWParams.bpow_lt_one {n : ℕ} (hn : n ≠ 0) : P.b ^ n < 1 := by
  have := P.bpow_lt (Nat.pos_of_ne_zero hn)
  simpa using this

theorem kwOut_of_lt {n : ℕ} {m : ℝ} (h : m < P.b ^ n) : kwOut P.a P.b n m = 0 := by
  simp [kwOut, not_lt.2 h.le, h.ne]

theorem kwOut_of_eq (n : ℕ) : kwOut P.a P.b n (P.b ^ n) = 1 / P.a := by
  simp [kwOut]

theorem kwOut_of_gt {n : ℕ} {m : ℝ} (h : P.b ^ n < m) : kwOut P.a P.b n m = 1 := by
  simp [kwOut, h]

theorem kwOut_mem (n : ℕ) (m : ℝ) : 0 ≤ kwOut P.a P.b n m ∧ kwOut P.a P.b n m ≤ 1 := by
  have ha := P.a_pos
  have ha1 := P.one_lt_a
  unfold kwOut
  split_ifs
  · norm_num
  · constructor
    · positivity
    · rw [div_le_one ha]
      exact ha1.le
  · norm_num

theorem kwFightR_zero (m : ℝ) : kwFightR P.b 0 m = 0 := by simp [kwFightR]

theorem kwFightR_of_le {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : P.b ^ n ≤ m) :
    kwFightR P.b n m = 1 := by
  simp [kwFightR, hn, h]

theorem kwFightR_of_lt {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : m < P.b ^ n) :
    kwFightR P.b n m = (1 - P.b ^ n) * m / ((1 - m) * P.b ^ n) := by
  simp [kwFightR, hn, not_le.2 h]

theorem kwFightR_at_zero (n : ℕ) : kwFightR P.b n 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact kwFightR_zero P 0
  · rw [kwFightR_of_lt P hn.ne' (P.bpow_pos n)]
    simp

theorem kwFightR_mem (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ kwFightR P.b n m ∧ kwFightR P.b n m ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kwFightR_zero]
    norm_num
  rcases le_or_gt (P.b ^ n) m with h | h
  · rw [kwFightR_of_le P hn.ne' h]
    norm_num
  · rw [kwFightR_of_lt P hn.ne' h]
    have hpos := P.bpow_pos n
    have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
    have h2 : 0 ≤ 1 - P.b ^ n := by linarith [P.bpow_le_one n]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith

theorem kwFightR_lt_one {n : ℕ} {m : ℝ} (hn : n ≠ 0) (h : m < P.b ^ n) :
    kwFightR P.b n m < 1 := by
  rw [kwFightR_of_lt P hn h]
  have hpos := P.bpow_pos n
  have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
  rw [div_lt_one (by positivity)]
  nlinarith

theorem kwFightR_pos {n : ℕ} {m : ℝ} (hn : n ≠ 0) (hm0 : 0 < m) (h : m < P.b ^ n) :
    0 < kwFightR P.b n m := by
  rw [kwFightR_of_lt P hn h]
  have hpos := P.bpow_pos n
  have h1 : 0 < 1 - m := by linarith [P.bpow_le_one n]
  have h2 : 0 < 1 - P.b ^ n := by linarith [P.bpow_lt_one hn]
  positivity

theorem kwFight_mem (tough : Bool) (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) :
    0 ≤ kwFight P.b tough n m ∧ kwFight P.b tough n m ≤ 1 := by
  cases tough
  · exact kwFightR_mem P n hm0
  · simp [kwFight]

theorem kwMix_mem {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (x : Bool) : 0 ≤ kwMix p x := by
  cases x <;> simp [kwMix] <;> linarith [hp.1, hp.2]

theorem kwMix_sum (p : ℝ) : ∑ x, kwMix p x = 1 := by
  rw [Fintype.sum_bool]
  simp [kwMix]

theorem kwUpd_zero (n : ℕ) : kwUpd P.b n 0 = 0 := by simp [kwUpd]

theorem kwUpd_of_le {n : ℕ} {m : ℝ} (hm : 0 < m) (h : m ≤ P.b ^ n) : kwUpd P.b n m = P.b ^ n := by
  simp [kwUpd, hm, h]

theorem kwUpd_of_ge {n : ℕ} {m : ℝ} (h : P.b ^ n ≤ m) : kwUpd P.b n m = m := by
  simp [kwUpd, lt_of_lt_of_le (P.bpow_pos n) h, h]

theorem kwUpd_mem (n : ℕ) {m : ℝ} (hm1 : m ≤ 1) : 0 ≤ kwUpd P.b n m ∧ kwUpd P.b n m ≤ 1 := by
  unfold kwUpd
  split_ifs with h
  · exact ⟨le_trans (P.bpow_pos n).le (le_max_left _ _), max_le (P.bpow_le_one n) hm1⟩
  · norm_num

/-- `µ_CS(h)(T) ∈ [0, 1]` after every history. -/
theorem kwBelief_mem (K : ℕ) (h : List Bool) :
    0 ≤ kwBelief K P.b P.ε h ∧ kwBelief K P.b P.ε h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨P.ε_pos.le, P.ε_lt_one.le⟩
  | append_singleton l x ih =>
    unfold kwBelief at ih ⊢
    rw [kwFold_append_singleton]
    unfold kwBelStep
    split_ifs
    · norm_num
    · exact kwUpd_mem P _ ih.2
    · exact ih

theorem kwBelief_nil (K : ℕ) : kwBelief K P.b P.ε [] = P.ε := rfl

theorem kwBelief_append_singleton (K : ℕ) (h : List Bool) (x : Bool) :
    kwBelief K P.b P.ε (h ++ [x]) =
      kwBelStep K P.b (chainStorePos h) (kwBelief K P.b P.ε h) x :=
  kwFold_append_singleton _ _ _ _

/-! ### Continuation values -/

/-- The continuation value, under the pair of Example 239.1, of the regular (`tough = false`)
or tough chain-store before a challenger moves, with `n` periods to go (including the current
one) and belief `µ`. -/
noncomputable def kwContR (a b : ℝ) (tough : Bool) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, m => kwOut a b (n + 1) m * (a + kwContR a b tough n m) +
      (1 - kwOut a b (n + 1) m) *
        (kwFight b tough n m * (kwCostF tough + kwContR a b tough n (kwUpd b n m)) +
          (1 - kwFight b tough n m) * (kwCostC tough + kwContR a b tough n 0))

/-- The continuation value after an entry, with `n` periods to go after the current one. -/
noncomputable def kwContQ (a b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) : ℝ :=
  kwFight b tough n m * (kwCostF tough + kwContR a b tough n (kwUpd b n m)) +
    (1 - kwFight b tough n m) * (kwCostC tough + kwContR a b tough n 0)

theorem kwContR_zero (a b : ℝ) (tough : Bool) (m : ℝ) : kwContR a b tough 0 m = 0 := rfl

theorem kwContR_succ (a b : ℝ) (tough : Bool) (n : ℕ) (m : ℝ) :
    kwContR a b tough (n + 1) m = kwOut a b (n + 1) m * (a + kwContR a b tough n m) +
      (1 - kwOut a b (n + 1) m) * kwContQ a b tough n m := rfl

/-- Below the next period's graph, the regular chain-store's value after an entry is `0`. -/
theorem kwContQ_reg_eq_zero (n : ℕ)
    (hA : ∀ m, 0 ≤ m → m < P.b ^ n → kwContR P.a P.b false n m = 0)
    (hB : n ≠ 0 → kwContR P.a P.b false n (P.b ^ n) = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m < P.b ^ n) : kwContQ P.a P.b false n m = 0 := by
  have hR0 : kwContR P.a P.b false n 0 = 0 := hA 0 le_rfl (P.bpow_pos n)
  unfold kwContQ kwFight kwCostF kwCostC
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kwFightR_zero, kwContR_zero, kwContR_zero]
    ring
  · rcases hm0.eq_or_lt with rfl | hm0'
    · rw [kwUpd_zero, hR0, kwFightR_at_zero]
      ring
    · rw [kwUpd_of_le P hm0' hm.le, hB hn.ne', hR0]
      ring

/-- The regular chain-store's continuation value is `0` below the graph and `1` on it. -/
theorem kwContR_reg (n : ℕ) :
    (∀ m, 0 ≤ m → m < P.b ^ n → kwContR P.a P.b false n m = 0) ∧
      (n ≠ 0 → kwContR P.a P.b false n (P.b ^ n) = 1) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun h => absurd rfl h⟩
  | succ n ih =>
    have hlt := P.bpow_succ_lt n
    have ha0 : P.a ≠ 0 := P.a_pos.ne'
    refine ⟨fun m hm0 hm => ?_, fun _ => ?_⟩
    · rw [kwContR_succ, kwOut_of_lt P hm, kwContQ_reg_eq_zero P n ih.1 ih.2 hm0 (hm.trans hlt)]
      ring
    · rw [kwContR_succ, kwOut_of_eq, ih.1 _ (P.bpow_pos _).le hlt,
        kwContQ_reg_eq_zero P n ih.1 ih.2 (P.bpow_pos _).le hlt]
      field_simp
      ring

theorem kwContR_reg_nonneg (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) : 0 ≤ kwContR P.a P.b false n m := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases lt_trichotomy m (P.b ^ (n + 1)) with h | rfl | h
    · rw [(kwContR_reg P (n + 1)).1 m hm0 h]
    · rw [(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n)]
      norm_num
    · rw [kwContR_succ, kwOut_of_gt P h]
      linarith [P.a_pos]

/-- On or above the graph, the regular chain-store's continuation value is at least `1`. -/
theorem kwContR_reg_ge_one (n : ℕ) {m : ℝ} (hm : P.b ^ (n + 1) ≤ m) :
    1 ≤ kwContR P.a P.b false (n + 1) m := by
  rcases hm.eq_or_lt with rfl | h
  · rw [(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n)]
  · rw [kwContR_succ, kwOut_of_gt P h]
    have := kwContR_reg_nonneg P n (le_trans (P.bpow_pos _).le h.le)
    linarith [P.one_lt_a]

theorem kwContR_tough_nonneg (n : ℕ) (m : ℝ) : 0 ≤ kwContR P.a P.b true n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [kwContR_succ]
    have hout := kwOut_mem P (n + 1) m
    have hQ : 0 ≤ kwContQ P.a P.b true n m := by
      simp only [kwContQ, kwFight, kwCostF, ↓reduceIte]
      linarith [ih (kwUpd P.b n m)]
    have := ih m
    have h1 : 0 ≤ kwOut P.a P.b (n + 1) m * (P.a + kwContR P.a P.b true n m) :=
      mul_nonneg hout.1 (by linarith [P.a_pos])
    have h2 : 0 ≤ (1 - kwOut P.a P.b (n + 1) m) * kwContQ P.a P.b true n m :=
      mul_nonneg (by linarith [hout.2]) hQ
    linarith

theorem kwContR_tough_zero (n : ℕ) : kwContR P.a P.b true n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kwContR_succ, kwOut_of_lt P (P.bpow_pos _)]
    simp only [kwContQ, kwFight, kwCostF, kwCostC, ↓reduceIte, kwUpd_zero, ih]
    ring

/-- **The one-step optimality** (the core of Exercise 243.1): after an entry, the response
prescribed for each type (fight with probability `kwFight`) gives the maximal continuation
value: neither `F` nor `C` does better. -/
theorem kwContQ_opt (tough : Bool) (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    kwCostF tough + kwContR P.a P.b tough n (kwUpd P.b n m) ≤ kwContQ P.a P.b tough n m ∧
      kwCostC tough + kwContR P.a P.b tough n 0 ≤ kwContQ P.a P.b tough n m := by
  cases tough with
  | true =>
    simp only [kwContQ, kwFight, kwCostF, kwCostC, ↓reduceIte, kwContR_tough_zero]
    constructor
    · linarith
    · linarith [kwContR_tough_nonneg P n (kwUpd P.b n m)]
  | false =>
    have hR0 : kwContR P.a P.b false n 0 = 0 := (kwContR_reg P n).1 0 le_rfl (P.bpow_pos n)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [kwContQ, kwFight, kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte,
        kwFightR_zero, kwContR_zero]
      norm_num
    rcases lt_or_ge m (P.b ^ n) with h | h
    · rw [kwContQ_reg_eq_zero P n (kwContR_reg P n).1 (kwContR_reg P n).2 hm0 h, hR0]
      simp only [kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by norm_num⟩
      rcases hm0.eq_or_lt with rfl | hm0'
      · rw [kwUpd_zero, hR0]
        norm_num
      · rw [kwUpd_of_le P hm0' h.le, (kwContR_reg P n).2 hn.ne']
        norm_num
    · have hge : 1 ≤ kwContR P.a P.b false n m := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact kwContR_reg_ge_one P n' h
      simp only [kwContQ, kwFight, kwCostF, kwCostC, Bool.false_eq_true, ↓reduceIte,
        kwFightR_of_le P hn.ne' h, kwUpd_of_ge P h, hR0]
      constructor <;> linarith

/-! ### Evaluating the profile -/

variable {K : ℕ}

theorem kwσ_ch (k : Fin K) (τ : kwTypes K (some k)) (h : List Bool) (x : Bool) :
    kwσ K P (some k) τ h x =
      kwMix (kwOut P.a P.b (K - (chainStorePos h).1) (kwBelief K P.b P.ε h)) x := by
  simp [kwσ]

theorem kwσ_cs (t : kwTypes K none) (h : List Bool) (x : Bool) :
    kwσ K P none t h x = kwMix (kwFight P.b (decide (t.val = 1))
      (K - ((chainStorePos h).1 + 1)) (kwBelief K P.b P.ε h)) x := by
  simp [kwσ]

/-- The history in which the first `j` challengers stayed out. -/
def kwHOut (j : ℕ) : List Bool := chainStoreFlatten (List.replicate j none)

theorem kwHOut_succ (j : ℕ) : kwHOut (j + 1) = kwHOut j ++ [false] := by
  unfold kwHOut
  rw [List.replicate_succ', chainStoreFlatten_append_singleton]
  rfl

theorem kwHOut_pos (j : ℕ) : chainStorePos (kwHOut j) = (j, false) := by
  rw [kwHOut, chainStorePos_flatten, List.length_replicate]

/-- While nobody enters, the belief stays `ε`. -/
theorem kwBelief_hOut (j : ℕ) : kwBelief K P.b P.ε (kwHOut j) = P.ε := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [kwHOut_succ, kwBelief_append_singleton, kwHOut_pos, ih]
    simp [kwBelStep]

theorem kwHIn_pos (j : ℕ) : chainStorePos (kwHOut j ++ [true]) = (j, true) := by
  rw [chainStorePos_append_singleton, kwHOut_pos]
  simp [chainStoreNext]

theorem kwBelief_hIn (j : ℕ) : kwBelief K P.b P.ε (kwHOut j ++ [true]) = P.ε := by
  rw [kwBelief_append_singleton, kwHOut_pos, kwBelief_hOut]
  simp [kwBelStep]

theorem kwBelief_hIn_resp (j : ℕ) (x : Bool) :
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [x]) =
      if x then 0 else kwUpd P.b (K - (j + 1)) P.ε := by
  rw [kwBelief_append_singleton, kwHIn_pos, kwBelief_hIn]
  simp [kwBelStep]

/-! ### Claims of pp. 240-243 -/

/-- **Claim** (O&R, §12.3.2, p. 240). For both types of chain-store the best outcome in any
period is that the challenger stays out; the regular chain-store prefers to accommodate an
entrant than to fight, the tough one prefers to fight. -/
theorem claim_12_3_u (tough : Bool) :
    kwCityCS P.a tough (some true) < kwCityCS P.a tough none ∧
      kwCityCS P.a tough (some false) < kwCityCS P.a tough none ∧
      kwCityCS P.a false (some false) < kwCityCS P.a false (some true) ∧
      kwCityCS P.a true (some true) < kwCityCS P.a true (some false) := by
  have := P.a_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals cases tough
  all_goals simp only [kwCityCS, kwCostC, kwCostF, Bool.false_eq_true, ↓reduceIte]
  all_goals linarith

/-- The first challenger to enter on the path: `j` is the number of earlier periods, so that
challenger `j + 1` is the book's `k*`, the smallest `k` with `ε < b^{K−k+1}` (O&R, p. 241). -/
def kwIsKStar (K : ℕ) (b ε : ℝ) (j : ℕ) : Prop :=
  j < K ∧ ε < b ^ (K - j) ∧ ∀ j' < j, b ^ (K - j') ≤ ε

/-- **Claim** (O&R, §12.3.2, p. 241). `k*` exists iff `ε < b` (for `K ≥ 1`). -/
theorem kw_exists_kstar_iff (hK : 1 ≤ K) : (∃ j, kwIsKStar K P.b P.ε j) ↔ P.ε < P.b := by
  constructor
  · rintro ⟨j, hj, he, _⟩
    have : P.b ^ (K - j) ≤ P.b ^ 1 := P.bpow_le (by omega)
    rw [pow_one] at this
    linarith
  · intro hε
    classical
    have hw : P.ε < P.b ^ (K - (K - 1)) := by
      rw [show K - (K - 1) = 1 by omega, pow_one]
      exact hε
    have hex : ∃ j, P.ε < P.b ^ (K - j) := ⟨K - 1, hw⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j' hj' => not_lt.1 (Nat.find_min hex hj')⟩
    have := Nat.find_min' hex hw
    omega

/-- If `ε > b`, no challenger ever enters on the path (O&R §12.3.2; the case excluded by the
book's "small probability"). -/
theorem kw_no_entry_of_lt (hε : P.b < P.ε) (k : Fin K) (τ : kwTypes K (some k)) :
    kwσ K P (some k) τ (kwHOut k.val) false = 1 := by
  rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
  have : P.b ^ (K - k.val) ≤ P.b ^ 1 := P.bpow_le (by omega)
  rw [pow_one] at this
  simp [kwMix, kwOut_of_gt P (lt_of_le_of_lt this hε)]

/-- **Claim** (O&R, §12.3.2, p. 241), corrected (`j` = `k* − 1`, challenger `k.val + 1` moves
after `kwHOut k.val`): along the path through period `k*` the belief stays `ε`;
challengers `1, …, k* − 2` stay out; challenger `k* − 1` stays out unless `ε = b^{K−k*+2}` (then
it randomises, `Out` with probability `1/a`); challenger `k*` enters; after its entry the regular
chain-store fights with probability in `(0, 1)` if `k* < K` and cooperates if `k* = K`, the
tough one fights; after `F` the belief is `b^{K−k*}`, after `C` it is `0`. Corrected
parenthetical: if challenger `k ≤ k* − 2` enters, the regular chain-store fights for sure and the
belief after `F` stays `ε`. -/
theorem claim_12_3_x {j : ℕ} (hj : kwIsKStar K P.b P.ε j) :
    (∀ i, kwBelief K P.b P.ε (kwHOut i) = P.ε) ∧
    (∀ (k : Fin K) τ, k.val + 1 < j → kwσ K P (some k) τ (kwHOut k.val) false = 1) ∧
    (∀ (k : Fin K) τ, k.val + 1 = j → P.ε ≠ P.b ^ (K - k.val) →
      kwσ K P (some k) τ (kwHOut k.val) false = 1) ∧
    (∀ (k : Fin K) τ, k.val + 1 = j → P.ε = P.b ^ (K - k.val) →
      kwσ K P (some k) τ (kwHOut k.val) false = 1 / P.a) ∧
    (∀ (k : Fin K) τ, k.val = j → kwσ K P (some k) τ (kwHOut k.val) true = 1) ∧
    (j + 1 < K → 0 < kwσ K P none (kwR K) (kwHOut j ++ [true]) false ∧
      kwσ K P none (kwR K) (kwHOut j ++ [true]) false < 1) ∧
    (j + 1 = K → kwσ K P none (kwR K) (kwHOut j ++ [true]) false = 0) ∧
    kwσ K P none (kwT K) (kwHOut j ++ [true]) false = 1 ∧
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [false]) = P.b ^ (K - (j + 1)) ∧
    kwBelief K P.b P.ε (kwHOut j ++ [true] ++ [true]) = 0 ∧
    (∀ i, i + 2 ≤ j → kwσ K P none (kwR K) (kwHOut i ++ [true]) false = 1 ∧
      kwBelief K P.b P.ε (kwHOut i ++ [true] ++ [false]) = P.ε) := by
  obtain ⟨hjK, hε, hmin⟩ := hj
  have hεb : P.ε < P.b ^ (K - (j + 1)) := lt_trans hε (P.bpow_lt (by omega))
  refine ⟨kwBelief_hOut P, fun k τ hk => ?_, fun k τ hk hne => ?_, fun k τ hk he => ?_,
    fun k τ hk => ?_, fun hjK' => ?_, fun hjK' => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
    have h1 := hmin (k.val + 1) hk
    have h2 : P.b ^ (K - k.val) < P.b ^ (K - (k.val + 1)) := P.bpow_lt (by omega)
    simp [kwMix, kwOut_of_gt P (lt_of_lt_of_le h2 h1)]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
    have h1 := hmin k.val (by omega)
    simp [kwMix, kwOut_of_gt P (lt_of_le_of_ne h1 (Ne.symm hne))]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut, he]
    simp [kwMix, kwOut_of_eq]
  · rw [kwσ_ch, kwHOut_pos, kwBelief_hOut, hk]
    simp [kwMix, kwOut_of_lt P hε]
  · rw [kwσ_cs, kwHIn_pos, kwBelief_hIn]
    simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
    exact ⟨kwFightR_pos P (by omega) P.ε_pos hεb,
      kwFightR_lt_one P (by omega) hεb⟩
  · rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, show K - (j + 1) = 0 by omega]
    simp [kwMix, kwFight, kwR_val, kwFightR_zero]
  · rw [kwσ_cs]
    simp [kwMix, kwFight, kwT_val]
  · rw [kwBelief_hIn_resp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact kwUpd_of_le P P.ε_pos hεb.le
  · rw [kwBelief_hIn_resp]
    simp
  · have h1 := hmin (i + 1) (by omega)
    rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, kwBelief_hIn_resp]
    simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
    exact ⟨kwFightR_of_le P (by omega) h1, kwUpd_of_ge P h1⟩

/-- **Claim** (O&R, §12.3.2, p. 241), as printed: "if, contrary to its strategy, one of [the
challengers through `k* − 1`] enters then the regular chain-store, as well as the tough one,
responds by fighting, after which the beliefs … are also maintained at `ε`". False for
challenger `k* − 1` (whenever `k* ≥ 2`): the regular chain-store randomises, and after `F` the
belief jumps to `b^{K−k*+1} > ε`. -/
theorem claim_12_3_x_printed_false {j : ℕ} (hj : kwIsKStar K P.b P.ε j) (hj1 : 1 ≤ j) :
    kwσ K P none (kwR K) (kwHOut (j - 1) ++ [true]) false < 1 ∧
      kwBelief K P.b P.ε (kwHOut (j - 1) ++ [true] ++ [false]) ≠ P.ε := by
  obtain ⟨hjK, hε, -⟩ := hj
  have hn : K - (j - 1 + 1) = K - j := by omega
  rw [kwσ_cs, kwHIn_pos, kwBelief_hIn, kwBelief_hIn_resp, hn]
  simp only [kwR_val, kwMix, kwFight, Bool.false_eq_true, ↓reduceIte]
  refine ⟨kwFightR_lt_one P (by omega) hε, ?_⟩
  rw [kwUpd_of_le P P.ε_pos hε.le]
  exact hε.ne'

/-- For `a = 2`, `b = 1/2`, `ε = 1/10` and `K = 5`, `k* = 3` (`j = 2`): a case of `kwIsKStar`
with `k* ≥ 2`, so `claim_12_3_x_printed_false` is not vacuous. -/
theorem kwEx_kstar : kwIsKStar 5 kwEx.b kwEx.ε 2 := by
  refine ⟨by norm_num, by norm_num [kwEx], fun j' hj' => ?_⟩
  interval_cases j' <;> norm_num [kwEx]

/-- **Claim** (O&R, §12.3.2, p. 240), formal content of the description of the equilibrium:
while challengers move the belief is unchanged; accommodated entry gives belief `0`; fought
entry maintains or increases a positive belief; belief `0` is absorbing, and at belief `0`
every challenger enters and the regular chain-store cooperates. -/
theorem claim_12_3_w (h : List Bool) :
    ((chainStorePos h).2 = false → ∀ x,
      kwBelief K P.b P.ε (h ++ [x]) = kwBelief K P.b P.ε h) ∧
    ((chainStorePos h).2 = true → kwBelief K P.b P.ε (h ++ [true]) = 0) ∧
    ((chainStorePos h).2 = true → 0 < kwBelief K P.b P.ε h →
      kwBelief K P.b P.ε h ≤ kwBelief K P.b P.ε (h ++ [false])) ∧
    (kwBelief K P.b P.ε h = 0 → ∀ x, kwBelief K P.b P.ε (h ++ [x]) = 0) ∧
    (∀ n, kwOut P.a P.b n 0 = 0) ∧ (∀ n, kwFightR P.b n 0 = 0) := by
  refine ⟨fun hp x => ?_, fun hp => ?_, fun hp hm => ?_, fun hm x => ?_,
    fun n => kwOut_of_lt P (P.bpow_pos n), kwFightR_at_zero P⟩
  · rw [kwBelief_append_singleton]
    simp [kwBelStep, hp]
  · rw [kwBelief_append_singleton]
    simp [kwBelStep, hp]
  · rw [kwBelief_append_singleton]
    simp only [kwBelStep, hp, ↓reduceIte, Bool.false_eq_true, kwUpd, hm]
    exact le_max_right _ _
  · rw [kwBelief_append_singleton, hm]
    unfold kwBelStep
    split_ifs
    · rfl
    · exact kwUpd_zero P _
    · rfl

/-- **Claim** (O&R, §12.3.2, p. 242), the transitions relative to the graph `b^{K−k+1}` (with
`n + 1` periods to go including the current one): below the graph the challenger enters; a
fight after entry from a positive belief at most `bⁿ` moves the belief to `bⁿ`, the graph for
the next period; on the graph the challenger randomises, `Out` with probability
`1/a ∈ (0, 1)`; after `Out` the unchanged belief is below the next period's graph; after `C` the
belief is `0`. -/
theorem claim_12_3_aa (n : ℕ) :
    (∀ m, m < P.b ^ (n + 1) → kwOut P.a P.b (n + 1) m = 0) ∧
    (∀ m, 0 < m → m ≤ P.b ^ n → kwUpd P.b n m = P.b ^ n) ∧
    (kwOut P.a P.b (n + 1) (P.b ^ (n + 1)) = 1 / P.a ∧ 0 < 1 / P.a ∧ 1 / P.a < 1) ∧
    P.b ^ (n + 1) < P.b ^ n ∧
    (∀ (j : ℕ) (m : ℝ), kwBelStep K P.b (j, true) m true = 0) := by
  refine ⟨fun m hm => kwOut_of_lt P hm, fun m hm h => kwUpd_of_le P hm h,
    ⟨kwOut_of_eq P _, by have := P.a_pos; positivity, ?_⟩, P.bpow_succ_lt n,
    fun j m => by simp [kwBelStep]⟩
  rw [div_lt_one P.a_pos]
  exact P.one_lt_a

/-- **Claim** (O&R, §12.3.2, p. 241). The closer the belief is to (below) the graph, the higher
the regular chain-store's fighting probability: `µ ↦ (1 − bⁿ)µ / ((1 − µ)bⁿ)` is strictly
increasing on `[0, bⁿ)` (`n ≥ 1`). -/
theorem claim_12_3_y {n : ℕ} (hn : n ≠ 0) :
    StrictMonoOn (fun m => (1 - P.b ^ n) * m / ((1 - m) * P.b ^ n)) (Set.Ico 0 (P.b ^ n)) := by
  intro x hx y hy hxy
  have hc := P.bpow_pos n
  have hc1 := P.bpow_lt_one hn
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : x * (1 - y) < y * (1 - x) := by nlinarith
  have hcc : 0 < (1 - P.b ^ n) * P.b ^ n := mul_pos (by linarith) hc
  nlinarith [mul_lt_mul_of_pos_left key hcc]

/-- The probability that the chain-store fights after entry at belief `µ < bⁿ` (`n ≥ 1`):
`µ(R)·m_CS(F) + µ(T)·1 = µ / bⁿ`. -/
theorem kw_fightbar {n : ℕ} (hn : n ≠ 0) {m : ℝ} (h : m < P.b ^ n) :
    (1 - m) * kwFightR P.b n m + m * 1 = m / P.b ^ n := by
  rw [kwFightR_of_lt P hn h]
  have hc := P.bpow_pos n
  have h1 : 1 - m ≠ 0 := by linarith [P.bpow_le_one n]
  field_simp
  ring

/-- **Claim** (O&R, §12.3.2, pp. 242-243). On the graph (`µ = b^{K−k+1}`, `n = K − k` periods
after the current one) the probability that the chain-store fights after entry is
`µ(R)σ_CS(R)(F) + µ(T)·1 = b`, so the challenger is indifferent; the printed expression
`(1 − b^{K−k+1})[(1 − b^{K−k})b^{K−k+1}]/[(1 − b^{K−k+1})b^{K−k}] + b^{K−k+1}` equals `b`. -/
theorem claim_12_3_ab (n : ℕ) :
    (1 - P.b ^ (n + 1)) * kwFightR P.b n (P.b ^ (n + 1)) + P.b ^ (n + 1) * 1 = P.b ∧
      (n ≠ 0 → (1 - P.b ^ (n + 1)) * ((1 - P.b ^ n) * P.b ^ (n + 1) /
        ((1 - P.b ^ (n + 1)) * P.b ^ n)) + P.b ^ (n + 1) = P.b) := by
  have hc := P.bpow_pos n
  have h1 : 1 - P.b ^ (n + 1) ≠ 0 := by
    have := P.bpow_lt_one (n := n + 1) (by omega)
    linarith
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [kwFightR_zero]
    · rw [kw_fightbar P hn.ne' (P.bpow_succ_lt n)]
      field_simp
      ring
  · intro _
    field_simp
    ring

/-- **Claim** (O&R, §12.3.2, p. 243). Below the graph the fighting probability after entry is
less than `b` (entering is optimal), above it greater than `b` (staying out is optimal). -/
theorem claim_12_3_ad (n : ℕ) {m : ℝ} :
    (m < P.b ^ (n + 1) → (1 - m) * kwFightR P.b n m + m * 1 < P.b) ∧
      (P.b ^ (n + 1) < m → P.b < (1 - m) * kwFightR P.b n m + m * 1) := by
  have hc := P.bpow_pos n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [kwFightR_zero, zero_add, pow_one, mul_zero, mul_one]
    exact ⟨id, id⟩
  have hbn : P.b ^ (n + 1) = P.b * P.b ^ n := by ring
  constructor
  · intro h
    rw [kw_fightbar P hn.ne' (lt_trans h (P.bpow_succ_lt n)), div_lt_iff₀ hc]
    linarith
  · intro h
    rcases lt_or_ge m (P.b ^ n) with h' | h'
    · rw [kw_fightbar P hn.ne' h', lt_div_iff₀ hc]
      linarith
    · rw [kwFightR_of_le P hn.ne' h']
      linarith [P.b_lt_one]

/-- **Claim** (O&R, §12.3.2, p. 243), read as indifference (the printed "expected payoff 0
regardless of its future actions" is imprecise): when the challenger on the graph stays out with
probability `1/a`, the regular chain-store's continuation value on the graph is
`(1/a)·a + (1 − 1/a)·0 = 1`, so after an entry below the next period's graph fighting
(`−1 + 1`) and cooperating (`0 + 0`) give the same payoff `0`. -/
theorem claim_12_3_ac (n : ℕ) :
    kwContR P.a P.b false (n + 1) (P.b ^ (n + 1)) = 1 ∧
      kwOut P.a P.b (n + 1) (P.b ^ (n + 1)) * P.a +
        (1 - kwOut P.a P.b (n + 1) (P.b ^ (n + 1))) * 0 = 1 ∧
      (∀ m, n ≠ 0 → 0 < m → m < P.b ^ n →
        kwCostF false + kwContR P.a P.b false n (kwUpd P.b n m) = 0 ∧
          kwCostC false + kwContR P.a P.b false n 0 = 0) := by
  refine ⟨(kwContR_reg P (n + 1)).2 (Nat.succ_ne_zero n), ?_, fun m hn hm h => ?_⟩
  · rw [kwOut_of_eq]
    field_simp [P.a_pos.ne']
    ring
  · rw [kwUpd_of_le P hm h.le, (kwContR_reg P n).2 hn,
      (kwContR_reg P n).1 0 le_rfl (P.bpow_pos n)]
    simp [kwCostF, kwCostC]

/-- **Claim** (O&R, §12.3.2, p. 243), with the needed qualifier: if `n̄ ≥ 1` is the largest `n`
with `bⁿ > ε` and `K ≥ n̄`, then `k* − 1 = K − n̄` periods pass without entry and `K − k* = n̄ − 1`
periods remain after the first entry, independently of `K`. -/
theorem claim_12_3_ae {j n : ℕ} (hj : kwIsKStar K P.b P.ε j) (hn1 : 1 ≤ n)
    (hn : P.ε < P.b ^ n) (hn' : P.b ^ (n + 1) ≤ P.ε) (hK : n ≤ K) :
    j = K - n ∧ K - (j + 1) = n - 1 := by
  obtain ⟨hjK, hε, hmin⟩ := hj
  have h1 : K - j ≤ n := by
    by_contra hc
    have : P.b ^ (K - j) ≤ P.b ^ (n + 1) := P.bpow_le (by omega)
    linarith
  have h2 : j ≤ K - n := by
    by_contra hc
    have := hmin (K - n) (by omega)
    rw [show K - (K - n) = n by omega] at this
    linarith
  omega

/-- **Claim** (O&R, §12.3.2, p. 243), as printed: "the number of periods remaining after the
first entry of a challenger (`K − k*`) is independent of the length of the game". False without
the qualifier `K ≥ n̄`: for `b = 1/2`, `ε = 1/10` (`n̄ = 3`), `K − k* = 0` when `K = 1` but
`K − k* = 2` when `K = 4`. -/
theorem claim_12_3_ae_printed_false :
    ¬ ∃ c : ℕ, ∀ K j, kwIsKStar K kwEx.b kwEx.ε j → K - (j + 1) = c := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 0 ⟨by norm_num, by norm_num [kwEx], fun j' hj' => absurd hj' (by omega)⟩
  have h2 := hc 4 1 ⟨by norm_num, by norm_num [kwEx], fun j' hj' => by
    rw [show j' = 0 by omega]
    norm_num [kwEx]⟩
  omega

/-- **Claim** (O&R, §12.3.2, pp. 238-239). In the unique subgame perfect equilibrium of the
chain-store game (§6.5.1, perfect information) the chain-store acquiesces after every history,
even one in which it fought many entrants: every subgame perfect equilibrium chooses `C` (and
`In`) after every nonterminal history, and its outcome is `(In, C)` in every period (project
05's `claim_6_5_e`). -/
theorem claim_12_3_t (s : Profile (chainStoreForm K).Strategy)
    (hs : (chainStoreGame K).IsSubgamePerfect s) {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) :
    (chainStoreForm K).act s h hh = true ∧
      ((chainStoreForm K).outcome s).1 =
        Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  have := (claim_6_5_e s).1.1 hs
  subst this
  exact ⟨rfl, (claim_6_5_e (chainStoreSPE K)).2⟩

/-- **Claim** (O&R, §12.3.2, p. 240). The equilibrium "differs radically" from the unique SPE:
in the perfect Bayesian equilibrium the challengers before `k*` stay out for sure (when no
belief lies on the graph) with the belief at `ε`, while in the unique SPE of the chain-store game
every challenger enters and is accommodated. -/
theorem claim_12_3_v {j : ℕ} (hj : kwIsKStar K P.b P.ε j)
    (hne : ∀ i < j, P.ε ≠ P.b ^ (K - i)) :
    (∀ (k : Fin K) τ, k.val < j → kwσ K P (some k) τ (kwHOut k.val) false = 1 ∧
      kwBelief K P.b P.ε (kwHOut k.val) = P.ε) ∧
    (∀ s : Profile (chainStoreForm K).Strategy,
      (chainStoreGame K).IsSubgamePerfect s ↔ s = chainStoreSPE K) ∧
    ((chainStoreForm K).outcome (chainStoreSPE K)).1 =
      Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  refine ⟨fun k τ hk => ⟨?_, kwBelief_hOut P _⟩, fun s => (claim_6_5_e s).1,
    (claim_6_5_e (chainStoreSPE K)).2⟩
  rw [kwσ_ch, kwHOut_pos, kwBelief_hOut]
  have h1 := hj.2.2 k.val hk
  simp [kwMix, kwOut_of_gt P (lt_of_le_of_ne h1 (Ne.symm (hne k.val hk)))]

/-- Only challenger `k* − 1` can be on the graph before `k*` (O&R, p. 241; the knife edge). -/
theorem kw_tie_only_last {j : ℕ} (hj : kwIsKStar K P.b P.ε j) (i : ℕ) (hi : i + 1 < j) :
    P.ε ≠ P.b ^ (K - i) := by
  have h1 := hj.2.2 (i + 1) hi
  have h2 : P.b ^ (K - i) < P.b ^ (K - (i + 1)) := P.bpow_lt (by have := hj.1; omega)
  exact (lt_of_lt_of_le h2 h1).ne'

/-- **Claim** (O&R, §12.3.2, p. 243), formal kernel of the "builds reputation" discussion: on
the path no entry takes place before `k*` (outside the knife edge), so the regular chain-store
never gets to fight on the path before `k*`; were a challenger `k ≤ k* − 2` to enter, the regular
chain-store would fight and keep the belief at `ε` (`claim_12_3_x`). -/
theorem claim_12_3_af {j : ℕ} (hj : kwIsKStar K P.b P.ε j)
    (hne : 1 ≤ j → P.ε ≠ P.b ^ (K - (j - 1))) (k : Fin K) (τ : kwTypes K (some k))
    (hk : k.val < j) : kwσ K P (some k) τ (kwHOut k.val) false = 1 := by
  refine ((claim_12_3_v P hj fun i hi => ?_).1 k τ hk).1
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
  · exact kw_tie_only_last P hj i h
  · have := hne (by omega)
    rwa [show j - 1 = i by omega] at this

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The perturbed chain-store game: the pair of Example 239.1 is a PBE (Exercise 243.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.2 (pp. 239-243).

* **Expectations in the chain-store game form** (`kw_expect_le`, `kw_expect_ge`): a function
  `V` on histories that dominates (is dominated by) its one-step average under a profile and
  equals the payoff on terminal histories bounds the expected payoff from above (below). This
  is backward induction on the remaining periods, through project 05's finite horizon.
* **The chain-store's value** `kwValCS` (payoff so far plus `kwContR`/`kwContQ` of
  `ORPerfectBayesian.ChainStore`): it averages correctly at the challengers' histories
  (`kwValCS_ch`) and, at the chain-store's histories, the prescribed response averages it while
  no response improves on it (`kwValCS_cs`, from `kwContQ_opt`). Hence every deviation of
  either type does at most as well as the prescribed strategy (`kw_typePayoff_cs_le`).
* **A challenger's value** `kwValCh`: its expected payoff when it enters with probability
  `s(In)` is `s(In)·(b − φ)` with `φ` the fighting probability of the chain-store's type; with
  the belief `µ_CS(h)` the comparison is `claim_12_3_ad` (`kw_challenger_opt`).
* **Bayes' rule** for the chain-store's responses (`kw_bayes_cs`).
* **Exercise 243.1** (`exercise_243_1`): the pair `(kwσ, kwμ)` is a perfect Bayesian equilibrium
  (Definition 232.1, `IsPBE`) of the game `kwGame K P`, for every `K` and all parameters
  `a > 1`, `0 < b < 1`, `0 < ε < 1`. **Example 239.1** (`example_239_1`): the game, the strategies
  and the beliefs are those printed, and the pair is a PBE.
* `claim_12_3_ac_value`: the regular chain-store's expected payoff (Definition 232.1's
  `typePayoff`) at a challenger's history on the graph is its payoff so far plus `1`.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation

variable {K : ℕ}

/-! ### Expectations in the chain-store game form -/

/-- Backward induction bound: if `V` equals the payoff at the terminal histories extending
`h0` and dominates its average under `prof` at the nonterminal ones, it bounds the expected
payoff from every history extending `h0`. -/
theorem kw_expect_le (prof : (j : Option (Fin K)) → List Bool → Bool → ℝ)
    (hprof : ∀ h, (chainStoreForm K).IsNonterminal h → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h) h x)
    (g V : List Bool → ℝ) (h0 : List Bool)
    (hterm : ∀ z, h0 <+: z → (chainStoreForm K).IsFiniteTerminal z → g z ≤ V z)
    (hstep : ∀ h, h0 <+: h → (chainStoreForm K).IsNonterminal h →
      ∑ x, prof ((chainStoreForm K).player h) h x * V (h ++ [x]) ≤ V h) :
    ∀ h ∈ (chainStoreForm K).H, h0 <+: h →
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g ≤ V h := by
  refine (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => h0 <+: h →
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g ≤ V h)
    fun h hh ih h0h => ?_
  by_cases hn : (chainStoreForm K).IsNonterminal h
  · rw [expectFrom_of_nonterminal _ prof _ hn]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hstep h h0h hn)
    rw [moveProb_toSimultaneous]
    exact mul_le_mul_of_nonneg_left (ih x (chainStore_mem_of_isNonterminal hn x)
      (h0h.trans (List.prefix_append h [x]))) (hprof h hn x)
  · have ht : (chainStoreForm K).IsFiniteTerminal h := ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩
    rw [expectFrom_of_terminal _ prof _ ht]
    exact hterm h h0h ht

/-- Backward induction bound from below (the mirror image of `kw_expect_le`). -/
theorem kw_expect_ge (prof : (j : Option (Fin K)) → List Bool → Bool → ℝ)
    (hprof : ∀ h, (chainStoreForm K).IsNonterminal h → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h) h x)
    (g V : List Bool → ℝ) (h0 : List Bool)
    (hterm : ∀ z, h0 <+: z → (chainStoreForm K).IsFiniteTerminal z → V z ≤ g z)
    (hstep : ∀ h, h0 <+: h → (chainStoreForm K).IsNonterminal h →
      V h ≤ ∑ x, prof ((chainStoreForm K).player h) h x * V (h ++ [x])) :
    ∀ h ∈ (chainStoreForm K).H, h0 <+: h →
      V h ≤ expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g := by
  refine (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => h0 <+: h →
      V h ≤ expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K) prof h g)
    fun h hh ih h0h => ?_
  by_cases hn : (chainStoreForm K).IsNonterminal h
  · rw [expectFrom_of_nonterminal _ prof _ hn]
    refine le_trans (hstep h h0h hn) (Finset.sum_le_sum fun x _ => ?_)
    rw [moveProb_toSimultaneous]
    exact mul_le_mul_of_nonneg_left (ih x (chainStore_mem_of_isNonterminal hn x)
      (h0h.trans (List.prefix_append h [x]))) (hprof h hn x)
  · have ht : (chainStoreForm K).IsFiniteTerminal h := ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩
    rw [expectFrom_of_terminal _ prof _ ht]
    exact hterm h h0h ht

/-! ### Positions and movers -/

/-- The position `2·(completed periods) + (pending entry)` never decreases along a history. -/
theorem kw_pos_rank (h w : List Bool) :
    2 * (chainStorePos h).1 + (if (chainStorePos h).2 then 1 else 0) ≤
      2 * (chainStorePos (h ++ w)).1 + (if (chainStorePos (h ++ w)).2 then 1 else 0) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [← List.append_assoc, chainStorePos_append_singleton]
    rcases hq : chainStorePos (h ++ w) with ⟨j, p⟩
    rw [hq] at ih
    cases p <;> cases x <;> simp [chainStoreNext] at ih ⊢ <;> omega

theorem kw_player_some {h : List Bool} {k : Fin K}
    (hp : (chainStoreForm K).player h = some k) : chainStorePos h = (k.val, false) := by
  simp only [chainStoreForm] at hp
  split_ifs at hp with h1 h2
  cases hp
  exact Prod.ext rfl (by simpa using h1)

theorem kw_lt_of_nonterminal {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h)
    (hc : (chainStorePos h).2 = false) : (chainStorePos h).1 < K := by
  obtain ⟨-, h2⟩ := chainStore_isNonterminal_iff.mp hn
  rcases h2 with h2 | h2
  · rw [hc] at h2
    cases h2
  · unfold chainStoreCount at h2
    simpa [hc] using h2

theorem kw_player_none {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h)
    (hp : (chainStoreForm K).player h = none) : (chainStorePos h).2 = true := by
  by_contra hc
  simp only [Bool.not_eq_true] at hc
  rw [chainStore_player_of_not_pending hc (kw_lt_of_nonterminal hn hc)] at hp
  cases hp

variable (P : KWParams)

/-- Every `σᵢ(θᵢ)(h)` is a probability distribution on `{false, true}`. -/
theorem kwσ_mem (i : Option (Fin K)) (t : kwTypes K i) (h : List Bool) :
    (∀ x, 0 ≤ kwσ K P i t h x) ∧ ∑ x, kwσ K P i t h x = 1 := by
  rcases i with _ | k
  · simp only [kwσ_cs]
    exact ⟨kwMix_mem (kwFight_mem P _ _ (kwBelief_mem P K h).1), kwMix_sum _⟩
  · simp only [kwσ_ch]
    exact ⟨kwMix_mem (kwOut_mem P _ _), kwMix_sum _⟩

/-- A profile in which one player deviates to a behavioral strategy is a distribution at every
nonterminal history. -/
theorem kw_dev_mem (θ : (i : Option (Fin K)) → kwTypes K i) (i : Option (Fin K))
    (s : List Bool → Bool → ℝ) (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous i s)
    {h : List Bool} (hn : (chainStoreForm K).IsNonterminal h) :
    (∀ x, 0 ≤ devProfile (kwσ K P) θ i s ((chainStoreForm K).player h) h x) ∧
      ∑ x, devProfile (kwσ K P) θ i s ((chainStoreForm K).player h) h x = 1 := by
  by_cases hi : (chainStoreForm K).player h = i
  · rw [hi, devProfile_self]
    obtain ⟨h1, -, h3⟩ := hs h hn hi.symm
    exact ⟨h1, h3⟩
  · rw [devProfile_of_ne (kwσ K P) θ s hi]
    exact kwσ_mem P _ _ h

/-! ### The chain-store's value -/

/-- The value of the regular (`tough = false`) or tough chain-store after `h` under the pair:
its payoff so far plus its continuation value. -/
noncomputable def kwValCS (K : ℕ) (tough : Bool) (h : List Bool) : ℝ :=
  kwPayList (kwEventCS P.a tough) h +
    if (chainStorePos h).2 then
      kwContQ P.a P.b tough (K - ((chainStorePos h).1 + 1)) (kwBelief K P.b P.ε h)
    else kwContR P.a P.b tough (K - (chainStorePos h).1) (kwBelief K P.b P.ε h)

/-- At a challenger's history the chain-store's value is the average under the challenger's
strategy. -/
theorem kwValCS_ch {h : List Bool} {j : ℕ} (hpos : chainStorePos h = (j, false)) (hj : j < K)
    (tough : Bool) (k : Fin K) (τ : kwTypes K (some k)) :
    ∑ x, kwσ K P (some k) τ h x * kwValCS P K tough (h ++ [x]) = kwValCS P K tough h := by
  rw [Fintype.sum_bool]
  simp only [kwσ_ch, kwValCS, kwPayList_append_singleton, chainStorePos_append_singleton,
    kwBelief_append_singleton, hpos, chainStoreNext, kwEventCS, kwBelStep, kwMix,
    Bool.false_eq_true, ↓reduceIte]
  rw [show K - j = (K - (j + 1)) + 1 by omega, kwContR_succ]
  ring

/-- At the chain-store's history the prescribed response averages the value and no response
improves on it. -/
theorem kwValCS_cs {h : List Bool} {j : ℕ} (hpos : chainStorePos h = (j, true)) (tough : Bool) :
    ∑ x, kwMix (kwFight P.b tough (K - (j + 1)) (kwBelief K P.b P.ε h)) x *
        kwValCS P K tough (h ++ [x]) = kwValCS P K tough h ∧
      ∀ x, kwValCS P K tough (h ++ [x]) ≤ kwValCS P K tough h := by
  have hm := kwBelief_mem P K h
  have hopt := kwContQ_opt P tough (K - (j + 1)) hm.1 hm.2
  have e : ∀ x, kwValCS P K tough (h ++ [x]) = kwPayList (kwEventCS P.a tough) h +
      (if x then kwCostC tough + kwContR P.a P.b tough (K - (j + 1)) 0 else
        kwCostF tough + kwContR P.a P.b tough (K - (j + 1))
          (kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h))) := by
    intro x
    cases x <;> simp only [kwValCS, kwPayList_append_singleton, chainStorePos_append_singleton,
      kwBelief_append_singleton, hpos, chainStoreNext, kwEventCS, kwBelStep,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  have e0 : kwValCS P K tough h = kwPayList (kwEventCS P.a tough) h +
      kwContQ P.a P.b tough (K - (j + 1)) (kwBelief K P.b P.ε h) := by
    simp only [kwValCS, hpos, ↓reduceIte]
  refine ⟨?_, fun x => ?_⟩
  · rw [Fintype.sum_bool, e true, e false, e0]
    simp only [kwMix, kwContQ, ↓reduceIte, Bool.false_eq_true]
    ring
  · rw [e x, e0]
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [hopt.1]
    · simp only [↓reduceIte]
      linarith [hopt.2]

theorem kwValCS_terminal {z : List Bool} (hz : (chainStoreForm K).IsFiniteTerminal z)
    (tough : Bool) : kwValCS P K tough z = kwPayList (kwEventCS P.a tough) z := by
  have hpos := chainStorePos_of_not_isNonterminal hz.1 fun hn => by
    obtain ⟨a, ha⟩ := hn.2
    exact hz.2 a ha
  simp [kwValCS, hpos, kwContR_zero]

/-- Type `t` of the chain-store, when it uses `s`: Definition 232.1's expected payoff is the
expectation under the profile in which the challengers follow `kwσ`. -/
theorem kw_typePayoff_cs (s : List Bool → Bool → ℝ) (t : kwTypes K none) (h : List Bool) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none s t h =
      expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
        (devProfile (kwσ K P) (kwθ K t) none s) h (kwPayoff K P none (kwθ K t)) := by
  unfold typePayoff
  rw [Finset.sum_eq_single (kwθ K t)]
  · have hw : othersWeight (kwμ K P) none t h (kwθ K t) = 1 := by
      unfold othersWeight
      simp only [kwθ_none, ↓reduceIte]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ none := Finset.ne_of_mem_erase hj
      simp [kwμ, hj']
    rw [hw, one_mul]
    rfl
  · intro θ _ hθ
    have : othersWeight (kwμ K P) none t h θ = 0 := by
      unfold othersWeight
      split_ifs with he
      · exact absurd (kw_prof_ext (by rw [he]; rfl)) hθ
      · rfl
    rw [this, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The chain-store's expected payoff from `h` under `kwσ` is its value `kwValCS`. -/
theorem kw_value_cs (t : kwTypes K none) {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none (kwσ K P none t)
      t h = kwValCS P K (decide (t.val = 1)) h := by
  rw [kw_typePayoff_cs, show kwσ K P none t = kwσ K P none (kwθ K t none) from rfl,
    devProfile_eq]
  have hprof : ∀ h', (chainStoreForm K).IsNonterminal h' → ∀ x,
      0 ≤ kwσ K P ((chainStoreForm K).player h') (kwθ K t ((chainStoreForm K).player h')) h' x :=
    fun h' _ x => (kwσ_mem P _ _ h').1 x
  have hstep : ∀ h', (chainStoreForm K).IsNonterminal h' →
      ∑ x, kwσ K P ((chainStoreForm K).player h') (kwθ K t ((chainStoreForm K).player h')) h' x *
        kwValCS P K (decide (t.val = 1)) (h' ++ [x]) = kwValCS P K (decide (t.val = 1)) h' := by
    intro h' hn
    rcases hpl : (chainStoreForm K).player h' with _ | k
    · have hp := kw_player_none hn hpl
      rcases hq : chainStorePos h' with ⟨j, p⟩
      rw [hq] at hp
      subst hp
      have := (kwValCS_cs (K := K) P hq (decide (t.val = 1))).1
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [kwσ_cs, hq]
      rfl
    · have hq := kw_player_some hpl
      exact kwValCS_ch P hq k.isLt _ k _
  have hterm : ∀ z, (chainStoreForm K).IsFiniteTerminal z →
      kwPayoff K P none (kwθ K t) z = kwValCS P K (decide (t.val = 1)) z := fun z hz => by
    rw [kwValCS_terminal P hz]
    rfl
  refine le_antisymm (kw_expect_le _ hprof _ _ h (fun z _ hz => (hterm z hz).le)
    (fun h' _ hn => (hstep h' hn).le) h hh (List.prefix_refl h))
    (kw_expect_ge _ hprof _ _ h (fun z _ hz => (hterm z hz).ge)
    (fun h' _ hn => (hstep h' hn).ge) h hh (List.prefix_refl h))

/-- No deviation of type `t` of the chain-store does better than its value. -/
theorem kw_typePayoff_cs_le (t : kwTypes K none) (s : List Bool → Bool → ℝ)
    (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous none s) {h : List Bool}
    (hh : h ∈ (chainStoreForm K).H) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none s t h ≤
      kwValCS P K (decide (t.val = 1)) h := by
  rw [kw_typePayoff_cs]
  refine kw_expect_le _ (fun h' hn => (kw_dev_mem P _ none s hs hn).1) _ _ h
    (fun z _ hz => by rw [kwValCS_terminal P hz]; rfl) (fun h' _ hn => ?_) h hh
    (List.prefix_refl h)
  rcases hpl : (chainStoreForm K).player h' with _ | k
  · have hp := kw_player_none hn hpl
    rcases hq : chainStorePos h' with ⟨j, p⟩
    rw [hq] at hp
    subst hp
    have hle := (kwValCS_cs (K := K) P hq (decide (t.val = 1))).2
    obtain ⟨h1, -, h3⟩ := hs h' hn hpl.symm
    rw [devProfile_self]
    calc ∑ x, s h' x * kwValCS P K (decide (t.val = 1)) (h' ++ [x])
        ≤ ∑ x, s h' x * kwValCS P K (decide (t.val = 1)) h' :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (h1 x)
      _ = kwValCS P K (decide (t.val = 1)) h' := by rw [← Finset.sum_mul, h3, one_mul]
  · have hq := kw_player_some hpl
    rw [devProfile_of_ne (kwσ K P) _ s (by simp)]
    exact (kwValCS_ch P hq k.isLt _ k _).le

/-! ### A challenger's value -/

/-- Challenger `k + 1`'s value under the profile `prof` after histories from its own move on:
its payoff so far plus `b − φ` after its entry (`φ` the chain-store's fighting probability) and
`s(In)·(b − φ)` before its move. -/
noncomputable def kwValCh (k : ℕ) (prof : Option (Fin K) → List Bool → Bool → ℝ)
    (h : List Bool) : ℝ :=
  kwPayList (kwEventCh P.b k) h +
    if chainStorePos h = (k, true) then P.b - prof none h false
    else if chainStorePos h = (k, false) then
      prof ((chainStoreForm K).player h) h true * (P.b - prof none (h ++ [true]) false)
    else 0

theorem kwValCh_step (k : ℕ) (prof : Option (Fin K) → List Bool → Bool → ℝ) {h : List Bool}
    (hs : prof ((chainStoreForm K).player h) h true +
      prof ((chainStoreForm K).player h) h false = 1)
    (hr : k ≤ (chainStorePos h).1) :
    ∑ x, prof ((chainStoreForm K).player h) h x * kwValCh P k prof (h ++ [x]) =
      kwValCh P k prof h := by
  rw [Fintype.sum_bool]
  rcases hpos : chainStorePos h with ⟨j, p⟩
  rw [hpos] at hr
  simp only at hr
  rcases eq_or_lt_of_le hr with rfl | hjk
  · cases p with
    | false =>
      simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton, hpos,
        chainStoreNext, kwEventCh, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true,
        and_false, Nat.succ_ne_self]
      linear_combination (kwPayList (kwEventCh P.b k) h) * hs
    | true =>
      have hpl := chainStore_player_of_pending (K := K) (h := h) (by rw [hpos])
      rw [hpl] at hs ⊢
      simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton, hpos,
        chainStoreNext, kwEventCh, ↓reduceIte, Prod.mk.injEq, and_true, and_false,
        Nat.succ_ne_self, Bool.false_eq_true]
      linear_combination (kwPayList (kwEventCh P.b k) h + P.b) * hs
  · have h1 : j ≠ k := hjk.ne'
    have h2 : j + 1 ≠ k := by omega
    cases p <;> simp only [kwValCh, kwPayList_append_singleton, chainStorePos_append_singleton,
      hpos, chainStoreNext, kwEventCh, ↓reduceIte, Prod.mk.injEq, h1, h2, false_and,
      Bool.false_eq_true, and_false] <;>
      linear_combination (kwPayList (kwEventCh P.b k) h) * hs

/-- Challenger `k + 1`'s expected payoff at its own history `h` when it uses `s` and the
chain-store's type is `θ_CS`. -/
theorem kw_expect_ch (k : Fin K) (θ : (i : Option (Fin K)) → kwTypes K i)
    (s : List Bool → Bool → ℝ) (hs : IsBehavStrategy (chainStoreForm K).toSimultaneous (some k) s)
    {h : List Bool} (hh : h ∈ (chainStoreForm K).H) (hpos : chainStorePos h = (k.val, false)) :
    expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
        (devProfile (kwσ K P) θ (some k) s) h (kwPayoff K P (some k) θ) =
      kwPayList (kwEventCh P.b k.val) h +
        s h true * (P.b - kwσ K P none (θ none) (h ++ [true]) false) := by
  set prof := devProfile (kwσ K P) θ (some k) s with hprof
  have hval : kwValCh P k.val prof h = kwPayList (kwEventCh P.b k.val) h +
      s h true * (P.b - kwσ K P none (θ none) (h ++ [true]) false) := by
    have hpl : (chainStoreForm K).player h = some k := by
      rw [chainStore_player_of_not_pending (by rw [hpos]) (by rw [hpos]; exact k.isLt)]
      congr 1
      ext
      simp [hpos]
    simp only [kwValCh, hpos, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte,
      hpl, hprof, devProfile_self]
    rw [devProfile_of_ne (kwσ K P) θ s (by simp)]
  rw [← hval]
  have hterm : ∀ z, h <+: z → (chainStoreForm K).IsFiniteTerminal z →
      kwPayoff K P (some k) θ z = kwValCh P k.val prof z := by
    intro z _ hz
    have hz' := chainStorePos_of_not_isNonterminal hz.1 fun hn => by
      obtain ⟨a, ha⟩ := hn.2
      exact hz.2 a ha
    have h1 : ¬ (K, false) = (k.val, true) := by simp
    have h2 : ¬ (K, false) = (k.val, false) := by simp [k.isLt.ne']
    simp only [kwValCh, hz', h1, h2, ↓reduceIte, add_zero]
    rfl
  have hstep : ∀ h', h <+: h' → (chainStoreForm K).IsNonterminal h' →
      ∑ x, prof ((chainStoreForm K).player h') h' x * kwValCh P k.val prof (h' ++ [x]) =
        kwValCh P k.val prof h' := by
    intro h' hpre hn
    refine kwValCh_step P k.val prof ?_ ?_
    · have := (kw_dev_mem P θ (some k) s hs hn).2
      rwa [Fintype.sum_bool] at this
    · obtain ⟨w, rfl⟩ := hpre
      have := kw_pos_rank h w
      rw [hpos] at this
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at this
      split_ifs at this <;> omega
  have hp : ∀ h', (chainStoreForm K).IsNonterminal h' → ∀ x,
      0 ≤ prof ((chainStoreForm K).player h') h' x :=
    fun h' hn => (kw_dev_mem P θ (some k) s hs hn).1
  exact le_antisymm
    (kw_expect_le _ hp _ _ h (fun z hz ht => (hterm z hz ht).le)
      (fun h' hpre hn => (hstep h' hpre hn).le) h hh (List.prefix_refl h))
    (kw_expect_ge _ hp _ _ h (fun z hz ht => (hterm z hz ht).ge)
      (fun h' hpre hn => (hstep h' hpre hn).ge) h hh (List.prefix_refl h))

/-- Challenger `k + 1`'s expected payoff (Definition 232.1) averages over the chain-store's
types with the belief `µ_CS(h)`. -/
theorem kw_typePayoff_ch (k : Fin K) (s : List Bool → Bool → ℝ) (t : kwTypes K (some k))
    (h : List Bool) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) (some k) s t h =
      ∑ t' : kwTypes K none, kwμ K P none h t' *
        expectFrom (chainStoreForm K).toSimultaneous (chainStore_isFinite K)
          (devProfile (kwσ K P) (kwθ K t') (some k) s) h (kwPayoff K P (some k) (kwθ K t')) := by
  unfold typePayoff
  rw [← Equiv.sum_comp (kwProfEquiv K).symm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have e : (kwProfEquiv K).symm t' = kwθ K t' := rfl
  rw [e]
  congr 1
  unfold othersWeight
  split_ifs with hc
  · rw [Finset.prod_eq_single_of_mem none (by simp) fun j _ hj => by simp [kwμ, hj]]
    rfl
  · exact absurd (kw_ch_eq _ _) hc

/-- The challenger's comparison: entering with probability `1 − kwOut` is optimal against the
average fighting probability `(1 − µ)φ_R + µ`. -/
theorem kw_challenger_opt (n : ℕ) {m s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * (P.b - ((1 - m) * kwFightR P.b n m + m * 1)) ≤
      (1 - kwOut P.a P.b (n + 1) m) * (P.b - ((1 - m) * kwFightR P.b n m + m * 1)) := by
  have had := claim_12_3_ad P n (m := m)
  rcases lt_trichotomy m (P.b ^ (n + 1)) with h | h | h
  · rw [kwOut_of_lt P h, sub_zero, one_mul]
    have := had.1 h
    nlinarith
  · rw [h, (claim_12_3_ab P n).1]
    simp
  · rw [kwOut_of_gt P h, sub_self, zero_mul]
    have := had.2 h
    nlinarith

/-! ### Bayes' rule -/

/-- Bayes' rule after the chain-store's response `x` at belief `µ`, with the regular type
fighting with probability `kwFightR` and the tough type with probability `1`: the posterior
probability of `T` is `0` after `C` and `max{bⁿ, µ}` after `F`. -/
theorem kw_bayes_cs (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (x : Bool)
    (hD : 0 < kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) :
    (if x then 0 else kwUpd P.b n m) =
        kwMix 1 x * m / (kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) ∧
      1 - (if x then 0 else kwUpd P.b n m) =
        kwMix (kwFightR P.b n m) x * (1 - m) /
          (kwMix (kwFightR P.b n m) x * (1 - m) + kwMix 1 x * m) := by
  cases x with
  | true =>
    simp only [kwMix, ↓reduceIte, sub_self, zero_mul, add_zero, zero_div, sub_zero] at hD ⊢
    exact ⟨trivial, (div_self hD.ne').symm⟩
  | false =>
    simp only [kwMix, Bool.false_eq_true, ↓reduceIte, one_mul] at hD ⊢
    rcases hm0.eq_or_lt with rfl | hm
    · rw [kwFightR_at_zero] at hD
      simp at hD
    have hc := P.bpow_pos n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu : kwUpd P.b 0 m = 1 := by
        simp only [kwUpd, hm, ↓reduceIte, pow_zero]
        exact max_eq_left hm1
      rw [kwFightR_zero, hu, zero_mul, zero_add, div_self hm.ne']
      simp
    rcases le_or_gt (P.b ^ n) m with h | h
    · have hD1 : kwFightR P.b n m * (1 - m) + m = 1 := by
        rw [kwFightR_of_le P hn.ne' h]
        ring
      rw [hD1, div_one, div_one, kwUpd_of_ge P h, kwFightR_of_le P hn.ne' h, one_mul]
      exact ⟨rfl, rfl⟩
    · have h1m' : (1 : ℝ) - m ≠ 0 := by linarith [P.bpow_le_one n]
      have hD1 : kwFightR P.b n m * (1 - m) + m = m / P.b ^ n := by
        have := kw_fightbar P hn.ne' h
        linear_combination this
      rw [hD1, kwUpd_of_le P hm h.le, kwFightR_of_lt P hn.ne' h]
      constructor
      · field_simp
      · field_simp

/-! ### Exercise 243.1 -/

theorem kwσ_behav (i : Option (Fin K)) (t : kwTypes K i) :
    IsBehavStrategy (chainStoreForm K).toSimultaneous i (kwσ K P i t) :=
  fun h hn _ => ⟨(kwσ_mem P i t h).1, fun x hx => absurd
    ((mem_actionSetOf_toSimultaneous _).mpr (chainStore_mem_of_isNonterminal hn x)) hx,
    (kwσ_mem P i t h).2⟩

/-- **Exercise 243.1** (O&R, p. 243). The pair `((σᵢ), (µᵢ))` of Example 239.1 is a perfect
Bayesian equilibrium (Definition 232.1) of the perturbed chain-store game, for every number `K`
of challengers and all parameters `a > 1`, `0 < b < 1`, `0 < ε < 1`. -/
theorem exercise_243_1 : IsPBE (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) where
  behav := kwσ_behav P
  beliefs i h _ := by
    have hm := kwBelief_mem P K h
    rcases i with _ | k
    · refine ⟨fun t => ?_, ?_⟩
      · simp only [kwμ, ↓reduceIte]
        split_ifs <;> linarith
      · rw [kw_sum_cs]
        simp only [kwμ, kwR_val, kwT_val, ↓reduceIte]
        norm_num
    · refine ⟨fun t => by simp [kwμ], ?_⟩
      rw [kw_sum_ch]
      simp [kwμ]
  seqRational h hn i hi t s hs := by
    rcases i with _ | k
    · rw [kw_value_cs P t hn.1]
      exact kw_typePayoff_cs_le P t s hs hn.1
    · have hpos := kw_player_some (K := K) ((mem_players_toSimultaneous _).mp hi).symm
      rw [kw_typePayoff_ch, kw_typePayoff_ch, kw_sum_cs, kw_sum_cs,
        kw_expect_ch P k (kwθ K (kwR K)) s hs hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwT K)) s hs hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwR K)) _ (kwσ_behav P _ t) hn.1 hpos,
        kw_expect_ch P k (kwθ K (kwT K)) _ (kwσ_behav P _ t) hn.1 hpos]
      have hpos1 : chainStorePos (h ++ [true]) = (k.val, true) := by
        rw [chainStorePos_append_singleton, hpos]
        simp [chainStoreNext]
      have hb1 : kwBelief K P.b P.ε (h ++ [true]) = kwBelief K P.b P.ε h :=
        (claim_12_3_w P h).1 (by rw [hpos]) true
      have eR : kwσ K P none (kwθ K (kwR K) none) (h ++ [true]) false =
          kwFightR P.b (K - (k.val + 1)) (kwBelief K P.b P.ε h) := by
        rw [kwθ_none, kwσ_cs, hpos1, hb1]
        simp [kwMix, kwFight, kwR_val]
      have eT : kwσ K P none (kwθ K (kwT K) none) (h ++ [true]) false = 1 := by
        rw [kwθ_none, kwσ_cs]
        simp [kwMix, kwFight, kwT_val]
      have eμR : kwμ K P none h (kwR K) = 1 - kwBelief K P.b P.ε h := by simp [kwμ, kwR_val]
      have eμT : kwμ K P none h (kwT K) = kwBelief K P.b P.ε h := by simp [kwμ, kwT_val]
      have hK : K - k.val = (K - (k.val + 1)) + 1 := by have := k.isLt; omega
      have eσ : kwσ K P (some k) t h true =
          1 - kwOut P.a P.b ((K - (k.val + 1)) + 1) (kwBelief K P.b P.ε h) := by
        simp only [kwσ_ch, hpos, kwMix, ↓reduceIte]
        rw [hK]
      rw [eR, eT, eμR, eμT, eσ]
      obtain ⟨h1, -, h3⟩ := hs h hn hi
      rw [Fintype.sum_bool] at h3
      have hopt := kw_challenger_opt P (K - (k.val + 1)) (m := kwBelief K P.b P.ε h) (h1 true)
        (by linarith [h1 false])
      linear_combination hopt
  correctInitial i := by
    funext t
    rcases i with _ | k
    · simp [kwμ, kwGame, kwPrior, kwBelief_nil]
    · simp [kwμ, kwGame, kwPrior]
  actionDetermined h a ha := by
    refine ⟨fun i hi => ?_, fun i _ a' _ he => ?_⟩
    · rcases i with _ | k
      · have hp : (chainStorePos h).2 = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          exact hi (chainStore_player_of_pending hc).symm
        funext t
        simp only [kwμ, ↓reduceIte, (claim_12_3_w P h).1 hp a]
      · funext t
        simp [kwμ]
    · have e : a = a' := he
      subst e
      rfl
  bayes h a ha i hi hex t' := by
    have hn : (chainStoreForm K).IsNonterminal h :=
      (chainStoreForm K).isNonterminal_iff.mpr ⟨a, ha⟩
    have hi' := (mem_players_toSimultaneous _).mp hi
    obtain ⟨t0, hμ0, hσ0⟩ := hex
    change kwμ K P i (h ++ [a]) t' = kwσ K P i t' h a * kwμ K P i h t' /
      ∑ t, kwσ K P i t h a * kwμ K P i h t
    rcases i with _ | k
    · have hσ0' : 0 < kwσ K P none t0 h a := hσ0
      have hp := kw_player_none hn hi'.symm
      rcases hq : chainStorePos h with ⟨j, p⟩
      rw [hq] at hp
      subst hp
      have hm := kwBelief_mem P K h
      have eσ : ∀ t x, kwσ K P none t h x = kwMix (kwFight P.b (decide (t.val = 1))
          (K - (j + 1)) (kwBelief K P.b P.ε h)) x := fun t x => by rw [kwσ_cs, hq]
      have eR : ∀ x, kwσ K P none (kwR K) h x =
          kwMix (kwFightR P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) x := fun x => by
        rw [eσ]
        simp [kwFight, kwR_val]
      have eT : ∀ x, kwσ K P none (kwT K) h x = kwMix 1 x := fun x => by
        rw [eσ]
        simp [kwFight, kwT_val]
      have eμR : kwμ K P none h (kwR K) = 1 - kwBelief K P.b P.ε h := by simp [kwμ, kwR_val]
      have eμT : kwμ K P none h (kwT K) = kwBelief K P.b P.ε h := by simp [kwμ, kwT_val]
      have hb : kwBelief K P.b P.ε (h ++ [a]) =
          if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h) := by
        rw [kwBelief_append_singleton, hq]
        simp [kwBelStep]
      have eμR' : kwμ K P none (h ++ [a]) (kwR K) =
          1 - (if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) := by
        simp only [kwμ, kwR_val, ↓reduceIte, hb]
        simp
      have eμT' : kwμ K P none (h ++ [a]) (kwT K) =
          (if a then 0 else kwUpd P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) := by
        simp only [kwμ, kwT_val, ↓reduceIte, hb]
      have hD : 0 < kwMix (kwFightR P.b (K - (j + 1)) (kwBelief K P.b P.ε h)) a *
          (1 - kwBelief K P.b P.ε h) + kwMix 1 a * kwBelief K P.b P.ε h := by
        have hsum : 0 < ∑ t, kwσ K P none t h a * kwμ K P none h t := by
          refine Finset.sum_pos' (fun t _ => mul_nonneg ((kwσ_mem P _ t h).1 a) ?_)
            ⟨t0, Finset.mem_univ _, mul_pos hσ0' hμ0⟩
          rcases kw_cs_cases t with rfl | rfl
          · rw [eμR]
            linarith
          · rw [eμT]
            linarith
        rwa [kw_sum_cs, eR, eT, eμR, eμT] at hsum
      obtain ⟨b1, b2⟩ := kw_bayes_cs P (K - (j + 1)) hm.1 hm.2 a hD
      rw [kw_sum_cs, eR, eT, eμR, eμT]
      rcases kw_cs_cases t' with rfl | rfl
      · rw [eR, eμR, eμR']
        exact b2
      · rw [eT, eμT, eμT']
        exact b1
    · have hσ0' : kwσ K P (some k) t0 h a ≠ 0 := hσ0.ne'
      have e3 : ∀ τ, kwσ K P (some k) τ h a = kwσ K P (some k) t0 h a := fun τ => by
        rw [kwσ_ch, kwσ_ch]
      simp only [kwμ, reduceCtorEq, ↓reduceIte, mul_one]
      rw [kw_sum_ch, e3 t', e3 ⟨0, by simp⟩, div_self hσ0']

/-! ### Example 239.1 and the regular chain-store's value on the graph -/

/-- **Example 239.1** (O&R, pp. 239-241). In the perturbed chain-store game `kwGame K P` (payoffs:
`kwPay_flatten_cs`, `kwPay_flatten_ch`): the prior gives `T` probability `ε`; after the entry of
challenger `t(h) = j + 1` the regular chain-store cooperates if `t(h) = K`, fights if
`t(h) ≤ K − 1` and `µ_CS(h)(T) ≥ b^{K−t(h)}`, and otherwise fights with probability
`(1 − b^{K−t(h)})µ / ((1 − µ)b^{K−t(h)})`; the tough one fights; challenger `k + 1` stays out
with probability `1`, `1/a` or `0` according as `µ` is above, on or below `b^{K−k}`; the beliefs
start at `ε`, are unchanged by a challenger's move, and after a response become `0` after `C`
and `max{b^{K−t(h)}, µ}` (`0` if `µ = 0`) after `F`; and this pair is a perfect Bayesian
equilibrium (Exercise 243.1). -/
theorem example_239_1 :
    (kwGame K P).prior none (kwT K) = P.ε ∧ (kwGame K P).prior none (kwR K) = 1 - P.ε ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 = K → kwσ K P none (kwR K) h true = 1) ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 ≤ K - 1 →
      P.b ^ (K - (j + 1)) ≤ kwBelief K P.b P.ε h → kwσ K P none (kwR K) h false = 1) ∧
    (∀ h j, chainStorePos h = (j, true) → j + 1 ≤ K - 1 →
      kwBelief K P.b P.ε h < P.b ^ (K - (j + 1)) → kwσ K P none (kwR K) h false =
        (1 - P.b ^ (K - (j + 1))) * kwBelief K P.b P.ε h /
          ((1 - kwBelief K P.b P.ε h) * P.b ^ (K - (j + 1)))) ∧
    (∀ h, kwσ K P none (kwT K) h false = 1) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      P.b ^ (K - k.val) < kwBelief K P.b P.ε h → kwσ K P (some k) τ h false = 1) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      kwBelief K P.b P.ε h = P.b ^ (K - k.val) → kwσ K P (some k) τ h false = 1 / P.a) ∧
    (∀ (k : Fin K) τ h, chainStorePos h = (k.val, false) →
      kwBelief K P.b P.ε h < P.b ^ (K - k.val) → kwσ K P (some k) τ h true = 1) ∧
    kwμ K P none [] (kwT K) = P.ε ∧
    (∀ h j x, chainStorePos h = (j, false) → kwμ K P none (h ++ [x]) = kwμ K P none h) ∧
    (∀ h j, chainStorePos h = (j, true) → kwBelief K P.b P.ε (h ++ [true]) = 0) ∧
    (∀ h j, chainStorePos h = (j, true) → 0 < kwBelief K P.b P.ε h →
      kwBelief K P.b P.ε (h ++ [false]) = max (P.b ^ (K - (j + 1))) (kwBelief K P.b P.ε h)) ∧
    (∀ h j, chainStorePos h = (j, true) → kwBelief K P.b P.ε h = 0 →
      kwBelief K P.b P.ε (h ++ [false]) = 0) ∧
    IsPBE (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) := by
  refine ⟨by simp [kwGame, kwPrior, kwT_val], by simp [kwGame, kwPrior, kwR_val],
    fun h j hp hj => ?_, fun h j hp hj hm => ?_, fun h j hp hj hm => ?_, fun h => ?_,
    fun k τ h hp hm => ?_, fun k τ h hp hm => ?_, fun k τ h hp hm => ?_, by simp [kwμ, kwT_val,
    kwBelief_nil], fun h j x hp => ?_, fun h j hp => ?_, fun h j hp hm => ?_, fun h j hp hm => ?_,
    exercise_243_1 P⟩
  · rw [kwσ_cs, hp, show K - (j + 1) = 0 by omega]
    simp [kwMix, kwFight, kwR_val, kwFightR_zero]
  · rw [kwσ_cs, hp]
    simp only [kwMix, kwFight, kwR_val, Bool.false_eq_true, ↓reduceIte]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact kwFightR_of_le P (by omega) hm
  · rw [kwσ_cs, hp]
    simp only [kwMix, kwFight, kwR_val, Bool.false_eq_true, ↓reduceIte]
    simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact kwFightR_of_lt P (by omega) hm
  · rw [kwσ_cs]
    simp [kwMix, kwFight, kwT_val]
  · rw [kwσ_ch, hp]
    simp [kwMix, kwOut_of_gt P hm]
  · rw [kwσ_ch, hp, hm]
    simp [kwMix, kwOut_of_eq]
  · rw [kwσ_ch, hp]
    simp [kwMix, kwOut_of_lt P hm]
  · funext t
    simp only [kwμ, ↓reduceIte, (claim_12_3_w P h).1 (by rw [hp]) x]
  · exact (claim_12_3_w P h).2.1 (by rw [hp])
  · rw [kwBelief_append_singleton, hp]
    simp [kwBelStep, kwUpd, hm]
  · rw [kwBelief_append_singleton, hp, hm]
    simp [kwBelStep, kwUpd]

/-- **Claim** (O&R, §12.3.2, p. 243), in terms of Definition 232.1's expected payoffs: at a
challenger's history `h` whose belief is on the graph (`µ_CS(h)(T) = b^{K−j}` before challenger
`j + 1` moves), the regular chain-store's expected payoff under the pair is its payoff so far plus
`1` (the challenger's `Out` probability `1/a` makes `(1/a)·a + (1 − 1/a)·0 = 1`), which is what
makes fighting at the preceding entry (`−1 + 1`) as good as cooperating (`0`). -/
theorem claim_12_3_ac_value {h : List Bool} (hh : h ∈ (chainStoreForm K).H) {j : ℕ}
    (hpos : chainStorePos h = (j, false)) (hj : j < K)
    (hm : kwBelief K P.b P.ε h = P.b ^ (K - j)) :
    typePayoff (kwGame K P) (chainStore_isFinite K) (kwσ K P) (kwμ K P) none
      (kwσ K P none (kwR K)) (kwR K) h = kwPayList (kwEventCS P.a false) h + 1 := by
  have hd : decide ((kwR K).val = 1) = false := rfl
  rw [kw_value_cs P _ hh, hd]
  simp only [kwValCS, hpos, Bool.false_eq_true, ↓reduceIte]
  rw [hm, show K - j = (K - j - 1) + 1 by omega, (kwContR_reg P _).2 (Nat.succ_ne_zero _)]

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Refinements of sequential equilibrium: Example 244.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 243-244 (the
introduction of §12.4, Example 244.1 and Figure 244.1).

The game of Figure 244.1 has the game form `triForm` of project 11 (`ORSequentialEquilibrium`,
Figures 219.1-227.1): player 1 (`0`) chooses `L = 0` (ending the game with payoffs `(2, 2)`),
`M = 1` or `R = 2`; player 2 (`1`), at the information set `{M, R}`, chooses `ℓ = 0` or `r = 1`.
The payoffs (`w244`) are `(M, ℓ) ↦ (1, 3)`, `(M, r) ↦ (0, 0)`, `(R, ℓ) ↦ (0, 0)`,
`(R, r) ↦ (5, 1)`. Sequential equilibria are those of project 11 (`IsSeqEquilibrium`,
Definition 225.1), characterised for this game form by `tri_isSeqEquilibrium_iff`.

* `example_244_1_a`: `((R, r), µ(M) = 0)` is a sequential equilibrium, and every sequential
  equilibrium in which player 1 chooses `R` has `µ(M) = 0`.
* `example_244_1_b`: `((L, ℓ), µ(M) = α)` is a sequential equilibrium iff `α ≥ 1/4`; in
  particular with `α = 1/4` (`example_244_1_b_quarter`).
* `claim_12_4_c` (the caption of Figure 244.1): in every sequential equilibrium with outcome
  `L` (player 1 chooses `L` for sure, player 2 may mix) player 2's belief gives `M` probability
  at least `1/4`, so positive probability.
* `example_244_1_c`: `M` is strictly dominated by `L` for player 1 (whatever player 2 does).
* `example_244_1_d`: the belief `µ(M) = 0` forced by the domination argument supports only the
  sequential equilibrium `(R, r)`; no sequential equilibrium has outcome `L` and a belief
  excluding `M`.

The verbal parts of §12.4 (`claim_12_4_a`, `claim_12_4_b`: what refinements are) and the Notes
(`claim_12_4_f`, p. 254: attributions) have no formal content.

## Departures

* "In which player 2 believes ... that with high probability player 1 chose `M`": the
  equilibrium beliefs are exactly `µ(M) ≥ 1/4` (`example_244_1_b`); `µ(M) = 1/4` is not a "high"
  probability (`example_244_1_b_quarter`). See docs/corrections.md.
-/

namespace OR.PerfectBayesian

open OR.ImperfectInformation OR.PerfectInformation OR.SequentialEquilibrium

/-- The payoffs of Figure 244.1 (O&R, p. 244): `L` gives `(2, 2)`; `(M, ℓ)` `(1, 3)`, `(M, r)`
`(0, 0)`, `(R, ℓ)` `(0, 0)`, `(R, r)` `(5, 1)` (`L = 0`, `M = 1`, `R = 2`; `ℓ = 0`, `r = 1`). -/
def w244 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 1 else 3
  | [2, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The profile `(R, r)`. -/
noncomputable abbrev triRr : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 2) (triDirac 1)

/-- The profile `(L, ℓ)`. -/
noncomputable abbrev triLl : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 0)

/-- **Example 244.1** (O&R, p. 244), first sentence. The game of Figure 244.1 has a sequential
equilibrium with the outcome `(R, r)`: the profile `(R, r)` with the belief `µ(M) = 0`. Every
sequential equilibrium in which player 1 chooses `R` has `µ(M) = 0` (Bayes' rule). -/
theorem example_244_1_a :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triRr (triBel 0) ∧
      ∀ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ →
        β 0 triS0 2 = 1 → μ 1 triS1 [1] = 0 := by
  refine ⟨(tri_isSeqEquilibrium_iff w244 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 2)
    (triDirac_sum 2) (triDirac_nonneg 1) (by simp [triDirac]) (by simp [triDirac]) le_rfl
    zero_le_one, ⟨fun a => ?_, fun x hx => ?_⟩, fun _ => ?_⟩, fun β μ h h2 => ?_⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w244]
  · fin_cases x
    · norm_num [triV2, triProf, triDirac, triBel, w244]
    · norm_num [triV2, triProf, triDirac, triBel, w244]
    · exact absurd rfl hx
  · norm_num [triProf, triDirac, triBel]
  · obtain ⟨hA, -, hc⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
    have hs := tri_beh0_sum (hA.1 0)
    have h0 := (hA.1 0 triS0).1 0
    have h1 := (hA.1 0 triS0).1 1
    have hM : β 0 triS0 1 = 0 := by linarith
    have := hc (by linarith)
    rw [hM, h2, zero_add, mul_one] at this
    exact this

/-- **Example 244.1** (O&R, p. 244), second sentence, sharp form. For every belief `µ(M) = α`,
`α ∈ [0, 1]`, the assessment `((L, ℓ), µ)` is a sequential equilibrium iff `α ≥ 1/4`
(player 2 prefers `ℓ` iff `3α ≥ 1 - α`; his information set is not reached, so every belief
is consistent). -/
theorem example_244_1_b {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel α) ↔ 1 / 4 ≤ α := by
  have hA : IsAssessment triForm tri_finite triLl (triBel α) :=
    tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 0)
      (by simp [triDirac]) (by simp [triDirac]) hα0 hα1
  rw [tri_isSeqEquilibrium_iff]
  constructor
  · rintro ⟨-, ⟨-, h⟩, -⟩
    have := h 1 (by decide)
    norm_num [triV2, triProf, triDirac, triBel, w244] at this
    linarith
  · intro h
    refine ⟨hA, ⟨fun a => ?_, fun x hx => ?_⟩, fun hpos => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w244]
    · fin_cases x
      · norm_num [triV2, triProf, triDirac, triBel, w244]
      · norm_num [triV2, triProf, triDirac, triBel, w244]
        linarith
      · exact absurd rfl hx
    · norm_num [triProf, triDirac] at hpos

/-- **Example 244.1** (O&R, p. 244): the sequential equilibrium with outcome `(L, ℓ)` exists,
and it already exists with the belief `µ(M) = 1/4` (not a "high" probability, cf.
docs/corrections.md); with `µ(M) < 1/4` it does not. -/
theorem example_244_1_b_quarter :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel (1 / 4)) ∧
      ∀ α, 0 ≤ α → α < 1 / 4 →
        ¬ IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel α) :=
  ⟨(example_244_1_b (by norm_num) (by norm_num)).mpr le_rfl, fun _ h0 h1 h =>
    absurd ((example_244_1_b h0 (by linarith)).mp h) (not_le.mpr h1)⟩

/-- **Claim** (O&R, §12.4, caption of Figure 244.1). In every sequential equilibrium of the game
of Figure 244.1 with the outcome `L` (player 1 chooses `L` with probability one; player 2 may
randomise), player 2's belief assigns probability at least `1/4`, hence positive probability,
to player 1's having chosen `M`. (Player 1 needs `β₂(ℓ) ≥ 3/5` to prefer `L` to `R`, and player 2
uses `ℓ` with positive probability only if `3µ(M) ≥ 1 - µ(M)`.) -/
theorem claim_12_4_c {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (h : IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ)
    (hL : β 0 triS0 0 = 1) : 1 / 4 ≤ μ 1 triS1 [1] ∧ 0 < μ 1 triS1 [1] := by
  obtain ⟨hA, ⟨h1, h2⟩, -⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
  have hs0 := tri_beh0_sum (hA.1 0)
  have hb1 := (hA.1 0 triS0).1 1
  have hb2 := (hA.1 0 triS0).1 2
  have hM : β 0 triS0 1 = 0 := by linarith
  have hR : β 0 triS0 2 = 0 := by linarith
  have hs1 := tri_beh1_sum (hA.1 1)
  have hq0 := (hA.1 1 triS1).1 0
  have hq1 := (hA.1 1 triS1).1 1
  have hbs := tri_beliefs_sum (hA.2)
  have hR1 := h1 2
  rw [tri_behavPayoff, hL, hM, hR] at hR1
  norm_num [triV1, w244] at hR1
  have hr := h2 1 (by decide)
  norm_num [triV2, w244] at hr
  have hq : 3 / 5 ≤ β 1 triS1 0 := by linarith
  have key : 1 / 4 ≤ μ 1 triS1 [1] := by
    by_contra hc
    replace hc := not_le.mp hc
    have : β 1 triS1 0 * (μ 1 triS1 [1] * 3) + β 1 triS1 1 * μ 1 triS1 [2] < μ 1 triS1 [2] := by
      nlinarith
    linarith
  exact ⟨key, by linarith⟩

/-- **Example 244.1** (O&R, p. 244): "the action `M` for player 1 is strictly dominated by `L`":
whatever (behavioral) strategy player 2 uses, `M` gives player 1 at most `1 < 2`. -/
theorem example_244_1_c (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (hβ : triForm.IsBehavioral 1 (β 1)) : triV1 w244 β 1 < triV1 w244 β 0 := by
  have hs := tri_beh1_sum hβ
  have h1 := (hβ triS1).1 1
  norm_num [triV1, w244]
  linarith

/-- **Example 244.1** (O&R, p. 244), last sentence. If player 2 concludes that player 1 did
not choose `M` (`µ(M) = 0`), the only sequential equilibrium is `(R, r)`: player 2 must choose
`r` and player 1 then chooses `R`. Hence the argument excludes every belief that supports
`(L, ℓ)` (indeed every sequential equilibrium with outcome `L`). -/
theorem example_244_1_d :
    (∀ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ →
      μ 1 triS1 [1] = 0 → β 1 triS1 1 = 1 ∧ β 0 triS0 2 = 1) ∧
    ¬ ∃ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ ∧
      β 0 triS0 0 = 1 ∧ μ 1 triS1 [1] = 0 := by
  refine ⟨fun β μ h hμ => ?_, fun ⟨β, μ, h, hL, hμ⟩ => ?_⟩
  · obtain ⟨hA, ⟨h1, h2⟩, -⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
    have hs1 := tri_beh1_sum (hA.1 1)
    have hq0 := (hA.1 1 triS1).1 0
    have hq1 := (hA.1 1 triS1).1 1
    have hbs := tri_beliefs_sum (hA.2)
    have hr := h2 1 (by decide)
    norm_num [triV2, w244, hμ] at hr
    have hm2 : μ 1 triS1 [2] = 1 := by linarith
    rw [hm2] at hr
    have hq : β 1 triS1 1 = 1 := by linarith
    refine ⟨hq, ?_⟩
    have hs0 := tri_beh0_sum (hA.1 0)
    have hb0 := (hA.1 0 triS0).1 0
    have hb1 := (hA.1 0 triS0).1 1
    have hR1 := h1 2
    rw [tri_behavPayoff] at hR1
    norm_num [triV1, w244, hq, show β 1 triS1 0 = 0 by linarith] at hR1
    linarith
  · have := (claim_12_4_c h hL).2
    linarith

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed strategies in two-type, two-message, two-response signaling games

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1 (p. 237) and §12.4
(pp. 244-247): the tools for Example 244.2 (Beer or Quiche) and Exercise 246.2 (pre-trial
negotiation), signaling games (`sigBEGOA`) in which player 1 has two types (`tl`, `tr`), two
messages (`Bool`) and player 2 two responses (`Bool`), with mixed strategies.

* `sigMix x y`: the behavioral profile in which type `t` sends `m` with probability `x t m` and
  player 2 answers `m` by `r` with probability `y m r`.
* `IsSigMixEq p u x y ν`: the reduced conditions — `x`, `y`, `ν` are probability vectors, every
  type's mixture is optimal against `y` (`sigU`), every response mixture is optimal given the
  belief `ν m` (`sigV`), and `ν m` is given by Bayes' rule when `m` is sent with positive
  probability.
* `isSigMixEq_of_isPBE`: in every perfect Bayesian equilibrium (Definition 232.1) of the game the
  reduced strategies `σ₁(t)(∅)`, `σ₂((m))` and beliefs `µ₁((m))` satisfy `IsSigMixEq`;
  conversely (`isPBE_sigMix`) every solution of `IsSigMixEq` is a PBE (`sigMix x y`, `sigBel p ν`).
* `sigMix_isSE`: every solution of `IsSigMixEq` is (through the associated extensive game) a
  sequential equilibrium (Definition 225.1): trembles `(1 − ε)x + εg` where, at a message sent by
  no type, the tremble weights are chosen so that the posterior is exactly `(ν + ε)/(1 + 2ε)`.
* `sig_SE_reduced`: every sequential equilibrium of the associated game comes from a profile `σ`
  whose reduced strategies, with some beliefs, satisfy `IsSigMixEq` (Proposition 234.1).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-- The behavioral profile of a two-message, two-response signaling game in which type `t` of
player 1 sends `m` with probability `x t m` and player 2 answers `m` by `r` with probability
`y m r`. -/
def sigMix (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) :
    (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  Fin.cons (fun t _ a => Sum.elim (x t) (fun _ => 0) a)
    (fun _ _ h a => match h with
      | Sum.inl m :: _ => Sum.elim (fun _ => 0) (y m) a
      | _ => 0)

theorem sigMix_zero (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (t : exTypes 0)
    (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 0 t h a = Sum.elim (x t) (fun _ => 0) a :=
  rfl

theorem sigMix_one (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1) (m : Bool)
    (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 1 w (Sum.inl m :: h) a = Sum.elim (fun _ => 0) (y m) a :=
  rfl

theorem sigMix_one_nil (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1)
    (a : Bool ⊕ Bool) : sigMix x y 1 w [] a = 0 :=
  rfl

theorem sigMix_one_inr (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1)
    (r : Bool) (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 1 w (Sum.inr r :: h) a = 0 :=
  rfl

/-- Type `t`'s expected payoff from the message `m` when player 2 answers `m` by `y m`. -/
def sigU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (y : Bool → Bool → ℝ) (t : exTypes 0)
    (m : Bool) : ℝ :=
  y m true * u 0 t m true + y m false * u 0 t m false

/-- Player 2's expected payoff from the response `r` to `m` given the belief `ν m`. -/
def sigV (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (m r : Bool) :
    ℝ :=
  ν m tl * u 1 tl m r + ν m tr * u 1 tr m r

/-- The reduced equilibrium conditions of a two-type, two-message, two-response signaling game
with priors `p` and payoffs `u`: `x t`, `y m`, `ν m` are probability vectors; every type's
mixture is optimal against `y`; every response mixture is optimal given `ν m`; `ν m` follows
Bayes' rule whenever some type sends `m` with positive probability. -/
def IsSigMixEq (p : (i : Fin 2) → exTypes i → ℝ) (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ)
    (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) : Prop :=
  (∀ t m, 0 ≤ x t m) ∧ (∀ t, x t true + x t false = 1) ∧
  (∀ m r, 0 ≤ y m r) ∧ (∀ m, y m true + y m false = 1) ∧
  (∀ m t, 0 ≤ ν m t) ∧ (∀ m, ν m tl + ν m tr = 1) ∧
  (∀ t m', sigU u y t m' ≤ x t true * sigU u y t true + x t false * sigU u y t false) ∧
  (∀ m r', sigV u ν m r' ≤ y m true * sigV u ν m true + y m false * sigV u ν m false) ∧
  ∀ m, (∃ t, 0 < x t m) → ∀ t', ν m t' * (x tl m * p 0 tl + x tr m * p 0 tr) = x t' m * p 0 t'

/-! ### The profile `sigMix` -/

/-- `sigMix x y` is a profile of behavioral strategies when `x t` and `y m` are probability
vectors. -/
theorem sigMix_behav {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ} (hx0 : ∀ t m, 0 ≤ x t m)
    (hx1 : ∀ t, x t true + x t false = 1) (hy0 : ∀ m r, 0 ≤ y m r)
    (hy1 : ∀ m, y m true + y m false = 1) :
    ∀ j t, IsBehavStrategy (sigForm Bool Bool).toSimultaneous j (sigMix x y j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with m | r
      · exact hx0 t m
      · exact le_rfl
    · rcases a with m | r
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩))) ha
      · rfl
    · rw [Fintype.sum_sum_type]
      simp only [sigMix_zero, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero,
        Fintype.sum_bool]
      exact hx1 t
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with m' | r
      · exact le_rfl
      · exact hy0 m r
    · rcases a with m' | r
      · rfl
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩))) ha
    · rw [Fintype.sum_sum_type]
      simp only [sigMix_one, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add,
        Fintype.sum_bool]
      exact hy1 m

/-- A mixture of two values below `W` is below `W`. -/
theorem mix_le {a b c d W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hc : c ≤ W)
    (hd : d ≤ W) : a * c + b * d ≤ W := by
  have h1 := mul_le_mul_of_nonneg_left hc ha
  have h2 := mul_le_mul_of_nonneg_left hd hb
  have h3 : a * W + b * W = W := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Expected payoffs -/

variable (p : (i : Fin 2) → exTypes i → ℝ) (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1)
  (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ)

/-- Player 1's expected payoff at `∅` in a two-message, two-response signaling game. -/
theorem bsig_sender (σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ)
    (s : List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (t : exTypes 0) :
    typePayoff (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ 0 s t [] =
      μ 1 [] wu * (s [] (Sum.inl true) * (σ 1 wu [Sum.inl true] (Sum.inr true) * u 0 t true true +
          σ 1 wu [Sum.inl true] (Sum.inr false) * u 0 t true false) +
        s [] (Sum.inl false) * (σ 1 wu [Sum.inl false] (Sum.inr true) * u 0 t false true +
          σ 1 wu [Sum.inl false] (Sum.inr false) * u 0 t false false)) := by
  rw [sig_typePayoff_sender, sum_ex1]
  simp only [Fintype.sum_bool]

/-- Player 2's expected payoff after `(m)` in a two-type, two-response signaling game. -/
theorem bsig_receiver (σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ)
    (s : List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (m : Bool) :
    typePayoff (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ 1 s wu [Sum.inl m] =
      μ 0 [Sum.inl m] tl * (s [Sum.inl m] (Sum.inr true) * u 1 tl m true +
          s [Sum.inl m] (Sum.inr false) * u 1 tl m false) +
        μ 0 [Sum.inl m] tr * (s [Sum.inl m] (Sum.inr true) * u 1 tr m true +
          s [Sum.inl m] (Sum.inr false) * u 1 tr m false) := by
  rw [sig_typePayoff_receiver, sum_ex0]
  simp only [Fintype.sum_bool]

include hp1 in
theorem bsig_prior_one : p 1 wu = 1 := by
  have := hp1 1
  rwa [sum_ex1] at this

/-! ### Perfect Bayesian equilibria and the reduced conditions -/

/-- **Mixed PBE of a two-type signaling game, necessity.** In every perfect Bayesian
equilibrium (Definition 232.1) the reduced strategies `x t m = σ₁(t)(∅)(m)`,
`y m r = σ₂((m))(r)` and beliefs `ν m = µ₁((m))` satisfy `IsSigMixEq`. -/
theorem isSigMixEq_of_isPBE
    {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ) :
    IsSigMixEq p u (fun t m => σ 0 t [] (Sum.inl m)) (fun m r => σ 1 wu [Sum.inl m] (Sum.inr r))
      (fun m t => μ 0 [Sum.inl m] t) := by
  have hn0 : (sigForm Bool Bool).IsNonterminal [] := sigForm_isNonterminal_iff.mpr (Or.inl rfl)
  have hnm : ∀ m : Bool, (sigForm Bool Bool).IsNonterminal [Sum.inl m] := fun m =>
    sigForm_isNonterminal_iff.mpr (Or.inr ⟨m, rfl⟩)
  have hμ1 : μ 1 [] wu = 1 := by
    rw [hP.correctInitial 1]
    exact bsig_prior_one p hp1
  have hμ0 : μ 0 [] = p 0 := hP.correctInitial 0
  refine ⟨fun t m => (hP.behav 0 t [] hn0 rfl).1 _, fun t => ?_, fun m r =>
    (hP.behav 1 wu [Sum.inl m] (hnm m) rfl).1 _, fun m => ?_, fun m t =>
    (hP.beliefs 0 [Sum.inl m] (hnm m)).1 t, fun m => ?_, fun t m' => ?_, fun m r' => ?_,
    fun m ⟨t, ht⟩ t' => ?_⟩
  · have := sig_sum_inl (hP.behav 0 t)
    rwa [Fintype.sum_bool] at this
  · have := sig_sum_inr (hP.behav 1 wu) m
    rwa [Fintype.sum_bool] at this
  · have := (hP.beliefs 0 [Sum.inl m] (hnm m)).2
    rwa [sum_ex0] at this
  · have hs := sigPure_behav (fun _ => m') (fun _ => true) 0 t
    have := hP.seqRational [] hn0 0 rfl t _ hs
    rw [bsig_sender, bsig_sender, hμ1, one_mul, one_mul] at this
    unfold sigU
    cases m' <;> simpa [sigPure_zero] using this
  · have hs := sigPure_behav (fun _ => m) (fun _ => r') 1 wu
    have := hP.seqRational [Sum.inl m] (hnm m) 1 rfl wu _ hs
    rw [bsig_receiver, bsig_receiver] at this
    unfold sigV
    cases r' <;> simp only [sigPure_one, Sum.inr.injEq, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add] at this <;> linarith
  · have hm : [] ++ [Sum.inl m] ∈ (sigForm Bool Bool).H :=
      sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩)
    have hbu := hP.bayes [] (Sum.inl m) hm 0 rfl
      ⟨t, by rw [hμ0]; exact hp 0 t, ht⟩ t'
    simp only [List.nil_append, hμ0] at hbu
    change μ 0 [Sum.inl m] t' = σ 0 t' [] (Sum.inl m) * p 0 t' /
      ∑ t, σ 0 t [] (Sum.inl m) * p 0 t at hbu
    rw [sum_ex0] at hbu
    have hpos : 0 < σ 0 tl [] (Sum.inl m) * p 0 tl + σ 0 tr [] (Sum.inl m) * p 0 tr := by
      have a0 := (hP.behav 0 tl [] hn0 rfl).1 (Sum.inl m)
      have a1 := (hP.behav 0 tr [] hn0 rfl).1 (Sum.inl m)
      have p0 := hp 0 tl
      have p1 := hp 0 tr
      rcases ex0_cases t with rfl | rfl
      · nlinarith [mul_pos ht p0, mul_nonneg a1 p1.le]
      · nlinarith [mul_pos ht p1, mul_nonneg a0 p0.le]
    dsimp only
    rw [hbu, div_mul_cancel₀ _ hpos.ne']

/-- **Mixed PBE of a two-type signaling game, sufficiency.** Every solution of `IsSigMixEq` is a
perfect Bayesian equilibrium (Definition 232.1): the profile `sigMix x y` with the beliefs
`ν m` after `m` (`sigBel`). -/
theorem isPBE_sigMix {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (h : IsSigMixEq p u x y ν) :
    IsPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite (sigMix x y) (sigBel p ν) := by
  obtain ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩ := h
  have hpw := bsig_prior_one p hp1
  refine ⟨sigMix_behav hx0 hx1 hy0 hy1, fun i h hh => ?_, fun h hh i hi' t s hs => ?_,
    fun i => ?_, fun h a ha => ?_, fun h a ha i hi' hex t' => ?_⟩
  · -- beliefs
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩ <;>
      rcases fin_two_cases i with rfl | rfl
    · exact ⟨fun t => (hp 0 t).le, hp1 0⟩
    · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
    · refine ⟨fun t => hν0 m t, ?_⟩
      rw [sum_ex0]
      exact hν1 m
    · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
  · -- sequential rationality
    rw [mem_players_toSimultaneous] at hi'
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
    · rw [sigForm_player_nil] at hi'
      subst hi'
      rw [bsig_sender, bsig_sender]
      simp only [sigBel_one, hpw, one_mul, sigMix_zero, sigMix_one, Sum.elim_inl, Sum.elim_inr]
      have hs1 := sig_sum_inl hs
      rw [Fintype.sum_bool] at hs1
      have hs0 := (hs [] hh rfl).1
      have e1 := hS t true
      have e2 := hS t false
      unfold sigU at e1 e2
      exact mix_le (hs0 _) (hs0 _) hs1 e1 e2
    · rw [sigForm_player_cons] at hi'
      subst hi'
      rw [ex1_eq t, bsig_receiver, bsig_receiver]
      simp only [sigBel_zero_msg, sigMix_one, Sum.elim_inr]
      have hs1 := sig_sum_inr hs m
      rw [Fintype.sum_bool] at hs1
      have hs0 := (hs [Sum.inl m] hh rfl).1
      have e1 := hR m true
      have e2 := hR m false
      unfold sigV at e1 e2
      have := mix_le (hs0 _) (hs0 _) hs1 e1 e2
      linarith
  · -- correct initial beliefs
    funext t
    rcases fin_two_cases i with rfl | rfl
    · rfl
    · rfl
  · -- action-determined beliefs
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
      rw [mem_players_toSimultaneous, sigForm_player_nil] at hi
      rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · rfl
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
      rw [mem_players_toSimultaneous, sigForm_player_cons] at hi
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · exact absurd rfl hi
  · -- Bayesian updating
    rw [mem_players_toSimultaneous] at hi'
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hi'
      subst hi'
      obtain ⟨θ', -, hσ⟩ := hex
      change 0 < x θ' m at hσ
      have hb := hB m ⟨θ', hσ⟩ t'
      have hpos : 0 < x tl m * p 0 tl + x tr m * p 0 tr := by
        have a0 := hx0 tl m
        have a1 := hx0 tr m
        rcases ex0_cases θ' with rfl | rfl
        · nlinarith [mul_pos hσ (hp 0 tl), mul_nonneg a1 (hp 0 tr).le]
        · nlinarith [mul_pos hσ (hp 0 tr), mul_nonneg a0 (hp 0 tl).le]
      change ν m t' = x t' m * p 0 t' / ∑ t, x t m * p 0 t
      rw [sum_ex0, eq_div_iff hpos.ne', hb]
    · rw [sigForm_player_cons] at hi'
      subst hi'
      obtain ⟨θ', -, hσ⟩ := hex
      change 0 < y m r at hσ
      change p 1 t' = y m r * p 1 t' / ∑ t, y m r * p 1 t
      rw [sum_ex1, ex1_eq t', hpw, mul_one, div_self hσ.ne']

/-! ### Sequential equilibrium -/

/-- The tremble weight of type `t` on a message `m` sent by no type:
`(1 − p(t))(ν(m)(t) + e)/4` (`1 − p(t)` is the prior of the other type). -/
noncomputable def offW (p : (i : Fin 2) → exTypes i → ℝ) (ν : Bool → exTypes 0 → ℝ) (e : ℝ)
    (t : exTypes 0) (m : Bool) : ℝ :=
  (1 - p 0 t) * (ν m t + e) / 4

/-- The tremble distribution of type `t`: the weight `offW` on a message sent by no type, the
rest on the other message; `1/2` each when both messages are sent. -/
noncomputable def trG (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) (m : Bool) : ℝ :=
  if x tl m = 0 ∧ x tr m = 0 then offW p ν e t m
  else if x tl (!m) = 0 ∧ x tr (!m) = 0 then 1 - offW p ν e t (!m) else 1 / 2

/-- The trembled sender strategy `(1 − e)x + e·g`. -/
noncomputable def trX (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) (m : Bool) : ℝ :=
  (1 - e) * x t m + e * trG p x ν e t m

/-- The trembled response strategy `(1 − e)y + e/2`. -/
noncomputable def trY (y : Bool → Bool → ℝ) (e : ℝ) (m r : Bool) : ℝ :=
  (1 - e) * y m r + e / 2

variable {p}

include hp hp1 in
theorem offW_bounds {ν : Bool → exTypes 0 → ℝ} (hν0 : ∀ m t, 0 ≤ ν m t)
    (hν1 : ∀ m, ν m tl + ν m tr = 1) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (t : exTypes 0)
    (m : Bool) : 0 < offW p ν e t m ∧ offW p ν e t m < 1 := by
  have hs : p 0 tl + p 0 tr = 1 := by
    have := hp1 0
    rwa [sum_ex0] at this
  have h1 := hp 0 tl
  have h2 := hp 0 tr
  have hq : 0 < 1 - p 0 t ∧ 1 - p 0 t ≤ 1 := by
    rcases ex0_cases t with rfl | rfl <;> constructor <;> linarith
  have hνt : ν m t ≤ 1 := by
    have a := hν0 m tl
    have b := hν0 m tr
    rcases ex0_cases t with rfl | rfl <;> linarith [hν1 m]
  unfold offW
  constructor
  · exact div_pos (mul_pos hq.1 (by linarith [hν0 m t])) (by norm_num)
  · rw [div_lt_one (by norm_num)]
    nlinarith [hν0 m t]

include hp hp1 in
theorem trG_bounds {x : exTypes 0 → Bool → ℝ} {ν : Bool → exTypes 0 → ℝ}
    (hν0 : ∀ m t, 0 ≤ ν m t) (hν1 : ∀ m, ν m tl + ν m tr = 1) {e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1 / 2) (t : exTypes 0) (m : Bool) : 0 < trG p x ν e t m := by
  unfold trG
  have h1 := offW_bounds hp hp1 hν0 hν1 he0 he1 t m
  have h2 := offW_bounds hp hp1 hν0 hν1 he0 he1 t (!m)
  split_ifs
  · exact h1.1
  · linarith [h2.2]
  · norm_num

theorem trG_sum {x : exTypes 0 → Bool → ℝ} (hx1 : ∀ t, x t true + x t false = 1)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) :
    trG p x ν e t true + trG p x ν e t false = 1 := by
  have a := hx1 tl
  have b := hx1 tr
  unfold trG
  by_cases hT : x tl true = 0 ∧ x tr true = 0
  · have hF : ¬ (x tl false = 0 ∧ x tr false = 0) := fun hF => by linarith [hT.1, hF.1]
    simp only [hT, and_self, ↓reduceIte, hF, Bool.not_false]
    ring
  · by_cases hF : x tl false = 0 ∧ x tr false = 0
    · simp only [hT, ↓reduceIte, Bool.not_true, hF, and_self]
      ring
    · simp only [hT, ↓reduceIte, Bool.not_true, hF, Bool.not_false]
      norm_num

theorem continuous_trX (x : exTypes 0 → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (t : exTypes 0)
    (m : Bool) : Continuous fun e => trX p x ν e t m := by
  unfold trX trG offW
  split_ifs <;> fun_prop

/-- The trembles: `σⁿ = sigMix (trX εₙ) (trY εₙ)` with `εₙ = barEps n`. -/
noncomputable def sigTr (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (n : ℕ) :
    (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  sigMix (trX p x ν (barEps n)) (trY y (barEps n))

/-- The posterior about player 1 after `(m)` in a two-type signaling game. -/
theorem bsig_post (σ' : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (m : Bool) (t : exTypes 0) :
    typePosterior (sigBEGOA Bool Bool p hp hp1 u) σ' 0 [Sum.inl m] t =
      p 0 t * σ' 0 t [] (Sum.inl m) /
        (p 0 tl * σ' 0 tl [] (Sum.inl m) + p 0 tr * σ' 0 tr [] (Sum.inl m)) := by
  have hmem : [Sum.inl m] ∈ (sigForm Bool Bool).H := Or.inr (Or.inl ⟨m, rfl⟩)
  rw [typePosterior_of_mem _ _ hmem, sum_ex0]
  simp only [typeWeight, grid_like]
  rfl

/-- **Mixed equilibria are sequential equilibria.** Every solution of `IsSigMixEq` gives a
sequential equilibrium (Definition 225.1) of the extensive game associated with the signaling
game: the assessment of `sigMix x y` with the beliefs `sigBel p ν`. -/
theorem sigMix_isSE {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (h : IsSigMixEq p u x y ν) :
    IsSeqEquilibrium (assocForm (sigBEGOA Bool Bool p hp hp1 u))
      (assoc_finite (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite)
      (assoc_h0 (sigBEGOA Bool Bool p hp hp1 u)) (assocPayoff (sigBEGOA Bool Bool p hp hp1 u))
      (assocProfile (sigBEGOA Bool Bool p hp hp1 u) (sigMix x y))
      (prodBelief (sigBEGOA Bool Bool p hp hp1 u) (sigBel p ν)) := by
  have hP := isPBE_sigMix p hp hp1 u h
  obtain ⟨hx0, hx1, hy0, hy1, hν0, hν1, -, -, hB⟩ := h
  have hs : p 0 tl + p 0 tr = 1 := by
    have := hp1 0
    rwa [sum_ex0] at this
  -- the trembles are behavioral and completely mixed
  have hXpos : ∀ n t m, 0 < trX p x ν (barEps n) t m := fun n t m => by
    have he := barEps_pos n
    have he1 := barEps_le n
    unfold trX
    have := trG_bounds hp hp1 (x := x) hν0 hν1 he he1 t m
    nlinarith [hx0 t m]
  have hYpos : ∀ n m r, 0 < trY y (barEps n) m r := fun n m r => by
    have he := barEps_pos n
    have he1 := barEps_le n
    unfold trY
    nlinarith [hy0 m r]
  have hXsum : ∀ n t, trX p x ν (barEps n) t true + trX p x ν (barEps n) t false = 1 :=
    fun n t => by
      unfold trX
      linear_combination (1 - barEps n) * hx1 t + barEps n * trG_sum hx1 ν (barEps n) t
  have hYsum : ∀ n m, trY y (barEps n) m true + trY y (barEps n) m false = 1 := fun n m => by
    unfold trY
    linear_combination (1 - barEps n) * hy1 m
  have hb : ∀ n j t, IsBehavStrategy (sigForm Bool Bool).toSimultaneous j (sigTr p x y ν n j t) :=
    fun n => sigMix_behav (fun t m => (hXpos n t m).le) (hXsum n) (fun m r => (hYpos n m r).le)
      (hYsum n)
  have hpos : ∀ n j (t : exTypes j) h a, (sigForm Bool Bool).IsNonterminal h →
      (sigForm Bool Bool).player h = j → h ++ [a] ∈ (sigForm Bool Bool).H →
        0 < sigTr p x y ν n j t h a := by
    intro n j t h a _ hpl ha
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hpl
      subst hpl
      exact hXpos n t m
    · rw [sigForm_player_cons] at hpl
      subst hpl
      exact hYpos n m r
  -- convergence of the trembles
  have hXc : ∀ t m, Tendsto (fun n => trX p x ν (barEps n) t m) atTop (𝓝 (x t m)) := by
    intro t m
    have := ((continuous_trX (p := p) x ν t m).tendsto 0).comp barEps_tendsto
    simp only [trX, sub_zero, one_mul, zero_mul, add_zero] at this
    exact this
  have hYc : ∀ m r, Tendsto (fun n => trY y (barEps n) m r) atTop (𝓝 (y m r)) := by
    intro m r
    have := ((show Continuous fun e : ℝ => (1 - e) * y m r + e / 2 by fun_prop).tendsto
      0).comp barEps_tendsto
    simp only [sub_zero, one_mul, zero_div, add_zero] at this
    exact this
  have hconv : ∀ j t h a, Tendsto (fun n => sigTr p x y ν n j t h a) atTop
      (𝓝 (sigMix x y j t h a)) := by
    intro j t h a
    rcases fin_two_cases j with rfl | rfl
    · rcases a with m | r
      · exact hXc t m
      · exact tendsto_const_nhds
    · rcases h with _ | ⟨b, h⟩
      · exact tendsto_const_nhds
      · rcases b with m | r
        · rcases a with m' | r'
          · exact tendsto_const_nhds
          · exact hYc m r'
        · exact tendsto_const_nhds
  -- convergence of the posteriors
  have hpost : ∀ (j : Fin 2) (h : List (Bool ⊕ Bool)) (t : exTypes j),
      (sigForm Bool Bool).IsNonterminal h →
      Tendsto (fun n => typePosterior (sigBEGOA Bool Bool p hp hp1 u) (sigTr p x y ν n) j h t)
        atTop (𝓝 (sigBel p ν j h t)) := by
    intro j h t hn
    rcases fin_two_cases j with rfl | rfl
    · rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
      · simp only [typePosterior_nil, sigBel_zero_nil]
        exact tendsto_const_nhds
      · rw [sigBel_zero_msg]
        simp only [bsig_post, sigTr, sigMix_zero, Sum.elim_inl]
        by_cases hon : ∃ t', 0 < x t' m
        · have hden : 0 < p 0 tl * x tl m + p 0 tr * x tr m := by
            obtain ⟨t', ht'⟩ := hon
            have a0 := hx0 tl m
            have a1 := hx0 tr m
            rcases ex0_cases t' with rfl | rfl
            · nlinarith [mul_pos (hp 0 tl) ht', mul_nonneg (hp 0 tr).le a1]
            · nlinarith [mul_pos (hp 0 tr) ht', mul_nonneg (hp 0 tl).le a0]
          have hlim := (tendsto_const_nhds (x := p 0 t)).mul (hXc t m) |>.div
            (((tendsto_const_nhds (x := p 0 tl)).mul (hXc tl m)).add
              ((tendsto_const_nhds (x := p 0 tr)).mul (hXc tr m))) hden.ne'
          have hv : p 0 t * x t m / (p 0 tl * x tl m + p 0 tr * x tr m) = ν m t := by
            rw [div_eq_iff hden.ne']
            linear_combination -(hB m hon t)
          rw [hv] at hlim
          exact hlim
        · push Not at hon
          have hz : x tl m = 0 ∧ x tr m = 0 :=
            ⟨le_antisymm (hon tl) (hx0 tl m), le_antisymm (hon tr) (hx0 tr m)⟩
          have hg : ∀ n t', trX p x ν (barEps n) t' m =
              barEps n * ((1 - p 0 t') * (ν m t' + barEps n) / 4) := by
            intro n t'
            have hx := hx0 t' m
            have hxz : x t' m = 0 := by
              rcases ex0_cases t' with rfl | rfl
              · exact hz.1
              · exact hz.2
            simp only [trX, trG, hz.1, hz.2, and_self, ↓reduceIte, offW, hxz, mul_zero,
              zero_add]
          have hlim : Tendsto (fun n => (ν m t + barEps n) / (1 + 2 * barEps n)) atTop
              (𝓝 (ν m t)) := by
            have := ((tendsto_const_nhds (x := ν m t)).add barEps_tendsto).div
              ((tendsto_const_nhds (x := (1 : ℝ))).add
                ((tendsto_const_nhds (x := (2 : ℝ))).mul barEps_tendsto)) (by norm_num)
            simp only [add_zero, mul_zero, div_one] at this
            exact this
          refine hlim.congr fun n => ?_
          simp only [hg]
          have he := barEps_pos n
          have hq : ∀ t', 0 < 1 - p 0 t' := fun t' => by
            rcases ex0_cases t' with rfl | rfl
            · linarith [hp 0 tr]
            · linarith [hp 0 tl]
          have key : ∀ t', 0 < p 0 t' * (barEps n * ((1 - p 0 t') * (ν m t' + barEps n) / 4)) :=
            fun t' => mul_pos (hp 0 t') (mul_pos he (div_pos (mul_pos (hq t')
              (by linarith [hν0 m t'])) (by norm_num)))
          have hν := hν1 m
          rw [div_eq_div_iff (by linarith : (1 : ℝ) + 2 * barEps n ≠ 0)
            (by linarith [key tl, key tr])]
          rcases ex0_cases t with rfl | rfl <;>
            rw [show p 0 tr = 1 - p 0 tl by linarith, show ν m tr = 1 - ν m tl by linarith] <;>
            ring
    · have hh : h ∈ (sigForm Bool Bool).H := hn.1
      have hone : ∀ n, typePosterior (sigBEGOA Bool Bool p hp hp1 u) (sigTr p x y ν n) 1 h t =
          1 := by
        intro n
        have hL : ∀ t', 0 < typeLikelihood (sigForm Bool Bool).toSimultaneous
            (sigTr p x y ν n) 1 t' h :=
          fun t' => typeLikelihood_pos _ 1 t'
            (fun h' a hn' hpl ha => hpos n 1 t' h' a hn' hpl ha) h hh
        have hs1 := sum_typePosterior (sigBEGOA Bool Bool p hp hp1 u) _ hh
          (sum_typeWeight_pos (sigBEGOA Bool Bool p hp hp1 u) _ hL)
        rw [sum_ex1, ← ex1_eq t] at hs1
        exact hs1
      simp only [hone, sigBel_one]
      rw [ex1_eq t, bsig_prior_one p hp1]
      exact tendsto_const_nhds
  exact isSeqEquilibrium_of_isPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite hP
    (sigTr p x y ν) hb hpos hconv hpost

/-- **Sequential equilibria give the reduced conditions** (through Proposition 234.1). Every
sequential equilibrium `(β, µ)` of the extensive game associated with the signaling game comes
from a type-indexed profile `σ` (`βᵢ = σᵢ` on the information sets) whose reduced strategies,
with some beliefs `ν`, satisfy `IsSigMixEq`. -/
theorem sig_SE_reduced
    {β : (j : Fin 2) → (assocForm (sigBEGOA Bool Bool p hp hp1 u)).InfoSet j →
      AssocAct exTypes (Bool ⊕ Bool) → ℝ}
    {μ : (j : Fin 2) → (assocForm (sigBEGOA Bool Bool p hp hp1 u)).InfoSet j →
      List (AssocAct exTypes (Bool ⊕ Bool)) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm (sigBEGOA Bool Bool p hp hp1 u))
      (assoc_finite (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite)
      (assoc_h0 (sigBEGOA Bool Bool p hp hp1 u))
      (assocPayoff (sigBEGOA Bool Bool p hp hp1 u)) β μ) :
    ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
      (∀ i, assocBehav (sigBEGOA Bool Bool p hp hp1 u) σ i = β i) ∧
      ∃ ν, IsSigMixEq p u (fun t m => σ 0 t [] (Sum.inl m))
        (fun m r => σ 1 wu [Sum.inl m] (Sum.inr r)) ν := by
  obtain ⟨σ, hσ, μ', -, -, hP⟩ := proposition_234_1 _ _ hSE
  exact ⟨σ, hσ, _, isSigMixEq_of_isPBE p hp hp1 u hP⟩

/-- The pure profile `sigPure aS sS` is `sigMix` of the corresponding point masses. -/
theorem sigMix_pure (aS : exTypes 0 → Bool) (sS : Bool → Bool) :
    sigMix (fun t m => if m = aS t then 1 else 0) (fun m r => if r = sS m then 1 else 0) =
      sigPure aS sS := by
  funext j t h a
  rcases fin_two_cases j with rfl | rfl
  · rcases a with m | r
    · simp only [sigMix_zero, sigPure_zero, Sum.elim_inl, Sum.inl.injEq]
    · simp only [sigMix_zero, sigPure_zero, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
  · rcases h with _ | ⟨b, h⟩
    · rfl
    · rcases b with m | r
      · rcases a with m' | r'
        · simp only [sigMix_one, sigPure_one, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        · simp only [sigMix_one, sigPure_one, Sum.elim_inr, Sum.inr.injEq]
      · rfl

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 244.2: Beer or Quiche

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 244-246 (Example
244.2, Figure 245.1, and the discussion after it).

The game (`bqGame`, a signaling game `sigBEGOA`): player 1 is strong (`tl`, probability `0.9`)
or weak (`tr`, `0.1`), has breakfast `B = true` or `Q = false`; player 2 fights (`F = true`) or
not (`N = false`). Player 1 gets `2` if player 2 does not fight plus `1` for her preferred
breakfast (`B` if strong, `Q` if weak); player 2 gets `1` for fighting the weak or not fighting
the strong type (`bqU`).

* `bq_scalar`, `bq_iff`: **all equilibria.** With mixed strategies allowed, the reduced
  conditions `IsSigMixEq` hold iff the strategies and beliefs are of one of the two types of the
  book: type (a), `BQPoolB` (both types choose `B`, player 2 does not fight after `B` and believes
  `µ(weak | Q) ≥ 1/2` after `Q`, fighting after `Q` with probability `≥ 1/2`, for sure if
  `µ(weak | Q) > 1/2`), or type (b), `BQPoolQ` (symmetric). There are no separating or hybrid
  equilibria.
* `example_244_2_pbe`, `example_244_2_se`: every perfect Bayesian equilibrium (Definition 232.1)
  and every sequential equilibrium (Definition 225.1, through Proposition 234.1) is of type (a)
  or (b), and every profile of type (a) or (b) is a sequential equilibrium (and a PBE).
* `example_244_2_printed_false`: "player 2 fights if he observes `Q`" is not true of every
  equilibrium of the first type: at the belief `µ(weak | Q) = 1/2` player 2 may fight with any
  probability in `[1/2, 1]` (an explicit sequential equilibrium with probability `1/2`).
* `example_244_2_payoffs`: the equilibrium payoffs (type (a): strong `3`, weak `2`; type (b):
  strong `2`, weak `3`).
* `claim_12_4_d`: the argument against type (b), through MWG's intuitive criterion
  (`MWG.AdverseSelection.SignalingGame.ViolatesIC`, (13.AA.4)) on the bridge `toMWG13`: the pure
  equilibrium of type (b) is a PBE of MWG's signaling game and violates the intuitive criterion
  (`B` is equilibrium dominated for the weak type, not for the strong one, and against the belief
  "strong" the strong type gains by deviating); the pure equilibrium of type (a) with
  `µ(weak | Q) = 1` has reasonable beliefs and passes it.
* `claim_12_4_e`: the formal kernel of "the argument here is weaker than in Example 244.1": no
  message is strictly dominated for any type (`DominatedFor`, (13.AA.1)), unlike `M` in Example
  244.1 (`example_244_1_c`), so the argument needs the equilibrium payoffs.

## Departures

* The book's description of the two types has player 2 fight for sure after the off-path message;
  when his belief that player 1 is weak is exactly `1/2` he may also mix (fighting with
  probability at least `1/2`): `example_244_2_printed_false`, docs/corrections.md.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function
  MWG.AdverseSelection MWG.SimultaneousMoveGames

/-! ### The game -/

/-- The priors of Beer or Quiche: strong (`tl`) `0.9`, weak (`tr`) `0.1`; player 2 has one
type. -/
noncomputable def bqPrior : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then 1 / 10 else 9 / 10) else 1

theorem bqPrior_tl : bqPrior 0 tl = 9 / 10 := rfl

theorem bqPrior_tr : bqPrior 0 tr = 1 / 10 := rfl

theorem bqPrior_pos : ∀ i t, 0 < bqPrior i t := by
  intro i t
  rcases fin_two_cases i with rfl | rfl
  · rcases ex0_cases t with rfl | rfl
    · rw [bqPrior_tl]
      norm_num
    · rw [bqPrior_tr]
      norm_num
  · rw [show bqPrior 1 t = 1 from rfl]
    norm_num

theorem bqPrior_sum : ∀ i, ∑ t, bqPrior i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, bqPrior_tl, bqPrior_tr]
    norm_num
  · rw [sum_ex1]
    rfl

/-- The payoffs of Figure 245.1: player 1 (`0`) gets `2` if player 2 does not fight
(`r = false`) and `1` for her preferred breakfast (`B = true` for the strong type `tl`,
`Q = false` for the weak type `tr`); player 2 gets `1` for fighting the weak type or not
fighting the strong type. -/
def bqU (i : Fin 2) (t : exTypes 0) (m r : Bool) : ℝ :=
  if i = 0 then (if r then 0 else 2) + (if m = decide ((t : ℕ) = 0) then 1 else 0)
  else if (t : ℕ) = 1 then (if r then 1 else 0) else (if r then 0 else 1)

/-- Beer or Quiche (Figure 245.1) as a signaling game. -/
noncomputable abbrev bqGame : BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  sigBEGOA Bool Bool bqPrior bqPrior_pos bqPrior_sum bqU

theorem bqU_s_B (r : Bool) : bqU 0 tl true r = if r then 1 else 3 := by
  cases r <;> norm_num [bqU, tl_val]

theorem bqU_s_Q (r : Bool) : bqU 0 tl false r = if r then 0 else 2 := by
  cases r <;> norm_num [bqU, tl_val]

theorem bqU_w_B (r : Bool) : bqU 0 tr true r = if r then 0 else 2 := by
  cases r <;> norm_num [bqU, tr_val]

theorem bqU_w_Q (r : Bool) : bqU 0 tr false r = if r then 1 else 3 := by
  cases r <;> norm_num [bqU, tr_val]

theorem bqU_2s (m r : Bool) : bqU 1 tl m r = if r then 0 else 1 := by
  simp [bqU, tl_val]

theorem bqU_2w (m r : Bool) : bqU 1 tr m r = if r then 1 else 0 := by
  simp [bqU, tr_val]

/-! ### The classification, on the reduced variables -/

/-- Equilibrium of the first type (`sB`, `wB`: probabilities of `B`; `fB`, `fQ`: probabilities
of fighting; `vB`, `vQ`: beliefs that player 1 is weak). -/
def BQA (sB wB fB fQ vB vQ : ℝ) : Prop :=
  sB = 1 ∧ wB = 1 ∧ fB = 0 ∧ vB = 1 / 10 ∧ 1 / 2 ≤ vQ ∧ 1 / 2 ≤ fQ ∧ (1 / 2 < vQ → fQ = 1)

/-- Equilibrium of the second type. -/
def BQB (sB wB fB fQ vB vQ : ℝ) : Prop :=
  sB = 0 ∧ wB = 0 ∧ fQ = 0 ∧ vQ = 1 / 10 ∧ 1 / 2 ≤ vB ∧ 1 / 2 ≤ fB ∧ (1 / 2 < vB → fB = 1)

theorem eq_zero_of_mul_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a * b ≤ 0) : a = 0 :=
  le_antisymm (by nlinarith) ha

/-- **Beer or Quiche on the reduced variables.** For probabilities `sB, wB, fB, fQ, vB, vQ`
the equilibrium conditions (optimality of both types and of player 2's responses, Bayes' rule
on the path) hold iff the variables are of the first or the second type. -/
theorem bq_scalar {sB wB fB fQ vB vQ : ℝ} (hs0 : 0 ≤ sB) (hs1 : sB ≤ 1) (hw0 : 0 ≤ wB)
    (hw1 : wB ≤ 1) (hf0 : 0 ≤ fB) (hf1 : fB ≤ 1) (hg0 : 0 ≤ fQ) (hg1 : fQ ≤ 1) (hv0 : 0 ≤ vB)
    (hv1 : vB ≤ 1) (hq0 : 0 ≤ vQ) (hq1 : vQ ≤ 1) :
    ((1 - sB) * (1 + 2 * (fQ - fB)) ≤ 0 ∧ 0 ≤ sB * (1 + 2 * (fQ - fB)) ∧
      (1 - wB) * (2 * (fQ - fB) - 1) ≤ 0 ∧ 0 ≤ wB * (2 * (fQ - fB) - 1) ∧
      (1 - fB) * (2 * vB - 1) ≤ 0 ∧ fB * (1 - 2 * vB) ≤ 0 ∧
      (1 - fQ) * (2 * vQ - 1) ≤ 0 ∧ fQ * (1 - 2 * vQ) ≤ 0 ∧
      ((0 < sB ∨ 0 < wB) → vB * (9 * sB + wB) = wB) ∧
      ((sB < 1 ∨ wB < 1) → vQ * (9 * (1 - sB) + (1 - wB)) = 1 - wB)) ↔
    BQA sB wB fB fQ vB vQ ∨ BQB sB wB fB fQ vB vQ := by
  constructor
  · rintro ⟨SB, SQ, WB, WQ, RB1, RB2, RQ1, RQ2, BB, BQ⟩
    rcases lt_trichotomy (2 * (fQ - fB)) 1 with hD | hD | hD
    · rcases lt_trichotomy (2 * (fQ - fB)) (-1) with hE | hE | hE
      · -- both types strictly prefer `Q`
        have hsB : sB = 0 := le_antisymm (by nlinarith) hs0
        have hwB : wB = 0 := le_antisymm (by nlinarith) hw0
        have hvQ : vQ = 1 / 10 := by
          have := BQ (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfQ : fQ = 0 := eq_zero_of_mul_nonpos hg0 (by rw [hvQ]; norm_num) RQ2
        rw [hfQ] at hE
        have hvB : 1 / 2 ≤ vB := by nlinarith
        refine Or.inr ⟨hsB, hwB, hfQ, hvQ, hvB, by linarith, fun h => ?_⟩
        have := eq_zero_of_mul_nonpos (by linarith) (by linarith) RB1
        linarith
      · -- the strong type is indifferent
        have h2 : 2 * (fQ - fB) - 1 = -2 := by linarith
        rw [h2] at WQ
        have hwB : wB = 0 := by linarith
        have hsB : sB = 0 := by
          by_contra hne
          have hpos : 0 < sB := lt_of_le_of_ne hs0 (Ne.symm hne)
          have := BB (Or.inl hpos)
          rw [hwB, add_zero] at this
          have hvB : vB = 0 := by
            rcases mul_eq_zero.mp this with h | h
            · exact h
            · linarith
          have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
          linarith
        have hvQ : vQ = 1 / 10 := by
          have := BQ (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfQ : fQ = 0 := eq_zero_of_mul_nonpos hg0 (by rw [hvQ]; norm_num) RQ2
        have hfB : fB = 1 / 2 := by linarith
        rw [hfB] at RB1 RB2
        refine Or.inr ⟨hsB, hwB, hfQ, hvQ, by linarith, by linarith, fun h => ?_⟩
        linarith
      · -- strong prefers `B`, weak prefers `Q`: separating, impossible
        have hsB : sB = 1 := by
          have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
          linarith
        have hwB : wB = 0 := le_antisymm (by nlinarith) hw0
        have hvB : vB = 0 := by
          have := BB (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
        have hvQ : vQ = 1 := by
          have := BQ (Or.inr (by linarith))
          rw [hsB, hwB] at this
          linarith
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - fQ) (by rw [hvQ]; norm_num) RQ1
        linarith
    · -- the weak type is indifferent
      have hsB : sB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
        linarith
      have hB := BB (Or.inl (by linarith))
      rw [hsB] at hB
      have hvB : vB ≤ 1 / 9 := by nlinarith
      have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by linarith) RB2
      have hfQ : fQ = 1 / 2 := by linarith
      have hwB : wB = 1 := by
        by_contra hne
        have hlt : wB < 1 := lt_of_le_of_ne hw1 hne
        have := BQ (Or.inr hlt)
        rw [hsB] at this
        have h3 : (vQ - 1) * (1 - wB) = 0 := by linarith
        have hvQ : vQ = 1 := by
          rcases mul_eq_zero.mp h3 with h | h
          · linarith
          · linarith
        rw [hvQ, hfQ] at RQ1
        linarith
      rw [hwB] at hB
      rw [hfQ] at RQ1 RQ2
      refine Or.inl ⟨hsB, hwB, hfB, by linarith, by linarith, by linarith, fun h => ?_⟩
      linarith
    · -- both types strictly prefer `B`
      have hsB : sB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
        linarith
      have hwB : wB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - wB) (by linarith) WB
        linarith
      have hvB : vB = 1 / 10 := by
        have := BB (Or.inl (by linarith))
        rw [hsB, hwB] at this
        linarith
      have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
      rw [hfB] at hD
      have hvQ : 1 / 2 ≤ vQ := by nlinarith
      refine Or.inl ⟨hsB, hwB, hfB, hvB, hvQ, by linarith, fun h => ?_⟩
      have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - fQ) (by linarith) RQ1
      linarith
  · rintro (⟨rfl, rfl, rfl, rfl, hvQ, hfQ, hc⟩ | ⟨rfl, rfl, rfl, rfl, hvB, hfB, hc⟩)
    · refine ⟨by norm_num, by nlinarith, by norm_num, by nlinarith, by norm_num, by norm_num,
        ?_, by nlinarith, fun _ => by norm_num, fun h => by norm_num at h⟩
      rcases eq_or_lt_of_le hvQ with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num
    · refine ⟨by nlinarith, by norm_num, by nlinarith, by norm_num, ?_, by nlinarith,
        by norm_num, by norm_num, fun h => by norm_num at h, fun _ => by norm_num⟩
      rcases eq_or_lt_of_le hvB with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num

/-! ### All equilibria of Beer or Quiche -/

/-- The probability conditions of `IsSigMixEq` (the first six conjuncts). -/
def SigProb (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    Prop :=
  (∀ t m, 0 ≤ x t m) ∧ (∀ t, x t true + x t false = 1) ∧
  (∀ m r, 0 ≤ y m r) ∧ (∀ m, y m true + y m false = 1) ∧
  (∀ m t, 0 ≤ ν m t) ∧ (∀ m, ν m tl + ν m tr = 1)

/-- **Example 244.2** (O&R, pp. 244-245), the classification. In Beer or Quiche the reduced
equilibrium conditions (which are those of every PBE and every sequential equilibrium:
`example_244_2_pbe`, `example_244_2_se`) hold iff the strategies are probabilities and either
(type (a)) both types choose `B`, player 2 does not fight after `B` (belief `µ(weak | B) = 0.1`),
believes `µ(weak | Q) ≥ 1/2` and fights after `Q` with probability at least `1/2` (for sure if
`µ(weak | Q) > 1/2`), or (type (b)) symmetrically with `B` and `Q` exchanged. -/
theorem bq_iff (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    IsSigMixEq bqPrior bqU x y ν ↔ SigProb x y ν ∧
      (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) := by
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩
    refine ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, ?_⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    have hS1 := hS tl true
    have hS2 := hS tl false
    have hW1 := hS tr true
    have hW2 := hS tr false
    have hR1 := hR true true
    have hR2 := hR true false
    have hR3 := hR false true
    have hR4 := hR false false
    simp only [sigU, sigV, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, bqU_2s, bqU_2w, ↓reduceIte,
      Bool.false_eq_true, e1, e2, e3, e4, e5, e6] at hS1 hS2 hW1 hW2 hR1 hR2 hR3 hR4
    refine (bq_scalar (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
      (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
      (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
      (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mp
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, fun h => ?_, fun h => ?_⟩
    · have hex : ∃ t, 0 < x t true := by
        rcases h with h | h
        · exact ⟨tl, h⟩
        · exact ⟨tr, h⟩
      have := hB true hex tr
      rw [bqPrior_tl, bqPrior_tr] at this
      linarith
    · have hex : ∃ t, 0 < x t false := by
        rcases h with h | h
        · exact ⟨tl, by linarith⟩
        · exact ⟨tr, by linarith⟩
      have := hB false hex tr
      rw [bqPrior_tl, bqPrior_tr, e1, e2] at this
      linarith
  · rintro ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, hT⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    obtain ⟨SB, SQ, WB, WQ, RB1, RB2, RQ1, RQ2, BB, BQ⟩ :=
      (bq_scalar (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
        (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
        (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
        (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mpr hT
    refine ⟨hx0, hx1, hy0, hy1, hν0, hν1, fun t m' => ?_, fun m r' => ?_, fun m hm t' => ?_⟩
    · rcases ex0_cases t with rfl | rfl <;> cases m' <;>
        simp only [sigU, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, ↓reduceIte, Bool.false_eq_true,
          e1, e2, e3, e4] <;> linarith
    · cases m <;> cases r' <;>
        simp only [sigV, bqU_2s, bqU_2w, ↓reduceIte, Bool.false_eq_true, e3, e4, e5, e6] <;>
        linarith
    · cases m
      · have hlt : x tl true < 1 ∨ x tr true < 1 := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have := BQ hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [bqPrior_tl, bqPrior_tr, e1, e2, e6] <;> linarith
      · have hlt : 0 < x tl true ∨ 0 < x tr true := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        have := BB hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [bqPrior_tl, bqPrior_tr, e5] <;> linarith

/-- **Example 244.2** (O&R, pp. 244-245), perfect Bayesian equilibria. In every perfect Bayesian
equilibrium of Beer or Quiche (Definition 232.1, mixed strategies allowed) both types choose the
same breakfast, and the equilibrium is of type (a) or (b) (`bq_iff`). -/
theorem example_244_2_pbe {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE bqGame sigForm_finite σ μ) :
    BQA (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      BQB (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) :=
  ((bq_iff _ _ _).mp (isSigMixEq_of_isPBE bqPrior bqPrior_pos bqPrior_sum bqU hP)).2

/-- **Example 244.2** (O&R, pp. 244-245): "this game has two types of sequential equilibrium".
Every sequential equilibrium of the associated extensive game comes from a profile of type (a)
or (b); conversely every profile of type (a) or (b), with its beliefs, is a sequential
equilibrium (and a perfect Bayesian equilibrium). -/
theorem example_244_2_se :
    (∀ β μ, IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame) β μ →
      ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
        (∀ i, assocBehav bqGame σ i = β i) ∧ ∃ ν : Bool → exTypes 0 → ℝ,
          BQA (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          BQB (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr)) ∧
    ∀ x y ν, SigProb x y ν →
      (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) →
      IsPBE bqGame sigForm_finite (sigMix x y) (sigBel bqPrior ν) ∧
      IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame) (assocProfile bqGame (sigMix x y))
        (prodBelief bqGame (sigBel bqPrior ν)) := by
  refine ⟨fun β μ hSE => ?_, fun x y ν hp hT => ?_⟩
  · obtain ⟨σ, hσ, ν, hν⟩ := sig_SE_reduced bqPrior_pos bqPrior_sum bqU hSE
    exact ⟨σ, hσ, ν, ((bq_iff _ _ _).mp hν).2⟩
  · have h := (bq_iff x y ν).mpr ⟨hp, hT⟩
    exact ⟨isPBE_sigMix bqPrior bqPrior_pos bqPrior_sum bqU h,
      sigMix_isSE bqPrior_pos bqPrior_sum bqU h⟩

/-- The sender strategy "both types choose `m`". -/
def bqPool (m : Bool) : exTypes 0 → Bool → ℝ := fun _ m' => if m' = m then 1 else 0

/-- Player 2's strategy fighting after `B` with probability `a` and after `Q` with
probability `b`. -/
noncomputable def bqResp (a b : ℝ) : Bool → Bool → ℝ := fun m r =>
  if m then (if r then a else 1 - a) else (if r then b else 1 - b)

/-- The beliefs `µ(weak | B) = c`, `µ(weak | Q) = d`. -/
noncomputable def bqBel (c d : ℝ) : Bool → exTypes 0 → ℝ := fun m t =>
  if m then (if (t : ℕ) = 1 then c else 1 - c) else (if (t : ℕ) = 1 then d else 1 - d)

theorem bq_sigProb {m : Bool} {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    SigProb (bqPool m) (bqResp a b) (bqBel c d) := by
  refine ⟨fun t m' => ?_, fun t => ?_, fun m' r => ?_, fun m' => ?_, fun m' t => ?_,
    fun m' => ?_⟩
  · unfold bqPool
    split_ifs <;> norm_num
  · cases m <;> simp [bqPool]
  · unfold bqResp
    split_ifs <;> linarith
  · cases m' <;> simp [bqResp]
  · rcases ex0_cases t with rfl | rfl <;> cases m' <;> simp [bqBel, tl_val, tr_val] <;>
      linarith
  · cases m' <;> simp [bqBel, tl_val, tr_val]

/-- **Example 244.2** (O&R, p. 244), printed claim false: "player 2 fights if he observes `Q`"
does not hold in every equilibrium of the first type. Both types choosing `B`, player 2 not
fighting after `B` and fighting after `Q` with probability `1/2`, with the belief
`µ(weak | Q) = 1/2`, is a sequential equilibrium. -/
theorem example_244_2_printed_false :
    IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame)
        (assocProfile bqGame (sigMix (bqPool true) (bqResp 0 (1 / 2))))
        (prodBelief bqGame (sigBel bqPrior (bqBel (1 / 10) (1 / 2)))) ∧
      bqResp 0 (1 / 2) false true = 1 / 2 := by
  refine ⟨(example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).2, rfl⟩
  left
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun h => ?_⟩ <;>
    norm_num [bqResp, bqBel, tr_val] at *

/-- **Example 244.2** (O&R, pp. 244-245), equilibrium payoffs. In type (a) the strong type gets
`3` and the weak type `2`; in type (b) the strong type gets `2` and the weak type `3`. -/
theorem example_244_2_payoffs {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (hp : SigProb x y ν) :
    (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
      sigU bqU y tl true = 3 ∧ sigU bqU y tr true = 2) ∧
    (BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
      sigU bqU y tl false = 2 ∧ sigU bqU y tr false = 3) := by
  obtain ⟨-, -, -, hy1, -, -⟩ := hp
  have e3 : y true false = 1 - y true true := by linarith [hy1 true]
  have e4 : y false false = 1 - y false true := by linarith [hy1 false]
  refine ⟨fun ⟨_, _, hf, _⟩ => ?_, fun ⟨_, _, hf, _⟩ => ?_⟩ <;>
    simp only [sigU, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, ↓reduceIte, Bool.false_eq_true, e3,
      e4, hf] <;> constructor <;> ring

/-! ### The argument against type (b): MWG's intuitive criterion -/

/-- The point-mass belief on type `t`. -/
noncomputable def ptB (t : exTypes 0) : exTypes 0 → ℝ := fun θ => if θ = t then 1 else 0

theorem ptB_isBeliefOn (t : exTypes 0) : SignalingGame.IsBeliefOn {t} (ptB t) := by
  refine ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩
  · unfold ptB
    split_ifs <;> norm_num
  · simp [ptB]
  · unfold ptB at hθ
    split_ifs at hθ with h
    · exact h
    · norm_num at hθ

/-- Against the belief "strong", player 2's unique best response to any breakfast is `N`. -/
theorem bq_ne_strong (a : Bool) (s : (j : Unit) → Bool) :
    IsNashEquilibrium ((toMWG13 bqU).responseGame a (ptB tl)) s ↔ s () = false := by
  have hsum : ∀ s' : (j : Unit) → Bool, ((toMWG13 bqU).responseGame a (ptB tl)).payoff () s' =
      bqU 1 tl a (s' ()) := by
    intro s'
    simp [SignalingGame.responseGame, toMWG13, ptB]
  constructor
  · intro h
    have := h () false
    rw [hsum, hsum, update_self, bqU_2s, bqU_2s] at this
    by_contra hne
    simp only [Bool.not_eq_false] at hne
    norm_num [hne] at this
  · intro h j t
    cases j
    rw [hsum, hsum, update_self, h, bqU_2s, bqU_2s]
    cases t <;> norm_num

theorem bq_N_mem (a : Bool) :
    (fun _ => false) ∈ (toMWG13 bqU).eqResponses Set.univ a :=
  ⟨ptB tl, ⟨(ptB_isBeliefOn tl).1, (ptB_isBeliefOn tl).2.1, fun _ _ => Set.mem_univ _⟩,
    (bq_ne_strong a _).mpr rfl⟩

/-- **Claim** (O&R, §12.4, p. 245), the argument against equilibria of the second type, via
MWG's intuitive criterion (13.AA.4). The pure equilibrium of type (b) — both types choose `Q`,
player 2 fights after `B` and not after `Q`, believing `µ(weak | B) = 1` — is a perfect Bayesian
equilibrium of O&R (Definition 232.1) and of MWG's signaling game (`toMWG13`, through
`sig_isPBE_iff`). For the weak type `B` is equilibrium dominated (it yields at most `2` whatever
player 2 does, less than her equilibrium payoff `3`), for the strong type it is not; and against
the only reasonable belief (strong) the strong type gets `3 > 2` from `B`: the equilibrium
violates the intuitive criterion. -/
theorem claim_12_4_d :
    IsPBE bqGame sigForm_finite (sigPure (fun _ => false) id) (sigBel bqPrior (bqBel 1 (1 / 10)))
      ∧ (toMWG13 bqU).IsPBE (bqPrior 0) (fun _ => false) (fun m _ => m) (bqBel 1 (1 / 10)) ∧
      (∀ r, bqU 0 tr true r < sigU bqU (bqResp 1 0) tr false) ∧
      sigU bqU (bqResp 1 0) tl false < bqU 0 tl true false ∧
      (toMWG13 bqU).typesNotEqDominated
        ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} ∧
      (toMWG13 bqU).ViolatesIC ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) := by
  have hmix : sigMix (bqPool false) (bqResp 1 0) = sigPure (fun _ => false) id := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hP : IsPBE bqGame sigForm_finite (sigPure (fun _ => false) id)
      (sigBel bqPrior (bqBel 1 (1 / 10))) := by
    rw [← hmix]
    refine (example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).1
    right
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;>
      norm_num [bqPool, bqResp, bqBel, tr_val]
  have huS : ∀ θ, (toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m) θ =
      bqU 0 θ false false := fun θ => rfl
  have hT : (toMWG13 bqU).typesNotEqDominated
      ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} := by
    ext θ
    rcases ex0_cases θ with rfl | rfl
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      change ¬ (toMWG13 bqU).EqDominated _ true tl
      intro h
      have := h _ (bq_N_mem true)
      rw [huS] at this
      simp only [toMWG13, bqU_s_B, bqU_s_Q] at this
      norm_num at this
    · have hne : tr ≠ tl := by decide
      refine ⟨fun h => ?_, fun h => absurd (Set.mem_singleton_iff.mp h) hne⟩
      exfalso
      change ¬ (toMWG13 bqU).EqDominated _ true tr at h
      apply h
      intro s _
      rw [huS]
      simp only [toMWG13, bqU_w_B, bqU_w_Q]
      cases s () <;> norm_num
  refine ⟨hP, (sig_isPBE_iff bqPrior bqPrior_pos bqPrior_sum bqU _ _ _).mp hP, fun r => ?_, ?_,
    hT, ⟨tl, true, fun s hs => ?_⟩⟩
  · simp only [sigU, bqResp, bqU_w_B, bqU_w_Q]
    cases r <;> norm_num
  · simp only [sigU, bqResp, bqU_s_B, bqU_s_Q]
    norm_num
  · have hic : (toMWG13 bqU).icTypes
        ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} := by
      simp [SignalingGame.icTypes, hT]
    rw [hic] at hs
    obtain ⟨μ, hμ, hne⟩ := hs
    have hμtr : μ tr = 0 := by
      by_contra h
      have := hμ.2.2 tr (lt_of_le_of_ne (hμ.1 tr) (Ne.symm h))
      exact absurd (Set.mem_singleton_iff.mp this) (by decide)
    have hμtl : μ tl = 1 := by
      have := hμ.2.1
      rw [sum_ex0, hμtr] at this
      linarith
    have hμe : μ = ptB tl := by
      funext θ
      rcases ex0_cases θ with rfl | rfl
      · simp [ptB, hμtl]
      · have : tr ≠ tl := by decide
        simp [ptB, hμtr, this]
    rw [hμe, bq_ne_strong] at hne
    rw [huS]
    simp only [toMWG13, hne, bqU_s_B, bqU_s_Q]
    norm_num

/-- **Claim** (O&R, §12.4, p. 245), type (a) survives: the pure equilibrium of type (a) with
`µ(weak | Q) = 1` (both types choose `B`, player 2 does not fight after `B` and fights after
`Q`) is a PBE of O&R and of MWG's signaling game whose beliefs are reasonable relative to
`Θ**` (only the weak type is not equilibrium dominated at `Q`), so it passes the intuitive
criterion. -/
theorem claim_12_4_d_typeA :
    IsPBE bqGame sigForm_finite (sigPure (fun _ => true) (fun m => !m))
        (sigBel bqPrior (bqBel (1 / 10) 1)) ∧
      ¬ (toMWG13 bqU).ViolatesIC ((toMWG13 bqU).eqPayoff (fun _ => true) (fun m _ => !m)) := by
  have hmix : sigMix (bqPool true) (bqResp 0 1) = sigPure (fun _ => true) (fun m => !m) := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hP : IsPBE bqGame sigForm_finite (sigPure (fun _ => true) (fun m => !m))
      (sigBel bqPrior (bqBel (1 / 10) 1)) := by
    rw [← hmix]
    refine (example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).1
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;>
      norm_num [bqPool, bqResp, bqBel, tr_val]
  refine ⟨hP, SignalingGame.passesIC_of_reasonable
    ((sig_isPBE_iff bqPrior bqPrior_pos bqPrior_sum bqU _ _ _).mp hP) ?_⟩
  intro a _ θ hθ
  change ¬ (toMWG13 bqU).EqDominated _ a θ
  intro h
  have := h _ (bq_N_mem a)
  simp only [SignalingGame.eqPayoff, toMWG13] at this
  cases a
  · -- at `Q` only the weak type has positive belief
    rcases ex0_cases θ with rfl | rfl
    · norm_num [bqBel, tl_val] at hθ
    · simp only [Bool.not_true, bqU_w_B, bqU_w_Q] at this
      norm_num at this
  · rcases ex0_cases θ with rfl | rfl
    · simp only [Bool.not_true, bqU_s_B] at this
      norm_num at this
    · simp only [Bool.not_true, bqU_w_B] at this
      norm_num at this

/-- **Claim** (O&R, §12.4, pp. 245-246), formal kernel: unlike `M` in Example 244.1
(`example_244_1_c`), no breakfast is strictly dominated for any type in Beer or Quiche
((13.AA.1): `N` after the first breakfast beats `F` after the other), so the argument against
type (b) must use the equilibrium payoffs ("relative to the equilibrium that is eliminated"). -/
theorem claim_12_4_e (a : Bool) (θ : exTypes 0) :
    ¬ (toMWG13 bqU).DominatedFor (fun _ => Set.univ) a θ ∧
      θ ∈ (toMWG13 bqU).typesUndominated a := by
  have h : ¬ (toMWG13 bqU).DominatedFor (fun _ => Set.univ) a θ := by
    rintro ⟨a', h⟩
    have := h (fun _ => false) trivial (fun _ => true) trivial
    simp only [toMWG13] at this
    rcases ex0_cases θ with rfl | rfl <;> cases a <;> cases a' <;>
      norm_num [bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q] at this
  exact ⟨h, h⟩

end OR.PerfectBayesian

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 246.2: pre-trial negotiation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 246-247 (Exercise
246.2, Figure 247.1).

Player 1 is non-negligent (`tl`) or negligent (`tr`, prior probability `q`, a parameter: the book
does not give it); she offers `3` (`true`) or `5` (`false`); player 2 accepts (`Y = true`) or
rejects (`N = false`). Payoffs (`ptU`, Figure 247.1): an accepted offer `o` gives `(-o, o)`; a
rejection gives `(-6, 0)` if player 1 is non-negligent and `(-11, 5)` if she is negligent.

* `exercise_246_2_a`: the situation as a signaling game (`ptGame q`, a `sigBEGOA`) with the payoffs
  of Figure 247.1.
* `pt_scalar`, `pt_iff`, `exercise_246_2_b`: **all sequential equilibria** (and PBE), for every
  prior `q ∈ (0, 1)`:
  - `PT5` (both types offer `5`, for every `q`): `5` is accepted, `µ(neg | 3) ≥ 3/5` and `3` is
    accepted with probability at most `1/3` (rejected for sure if `µ(neg | 3) > 3/5`);
  - `PT3` (both types offer `3`): if `q < 3/5`, `3` is accepted; if `q = 3/5`, `3` is accepted
    with probability `a₃` and `5` with probability `a₅ ≤ 4a₃/3`; if `q > 3/5` both offers are
    rejected; in all cases `5` is accepted unless `µ(neg | 5) = 1`;
  - `PTH` (only for `q > 3/5`): the non-negligent type offers `3`, the negligent type mixes,
    `µ(neg | 5) = 1`, and either both offers are rejected (when the negligent type offers `3`
    with probability `x ≥ 3(1 − q)/(2q)`), or `x = 3(1 − q)/(2q)` (so `µ(neg | 3) = 3/5`) and
    the acceptance probabilities satisfy `4a₃ = 3a₅ > 0`.
  There are no separating equilibria.
* `exercise_246_2_c`: a criterion ruling out unreasonable equilibria — the D1 criterion of
  Cho and Kreps (universal divinity of Banks and Sobel, for two types) `PassesD1`: after an
  unused message, a type for whom the set of player 2's responses (acceptance probabilities)
  making the deviation weakly profitable is contained in the set making it strictly profitable
  for the other type gets belief zero. Every `PT5` equilibrium fails it (the negligent type gains
  from offering `3` only if it is accepted with probability `≥ 3/4`, the non-negligent type for
  every probability `> 1/3`, so after `3` player 2 must believe "non-negligent" and accept),
  while for every `q` some sequential equilibrium of type `PT3` passes it.
  `exercise_246_2_c_ic`: MWG's intuitive criterion (13.AA.4) does not suffice: the pure `PT5`
  equilibrium has reasonable beliefs relative to `Θ**` and passes it.

## Departures

* The prior probability of negligence is not given in the book: it is a parameter `q ∈ (0, 1)`
  and the answer is given by cases (docs/corrections.md).
* "Player 1 has to pay 5 to player 2 if he is negligent": "he" is player 1 (pronoun slip).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function
  MWG.AdverseSelection MWG.SimultaneousMoveGames

/-! ### The game -/

/-- The priors: player 1 is negligent (`tr`) with probability `q`, non-negligent (`tl`) with
probability `1 − q`; player 2 has one type. -/
noncomputable def ptPrior (q : ℝ) : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then q else 1 - q) else 1

theorem ptPrior_tl (q : ℝ) : ptPrior q 0 tl = 1 - q := rfl

theorem ptPrior_tr (q : ℝ) : ptPrior q 0 tr = q := rfl

theorem ptPrior_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∀ i t, 0 < ptPrior q i t := by
  intro i t
  rcases fin_two_cases i with rfl | rfl
  · rcases ex0_cases t with rfl | rfl
    · rw [ptPrior_tl]
      linarith
    · rw [ptPrior_tr]
      exact hq0
  · rw [show ptPrior q 1 t = 1 from rfl]
    norm_num

theorem ptPrior_sum (q : ℝ) : ∀ i, ∑ t, ptPrior q i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, ptPrior_tl, ptPrior_tr]
    ring
  · rw [sum_ex1]
    rfl

/-- The payoffs of Figure 247.1 (O&R, p. 247): the offer `m` (`true`: `3`, `false`: `5`) accepted
(`r = true`) gives `(-o, o)`; rejected, `(-6, 0)` for the non-negligent type `tl` and `(-11, 5)`
for the negligent type `tr` (court expenses `6`, compensation `5` if negligent). -/
def ptU (i : Fin 2) (t : exTypes 0) (m r : Bool) : ℝ :=
  if i = 0 then (if r then -(if m then 3 else 5) else if (t : ℕ) = 1 then -11 else -6)
  else (if r then (if m then 3 else 5) else if (t : ℕ) = 1 then 5 else 0)

/-- **Exercise 246.2** (O&R, p. 246): the pre-trial negotiation game with prior `q` of
negligence. -/
noncomputable abbrev ptGame {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  sigBEGOA Bool Bool (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU

theorem ptU_n3 (r : Bool) : ptU 0 tl true r = if r then -3 else -6 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_n5 (r : Bool) : ptU 0 tl false r = if r then -5 else -6 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_g3 (r : Bool) : ptU 0 tr true r = if r then -3 else -11 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_g5 (r : Bool) : ptU 0 tr false r = if r then -5 else -11 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_2n3 (r : Bool) : ptU 1 tl true r = if r then 3 else 0 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_2n5 (r : Bool) : ptU 1 tl false r = if r then 5 else 0 := by
  cases r <;> norm_num [ptU, tl_val]

theorem ptU_2g3 (r : Bool) : ptU 1 tr true r = if r then 3 else 5 := by
  cases r <;> norm_num [ptU, tr_val]

theorem ptU_2g5 (r : Bool) : ptU 1 tr false r = 5 := by
  cases r <;> norm_num [ptU, tr_val]

/-- **Exercise 246.2 (a)** (O&R, p. 246). The pre-trial negotiation is a signaling game
(`IsSignalingGame`, §12.3.1): player 1 (who knows whether she is negligent) sends the offer,
player 2 (one type) accepts or rejects, the prior of negligence is `q`, and the payoffs are those
of Figure 247.1. -/
theorem exercise_246_2_a {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsSignalingGame (sigForm Bool Bool).toSimultaneous exTypes ∧
      (ptGame hq0 hq1).prior 0 tl = 1 - q ∧ (ptGame hq0 hq1).prior 0 tr = q ∧
      (∀ θ : (i : Fin 2) → exTypes i, θ 0 = tl →
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr true] = -3 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr true] = 3 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr false] = -6 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr false] = 0 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr true] = -5 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr true] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr false] = -6 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr false] = 0) ∧
      (∀ θ : (i : Fin 2) → exTypes i, θ 0 = tr →
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr true] = -3 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr true] = 3 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl true, Sum.inr false] = -11 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl true, Sum.inr false] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr true] = -5 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr true] = 5 ∧
        (ptGame hq0 hq1).payoff 0 θ [Sum.inl false, Sum.inr false] = -11 ∧
        (ptGame hq0 hq1).payoff 1 θ [Sum.inl false, Sum.inr false] = 5) := by
  refine ⟨sigForm_isSignalingGame (by simp), rfl, rfl, fun θ hθ => ?_, fun θ hθ => ?_⟩ <;>
    simp only [sigBEGOA, sigPay, hθ, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ptU_2n3, ptU_2n5, ptU_2g3,
      ptU_2g5, ↓reduceIte, Bool.false_eq_true] <;> norm_num

/-! ### The sequential equilibria, on the reduced variables -/

/-- Both types offer `5` (`xn`, `xg`: probabilities that the non-negligent and the negligent
type offer `3`; `a3`, `a5`: acceptance probabilities; `v3`, `v5`: beliefs of negligence). -/
def PT5 (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 0 ∧ xg = 0 ∧ a5 = 1 ∧ v5 = q ∧ 3 / 5 ≤ v3 ∧ a3 ≤ 1 / 3 ∧ (3 / 5 < v3 → a3 = 0)

/-- Both types offer `3`. -/
def PT3 (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 1 ∧ xg = 1 ∧ v3 = q ∧ (v5 < 1 → a5 = 1) ∧
    ((q < 3 / 5 ∧ a3 = 1) ∨ (q = 3 / 5 ∧ 3 * a5 ≤ 4 * a3) ∨ (3 / 5 < q ∧ a3 = 0 ∧ a5 = 0))

/-- The non-negligent type offers `3`, the negligent type mixes (only for `q > 3/5`). -/
def PTH (q xn xg a3 a5 v3 v5 : ℝ) : Prop :=
  xn = 1 ∧ 0 < xg ∧ xg < 1 ∧ 3 / 5 < q ∧ v5 = 1 ∧ v3 * ((1 - q) + q * xg) = q * xg ∧
    ((a3 = 0 ∧ a5 = 0 ∧ 3 * (1 - q) ≤ 2 * q * xg) ∨
      (2 * q * xg = 3 * (1 - q) ∧ 4 * a3 = 3 * a5 ∧ 0 < a5))

theorem nonpos_of_mul_nonpos_of_pos {a b : ℝ} (ha : 0 < a) (h : a * b ≤ 0) : b ≤ 0 := by
  nlinarith

/-- **Pre-trial negotiation on the reduced variables.** For a prior `q ∈ (0, 1)` and
probabilities `xn, xg, a3, a5, v3, v5`, the equilibrium conditions (optimality of both types
and of player 2's responses, Bayes' rule on the path) hold iff the variables are of type `PT5`,
`PT3` or `PTH`. -/
theorem pt_scalar {q xn xg a3 a5 v3 v5 : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hn0 : 0 ≤ xn)
    (hn1 : xn ≤ 1) (hg0 : 0 ≤ xg) (hg1 : xg ≤ 1) (h30 : 0 ≤ a3) (h31 : a3 ≤ 1) (h50 : 0 ≤ a5)
    (h51 : a5 ≤ 1) (hv30 : 0 ≤ v3) (hv31 : v3 ≤ 1) (hv50 : 0 ≤ v5) (hv51 : v5 ≤ 1) :
    ((1 - xn) * (3 * a3 - a5) ≤ 0 ∧ xn * (a5 - 3 * a3) ≤ 0 ∧
      (1 - xg) * (8 * a3 - 6 * a5) ≤ 0 ∧ xg * (6 * a5 - 8 * a3) ≤ 0 ∧
      (1 - a3) * (3 - 5 * v3) ≤ 0 ∧ a3 * (5 * v3 - 3) ≤ 0 ∧
      (1 - a5) * (5 - 5 * v5) ≤ 0 ∧ a5 * (5 * v5 - 5) ≤ 0 ∧
      ((0 < xn ∨ 0 < xg) → v3 * ((1 - q) * xn + q * xg) = q * xg) ∧
      ((xn < 1 ∨ xg < 1) → v5 * ((1 - q) * (1 - xn) + q * (1 - xg)) = q * (1 - xg))) ↔
    PT5 q xn xg a3 a5 v3 v5 ∨ PT3 q xn xg a3 a5 v3 v5 ∨ PTH q xn xg a3 a5 v3 v5 := by
  constructor
  · rintro ⟨Sn1, Sn2, Sg1, Sg2, R31, R32, R51, R52, B3, B5⟩
    rcases eq_or_lt_of_le hn0 with hxn | hxn
    · -- the non-negligent type offers `5` for sure
      subst hxn
      have hB5 := B5 (Or.inl (by norm_num))
      have hv5 : v5 < 1 := by
        by_contra h
        have h1 : v5 = 1 := le_antisymm hv51 (not_lt.mp h)
        rw [h1] at hB5
        nlinarith
      have ha5 : a5 = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
        linarith
      rw [ha5] at Sn1 Sg2
      have ha3 : a3 ≤ 1 / 3 := by linarith
      have hxg : xg = 0 := eq_zero_of_mul_nonpos hg0 (by linarith) Sg2
      rw [hxg] at hB5
      have hv5q : v5 = q := by linarith
      have hv3 : 3 / 5 ≤ v3 := by
        have := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
        linarith
      refine Or.inl ⟨rfl, hxg, ha5, hv5q, hv3, ha3, fun h => ?_⟩
      exact eq_zero_of_mul_nonpos h30 (by linarith) R32
    · rcases eq_or_lt_of_le hn1 with hxn' | hxn'
      · -- the non-negligent type offers `3` for sure
        subst hxn'
        rcases eq_or_lt_of_le hg1 with hxg | hxg
        · -- pooling on `3`
          subst hxg
          have hv3 : v3 = q := by
            have := B3 (Or.inl hxn)
            linarith
          have hc5 : v5 < 1 → a5 = 1 := fun h => by
            have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
            linarith
          rw [hv3] at R31 R32
          refine Or.inr (Or.inl ⟨rfl, rfl, hv3, hc5, ?_⟩)
          rcases lt_trichotomy q (3 / 5) with hq | hq | hq
          · left
            refine ⟨hq, ?_⟩
            have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a3) (by linarith) R31
            linarith
          · right; left
            exact ⟨hq, by linarith⟩
          · right; right
            have ha3 : a3 = 0 := eq_zero_of_mul_nonpos h30 (by linarith) R32
            refine ⟨hq, ha3, ?_⟩
            rw [ha3] at Sn2
            linarith
        · -- the negligent type offers `5` with positive probability
          have hv5 : v5 = 1 := by
            have := B5 (Or.inr hxg)
            have h2 : (v5 - 1) * (q * (1 - xg)) = 0 := by linarith
            rcases mul_eq_zero.mp h2 with h | h
            · linarith
            · exfalso
              nlinarith [mul_pos hq0 (by linarith : (0 : ℝ) < 1 - xg)]
          rcases eq_or_lt_of_le hg0 with hxg0 | hxg0
          · -- separating: impossible
            subst hxg0
            have hv3 : v3 = 0 := by
              have := B3 (Or.inl hxn)
              have h2 : v3 * (1 - q) = 0 := by linarith
              rcases mul_eq_zero.mp h2 with h | h
              · exact h
              · linarith
            rw [hv3] at R31
            have ha3 : a3 = 1 := by
              have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a3) (by norm_num) R31
              linarith
            rw [ha3] at Sg1
            linarith
          · -- the negligent type mixes
            have hB3 := B3 (Or.inl hxn)
            have hD : 0 < (1 - q) + q * xg := by nlinarith [mul_nonneg hq0.le hg0]
            have hind : 4 * a3 = 3 * a5 := by
              have h1 := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - xg) Sg1
              have h2 := nonpos_of_mul_nonpos_of_pos hxg0 Sg2
              linarith
            have hqx : q * xg < q := by nlinarith [mul_lt_mul_of_pos_left hxg hq0]
            refine Or.inr (Or.inr ⟨rfl, hxg0, hxg, ?_, hv5, by linarith, ?_⟩)
            · rcases eq_or_lt_of_le h50 with ha5 | ha5
              · rw [← ha5] at hind
                have ha3 : a3 = 0 := by linarith
                rw [ha3] at R31
                have hv3 : 3 / 5 ≤ v3 := by linarith
                nlinarith [mul_le_mul_of_nonneg_right hv3 hD.le]
              · have ha3 : 0 < a3 := by linarith
                have hv3a := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
                have hv3b := nonpos_of_mul_nonpos_of_pos ha3 R32
                have hv3 : v3 = 3 / 5 := by linarith
                rw [hv3] at hB3
                linarith
            · rcases eq_or_lt_of_le h50 with ha5 | ha5
              · rw [← ha5] at hind
                have ha3 : a3 = 0 := by linarith
                rw [ha3] at R31
                have hv3 : 3 / 5 ≤ v3 := by linarith
                refine Or.inl ⟨ha3, ha5.symm, ?_⟩
                nlinarith [mul_le_mul_of_nonneg_right hv3 hD.le]
              · have ha3 : 0 < a3 := by linarith
                have hv3a := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - a3) R31
                have hv3b := nonpos_of_mul_nonpos_of_pos ha3 R32
                have hv3 : v3 = 3 / 5 := by linarith
                rw [hv3] at hB3
                exact Or.inr ⟨by linarith, hind, ha5⟩
      · -- the non-negligent type mixes: impossible
        have h1 := nonpos_of_mul_nonpos_of_pos (by linarith : 0 < 1 - xn) Sn1
        have h2 := nonpos_of_mul_nonpos_of_pos hxn Sn2
        have hB5 := B5 (Or.inl hxn')
        have hv5 : v5 < 1 := by
          by_contra h
          have h3 : v5 = 1 := le_antisymm hv51 (not_lt.mp h)
          rw [h3] at hB5
          nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - q) (by linarith : (0 : ℝ) < 1 - xn)]
        have ha5 : a5 = 1 := by
          have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - a5) (by linarith) R51
          linarith
        have ha3 : a3 = 1 / 3 := by linarith
        rw [ha5, ha3] at Sg2
        have hxg : xg = 0 := eq_zero_of_mul_nonpos hg0 (by norm_num) Sg2
        have hv3 : v3 = 0 := by
          have := B3 (Or.inl hxn)
          rw [hxg] at this
          have h3 : v3 * ((1 - q) * xn) = 0 := by linarith
          rcases mul_eq_zero.mp h3 with h | h
          · exact h
          · exfalso
            nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - q) hxn]
        rw [hv3, ha3] at R31
        norm_num at R31
  · rintro (⟨rfl, rfl, rfl, rfl, hv3, ha3, hc⟩ | ⟨rfl, rfl, rfl, hc5, hcase⟩ |
      ⟨rfl, hg0', hg1', hq, rfl, hB3, hcase⟩)
    · refine ⟨by linarith, by norm_num, by linarith, by norm_num, by nlinarith, ?_, by norm_num,
        by nlinarith, fun h => by norm_num at h, fun _ => by ring⟩
      rcases eq_or_lt_of_le hv3 with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num
    · have hR51 : (1 - a5) * (5 - 5 * v5) ≤ 0 := by
        rcases eq_or_lt_of_le hv51 with h | h
        · rw [h]
          norm_num
        · rw [hc5 h]
          norm_num
      rcases hcase with ⟨hq, rfl⟩ | ⟨rfl, h⟩ | ⟨hq, rfl, rfl⟩
      · exact ⟨by norm_num, by linarith, by norm_num, by linarith, by norm_num, by nlinarith, hR51,
          by nlinarith, fun _ => by ring, fun h => by norm_num at h⟩
      · exact ⟨by norm_num, by linarith, by norm_num, by linarith, by norm_num, by norm_num, hR51,
          by nlinarith, fun _ => by ring, fun h => by norm_num at h⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by norm_num, hR51,
          by norm_num, fun _ => by ring, fun h => by norm_num at h⟩
    · have hD : 0 < (1 - q) + q * xg := by nlinarith
      have hS : 8 * a3 - 6 * a5 = 0 := by
        rcases hcase with ⟨rfl, rfl, -⟩ | ⟨-, h, -⟩ <;> linarith
      have hv3 : 3 / 5 ≤ v3 ∧ (0 < a3 → v3 = 3 / 5) := by
        rcases hcase with ⟨rfl, rfl, h⟩ | ⟨h, -, -⟩
        · refine ⟨?_, fun h' => absurd h' (lt_irrefl 0)⟩
          by_contra hlt
          have hlt' : v3 < 3 / 5 := not_le.mp hlt
          nlinarith [mul_lt_mul_of_pos_right hlt' hD]
        · have h5 : (5 * v3 - 3) * ((1 - q) + q * xg) = 0 := by linarith
          rcases mul_eq_zero.mp h5 with h6 | h6
          · exact ⟨by linarith, fun _ => by linarith⟩
          · linarith
      have hR32 : a3 * (5 * v3 - 3) ≤ 0 := by
        rcases eq_or_lt_of_le h30 with h | h
        · rw [← h]
          norm_num
        · rw [hv3.2 h]
          norm_num
      have hS' : 6 * a5 - 8 * a3 = 0 := by linarith
      refine ⟨by norm_num, ?_, by rw [hS]; norm_num, by rw [hS']; norm_num,
        by nlinarith [hv3.1], hR32,
        by norm_num, by norm_num, fun _ => by linarith, fun _ => by ring⟩
      rcases hcase with ⟨rfl, rfl, -⟩ | ⟨-, h, -⟩ <;> linarith

/-! ### All sequential equilibria -/

/-- **Exercise 246.2 (b)**, the reduced form. For every prior `q ∈ (0, 1)` the reduced
equilibrium conditions (those of every PBE and every sequential equilibrium) hold iff the
strategies are probabilities and of type `PT5`, `PT3` or `PTH`. -/
theorem pt_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    IsSigMixEq (ptPrior q) ptU x y ν ↔ SigProb x y ν ∧
      (PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PTH q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) := by
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩
    refine ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, ?_⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    have hS1 := hS tl true
    have hS2 := hS tl false
    have hW1 := hS tr true
    have hW2 := hS tr false
    have hR1 := hR true true
    have hR2 := hR true false
    have hR3 := hR false true
    have hR4 := hR false false
    simp only [sigU, sigV, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ptU_2n3, ptU_2n5, ptU_2g3, ptU_2g5,
      ↓reduceIte, Bool.false_eq_true, e1, e2, e3, e4, e5, e6] at hS1 hS2 hW1 hW2 hR1 hR2 hR3 hR4
    refine (pt_scalar hq0 hq1 (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
      (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
      (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
      (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mp
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, fun h => ?_, fun h => ?_⟩
    · have hex : ∃ t, 0 < x t true := by
        rcases h with h | h
        · exact ⟨tl, h⟩
        · exact ⟨tr, h⟩
      have := hB true hex tr
      rw [ptPrior_tl, ptPrior_tr] at this
      linarith
    · have hex : ∃ t, 0 < x t false := by
        rcases h with h | h
        · exact ⟨tl, by linarith⟩
        · exact ⟨tr, by linarith⟩
      have := hB false hex tr
      rw [ptPrior_tl, ptPrior_tr, e1, e2] at this
      linarith
  · rintro ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, hT⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    obtain ⟨Sn1, Sn2, Sg1, Sg2, R31, R32, R51, R52, B3, B5⟩ :=
      (pt_scalar hq0 hq1 (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
        (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
        (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
        (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mpr hT
    refine ⟨hx0, hx1, hy0, hy1, hν0, hν1, fun t m' => ?_, fun m r' => ?_, fun m hm t' => ?_⟩
    · rcases ex0_cases t with rfl | rfl <;> cases m' <;>
        simp only [sigU, ptU_n3, ptU_n5, ptU_g3, ptU_g5, ↓reduceIte, Bool.false_eq_true,
          e1, e2, e3, e4] <;> linarith
    · cases m <;> cases r' <;>
        simp only [sigV, ptU_2n3, ptU_2n5, ptU_2g3, ptU_2g5, ↓reduceIte, Bool.false_eq_true, e3,
          e4, e5, e6] <;> linarith
    · cases m
      · have hlt : x tl true < 1 ∨ x tr true < 1 := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have := B5 hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [ptPrior_tl, ptPrior_tr, e1, e2, e6] <;> linarith
      · have hlt : 0 < x tl true ∨ 0 < x tr true := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        have := B3 hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [ptPrior_tl, ptPrior_tr, e5] <;> linarith

/-- **Exercise 246.2 (b)** (O&R, p. 246): the sequential equilibria of the pre-trial negotiation
game, for every prior `q ∈ (0, 1)` of negligence. Every sequential equilibrium of the associated
extensive game comes from a profile of type `PT5`, `PT3` or `PTH` (the latter only for
`q > 3/5`); conversely every such profile, with its beliefs, is a sequential equilibrium (and a
perfect Bayesian equilibrium). -/
theorem exercise_246_2_b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ β μ, IsSeqEquilibrium (assocForm (ptGame hq0 hq1))
        (assoc_finite (ptGame hq0 hq1) sigForm_finite) (assoc_h0 (ptGame hq0 hq1))
        (assocPayoff (ptGame hq0 hq1)) β μ →
      ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
        (∀ i, assocBehav (ptGame hq0 hq1) σ i = β i) ∧ ∃ ν : Bool → exTypes 0 → ℝ,
          PT5 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          PT3 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          PTH q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr)) ∧
    ∀ x y ν, SigProb x y ν →
      (PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        PTH q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) →
      IsPBE (ptGame hq0 hq1) sigForm_finite (sigMix x y) (sigBel (ptPrior q) ν) ∧
      IsSeqEquilibrium (assocForm (ptGame hq0 hq1)) (assoc_finite (ptGame hq0 hq1) sigForm_finite)
        (assoc_h0 (ptGame hq0 hq1)) (assocPayoff (ptGame hq0 hq1))
        (assocProfile (ptGame hq0 hq1) (sigMix x y))
        (prodBelief (ptGame hq0 hq1) (sigBel (ptPrior q) ν)) := by
  refine ⟨fun β μ hSE => ?_, fun x y ν hp hT => ?_⟩
  · obtain ⟨σ, hσ, ν, hν⟩ := sig_SE_reduced (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU hSE
    exact ⟨σ, hσ, ν, ((pt_iff hq0 hq1 _ _ _).mp hν).2⟩
  · have h := (pt_iff hq0 hq1 x y ν).mpr ⟨hp, hT⟩
    exact ⟨isPBE_sigMix (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU h,
      sigMix_isSE (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU h⟩

/-- **Exercise 246.2 (b)**, perfect Bayesian equilibria: every PBE (Definition 232.1, mixed
strategies allowed) is of type `PT5`, `PT3` or `PTH`. -/
theorem exercise_246_2_b_pbe {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE (ptGame hq0 hq1) sigForm_finite σ μ) :
    PT5 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      PT3 q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      PTH q (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) :=
  ((pt_iff hq0 hq1 _ _ _).mp
    (isSigMixEq_of_isPBE (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU hP)).2

/-- **Exercise 246.2 (b)**: no separating sequential equilibrium (a type offering `3` for sure
while the other offers `5` for sure) exists, for any prior. -/
theorem exercise_246_2_b_no_separating {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ)
    (h : IsSigMixEq (ptPrior q) ptU x y ν) :
    ¬ ((x tl true = 1 ∧ x tr true = 0) ∨ (x tl true = 0 ∧ x tr true = 1)) := by
  rcases ((pt_iff hq0 hq1 x y ν).mp h).2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> linarith

/-! ### Exercise 246.2 (c): the D1 criterion -/

/-- Type `t`'s payoff from the message `m` when player 2 answers with `true` with probability
`a`. -/
def devU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (t : exTypes 0) (m : Bool) (a : ℝ) : ℝ :=
  a * u 0 t m true + (1 - a) * u 0 t m false

/-- Type `t`'s equilibrium payoff. -/
def eqU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (t : exTypes 0) : ℝ :=
  x t true * sigU u y t true + x t false * sigU u y t false

/-- The D1 elimination of type `t` at the message `m` (Cho and Kreps; for two types, Banks and
Sobel's universal divinity): every response of player 2 (probability `a` of `true`) that makes
`m` weakly profitable for `t` makes it strictly profitable for the other type `t'`, and some
response makes it strictly profitable for `t'`. -/
def D1Elim (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (m : Bool) (t t' : exTypes 0) : Prop :=
  t ≠ t' ∧ (∀ a, 0 ≤ a → a ≤ 1 → eqU u x y t ≤ devU u t m a → eqU u x y t' < devU u t' m a) ∧
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ eqU u x y t' < devU u t' m a

/-- **The D1 criterion** (a refinement of sequential equilibrium for signaling games): after a
message sent by no type, player 2's belief gives probability zero to every type eliminated by
`D1Elim`. -/
def PassesD1 (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) : Prop :=
  ∀ m, x tl m = 0 → x tr m = 0 → ∀ t t', D1Elim u x y m t t' → ν m t = 0

/-- **Exercise 246.2 (c)** (O&R, p. 246). The D1 criterion (Cho–Kreps; Banks–Sobel's divinity,
the reference of the exercise) rules out every equilibrium in which both types offer `5`: after
the unused offer `3` the negligent type would gain only if `3` were accepted with probability at
least `3/4`, the non-negligent type for every probability above `1/3`, so player 2 must believe
that the offer `3` comes from the non-negligent type; but all these equilibria have
`µ(neg | 3) ≥ 3/5`. On the other hand, for every prior `q` some sequential equilibrium in which
both types offer `3` passes the criterion (accepted offers if `q ≤ 3/5`, rejected offers if
`q > 3/5`). -/
theorem exercise_246_2_c {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ x y ν, SigProb x y ν →
      PT5 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
        ¬ PassesD1 ptU x y ν) ∧
    ∃ x y ν, SigProb x y ν ∧
      PT3 q (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∧
      IsSeqEquilibrium (assocForm (ptGame hq0 hq1)) (assoc_finite (ptGame hq0 hq1) sigForm_finite)
        (assoc_h0 (ptGame hq0 hq1)) (assocPayoff (ptGame hq0 hq1))
        (assocProfile (ptGame hq0 hq1) (sigMix x y))
        (prodBelief (ptGame hq0 hq1) (sigBel (ptPrior q) ν)) ∧
      PassesD1 ptU x y ν := by
  refine ⟨fun x y ν hp hT hD1 => ?_, ?_⟩
  · obtain ⟨hx0, hx1, hy0, hy1, -, -⟩ := hp
    obtain ⟨hn, hg, ha5, -, hv3, -, -⟩ := hT
    have e1 : x tl false = 1 := by linarith [hx1 tl]
    have e2 : x tr false = 1 := by linarith [hx1 tr]
    have e4 : y false false = 0 := by linarith [hy1 false]
    have hEq : ∀ t, eqU ptU x y t = -5 := by
      intro t
      rcases ex0_cases t with rfl | rfl <;>
        simp only [eqU, sigU, hn, hg, e1, e2, ha5, e4, ptU_n5, ptU_g5, ↓reduceIte,
          Bool.false_eq_true] <;> ring
    have hel : D1Elim ptU x y true tr tl := by
      refine ⟨by decide, fun a _ _ h => ?_, 1, by norm_num, le_rfl, ?_⟩
      · rw [hEq] at h ⊢
        simp only [devU, ptU_n3, ptU_g3, ↓reduceIte, Bool.false_eq_true] at h ⊢
        linarith
      · rw [hEq]
        simp only [devU, ptU_n3, ↓reduceIte, Bool.false_eq_true]
        norm_num
    have := hD1 true hn hg tr tl hel
    linarith
  · rcases le_or_gt q (3 / 5) with hq | hq
    · -- `3` accepted
      have hp : SigProb (bqPool true) (bqResp 1 1) (bqBel q q) :=
        bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0.le hq1.le
          hq0.le hq1.le
      have hT : PT3 q (bqPool true tl true) (bqPool true tr true) (bqResp 1 1 true true)
          (bqResp 1 1 false true) (bqBel q q true tr) (bqBel q q false tr) := by
        refine ⟨rfl, rfl, rfl, fun _ => rfl, ?_⟩
        rcases lt_or_eq_of_le hq with hq | hq
        · exact Or.inl ⟨hq, rfl⟩
        · refine Or.inr (Or.inl ⟨hq, ?_⟩)
          norm_num [bqResp]
      refine ⟨_, _, _, hp, hT, ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inr (Or.inl hT))).2,
        fun m hl _ t t' hD => ?_⟩
      cases m
      · exfalso
        obtain ⟨-, -, a, ha0, ha1, hlt⟩ := hD
        have hEq : ∀ t, eqU ptU (bqPool true) (bqResp 1 1) t = -3 := by
          intro t
          rcases ex0_cases t with rfl | rfl <;>
            norm_num [eqU, sigU, bqPool, bqResp, ptU_n3, ptU_g3]
        rw [hEq] at hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [devU, ptU_n5, ptU_g5, ↓reduceIte, Bool.false_eq_true] at hlt <;> linarith
      · norm_num [bqPool] at hl
    · -- both offers rejected
      have hp : SigProb (bqPool true) (bqResp 0 0) (bqBel q 1) :=
        bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0.le hq1.le
          (by norm_num) (by norm_num)
      have hT : PT3 q (bqPool true tl true) (bqPool true tr true) (bqResp 0 0 true true)
          (bqResp 0 0 false true) (bqBel q 1 true tr) (bqBel q 1 false tr) := by
        refine ⟨rfl, rfl, rfl, fun h => ?_, Or.inr (Or.inr ⟨hq, rfl, rfl⟩)⟩
        norm_num [bqBel, tr_val] at h
      refine ⟨_, _, _, hp, hT, ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inr (Or.inl hT))).2,
        fun m hl _ t t' hD => ?_⟩
      cases m
      · exfalso
        obtain ⟨hne, hsub, -⟩ := hD
        have hEq : eqU ptU (bqPool true) (bqResp 0 0) tl = -6 ∧
            eqU ptU (bqPool true) (bqResp 0 0) tr = -11 := by
          constructor <;> norm_num [eqU, sigU, bqPool, bqResp, ptU_n3, ptU_g3]
        rcases ex0_cases t with rfl | rfl <;> rcases ex0_cases t' with rfl | rfl
        · exact hne rfl
        · have := hsub 0 le_rfl zero_le_one (by
            rw [hEq.1]
            simp only [devU, ptU_n5, ↓reduceIte, Bool.false_eq_true]
            norm_num)
          rw [hEq.2] at this
          simp only [devU, ptU_g5, ↓reduceIte, Bool.false_eq_true] at this
          norm_num at this
        · have := hsub 0 le_rfl zero_le_one (by
            rw [hEq.2]
            simp only [devU, ptU_g5, ↓reduceIte, Bool.false_eq_true]
            norm_num)
          rw [hEq.1] at this
          simp only [devU, ptU_n5, ↓reduceIte, Bool.false_eq_true] at this
          norm_num at this
        · exact hne rfl
      · norm_num [bqPool] at hl

/-- Against the belief "non-negligent", player 2 accepts every offer. -/
theorem pt_accept_mem (m : Bool) :
    (fun _ => true) ∈ (toMWG13 ptU).eqResponses Set.univ m := by
  refine ⟨ptB tl, ⟨(ptB_isBeliefOn tl).1, (ptB_isBeliefOn tl).2.1, fun _ _ => Set.mem_univ _⟩,
    fun j r => ?_⟩
  cases j
  have hsum : ∀ s' : (j : Unit) → Bool,
      ((toMWG13 ptU).responseGame m (ptB tl)).payoff () s' = ptU 1 tl m (s' ()) := by
    intro s'
    simp [SignalingGame.responseGame, toMWG13, ptB]
  rw [hsum, hsum, update_self]
  cases m <;> cases r <;> norm_num [ptU_2n3, ptU_2n5]

/-- **Exercise 246.2 (c)**: MWG's intuitive criterion (13.AA.4) is not enough. The pure
equilibrium in which both types offer `5`, `5` is accepted, `3` is rejected and player 2
believes that an offer of `3` comes from the negligent type is a PBE of O&R (and of MWG's
signaling game, for every prior) whose beliefs are reasonable relative to `Θ**` (neither type is
equilibrium dominated at `3`: an accepted `3` beats the equilibrium payoff `−5`), so it passes
the intuitive criterion, although it fails D1 (`exercise_246_2_c`). -/
theorem exercise_246_2_c_ic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsPBE (ptGame hq0 hq1) sigForm_finite (sigPure (fun _ => false) (fun m => !m))
        (sigBel (ptPrior q) (bqBel 1 q)) ∧
      ¬ (toMWG13 ptU).ViolatesIC ((toMWG13 ptU).eqPayoff (fun _ => false) (fun m _ => !m)) ∧
      ¬ PassesD1 ptU (bqPool false) (bqResp 0 1) (bqBel 1 q) := by
  have hmix : sigMix (bqPool false) (bqResp 0 1) = sigPure (fun _ => false) (fun m => !m) := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hp : SigProb (bqPool false) (bqResp 0 1) (bqBel 1 q) :=
    bq_sigProb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq0.le hq1.le
  have hT : PT5 q (bqPool false tl true) (bqPool false tr true) (bqResp 0 1 true true)
      (bqResp 0 1 false true) (bqBel 1 q true tr) (bqBel 1 q false tr) := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩ <;> norm_num [bqBel, bqResp, tr_val]
  have hP : IsPBE (ptGame hq0 hq1) sigForm_finite (sigPure (fun _ => false) (fun m => !m))
      (sigBel (ptPrior q) (bqBel 1 q)) := by
    rw [← hmix]
    exact ((exercise_246_2_b hq0 hq1).2 _ _ _ hp (Or.inl hT)).1
  refine ⟨hP, SignalingGame.passesIC_of_reasonable
    ((sig_isPBE_iff (ptPrior q) (ptPrior_pos hq0 hq1) (ptPrior_sum q) ptU _ _ _).mp hP) ?_,
    (exercise_246_2_c hq0 hq1).1 _ _ _ hp hT⟩
  intro a _ θ _
  change ¬ (toMWG13 ptU).EqDominated _ a θ
  intro h
  have := h _ (pt_accept_mem a)
  simp only [SignalingGame.eqPayoff, toMWG13, Bool.not_false] at this
  rcases ex0_cases θ with rfl | rfl <;> cases a <;>
    norm_num [ptU_n3, ptU_n5, ptU_g3, ptU_g5] at this

end OR.PerfectBayesian

set_option linter.style.longLine false
#print axioms OR.PerfectBayesian.sum_prod_types
#print axioms OR.PerfectBayesian.sum_ite_prod_erase
#print axioms OR.PerfectBayesian.BEGOA
#print axioms OR.PerfectBayesian.BEGOA.mk
#print axioms OR.PerfectBayesian.BEGOA.prior
#print axioms OR.PerfectBayesian.BEGOA.prior_pos
#print axioms OR.PerfectBayesian.BEGOA.prior_sum
#print axioms OR.PerfectBayesian.BEGOA.payoff
#print axioms OR.PerfectBayesian.BEGOA.jointPrior
#print axioms OR.PerfectBayesian.BEGOA.jointPrior_pos
#print axioms OR.PerfectBayesian.BEGOA.jointPrior_sum
#print axioms OR.PerfectBayesian.BEGOA.card_types_pos
#print axioms OR.PerfectBayesian.BEGOA.jointPrior_marginal
#print axioms OR.PerfectBayesian.definition_231_1
#print axioms OR.PerfectBayesian.IsBehavStrategy
#print axioms OR.PerfectBayesian.movers
#print axioms OR.PerfectBayesian.mem_movers
#print axioms OR.PerfectBayesian.moveProb
#print axioms OR.PerfectBayesian.stepsProb
#print axioms OR.PerfectBayesian.outcomeAt
#print axioms OR.PerfectBayesian.termSet
#print axioms OR.PerfectBayesian.mem_termSet
#print axioms OR.PerfectBayesian.expectFrom
#print axioms OR.PerfectBayesian.stepsProb_nil
#print axioms OR.PerfectBayesian.stepsProb_cons
#print axioms OR.PerfectBayesian.outcomeAt_append
#print axioms OR.PerfectBayesian.outcomeAt_self
#print axioms OR.PerfectBayesian.outcomeAt_of_not_prefix
#print axioms OR.PerfectBayesian.prefix_of_outcomeAt_ne_zero
#print axioms OR.PerfectBayesian.outcomeAt_eq_sum
#print axioms OR.PerfectBayesian.outcomeAt_of_terminal
#print axioms OR.PerfectBayesian.expectFrom_of_terminal
#print axioms OR.PerfectBayesian.expectFrom_of_nonterminal
#print axioms OR.PerfectBayesian.expectFrom_of_not_mem
#print axioms OR.PerfectBayesian.moveProb_toSimultaneous
#print axioms OR.PerfectBayesian.stepsProb_nonneg
#print axioms OR.PerfectBayesian.outcomeAt_nonneg
#print axioms OR.PerfectBayesian.moveProb_nonneg
#print axioms OR.PerfectBayesian.sum_moveProb
#print axioms OR.PerfectBayesian.expectFrom_one
#print axioms OR.PerfectBayesian.claim_12_3_d
#print axioms OR.PerfectBayesian.othersWeight
#print axioms OR.PerfectBayesian.devProfile
#print axioms OR.PerfectBayesian.devProfile_self
#print axioms OR.PerfectBayesian.devProfile_of_ne
#print axioms OR.PerfectBayesian.devProfile_eq
#print axioms OR.PerfectBayesian.devProfile_update
#print axioms OR.PerfectBayesian.compOutcome
#print axioms OR.PerfectBayesian.typePayoff
#print axioms OR.PerfectBayesian.othersWeight_nonneg
#print axioms OR.PerfectBayesian.sum_othersWeight
#print axioms OR.PerfectBayesian.sum_ite_type_eq
#print axioms OR.PerfectBayesian.claim_12_3_e
#print axioms OR.PerfectBayesian.IsPBE
#print axioms OR.PerfectBayesian.IsPBE.mk
#print axioms OR.PerfectBayesian.IsPBE.behav
#print axioms OR.PerfectBayesian.IsPBE.beliefs
#print axioms OR.PerfectBayesian.IsPBE.seqRational
#print axioms OR.PerfectBayesian.IsPBE.correctInitial
#print axioms OR.PerfectBayesian.IsPBE.actionDetermined
#print axioms OR.PerfectBayesian.IsPBE.bayes
#print axioms OR.PerfectBayesian.definition_232_1
#print axioms OR.PerfectBayesian.claim_12_3_g
#print axioms OR.PerfectBayesian.likeFrom
#print axioms OR.PerfectBayesian.typeLikelihood
#print axioms OR.PerfectBayesian.likeFrom_append
#print axioms OR.PerfectBayesian.typeLikelihood_append
#print axioms OR.PerfectBayesian.typeLikelihood_nonneg
#print axioms OR.PerfectBayesian.claim_12_3_h
#print axioms OR.PerfectBayesian.IsSignalingGame
#print axioms OR.PerfectBayesian.sigForm
#print axioms OR.PerfectBayesian.mem_sigForm
#print axioms OR.PerfectBayesian.sigForm_player_nil
#print axioms OR.PerfectBayesian.sigForm_player_cons
#print axioms OR.PerfectBayesian.sigForm_not_mem_inr
#print axioms OR.PerfectBayesian.sigForm_not_mem_inl_inl
#print axioms OR.PerfectBayesian.sigForm_isFiniteTerminal
#print axioms OR.PerfectBayesian.sigForm_append_mem
#print axioms OR.PerfectBayesian.sigForm_isNonterminal_iff
#print axioms OR.PerfectBayesian.sigForm_finite
#print axioms OR.PerfectBayesian.sigPay
#print axioms OR.PerfectBayesian.sigBEGOA
#print axioms OR.PerfectBayesian.sigForm_isSignalingGame
#print axioms OR.PerfectBayesian.claim_12_3_p
#print axioms OR.PerfectBayesian.sig_expectFrom_msg
#print axioms OR.PerfectBayesian.sig_expectFrom_nil
#print axioms OR.PerfectBayesian.sum_types_fin_two
#print axioms OR.PerfectBayesian.sig_typePayoff_sender
#print axioms OR.PerfectBayesian.sig_typePayoff_receiver
#print axioms OR.PerfectBayesian.mem_players_toSimultaneous
#print axioms OR.PerfectBayesian.mem_actionSetOf_toSimultaneous
#print axioms OR.PerfectBayesian.exTypes
#print axioms OR.PerfectBayesian.sum_exTypes0
#print axioms OR.PerfectBayesian.sum_exTypes1
#print axioms OR.PerfectBayesian.exPrior
#print axioms OR.PerfectBayesian.exPrior_pos
#print axioms OR.PerfectBayesian.exPrior_sum
#print axioms OR.PerfectBayesian.exU
#print axioms OR.PerfectBayesian.exGame
#print axioms OR.PerfectBayesian.exSend
#print axioms OR.PerfectBayesian.exRespond
#print axioms OR.PerfectBayesian.exσ
#print axioms OR.PerfectBayesian.exBelief
#print axioms OR.PerfectBayesian.exμ
#print axioms OR.PerfectBayesian.exTypes0_cases
#print axioms OR.PerfectBayesian.exTypes1_eq
#print axioms OR.PerfectBayesian.fin_two_cases
#print axioms OR.PerfectBayesian.ex_behav
#print axioms OR.PerfectBayesian.ex_payoff_sender
#print axioms OR.PerfectBayesian.ex_payoff_receiver
#print axioms OR.PerfectBayesian.ex_isPBE
#print axioms OR.PerfectBayesian.AssocAct
#print axioms OR.PerfectBayesian.assocHist
#print axioms OR.PerfectBayesian.assocHist_inj
#print axioms OR.PerfectBayesian.assocHist_append
#print axioms OR.PerfectBayesian.assocHist_nil
#print axioms OR.PerfectBayesian.filterMap_getRight_map
#print axioms OR.PerfectBayesian.assocExt
#print axioms OR.PerfectBayesian.mem_assocExt
#print axioms OR.PerfectBayesian.assocHist_mem
#print axioms OR.PerfectBayesian.assocExt_player
#print axioms OR.PerfectBayesian.assocExt_player_nil
#print axioms OR.PerfectBayesian.assoc_append_mem
#print axioms OR.PerfectBayesian.assoc_isNonterminal_iff
#print axioms OR.PerfectBayesian.assoc_isFiniteTerminal_iff
#print axioms OR.PerfectBayesian.priorPMF
#print axioms OR.PerfectBayesian.assocBase
#print axioms OR.PerfectBayesian.nonempty_profiles
#print axioms OR.PerfectBayesian.movesAt_assoc_iff
#print axioms OR.PerfectBayesian.isChanceHistory_assoc_iff
#print axioms OR.PerfectBayesian.assocForm
#print axioms OR.PerfectBayesian.assocForm_base
#print axioms OR.PerfectBayesian.mem_info_assoc
#print axioms OR.PerfectBayesian.info_assocHist
#print axioms OR.PerfectBayesian.ncard_info_assoc
#print axioms OR.PerfectBayesian.assocBase_chance
#print axioms OR.PerfectBayesian.claim_12_3_b
#print axioms OR.PerfectBayesian.assoc_finite
#print axioms OR.PerfectBayesian.assoc_chanceFullSupport
#print axioms OR.PerfectBayesian.past_assocHist
#print axioms OR.PerfectBayesian.assoc_hasPerfectRecall
#print axioms OR.PerfectBayesian.infoRep
#print axioms OR.PerfectBayesian.infoRep_infoOf
#print axioms OR.PerfectBayesian.assocBehav
#print axioms OR.PerfectBayesian.behavAt_assocBehav
#print axioms OR.PerfectBayesian.behavAt_assocBehav_inl
#print axioms OR.PerfectBayesian.mem_actionsAt_assoc
#print axioms OR.PerfectBayesian.exists_infoSet_assoc
#print axioms OR.PerfectBayesian.isBehavioral_assocBehav
#print axioms OR.PerfectBayesian.exists_assocBehav
#print axioms OR.PerfectBayesian.assocBehav_eq_iff
#print axioms OR.PerfectBayesian.prodBelief
#print axioms OR.PerfectBayesian.prodBelief_assocHist
#print axioms OR.PerfectBayesian.infoFinset_assoc
#print axioms OR.PerfectBayesian.isBeliefs_prodBelief
#print axioms OR.PerfectBayesian.claim_12_3_c
#print axioms OR.PerfectBayesian.stepsProb_append
#print axioms OR.PerfectBayesian.assocHist_prefix_iff
#print axioms OR.PerfectBayesian.devProfile_update_self
#print axioms OR.PerfectBayesian.stepsProb_eq_prod_likelihood
#print axioms OR.PerfectBayesian.assoc_h0
#print axioms OR.PerfectBayesian.assocPayoff
#print axioms OR.PerfectBayesian.liftPayoff_assoc
#print axioms OR.PerfectBayesian.assocProfile
#print axioms OR.PerfectBayesian.assocForm_chance
#print axioms OR.PerfectBayesian.typeWeight
#print axioms OR.PerfectBayesian.typeWeight_nonneg
#print axioms OR.PerfectBayesian.typePayoff_update_self
#print axioms OR.PerfectBayesian.assoc_termSet
#print axioms OR.PerfectBayesian.pathProb_assoc
#print axioms OR.PerfectBayesian.condExpPayoff_assoc
#print axioms OR.PerfectBayesian.behavOutcome_assoc
#print axioms OR.PerfectBayesian.prodBelief_eq_bayes
#print axioms OR.PerfectBayesian.isWeakPBE_of_conditions
#print axioms OR.PerfectBayesian.isWeakPBE_of_isPBE
#print axioms OR.PerfectBayesian.isTPBE_of_isPBE
#print axioms OR.PerfectBayesian.cxHist
#print axioms OR.PerfectBayesian.cxForm
#print axioms OR.PerfectBayesian.cx_mem
#print axioms OR.PerfectBayesian.cx_finite
#print axioms OR.PerfectBayesian.cxPrior
#print axioms OR.PerfectBayesian.cxPrior_pos
#print axioms OR.PerfectBayesian.cxPrior_sum
#print axioms OR.PerfectBayesian.cxPay2
#print axioms OR.PerfectBayesian.cxGame
#print axioms OR.PerfectBayesian.cxσ
#print axioms OR.PerfectBayesian.cxBelief
#print axioms OR.PerfectBayesian.cxμ
#print axioms OR.PerfectBayesian.cx_terminal0
#print axioms OR.PerfectBayesian.cx_terminal10
#print axioms OR.PerfectBayesian.cx_terminal11
#print axioms OR.PerfectBayesian.cx_nonterminal_nil
#print axioms OR.PerfectBayesian.cx_nonterminal_one
#print axioms OR.PerfectBayesian.cx_nonterminal_iff
#print axioms OR.PerfectBayesian.cx_expect_one
#print axioms OR.PerfectBayesian.cx_expect_nil
#print axioms OR.PerfectBayesian.cx_typePayoff_one
#print axioms OR.PerfectBayesian.cx_behav_of
#print axioms OR.PerfectBayesian.cxσ_behav
#print axioms OR.PerfectBayesian.cx_isWeakPBE
#print axioms OR.PerfectBayesian.cx_not_isPBE
#print axioms OR.PerfectBayesian.isWeakPBE_not_isPBE
#print axioms OR.PerfectBayesian.isTPBE_not_isPBE
#print axioms OR.PerfectBayesian.toMWG13
#print axioms OR.PerfectBayesian.sigPure
#print axioms OR.PerfectBayesian.sigBel
#print axioms OR.PerfectBayesian.sigPure_zero
#print axioms OR.PerfectBayesian.sigPure_one
#print axioms OR.PerfectBayesian.sigBel_zero_msg
#print axioms OR.PerfectBayesian.sigBel_zero_nil
#print axioms OR.PerfectBayesian.sigBel_one
#print axioms OR.PerfectBayesian.sig_pure_sender
#print axioms OR.PerfectBayesian.sig_pure_receiver
#print axioms OR.PerfectBayesian.sig_comp
#print axioms OR.PerfectBayesian.sig_sum_inl
#print axioms OR.PerfectBayesian.sig_sum_inr
#print axioms OR.PerfectBayesian.sigPure_behav
#print axioms OR.PerfectBayesian.sig_ite_eq
#print axioms OR.PerfectBayesian.sig_isPBE_iff
#print axioms OR.PerfectBayesian.typeLikelihood_pos
#print axioms OR.PerfectBayesian.typeWeight_append_of_mem
#print axioms OR.PerfectBayesian.typeWeight_append_of_not
#print axioms OR.PerfectBayesian.typePosterior
#print axioms OR.PerfectBayesian.typePosterior_of_mem
#print axioms OR.PerfectBayesian.typePosterior_of_not_mem
#print axioms OR.PerfectBayesian.sum_typePosterior
#print axioms OR.PerfectBayesian.typePosterior_nil
#print axioms OR.PerfectBayesian.typePosterior_append_of_not
#print axioms OR.PerfectBayesian.typePosterior_append
#print axioms OR.PerfectBayesian.sum_typeWeight_pos
#print axioms OR.PerfectBayesian.typePosterior_mem_Icc
#print axioms OR.PerfectBayesian.assocBehav_apply_infoOf
#print axioms OR.PerfectBayesian.infoReach_pos_assoc
#print axioms OR.PerfectBayesian.condExpPayoff_congr_assoc
#print axioms OR.PerfectBayesian.proposition_234_1
#print axioms OR.PerfectBayesian.exercise_234_2
#print axioms OR.PerfectBayesian.claim_12_3_i
#print axioms OR.PerfectBayesian.SqAct
#print axioms OR.PerfectBayesian.sqXOf
#print axioms OR.PerfectBayesian.sqX
#print axioms OR.PerfectBayesian.sqTrailStep
#print axioms OR.PerfectBayesian.sqTrail
#print axioms OR.PerfectBayesian.sqHead
#print axioms OR.PerfectBayesian.sqX_append
#print axioms OR.PerfectBayesian.sqX_map_comp
#print axioms OR.PerfectBayesian.sqTrail_map_comp
#print axioms OR.PerfectBayesian.sqTrail_append_map_comp
#print axioms OR.PerfectBayesian.sqTrail_append_asm
#print axioms OR.PerfectBayesian.sqMovers
#print axioms OR.PerfectBayesian.nodup_sqMovers
#print axioms OR.PerfectBayesian.mem_sqMovers
#print axioms OR.PerfectBayesian.sqComps
#print axioms OR.PerfectBayesian.length_sqComps
#print axioms OR.PerfectBayesian.sqBlock
#print axioms OR.PerfectBayesian.sqBlock_eq
#print axioms OR.PerfectBayesian.length_sqBlock
#print axioms OR.PerfectBayesian.sqSteps
#print axioms OR.PerfectBayesian.sqSteps_append
#print axioms OR.PerfectBayesian.sqHist
#print axioms OR.PerfectBayesian.sqHist_nil
#print axioms OR.PerfectBayesian.sqHist_append
#print axioms OR.PerfectBayesian.sqPos
#print axioms OR.PerfectBayesian.sqPos_zero
#print axioms OR.PerfectBayesian.sqPos_full
#print axioms OR.PerfectBayesian.sqHist_append_eq_sqPos
#print axioms OR.PerfectBayesian.sqPos_succ
#print axioms OR.PerfectBayesian.sqHead_sqHist_append
#print axioms OR.PerfectBayesian.sqX_sqHist
#print axioms OR.PerfectBayesian.sqTrail_sqHist
#print axioms OR.PerfectBayesian.sqX_sqPos
#print axioms OR.PerfectBayesian.sqTrail_sqPos
#print axioms OR.PerfectBayesian.sqHist_inj
#print axioms OR.PerfectBayesian.take_sqComps_eq_iff
#print axioms OR.PerfectBayesian.sqPos_inj
#print axioms OR.PerfectBayesian.sqPos_congr
#print axioms OR.PerfectBayesian.sq_not_mem_take_of_getElem_opt
#print axioms OR.PerfectBayesian.sq_eq_of_getElem_opt_eq
#print axioms OR.PerfectBayesian.sqH
#print axioms OR.PerfectBayesian.sqHist_eq_append
#print axioms OR.PerfectBayesian.sq_lt_of_getElem_opt_eq_some
#print axioms OR.PerfectBayesian.sq_append_mem
#print axioms OR.PerfectBayesian.sqPos_mem
#print axioms OR.PerfectBayesian.sqH_dropLast
#print axioms OR.PerfectBayesian.sqH_prefix
#print axioms OR.PerfectBayesian.sqPlayer
#print axioms OR.PerfectBayesian.sqExt
#print axioms OR.PerfectBayesian.mem_sqExt
#print axioms OR.PerfectBayesian.sqExt_player_nil
#print axioms OR.PerfectBayesian.sqExt_player_sqPos
#print axioms OR.PerfectBayesian.sqHist_mem
#print axioms OR.PerfectBayesian.exists_comp_agree
#print axioms OR.PerfectBayesian.sqPos_append_mem_iff
#print axioms OR.PerfectBayesian.sqPos_full_append_mem
#print axioms OR.PerfectBayesian.sqBase
#print axioms OR.PerfectBayesian.sq_nonempty_profiles
#print axioms OR.PerfectBayesian.movesAt_sq_iff
#print axioms OR.PerfectBayesian.isChanceHistory_sq_iff
#print axioms OR.PerfectBayesian.sqBase_chance_nil
#print axioms OR.PerfectBayesian.sqBase_chance_of_ne_nil
#print axioms OR.PerfectBayesian.sqBase_chance_assembly
#print axioms OR.PerfectBayesian.sqForm
#print axioms OR.PerfectBayesian.sqForm_base
#print axioms OR.PerfectBayesian.info_sqPos
#print axioms OR.PerfectBayesian.mem_info_sqPos_iff
#print axioms OR.PerfectBayesian.claim_12_3_b_general
#print axioms OR.PerfectBayesian.sq_finite
#print axioms OR.PerfectBayesian.sq_chanceFullSupport
#print axioms OR.PerfectBayesian.movesAt_sqPos_iff
#print axioms OR.PerfectBayesian.past_sqPos_eq_past_sqHist
#print axioms OR.PerfectBayesian.past_sqPos_congr
#print axioms OR.PerfectBayesian.past_sqHist_congr
#print axioms OR.PerfectBayesian.sq_hasPerfectRecall
#print axioms OR.PerfectBayesian.sqInfoRep
#print axioms OR.PerfectBayesian.sqInfoRep_infoOf
#print axioms OR.PerfectBayesian.sqProfile
#print axioms OR.PerfectBayesian.sqProfile_infoOf
#print axioms OR.PerfectBayesian.behavAt_sqProfile
#print axioms OR.PerfectBayesian.sum_sqAct
#print axioms OR.PerfectBayesian.mem_actionsAt_sq
#print axioms OR.PerfectBayesian.isBehavioral_sqProfile
#print axioms OR.PerfectBayesian.exists_sqProfile
#print axioms OR.PerfectBayesian.sqBelief
#print axioms OR.PerfectBayesian.sqBelief_sqHist_append
#print axioms OR.PerfectBayesian.sqBelief_sqPos
#print axioms OR.PerfectBayesian.sqBelief_sqPos_append
#print axioms OR.PerfectBayesian.sqLayer
#print axioms OR.PerfectBayesian.mem_sqLayer
#print axioms OR.PerfectBayesian.sqLayer_zero
#print axioms OR.PerfectBayesian.sqLayer_succ
#print axioms OR.PerfectBayesian.sum_actionSetOf_behav
#print axioms OR.PerfectBayesian.sum_sqLayer
#print axioms OR.PerfectBayesian.infoFinset_sq
#print axioms OR.PerfectBayesian.isBeliefs_sqBelief
#print axioms OR.PerfectBayesian.sum_sqBelief_type
#print axioms OR.PerfectBayesian.claim_12_3_c_general
#print axioms OR.PerfectBayesian.sqCompLists
#print axioms OR.PerfectBayesian.ncard_sqCompLists
#print axioms OR.PerfectBayesian.take_sqComps_mem
#print axioms OR.PerfectBayesian.exists_take_sqComps
#print axioms OR.PerfectBayesian.info_sqPos_eq_image
#print axioms OR.PerfectBayesian.ncard_info_sq
#print axioms OR.PerfectBayesian.ncard_info_sq_first
#print axioms OR.PerfectBayesian.sqSteps_append_list
#print axioms OR.PerfectBayesian.sqHist_append_list
#print axioms OR.PerfectBayesian.sqHist_prefix
#print axioms OR.PerfectBayesian.sqHist_prefix_sqPos
#print axioms OR.PerfectBayesian.sqPos_prefix_sqPos
#print axioms OR.PerfectBayesian.sqPos_prefix_sqHist_append
#print axioms OR.PerfectBayesian.sqPos_prefix_sqHist
#print axioms OR.PerfectBayesian.exists_sqPos_append
#print axioms OR.PerfectBayesian.sq_isFiniteTerminal_iff
#print axioms OR.PerfectBayesian.prod_sqMovers
#print axioms OR.PerfectBayesian.sq_h0
#print axioms OR.PerfectBayesian.sqPayoff
#print axioms OR.PerfectBayesian.liftPayoff_sq
#print axioms OR.PerfectBayesian.sq_isFiniteTerminal_cases
#print axioms OR.PerfectBayesian.sq_termSet
#print axioms OR.PerfectBayesian.pathProb_sqPos_of
#print axioms OR.PerfectBayesian.pathProb_sqHist_of
#print axioms OR.PerfectBayesian.pathProb_sq
#print axioms OR.PerfectBayesian.pathProb_sqPos
#print axioms OR.PerfectBayesian.pathProb_sqPos_sqHist
#print axioms OR.PerfectBayesian.behavOutcome_sqPos_of
#print axioms OR.PerfectBayesian.behavOutcome_sq
#print axioms OR.PerfectBayesian.behavOutcome_sqPos
#print axioms OR.PerfectBayesian.sqProfile_update
#print axioms OR.PerfectBayesian.sqBelief_update
#print axioms OR.PerfectBayesian.condExpPayoff_sq_update
#print axioms OR.PerfectBayesian.condExpPayoff_sq
#print axioms OR.PerfectBayesian.condExpPayoff_sq_dev
#print axioms OR.PerfectBayesian.stepsProb_eq_prod_typeLikelihood
#print axioms OR.PerfectBayesian.sqTypeWeight
#print axioms OR.PerfectBayesian.sqTypeWeight_nonneg
#print axioms OR.PerfectBayesian.behavOutcome_sqPos_eq_weight
#print axioms OR.PerfectBayesian.sqBelief_eq_bayes
#print axioms OR.PerfectBayesian.sqBelief_eq_bayes_of_mem
#print axioms OR.PerfectBayesian.sqTypeLikelihood_pos
#print axioms OR.PerfectBayesian.sqTypeWeight_append_of_mem
#print axioms OR.PerfectBayesian.sqTypeWeight_append_of_not
#print axioms OR.PerfectBayesian.sqTypePosterior
#print axioms OR.PerfectBayesian.sqTypePosterior_of_mem
#print axioms OR.PerfectBayesian.sqTypePosterior_of_not_mem
#print axioms OR.PerfectBayesian.sum_sqTypePosterior
#print axioms OR.PerfectBayesian.sqTypePosterior_nil
#print axioms OR.PerfectBayesian.sqTypePosterior_append_of_not
#print axioms OR.PerfectBayesian.sqTypePosterior_append_congr
#print axioms OR.PerfectBayesian.sqTypePosterior_append
#print axioms OR.PerfectBayesian.sum_sqTypeWeight_pos
#print axioms OR.PerfectBayesian.sqTypePosterior_mem_Icc
#print axioms OR.PerfectBayesian.infoReach_pos_sq
#print axioms OR.PerfectBayesian.condExpPayoff_congr_sq
#print axioms OR.PerfectBayesian.proposition_234_1_general
#print axioms OR.PerfectBayesian.exercise_234_2_general
#print axioms OR.PerfectBayesian.claim_12_3_i_general
#print axioms OR.PerfectBayesian.isWeakPBE_of_conditions_general
#print axioms OR.PerfectBayesian.isWeakPBE_of_isPBE_general
#print axioms OR.PerfectBayesian.isTPBE_of_isPBE_general
#print axioms OR.PerfectBayesian.sqMovers_toSimultaneous
#print axioms OR.PerfectBayesian.sqBlock_toSimultaneous
#print axioms OR.PerfectBayesian.sqHist_toSimultaneous_append
#print axioms OR.PerfectBayesian.sqPos_one_toSimultaneous
#print axioms OR.PerfectBayesian.sqMovers_toSimultaneous_getElem_opt
#print axioms OR.PerfectBayesian.sqMovers_toSimultaneous_zero
#print axioms OR.PerfectBayesian.sqOfAssoc
#print axioms OR.PerfectBayesian.sqOfAssoc_nil
#print axioms OR.PerfectBayesian.sqOfAssoc_assocHist
#print axioms OR.PerfectBayesian.sqOfAssoc_mem
#print axioms OR.PerfectBayesian.sqOfAssoc_injOn
#print axioms OR.PerfectBayesian.isFiniteTerminal_sqOfAssoc_iff
#print axioms OR.PerfectBayesian.sq_isFiniteTerminal_sqOfAssoc
#print axioms OR.PerfectBayesian.movesAt_sqOfAssoc_iff
#print axioms OR.PerfectBayesian.movesAt_sqOfAssoc
#print axioms OR.PerfectBayesian.sq_mem_cases_toSimultaneous
#print axioms OR.PerfectBayesian.sq_chance_nil_eq_assoc
#print axioms OR.PerfectBayesian.image_info_sqOfAssoc
#print axioms OR.PerfectBayesian.sqInfoOfAssoc
#print axioms OR.PerfectBayesian.sqInfoOfAssoc_val
#print axioms OR.PerfectBayesian.sqInfoOfAssoc_infoOf
#print axioms OR.PerfectBayesian.sqInfoOfAssoc_infoOf_sqPos
#print axioms OR.PerfectBayesian.mem_sqInfoOfAssoc_iff
#print axioms OR.PerfectBayesian.sqInfoOfAssoc_bijective
#print axioms OR.PerfectBayesian.sqInfoEquivAssoc
#print axioms OR.PerfectBayesian.liftPayoff_sqOfAssoc
#print axioms OR.PerfectBayesian.sqProfile_sqInfoOfAssoc
#print axioms OR.PerfectBayesian.sqProfile_sqInfoOfAssoc_zero
#print axioms OR.PerfectBayesian.sqBelief_sqOfAssoc
#print axioms OR.PerfectBayesian.sq_termSet_eq_image
#print axioms OR.PerfectBayesian.behavOutcome_sqOfAssoc
#print axioms OR.PerfectBayesian.condExpPayoff_sqOfAssoc
#print axioms OR.PerfectBayesian.sq_agrees_assoc
#print axioms OR.PerfectBayesian.isWeakPBE_of_isPBE_toSimultaneous
#print axioms OR.PerfectBayesian.proposition_234_1_general_toSimultaneous
#print axioms OR.PerfectBayesian.assocHist_of_mem
#print axioms OR.PerfectBayesian.inl_not_mem_actionsAt_assoc
#print axioms OR.PerfectBayesian.sqComp_inj
#print axioms OR.PerfectBayesian.mem_actionsAt_sqInfoOfAssoc_iff
#print axioms OR.PerfectBayesian.sqBehOfAssoc
#print axioms OR.PerfectBayesian.assocBehOfSq
#print axioms OR.PerfectBayesian.assocOfSq
#print axioms OR.PerfectBayesian.sqBelOfAssoc
#print axioms OR.PerfectBayesian.sqInfoEquivAssoc_symm_apply
#print axioms OR.PerfectBayesian.assocOfSq_sqOfAssoc
#print axioms OR.PerfectBayesian.sqBehOfAssoc_self
#print axioms OR.PerfectBayesian.sqBehOfAssoc_ne
#print axioms OR.PerfectBayesian.sqBelOfAssoc_sqOfAssoc
#print axioms OR.PerfectBayesian.sqBehOfAssoc_update
#print axioms OR.PerfectBayesian.isBehavioral_sqBehOfAssoc
#print axioms OR.PerfectBayesian.isBehavioral_assocBehOfSq
#print axioms OR.PerfectBayesian.sqBehOfAssoc_assocBehOfSq
#print axioms OR.PerfectBayesian.assocBehOfSq_sqBehOfAssoc
#print axioms OR.PerfectBayesian.isCompletelyMixed_sqBehOfAssoc
#print axioms OR.PerfectBayesian.isCompletelyMixed_assocBehOfSq
#print axioms OR.PerfectBayesian.tendsto_sqBehOfAssoc
#print axioms OR.PerfectBayesian.tendsto_assocBehOfSq
#print axioms OR.PerfectBayesian.infoFinset_sqInfoOfAssoc
#print axioms OR.PerfectBayesian.sum_infoFinset_sqInfoOfAssoc
#print axioms OR.PerfectBayesian.pathProb_sqBehOfAssoc
#print axioms OR.PerfectBayesian.behavOutcome_sqBehOfAssoc
#print axioms OR.PerfectBayesian.bayesBeliefs_sqBehOfAssoc
#print axioms OR.PerfectBayesian.condExpPayoff_sqBehOfAssoc
#print axioms OR.PerfectBayesian.isBeliefs_sqBelOfAssoc
#print axioms OR.PerfectBayesian.isSeqEquilibrium_assoc_iff_sq
#print axioms OR.PerfectBayesian.proposition_234_1_of_general
#print axioms OR.PerfectBayesian.prof2
#print axioms OR.PerfectBayesian.prof2_zero
#print axioms OR.PerfectBayesian.prof2_one
#print axioms OR.PerfectBayesian.sum_prof2
#print axioms OR.PerfectBayesian.typePayoff_fin_two_zero
#print axioms OR.PerfectBayesian.typePayoff_fin_two_one
#print axioms OR.PerfectBayesian.dev_zero_zero
#print axioms OR.PerfectBayesian.dev_zero_one
#print axioms OR.PerfectBayesian.dev_one_one
#print axioms OR.PerfectBayesian.dev_one_zero
#print axioms OR.PerfectBayesian.isBehavStrategy_pureAt
#print axioms OR.PerfectBayesian.consistent_assoc_extract
#print axioms OR.PerfectBayesian.isConsistent_assoc_of
#print axioms OR.PerfectBayesian.isSeqRational_of_isPBE
#print axioms OR.PerfectBayesian.isSeqEquilibrium_of_isPBE
#print axioms OR.PerfectBayesian.hist234
#print axioms OR.PerfectBayesian.form234
#print axioms OR.PerfectBayesian.mem234
#print axioms OR.PerfectBayesian.fin234
#print axioms OR.PerfectBayesian.p234_nil
#print axioms OR.PerfectBayesian.p234_one
#print axioms OR.PerfectBayesian.p234_two
#print axioms OR.PerfectBayesian.nt234
#print axioms OR.PerfectBayesian.exp234_term
#print axioms OR.PerfectBayesian.exp234_out
#print axioms OR.PerfectBayesian.exp234_k
#print axioms OR.PerfectBayesian.exp234_1
#print axioms OR.PerfectBayesian.exp234_0
#print axioms OR.PerfectBayesian.append234
#print axioms OR.PerfectBayesian.nonterminal234
#print axioms OR.PerfectBayesian.T234
#print axioms OR.PerfectBayesian.tx
#print axioms OR.PerfectBayesian.ty
#print axioms OR.PerfectBayesian.tz
#print axioms OR.PerfectBayesian.w0
#print axioms OR.PerfectBayesian.T234_0_cases
#print axioms OR.PerfectBayesian.T234_1_eq
#print axioms OR.PerfectBayesian.sum_T234_0
#print axioms OR.PerfectBayesian.sum_T234_1
#print axioms OR.PerfectBayesian.prior234
#print axioms OR.PerfectBayesian.prior234_pos
#print axioms OR.PerfectBayesian.prior234_sum
#print axioms OR.PerfectBayesian.G234
#print axioms OR.PerfectBayesian.s234
#print axioms OR.PerfectBayesian.r234
#print axioms OR.PerfectBayesian.σ234
#print axioms OR.PerfectBayesian.bel234
#print axioms OR.PerfectBayesian.μ234
#print axioms OR.PerfectBayesian.pay234
#print axioms OR.PerfectBayesian.u234
#print axioms OR.PerfectBayesian.behav234
#print axioms OR.PerfectBayesian.tp234_nil
#print axioms OR.PerfectBayesian.tp234_one
#print axioms OR.PerfectBayesian.tp234_two
#print axioms OR.PerfectBayesian.μ234_one
#print axioms OR.PerfectBayesian.beliefs234
#print axioms OR.PerfectBayesian.init234
#print axioms OR.PerfectBayesian.adb234
#print axioms OR.PerfectBayesian.bu234
#print axioms OR.PerfectBayesian.example_234_3_a_iff
#print axioms OR.PerfectBayesian.example_234_3_a
#print axioms OR.PerfectBayesian.example_234_3_profile
#print axioms OR.PerfectBayesian.mem234_info
#print axioms OR.PerfectBayesian.like234
#print axioms OR.PerfectBayesian.post234
#print axioms OR.PerfectBayesian.example_234_3_b
#print axioms OR.PerfectBayesian.example_234_3_c
#print axioms OR.PerfectBayesian.claim_12_3_j
#print axioms OR.PerfectBayesian.claim_12_3_k
#print axioms OR.PerfectBayesian.eps234
#print axioms OR.PerfectBayesian.eps234_pos
#print axioms OR.PerfectBayesian.eps234_le
#print axioms OR.PerfectBayesian.eps234_tendsto
#print axioms OR.PerfectBayesian.k234d1
#print axioms OR.PerfectBayesian.k234d3
#print axioms OR.PerfectBayesian.k234d2
#print axioms OR.PerfectBayesian.tr234
#print axioms OR.PerfectBayesian.tr234_xL
#print axioms OR.PerfectBayesian.tr234_xM
#print axioms OR.PerfectBayesian.tr234_xR
#print axioms OR.PerfectBayesian.tr234_yL
#print axioms OR.PerfectBayesian.tr234_yM
#print axioms OR.PerfectBayesian.tr234_yR
#print axioms OR.PerfectBayesian.tr234_zL
#print axioms OR.PerfectBayesian.tr234_zM
#print axioms OR.PerfectBayesian.tr234_zR
#print axioms OR.PerfectBayesian.tr234_xC0
#print axioms OR.PerfectBayesian.tr234_yC0
#print axioms OR.PerfectBayesian.tr234_xC1
#print axioms OR.PerfectBayesian.tr234_yC1
#print axioms OR.PerfectBayesian.tr234_zC
#print axioms OR.PerfectBayesian.tr234_behav
#print axioms OR.PerfectBayesian.tr234_pos
#print axioms OR.PerfectBayesian.tr234_conv
#print axioms OR.PerfectBayesian.post234_one
#print axioms OR.PerfectBayesian.tendsto_post3
#print axioms OR.PerfectBayesian.μ234'
#print axioms OR.PerfectBayesian.tr234_post_two
#print axioms OR.PerfectBayesian.tr234_post_L
#print axioms OR.PerfectBayesian.tr234_post_M
#print axioms OR.PerfectBayesian.claim_12_3_k_separate
#print axioms OR.PerfectBayesian.hist236
#print axioms OR.PerfectBayesian.form236
#print axioms OR.PerfectBayesian.mem236
#print axioms OR.PerfectBayesian.fin236
#print axioms OR.PerfectBayesian.p236_a
#print axioms OR.PerfectBayesian.p236_b
#print axioms OR.PerfectBayesian.p236_c
#print axioms OR.PerfectBayesian.p236_d
#print axioms OR.PerfectBayesian.nt236
#print axioms OR.PerfectBayesian.exp236_term
#print axioms OR.PerfectBayesian.exp236_3
#print axioms OR.PerfectBayesian.exp236_2
#print axioms OR.PerfectBayesian.exp236_1
#print axioms OR.PerfectBayesian.exp236_0
#print axioms OR.PerfectBayesian.pay236
#print axioms OR.PerfectBayesian.G236
#print axioms OR.PerfectBayesian.tl
#print axioms OR.PerfectBayesian.tr
#print axioms OR.PerfectBayesian.wu
#print axioms OR.PerfectBayesian.tl_val
#print axioms OR.PerfectBayesian.tr_val
#print axioms OR.PerfectBayesian.sum_ex0
#print axioms OR.PerfectBayesian.sum_ex1
#print axioms OR.PerfectBayesian.ex0_cases
#print axioms OR.PerfectBayesian.ex1_eq
#print axioms OR.PerfectBayesian.tp236_nil
#print axioms OR.PerfectBayesian.tp236_cc
#print axioms OR.PerfectBayesian.tp236_c
#print axioms OR.PerfectBayesian.tp236_ccc
#print axioms OR.PerfectBayesian.n236_0
#print axioms OR.PerfectBayesian.n236_1
#print axioms OR.PerfectBayesian.n236_2
#print axioms OR.PerfectBayesian.n236_3
#print axioms OR.PerfectBayesian.mem236_act
#print axioms OR.PerfectBayesian.bh236
#print axioms OR.PerfectBayesian.m1_236
#print axioms OR.PerfectBayesian.ma236
#print axioms OR.PerfectBayesian.pbe236_r_cc
#print axioms OR.PerfectBayesian.pbe236_r_nil
#print axioms OR.PerfectBayesian.pbe236_l_cc
#print axioms OR.PerfectBayesian.pbe236_l_nil
#print axioms OR.PerfectBayesian.pbe236_bayes1
#print axioms OR.PerfectBayesian.pbe236_I2
#print axioms OR.PerfectBayesian.pbe236_I1
#print axioms OR.PerfectBayesian.pbe236_bayes2
#print axioms OR.PerfectBayesian.example_236_1_pbe
#print axioms OR.PerfectBayesian.example_236_1_exists
#print axioms OR.PerfectBayesian.example_236_1
#print axioms OR.PerfectBayesian.NoReversal
#print axioms OR.PerfectBayesian.IsPBENoReversal
#print axioms OR.PerfectBayesian.claim_12_3_l
#print axioms OR.PerfectBayesian.claim_12_3_m
#print axioms OR.PerfectBayesian.claim_12_3_n
#print axioms OR.PerfectBayesian.barForm
#print axioms OR.PerfectBayesian.mem_bar
#print axioms OR.PerfectBayesian.bar_finite
#print axioms OR.PerfectBayesian.bp0
#print axioms OR.PerfectBayesian.bp1
#print axioms OR.PerfectBayesian.bp2
#print axioms OR.PerfectBayesian.bp3
#print axioms OR.PerfectBayesian.bnt0
#print axioms OR.PerfectBayesian.bnt1
#print axioms OR.PerfectBayesian.bnt2
#print axioms OR.PerfectBayesian.bnt3
#print axioms OR.PerfectBayesian.bterm2
#print axioms OR.PerfectBayesian.bterm4
#print axioms OR.PerfectBayesian.bnot0
#print axioms OR.PerfectBayesian.bnot1
#print axioms OR.PerfectBayesian.bnot2
#print axioms OR.PerfectBayesian.bnot3
#print axioms OR.PerfectBayesian.nonterminal_bar
#print axioms OR.PerfectBayesian.bar_append
#print axioms OR.PerfectBayesian.expB3
#print axioms OR.PerfectBayesian.expB2
#print axioms OR.PerfectBayesian.expB1
#print axioms OR.PerfectBayesian.expB0
#print axioms OR.PerfectBayesian.barPay
#print axioms OR.PerfectBayesian.barGame
#print axioms OR.PerfectBayesian.barGame_payoff
#print axioms OR.PerfectBayesian.accOf
#print axioms OR.PerfectBayesian.barAcc
#print axioms OR.PerfectBayesian.barOffer
#print axioms OR.PerfectBayesian.barSellerP
#print axioms OR.PerfectBayesian.barBuyerP
#print axioms OR.PerfectBayesian.barProf
#print axioms OR.PerfectBayesian.isFive
#print axioms OR.PerfectBayesian.barBel
#print axioms OR.PerfectBayesian.barμ
#print axioms OR.PerfectBayesian.prof_zero
#print axioms OR.PerfectBayesian.prof_one
#print axioms OR.PerfectBayesian.barμ_one
#print axioms OR.PerfectBayesian.barμ_zero
#print axioms OR.PerfectBayesian.barAcc_one
#print axioms OR.PerfectBayesian.barAcc_three
#print axioms OR.PerfectBayesian.buyer_true
#print axioms OR.PerfectBayesian.buyer_false
#print axioms OR.PerfectBayesian.buyer_inl
#print axioms OR.PerfectBayesian.seller_inr
#print axioms OR.PerfectBayesian.seller_inl
#print axioms OR.PerfectBayesian.seller_inl_zero
#print axioms OR.PerfectBayesian.bpay0_one
#print axioms OR.PerfectBayesian.bpay0_two
#print axioms OR.PerfectBayesian.bpay0_none
#print axioms OR.PerfectBayesian.bpay1_one
#print axioms OR.PerfectBayesian.bpay1_two
#print axioms OR.PerfectBayesian.bpay1_none
#print axioms OR.PerfectBayesian.tpB_nil
#print axioms OR.PerfectBayesian.tpB_two
#print axioms OR.PerfectBayesian.barCont
#print axioms OR.PerfectBayesian.tpB_one
#print axioms OR.PerfectBayesian.tpB_three
#print axioms OR.PerfectBayesian.sum_mul_le_of_le
#print axioms OR.PerfectBayesian.accOf_le
#print axioms OR.PerfectBayesian.accOf_opt
#print axioms OR.PerfectBayesian.seller_weights
#print axioms OR.PerfectBayesian.buyer_weights
#print axioms OR.PerfectBayesian.accOf_nonneg
#print axioms OR.PerfectBayesian.accOf_le_one
#print axioms OR.PerfectBayesian.barAcc_mem
#print axioms OR.PerfectBayesian.bar_ne
#print axioms OR.PerfectBayesian.barBel_nonneg
#print axioms OR.PerfectBayesian.barBel_sum
#print axioms OR.PerfectBayesian.tpB_nil_eq
#print axioms OR.PerfectBayesian.tpB_two_eq
#print axioms OR.PerfectBayesian.seller_bound
#print axioms OR.PerfectBayesian.bar_sr
#print axioms OR.PerfectBayesian.barProf_behav
#print axioms OR.PerfectBayesian.bar_beliefs
#print axioms OR.PerfectBayesian.bar_adb
#print axioms OR.PerfectBayesian.bar_bu
#print axioms OR.PerfectBayesian.bar_isPBE
#print axioms OR.PerfectBayesian.barEps
#print axioms OR.PerfectBayesian.barEps_pos
#print axioms OR.PerfectBayesian.barEps_le
#print axioms OR.PerfectBayesian.barEps_tendsto
#print axioms OR.PerfectBayesian.tendsto_ratio
#print axioms OR.PerfectBayesian.barTr
#print axioms OR.PerfectBayesian.post_bar
#print axioms OR.PerfectBayesian.like_bar1
#print axioms OR.PerfectBayesian.like_bar2
#print axioms OR.PerfectBayesian.like_bar3
#print axioms OR.PerfectBayesian.seller_pos
#print axioms OR.PerfectBayesian.buyer_pos
#print axioms OR.PerfectBayesian.barEps_cube
#print axioms OR.PerfectBayesian.bar_pos
#print axioms OR.PerfectBayesian.bar_conv
#print axioms OR.PerfectBayesian.barS0
#print axioms OR.PerfectBayesian.barS1
#print axioms OR.PerfectBayesian.barS_bounds
#print axioms OR.PerfectBayesian.tendsto_pow_barEps
#print axioms OR.PerfectBayesian.lim_one
#print axioms OR.PerfectBayesian.lim_three
#print axioms OR.PerfectBayesian.bar_post
#print axioms OR.PerfectBayesian.bar_isSE
#print axioms OR.PerfectBayesian.barAcc_01
#print axioms OR.PerfectBayesian.exercise_237_1
#print axioms OR.PerfectBayesian.exercise_237_1_finset
#print axioms OR.PerfectBayesian.spence_sum_sq
#print axioms OR.PerfectBayesian.claim_12_3_r_general
#print axioms OR.PerfectBayesian.SpenceGame
#print axioms OR.PerfectBayesian.SpenceGame.mk
#print axioms OR.PerfectBayesian.SpenceGame.θL
#print axioms OR.PerfectBayesian.SpenceGame.θH
#print axioms OR.PerfectBayesian.SpenceGame.pL
#print axioms OR.PerfectBayesian.SpenceGame.pH
#print axioms OR.PerfectBayesian.SpenceGame.Valid
#print axioms OR.PerfectBayesian.SpenceGame.Valid.mk
#print axioms OR.PerfectBayesian.SpenceGame.Valid.θL_pos
#print axioms OR.PerfectBayesian.SpenceGame.Valid.lt
#print axioms OR.PerfectBayesian.SpenceGame.Valid.pL_pos
#print axioms OR.PerfectBayesian.SpenceGame.Valid.pH_pos
#print axioms OR.PerfectBayesian.SpenceGame.Valid.sum
#print axioms OR.PerfectBayesian.SpenceGame.θ
#print axioms OR.PerfectBayesian.SpenceGame.prior
#print axioms OR.PerfectBayesian.SpenceGame.workerPay
#print axioms OR.PerfectBayesian.SpenceGame.empPay
#print axioms OR.PerfectBayesian.SpenceGame.expPay
#print axioms OR.PerfectBayesian.SpenceGame.mean
#print axioms OR.PerfectBayesian.SpenceGame.wStar
#print axioms OR.PerfectBayesian.SpenceGame.toMWG
#print axioms OR.PerfectBayesian.SpenceGame.ex
#print axioms OR.PerfectBayesian.SpenceGame.ex_valid
#print axioms OR.PerfectBayesian.SpenceGame.θ_true
#print axioms OR.PerfectBayesian.SpenceGame.θ_false
#print axioms OR.PerfectBayesian.SpenceGame.Valid.θH_pos
#print axioms OR.PerfectBayesian.SpenceGame.Valid.θ_pos
#print axioms OR.PerfectBayesian.SpenceGame.Valid.pL_lt
#print axioms OR.PerfectBayesian.SpenceGame.Valid.toMWG_valid
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_expProd
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_θL
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_θH
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_lam
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_r
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_c
#print axioms OR.PerfectBayesian.SpenceGame.toMWG_θ
#print axioms OR.PerfectBayesian.SpenceGame.Valid.mean_mem
#print axioms OR.PerfectBayesian.SpenceGame.mean_one
#print axioms OR.PerfectBayesian.SpenceGame.mean_zero
#print axioms OR.PerfectBayesian.SpenceGame.Valid.mean_pH
#print axioms OR.PerfectBayesian.SpenceGame.Valid.wStar_gaps
#print axioms OR.PerfectBayesian.SpenceGame.expPay_eq
#print axioms OR.PerfectBayesian.SpenceGame.bestResponse_iff
#print axioms OR.PerfectBayesian.SpenceGame.mean_eq_sum
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.mk
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.educ_nonneg
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.belief
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.sender
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.receiver
#print axioms OR.PerfectBayesian.SpenceGame.IsSpencePBE.bayes
#print axioms OR.PerfectBayesian.SpenceGame.Valid.redPay_eq
#print axioms OR.PerfectBayesian.SpenceGame.Valid.bayes_iff
#print axioms OR.PerfectBayesian.SpenceGame.Valid.isSpencePBE_iff
#print axioms OR.PerfectBayesian.SpenceGame.Valid.exists_isSpencePBE_iff
#print axioms OR.PerfectBayesian.SpenceGame.Valid.isSpencePBE_iff_mwg
#print axioms OR.PerfectBayesian.claim_12_3_r
#print axioms OR.PerfectBayesian.example_237_2_pooling_wage
#print axioms OR.PerfectBayesian.example_237_2_pooling
#print axioms OR.PerfectBayesian.example_237_2_pooling_ineq
#print axioms OR.PerfectBayesian.example_237_2_pooling_support
#print axioms OR.PerfectBayesian.example_237_2_separating_facts
#print axioms OR.PerfectBayesian.example_237_2_separating_ineqs
#print axioms OR.PerfectBayesian.example_237_2_separating
#print axioms OR.PerfectBayesian.example_237_2_separating_support
#print axioms OR.PerfectBayesian.example_237_2_separating_exists
#print axioms OR.PerfectBayesian.example_237_2_classify
#print axioms OR.PerfectBayesian.SpenceGame.eqPayoff
#print axioms OR.PerfectBayesian.SpenceGame.FailsIntuitive
#print axioms OR.PerfectBayesian.example_246_1_a_interval
#print axioms OR.PerfectBayesian.example_246_1_a
#print axioms OR.PerfectBayesian.example_246_1_b
#print axioms OR.PerfectBayesian.example_246_1_c
#print axioms OR.PerfectBayesian.example_246_1_c_exists
#print axioms OR.PerfectBayesian.eqPayoff_ge
#print axioms OR.PerfectBayesian.SpenceGame.Valid.eqPay_eq
#print axioms OR.PerfectBayesian.failsIntuitive_iff_violatesIC
#print axioms OR.PerfectBayesian.example_246_1_c_mwg
#print axioms OR.PerfectBayesian.example_246_1_b_mwg
#print axioms OR.PerfectBayesian.example_246_1_a_mwg
#print axioms OR.PerfectBayesian.ofT
#print axioms OR.PerfectBayesian.toT
#print axioms OR.PerfectBayesian.ofT_tl
#print axioms OR.PerfectBayesian.ofT_tr
#print axioms OR.PerfectBayesian.ofT_toT
#print axioms OR.PerfectBayesian.spPrior
#print axioms OR.PerfectBayesian.spPrior_tl
#print axioms OR.PerfectBayesian.spPrior_tr
#print axioms OR.PerfectBayesian.spPrior_one
#print axioms OR.PerfectBayesian.spPrior_pos
#print axioms OR.PerfectBayesian.spPrior_sum
#print axioms OR.PerfectBayesian.gridU
#print axioms OR.PerfectBayesian.gridU_zero
#print axioms OR.PerfectBayesian.gridU_one
#print axioms OR.PerfectBayesian.gridGame
#print axioms OR.PerfectBayesian.gridGame_prior
#print axioms OR.PerfectBayesian.gridBel
#print axioms OR.PerfectBayesian.gridBel_tl
#print axioms OR.PerfectBayesian.gridBel_tr
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE.mk
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE.belief
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE.sender
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE.receiver
#print axioms OR.PerfectBayesian.SpenceGame.IsGridPBE.bayes
#print axioms OR.PerfectBayesian.expPay_gridBel
#print axioms OR.PerfectBayesian.grid_isPBE_iff
#print axioms OR.PerfectBayesian.isGridPBE_of_isSpencePBE
#print axioms OR.PerfectBayesian.trW
#print axioms OR.PerfectBayesian.trW_tl
#print axioms OR.PerfectBayesian.trW_tr
#print axioms OR.PerfectBayesian.trW_pos
#print axioms OR.PerfectBayesian.trW_le_one
#print axioms OR.PerfectBayesian.trW_tendsto
#print axioms OR.PerfectBayesian.trU
#print axioms OR.PerfectBayesian.trU_zero_inl
#print axioms OR.PerfectBayesian.trU_zero_inr
#print axioms OR.PerfectBayesian.trU_one_inl
#print axioms OR.PerfectBayesian.trU_one_inr
#print axioms OR.PerfectBayesian.isBehav_mix
#print axioms OR.PerfectBayesian.trU_behav
#print axioms OR.PerfectBayesian.gridTr
#print axioms OR.PerfectBayesian.gridTr_behav
#print axioms OR.PerfectBayesian.gridTr_pos
#print axioms OR.PerfectBayesian.gridTr_conv
#print axioms OR.PerfectBayesian.gridTr_msg
#print axioms OR.PerfectBayesian.grid_like
#print axioms OR.PerfectBayesian.grid_post
#print axioms OR.PerfectBayesian.trem_tendsto
#print axioms OR.PerfectBayesian.post_lim_L
#print axioms OR.PerfectBayesian.post_lim_H
#print axioms OR.PerfectBayesian.grid_post_tendsto
#print axioms OR.PerfectBayesian.grid_isSE
#print axioms OR.PerfectBayesian.exercise_238_1
#print axioms OR.PerfectBayesian.exercise_238_1_pooling
#print axioms OR.PerfectBayesian.exercise_238_1_separating
#print axioms OR.PerfectBayesian.exGrid
#print axioms OR.PerfectBayesian.exGridσ
#print axioms OR.PerfectBayesian.exGridμ
#print axioms OR.PerfectBayesian.exercise_238_1_ex
#print axioms OR.PerfectBayesian.KWParams
#print axioms OR.PerfectBayesian.KWParams.mk
#print axioms OR.PerfectBayesian.KWParams.a
#print axioms OR.PerfectBayesian.KWParams.b
#print axioms OR.PerfectBayesian.KWParams.ε
#print axioms OR.PerfectBayesian.KWParams.one_lt_a
#print axioms OR.PerfectBayesian.KWParams.b_pos
#print axioms OR.PerfectBayesian.KWParams.b_lt_one
#print axioms OR.PerfectBayesian.KWParams.ε_pos
#print axioms OR.PerfectBayesian.KWParams.ε_lt_one
#print axioms OR.PerfectBayesian.kwEx
#print axioms OR.PerfectBayesian.kwTypes
#print axioms OR.PerfectBayesian.kwR
#print axioms OR.PerfectBayesian.kwT
#print axioms OR.PerfectBayesian.kwθ
#print axioms OR.PerfectBayesian.kw_sum_cs
#print axioms OR.PerfectBayesian.kw_sum_ch
#print axioms OR.PerfectBayesian.kw_ch_eq
#print axioms OR.PerfectBayesian.kw_prof_ext
#print axioms OR.PerfectBayesian.kwθ_none
#print axioms OR.PerfectBayesian.kw_prof_eq_kwθ
#print axioms OR.PerfectBayesian.kwProfEquiv
#print axioms OR.PerfectBayesian.kw_cs_cases
#print axioms OR.PerfectBayesian.kwR_val
#print axioms OR.PerfectBayesian.kwT_val
#print axioms OR.PerfectBayesian.kwPrior
#print axioms OR.PerfectBayesian.kwFold
#print axioms OR.PerfectBayesian.kwFold_fst
#print axioms OR.PerfectBayesian.kwFold_nil
#print axioms OR.PerfectBayesian.kwFold_append_singleton
#print axioms OR.PerfectBayesian.kwCostF
#print axioms OR.PerfectBayesian.kwCostC
#print axioms OR.PerfectBayesian.kwEventCS
#print axioms OR.PerfectBayesian.kwEventCh
#print axioms OR.PerfectBayesian.kwPayList
#print axioms OR.PerfectBayesian.kwPayList_nil
#print axioms OR.PerfectBayesian.kwPayList_append_singleton
#print axioms OR.PerfectBayesian.kwCityCS
#print axioms OR.PerfectBayesian.kwCityCh
#print axioms OR.PerfectBayesian.kwPay_flatten_cs
#print axioms OR.PerfectBayesian.kwPay_flatten_ch
#print axioms OR.PerfectBayesian.kwPayoff
#print axioms OR.PerfectBayesian.kwPrior_pos
#print axioms OR.PerfectBayesian.kwPrior_sum
#print axioms OR.PerfectBayesian.kwGame
#print axioms OR.PerfectBayesian.kwUpd
#print axioms OR.PerfectBayesian.kwBelStep
#print axioms OR.PerfectBayesian.kwBelief
#print axioms OR.PerfectBayesian.kwFightR
#print axioms OR.PerfectBayesian.kwFight
#print axioms OR.PerfectBayesian.kwOut
#print axioms OR.PerfectBayesian.kwMix
#print axioms OR.PerfectBayesian.kwσ
#print axioms OR.PerfectBayesian.kwμ
#print axioms OR.PerfectBayesian.KWParams.a_pos
#print axioms OR.PerfectBayesian.KWParams.bpow_pos
#print axioms OR.PerfectBayesian.KWParams.bpow_le_one
#print axioms OR.PerfectBayesian.KWParams.bpow_succ_lt
#print axioms OR.PerfectBayesian.KWParams.bpow_lt
#print axioms OR.PerfectBayesian.KWParams.bpow_le
#print axioms OR.PerfectBayesian.KWParams.bpow_lt_one
#print axioms OR.PerfectBayesian.kwOut_of_lt
#print axioms OR.PerfectBayesian.kwOut_of_eq
#print axioms OR.PerfectBayesian.kwOut_of_gt
#print axioms OR.PerfectBayesian.kwOut_mem
#print axioms OR.PerfectBayesian.kwFightR_zero
#print axioms OR.PerfectBayesian.kwFightR_of_le
#print axioms OR.PerfectBayesian.kwFightR_of_lt
#print axioms OR.PerfectBayesian.kwFightR_at_zero
#print axioms OR.PerfectBayesian.kwFightR_mem
#print axioms OR.PerfectBayesian.kwFightR_lt_one
#print axioms OR.PerfectBayesian.kwFightR_pos
#print axioms OR.PerfectBayesian.kwFight_mem
#print axioms OR.PerfectBayesian.kwMix_mem
#print axioms OR.PerfectBayesian.kwMix_sum
#print axioms OR.PerfectBayesian.kwUpd_zero
#print axioms OR.PerfectBayesian.kwUpd_of_le
#print axioms OR.PerfectBayesian.kwUpd_of_ge
#print axioms OR.PerfectBayesian.kwUpd_mem
#print axioms OR.PerfectBayesian.kwBelief_mem
#print axioms OR.PerfectBayesian.kwBelief_nil
#print axioms OR.PerfectBayesian.kwBelief_append_singleton
#print axioms OR.PerfectBayesian.kwContR
#print axioms OR.PerfectBayesian.kwContQ
#print axioms OR.PerfectBayesian.kwContR_zero
#print axioms OR.PerfectBayesian.kwContR_succ
#print axioms OR.PerfectBayesian.kwContQ_reg_eq_zero
#print axioms OR.PerfectBayesian.kwContR_reg
#print axioms OR.PerfectBayesian.kwContR_reg_nonneg
#print axioms OR.PerfectBayesian.kwContR_reg_ge_one
#print axioms OR.PerfectBayesian.kwContR_tough_nonneg
#print axioms OR.PerfectBayesian.kwContR_tough_zero
#print axioms OR.PerfectBayesian.kwContQ_opt
#print axioms OR.PerfectBayesian.kwσ_ch
#print axioms OR.PerfectBayesian.kwσ_cs
#print axioms OR.PerfectBayesian.kwHOut
#print axioms OR.PerfectBayesian.kwHOut_succ
#print axioms OR.PerfectBayesian.kwHOut_pos
#print axioms OR.PerfectBayesian.kwBelief_hOut
#print axioms OR.PerfectBayesian.kwHIn_pos
#print axioms OR.PerfectBayesian.kwBelief_hIn
#print axioms OR.PerfectBayesian.kwBelief_hIn_resp
#print axioms OR.PerfectBayesian.claim_12_3_u
#print axioms OR.PerfectBayesian.kwIsKStar
#print axioms OR.PerfectBayesian.kw_exists_kstar_iff
#print axioms OR.PerfectBayesian.kw_no_entry_of_lt
#print axioms OR.PerfectBayesian.claim_12_3_x
#print axioms OR.PerfectBayesian.claim_12_3_x_printed_false
#print axioms OR.PerfectBayesian.kwEx_kstar
#print axioms OR.PerfectBayesian.claim_12_3_w
#print axioms OR.PerfectBayesian.claim_12_3_aa
#print axioms OR.PerfectBayesian.claim_12_3_y
#print axioms OR.PerfectBayesian.kw_fightbar
#print axioms OR.PerfectBayesian.claim_12_3_ab
#print axioms OR.PerfectBayesian.claim_12_3_ad
#print axioms OR.PerfectBayesian.claim_12_3_ac
#print axioms OR.PerfectBayesian.claim_12_3_ae
#print axioms OR.PerfectBayesian.claim_12_3_ae_printed_false
#print axioms OR.PerfectBayesian.claim_12_3_t
#print axioms OR.PerfectBayesian.claim_12_3_v
#print axioms OR.PerfectBayesian.kw_tie_only_last
#print axioms OR.PerfectBayesian.claim_12_3_af
#print axioms OR.PerfectBayesian.kw_expect_le
#print axioms OR.PerfectBayesian.kw_expect_ge
#print axioms OR.PerfectBayesian.kw_pos_rank
#print axioms OR.PerfectBayesian.kw_player_some
#print axioms OR.PerfectBayesian.kw_lt_of_nonterminal
#print axioms OR.PerfectBayesian.kw_player_none
#print axioms OR.PerfectBayesian.kwσ_mem
#print axioms OR.PerfectBayesian.kw_dev_mem
#print axioms OR.PerfectBayesian.kwValCS
#print axioms OR.PerfectBayesian.kwValCS_ch
#print axioms OR.PerfectBayesian.kwValCS_cs
#print axioms OR.PerfectBayesian.kwValCS_terminal
#print axioms OR.PerfectBayesian.kw_typePayoff_cs
#print axioms OR.PerfectBayesian.kw_value_cs
#print axioms OR.PerfectBayesian.kw_typePayoff_cs_le
#print axioms OR.PerfectBayesian.kwValCh
#print axioms OR.PerfectBayesian.kwValCh_step
#print axioms OR.PerfectBayesian.kw_expect_ch
#print axioms OR.PerfectBayesian.kw_typePayoff_ch
#print axioms OR.PerfectBayesian.kw_challenger_opt
#print axioms OR.PerfectBayesian.kw_bayes_cs
#print axioms OR.PerfectBayesian.kwσ_behav
#print axioms OR.PerfectBayesian.exercise_243_1
#print axioms OR.PerfectBayesian.example_239_1
#print axioms OR.PerfectBayesian.claim_12_3_ac_value
#print axioms OR.PerfectBayesian.w244
#print axioms OR.PerfectBayesian.triRr
#print axioms OR.PerfectBayesian.triLl
#print axioms OR.PerfectBayesian.example_244_1_a
#print axioms OR.PerfectBayesian.example_244_1_b
#print axioms OR.PerfectBayesian.example_244_1_b_quarter
#print axioms OR.PerfectBayesian.claim_12_4_c
#print axioms OR.PerfectBayesian.example_244_1_c
#print axioms OR.PerfectBayesian.example_244_1_d
#print axioms OR.PerfectBayesian.sigMix
#print axioms OR.PerfectBayesian.sigMix_zero
#print axioms OR.PerfectBayesian.sigMix_one
#print axioms OR.PerfectBayesian.sigMix_one_nil
#print axioms OR.PerfectBayesian.sigMix_one_inr
#print axioms OR.PerfectBayesian.sigU
#print axioms OR.PerfectBayesian.sigV
#print axioms OR.PerfectBayesian.IsSigMixEq
#print axioms OR.PerfectBayesian.sigMix_behav
#print axioms OR.PerfectBayesian.mix_le
#print axioms OR.PerfectBayesian.bsig_sender
#print axioms OR.PerfectBayesian.bsig_receiver
#print axioms OR.PerfectBayesian.bsig_prior_one
#print axioms OR.PerfectBayesian.isSigMixEq_of_isPBE
#print axioms OR.PerfectBayesian.isPBE_sigMix
#print axioms OR.PerfectBayesian.offW
#print axioms OR.PerfectBayesian.trG
#print axioms OR.PerfectBayesian.trX
#print axioms OR.PerfectBayesian.trY
#print axioms OR.PerfectBayesian.offW_bounds
#print axioms OR.PerfectBayesian.trG_bounds
#print axioms OR.PerfectBayesian.trG_sum
#print axioms OR.PerfectBayesian.continuous_trX
#print axioms OR.PerfectBayesian.sigTr
#print axioms OR.PerfectBayesian.bsig_post
#print axioms OR.PerfectBayesian.sigMix_isSE
#print axioms OR.PerfectBayesian.sig_SE_reduced
#print axioms OR.PerfectBayesian.sigMix_pure
#print axioms OR.PerfectBayesian.bqPrior
#print axioms OR.PerfectBayesian.bqPrior_tl
#print axioms OR.PerfectBayesian.bqPrior_tr
#print axioms OR.PerfectBayesian.bqPrior_pos
#print axioms OR.PerfectBayesian.bqPrior_sum
#print axioms OR.PerfectBayesian.bqU
#print axioms OR.PerfectBayesian.bqGame
#print axioms OR.PerfectBayesian.bqU_s_B
#print axioms OR.PerfectBayesian.bqU_s_Q
#print axioms OR.PerfectBayesian.bqU_w_B
#print axioms OR.PerfectBayesian.bqU_w_Q
#print axioms OR.PerfectBayesian.bqU_2s
#print axioms OR.PerfectBayesian.bqU_2w
#print axioms OR.PerfectBayesian.BQA
#print axioms OR.PerfectBayesian.BQB
#print axioms OR.PerfectBayesian.eq_zero_of_mul_nonpos
#print axioms OR.PerfectBayesian.bq_scalar
#print axioms OR.PerfectBayesian.SigProb
#print axioms OR.PerfectBayesian.bq_iff
#print axioms OR.PerfectBayesian.example_244_2_pbe
#print axioms OR.PerfectBayesian.example_244_2_se
#print axioms OR.PerfectBayesian.bqPool
#print axioms OR.PerfectBayesian.bqResp
#print axioms OR.PerfectBayesian.bqBel
#print axioms OR.PerfectBayesian.bq_sigProb
#print axioms OR.PerfectBayesian.example_244_2_printed_false
#print axioms OR.PerfectBayesian.example_244_2_payoffs
#print axioms OR.PerfectBayesian.ptB
#print axioms OR.PerfectBayesian.ptB_isBeliefOn
#print axioms OR.PerfectBayesian.bq_ne_strong
#print axioms OR.PerfectBayesian.bq_N_mem
#print axioms OR.PerfectBayesian.claim_12_4_d
#print axioms OR.PerfectBayesian.claim_12_4_d_typeA
#print axioms OR.PerfectBayesian.claim_12_4_e
#print axioms OR.PerfectBayesian.ptPrior
#print axioms OR.PerfectBayesian.ptPrior_tl
#print axioms OR.PerfectBayesian.ptPrior_tr
#print axioms OR.PerfectBayesian.ptPrior_pos
#print axioms OR.PerfectBayesian.ptPrior_sum
#print axioms OR.PerfectBayesian.ptU
#print axioms OR.PerfectBayesian.ptGame
#print axioms OR.PerfectBayesian.ptU_n3
#print axioms OR.PerfectBayesian.ptU_n5
#print axioms OR.PerfectBayesian.ptU_g3
#print axioms OR.PerfectBayesian.ptU_g5
#print axioms OR.PerfectBayesian.ptU_2n3
#print axioms OR.PerfectBayesian.ptU_2n5
#print axioms OR.PerfectBayesian.ptU_2g3
#print axioms OR.PerfectBayesian.ptU_2g5
#print axioms OR.PerfectBayesian.exercise_246_2_a
#print axioms OR.PerfectBayesian.PT5
#print axioms OR.PerfectBayesian.PT3
#print axioms OR.PerfectBayesian.PTH
#print axioms OR.PerfectBayesian.nonpos_of_mul_nonpos_of_pos
#print axioms OR.PerfectBayesian.pt_scalar
#print axioms OR.PerfectBayesian.pt_iff
#print axioms OR.PerfectBayesian.exercise_246_2_b
#print axioms OR.PerfectBayesian.exercise_246_2_b_pbe
#print axioms OR.PerfectBayesian.exercise_246_2_b_no_separating
#print axioms OR.PerfectBayesian.devU
#print axioms OR.PerfectBayesian.eqU
#print axioms OR.PerfectBayesian.D1Elim
#print axioms OR.PerfectBayesian.PassesD1
#print axioms OR.PerfectBayesian.exercise_246_2_c
#print axioms OR.PerfectBayesian.pt_accept_mem
#print axioms OR.PerfectBayesian.exercise_246_2_c_ic
