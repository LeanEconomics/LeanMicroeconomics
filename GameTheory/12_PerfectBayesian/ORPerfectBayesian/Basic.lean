/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Basic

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
