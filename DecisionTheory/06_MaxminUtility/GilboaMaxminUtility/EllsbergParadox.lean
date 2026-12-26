/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.EmpiricalCritiques
import GilboaMaxminUtility.MaxminApplications

/-!
# Ellsberg's paradox

Gilboa, *Theory of Decision under Uncertainty*, Section 13.3 (pp. 187-196): the critique of P1 and
P2. Payoffs are `1` for winning the bet and `0` for losing it, as in the decision matrices of the
book. P2 is `SureThing` of the Kreps project: if two acts are equal outside an event and are
changed there to other values, again equal to each other, the preference is not reversed.

* The two-urn paradox: the state space `{R, B}^{I, II}`, the decision matrix, the violation of P2
  and the impossibility of an explanation by probabilities.
* The single-urn paradox.
* Maxmin preferences explain both patterns.
* Symmetric second-order probabilities (pp. 194-195), P2 in a larger model (p. 196), and the size of
  state spaces (p. 196).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility

/-! ### Reasoning with P2 -/

/-- **P2 as an aid to reasoning** (Gilboa, p. 189): "`f` is preferred to `g` given `A` and also
given `Aᶜ`, so I prefer `f` to `g`". The two conditional preferences are stated with some common
values `h` and `k` outside the event. -/
theorem claim_13_3_reasoned_choice {S X : Type*} {r : (S → X) → (S → X) → Prop} (hS : SureThing r)
    (ht : TransitiveRel r) (A : Set S) [DecidablePred (· ∈ A)] {f g : S → X} (h k : S → X)
    (h1 : r (fun s => if s ∈ A then f s else h s) (fun s => if s ∈ A then g s else h s))
    (h2 : r (fun s => if s ∈ A then k s else f s) (fun s => if s ∈ A then k s else g s)) :
    r f g := by
  have h3 : r f fun s => if s ∈ A then g s else f s := by
    refine (hS A _ f _ _ (fun s hs => ?_) fun s hs => ?_).1 h1
    · simp [hs]
    · simp [hs]
  have h4 : r (fun s => if s ∈ A then g s else f s) g := by
    refine (hS Aᶜ _ _ _ g (fun s hs => ?_) fun s hs => ?_).1 h2
    · have hs' : s ∉ A := hs
      simp [hs']
    · have hs' : s ∈ A := not_not.1 hs
      simp [hs']
  exact ht _ _ _ h3 h4

/-! ### The two-urn paradox -/

/-- A state of the two-urn problem (Gilboa, p. 192): for each urn the colour of the ball that would
be drawn from it, `true` for red. Urn I is `0` and urn II is `1`. -/
abbrev UrnState := Fin 2 → Bool

/-- The states `RR, RB, BR, BB` in the order of the decision matrix. -/
def urnStates : Fin 4 → UrnState :=
  ![![true, true], ![true, false], ![false, true], ![false, false]]

/-- The bet on the colour `c` for the ball from urn `i`: it pays `1` or `0`. -/
def urnBet (i : Fin 2) (c : Bool) (s : UrnState) : ℝ := if s i = c then 1 else 0

/-- **The decision matrix of the two-urn problem** (Gilboa, p. 192): there are four states, and the
rows are the payoffs of the acts `IR`, `IB`, `IIR`, `IIB`. -/
theorem claim_13_3_two_urn_matrix : Function.Bijective urnStates ∧
    (fun j => urnBet 0 true (urnStates j)) = ![1, 1, 0, 0] ∧
    (fun j => urnBet 0 false (urnStates j)) = ![0, 0, 1, 1] ∧
    (fun j => urnBet 1 true (urnStates j)) = ![1, 0, 1, 0] ∧
    (fun j => urnBet 1 false (urnStates j)) = ![0, 1, 0, 1] := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;>
  · funext j
    fin_cases j <;> simp [urnBet, urnStates]

/-- **Agreement of the bets** (Gilboa, pp. 192-193): with `A = {RR, BB}` the acts `IR` and `IIB`,
and the acts `IB` and `IIR`, are equal outside `A`; `IR` and `IIR`, and `IB` and `IIB`, are equal
on `A`. -/
theorem claim_13_3_two_urn_agree (s : UrnState) :
    (s 0 ≠ s 1 → urnBet 0 true s = urnBet 1 false s ∧ urnBet 0 false s = urnBet 1 true s) ∧
      (s 0 = s 1 → urnBet 0 true s = urnBet 1 true s ∧ urnBet 0 false s = urnBet 1 false s) := by
  unfold urnBet
  cases s 0 <;> cases s 1 <;> simp

/-- **The implication of P2** (Gilboa, p. 193): `IR ≽ IIB` if and only if `IIR ≽ IB`. -/
theorem claim_13_3_two_urn_p2 {r : (UrnState → ℝ) → (UrnState → ℝ) → Prop} (hS : SureThing r) :
    r (urnBet 0 true) (urnBet 1 false) ↔ r (urnBet 1 true) (urnBet 0 false) := by
  refine hS {s | s 0 = s 1} _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨h1, h2⟩ := (claim_13_3_two_urn_agree s).2 hs
    exact ⟨h1, h2.symm⟩
  · obtain ⟨h1, h2⟩ := (claim_13_3_two_urn_agree s).1 hs
    exact ⟨h1, h2.symm⟩

/-- **The preference for black bets follows** (Gilboa, p. 191): for a transitive relation with
indifference between the colours in each urn, a strict preference for the red bet on urn I gives a
strict preference for the black bet on urn I. -/
theorem claim_13_3_two_urn_black {A : Type*} {r : A → A → Prop} (ht : TransitiveRel r)
    {IR IB IIR IIB : A} (h1 : IndiffPart r IR IB) (h2 : IndiffPart r IIR IIB)
    (h3 : StrictPart r IR IIR) : StrictPart r IB IIB :=
  ⟨ht _ _ _ h1.2 (ht _ _ _ h3.1 h2.1), fun h => h3.2 (ht _ _ _ h2.1 (ht _ _ _ h h1.2))⟩

/-- **Ellsberg's two-urn paradox** (Gilboa, p. 193): the modal preferences `IR ∼ IB ≻ IIR ∼ IIB` of
a transitive relation violate P2. -/
theorem claim_13_3_two_urn_paradox {r : (UrnState → ℝ) → (UrnState → ℝ) → Prop}
    (ht : TransitiveRel r) (h1 : IndiffPart r (urnBet 0 true) (urnBet 0 false))
    (h2 : StrictPart r (urnBet 0 false) (urnBet 1 true))
    (h3 : IndiffPart r (urnBet 1 true) (urnBet 1 false)) : ¬ SureThing r := fun hS =>
  h2.2 ((claim_13_3_two_urn_p2 hS).1 (ht _ _ _ h1.1 (ht _ _ _ h2.1 h3.1)))

/-- The probability that the bet on colour `c` from urn `i` wins. -/
noncomputable def winProb (p : UrnState → ℝ) (i : Fin 2) (c : Bool) : ℝ := priorMean p (urnBet i c)

/-- In each urn the probabilities of the two colours add up to one (Gilboa, pp. 191-192). -/
theorem winProb_add {p : UrnState → ℝ} (hp : IsProbVector p) (i : Fin 2) :
    winProb p i true + winProb p i false = 1 := by
  rw [winProb, winProb, ← priorMean_add]
  have e : (fun s => urnBet i true s + urnBet i false s) = fun _ => 1 := by
    funext s
    unfold urnBet
    cases s i <;> simp
  rw [e, priorMean_const hp]

/-- Expected utility of a bet is an affine function of the probability of winning. -/
theorem urnBet_expectedUtility {p : UrnState → ℝ} (hp : IsProbVector p) (U : ℝ → ℝ) (i : Fin 2)
    (c : Bool) : priorMean p (fun s => U (urnBet i c s)) = (U 1 - U 0) * winProb p i c + U 0 := by
  rw [winProb, ← priorMean_affine hp]
  congr 1
  funext s
  unfold urnBet
  split_ifs <;> ring

/-- **No subjective probabilities explain the two-urn pattern** (Gilboa, p. 191): for no probability
on the states and no utility function are both bets on urn I strictly better in expected utility
than the bets of the same colour on urn II. -/
theorem claim_13_3_no_expected_utility {p : UrnState → ℝ} (hp : IsProbVector p) (U : ℝ → ℝ) :
    ¬ ((∑ s, p s * U (urnBet 1 true s) < ∑ s, p s * U (urnBet 0 true s)) ∧
      ∑ s, p s * U (urnBet 1 false s) < ∑ s, p s * U (urnBet 0 false s)) := by
  rintro ⟨h1, h2⟩
  have e := urnBet_expectedUtility hp U
  change priorMean p _ < priorMean p _ at h1 h2
  rw [e, e] at h1 h2
  have h3 := congrArg (fun t => (U 1 - U 0) * t) (winProb_add hp 0)
  have h4 := congrArg (fun t => (U 1 - U 0) * t) (winProb_add hp 1)
  linarith

/-- **No reasonable rule that employs probabilities explains the pattern** (Gilboa, p. 192): this
holds for every rule under which the value of a bet is a nondecreasing function `F` of its
probability of winning. -/
theorem claim_13_3_no_probabilistic_rule {p : UrnState → ℝ} (hp : IsProbVector p) {F : ℝ → ℝ}
    (hF : Monotone F) : ¬ (F (winProb p 1 true) < F (winProb p 0 true) ∧
      F (winProb p 1 false) < F (winProb p 0 false)) := by
  rintro ⟨h1, h2⟩
  linarith [hF.reflect_lt h1, hF.reflect_lt h2, winProb_add hp 0, winProb_add hp 1]

/-! ### The single-urn paradox -/

/-- The bets `red`, `blue`, `not-red`, `not-blue` on the states `R, B, Y`: the decision matrix of
the single-urn problem (Gilboa, p. 194). -/
def singleUrnBet : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]]

/-- **The implication of P2** (Gilboa, p. 194): `red ≽ blue` if and only if
`not-blue ≽ not-red`. -/
theorem claim_13_3_single_urn_p2 {r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop} (hS : SureThing r) :
    r (singleUrnBet 0) (singleUrnBet 1) ↔ r (singleUrnBet 3) (singleUrnBet 2) := by
  refine hS {s | s ≠ 2} _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · fin_cases s
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hs
  · obtain rfl : s = 2 := not_not.1 hs
    exact ⟨rfl, rfl⟩

/-- **Ellsberg's single-urn paradox** (Gilboa, p. 194): the preferences `red ≻ blue` and
`not-red ≻ not-blue` violate P2. -/
theorem claim_13_3_single_urn_paradox {r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop}
    (h1 : StrictPart r (singleUrnBet 0) (singleUrnBet 1))
    (h2 : StrictPart r (singleUrnBet 2) (singleUrnBet 3)) : ¬ SureThing r := fun hS =>
  h2.2 ((claim_13_3_single_urn_p2 hS).1 h1.1)

/-- Probabilities do not explain the single-urn pattern either: the value of a bet cannot be a
nondecreasing function of its probability of winning. -/
theorem claim_13_3_single_urn_no_rule {p : Fin 3 → ℝ} (hp : IsProbVector p) {F : ℝ → ℝ}
    (hF : Monotone F) :
    ¬ (F (priorMean p (singleUrnBet 1)) < F (priorMean p (singleUrnBet 0)) ∧
      F (priorMean p (singleUrnBet 3)) < F (priorMean p (singleUrnBet 2))) := by
  rintro ⟨h1, h2⟩
  have h3 := hF.reflect_lt h1
  have h4 := hF.reflect_lt h2
  have h5 := hp.total
  simp only [priorMean, singleUrnBet, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h3 h4 h5
  linarith

/-- The probabilities on `R, B, Y` that agree with the information about the single urn: `30` of the
`90` balls are red. -/
def singleUrnPriors : Set (Fin 3 → ℝ) := {p | IsProbVector p ∧ p 0 = 1 / 3}

/-- The four probabilities of winning, for the priors that agree with the information. -/
theorem singleUrn_means {p : Fin 3 → ℝ} (hp : p ∈ singleUrnPriors) :
    priorMean p (singleUrnBet 0) = 1 / 3 ∧ priorMean p (singleUrnBet 1) = p 1 ∧
      priorMean p (singleUrnBet 2) = 2 / 3 ∧ priorMean p (singleUrnBet 3) = 1 - p 1 ∧
      0 ≤ p 1 ∧ p 1 ≤ 2 / 3 := by
  obtain ⟨hp, h0⟩ := hp
  have h1 := hp.total
  rw [Fin.sum_univ_three, h0] at h1
  have h2 := hp.nonneg 1
  have h3 := hp.nonneg 2
  simp only [priorMean, singleUrnBet, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, h2, ?_⟩ <;> linarith

/-- Every probability of blue from `0` to `2/3` agrees with the information. -/
theorem singleUrnPriors_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 3) :
    ![1 / 3, t, 2 / 3 - t] ∈ singleUrnPriors := by
  refine ⟨⟨fun s => ?_, ?_⟩, rfl⟩
  · fin_cases s
    · change (0 : ℝ) ≤ 1 / 3
      norm_num
    · exact h0
    · exact sub_nonneg.2 h1
  · rw [Fin.sum_univ_three]
    change 1 / 3 + t + (2 / 3 - t) = 1
    ring

/-- **Known and unknown probabilities** (Gilboa, pp. 193-194): red has probability `1/3` and not-red
`2/3`; blue can have any probability from `0` to `2/3`, and not-blue any probability from `1/3` to
`1`. -/
theorem claim_13_3_single_urn_ranges :
    (fun p => priorMean p (singleUrnBet 0)) '' singleUrnPriors = {1 / 3} ∧
    (fun p => priorMean p (singleUrnBet 1)) '' singleUrnPriors = Set.Icc 0 (2 / 3) ∧
    (fun p => priorMean p (singleUrnBet 2)) '' singleUrnPriors = {2 / 3} ∧
    (fun p => priorMean p (singleUrnBet 3)) '' singleUrnPriors = Set.Icc (1 / 3) 1 := by
  have hm := singleUrnPriors_mem (t := 0) le_rfl (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (singleUrn_means hp).1
    · rintro rfl
      exact ⟨_, hm, (singleUrn_means hm).1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, e, -, -, h⟩ := singleUrn_means hp
      dsimp only
      rwa [e]
    · rintro ⟨h0, h1⟩
      have h := singleUrnPriors_mem h0 h1
      exact ⟨_, h, (singleUrn_means h).2.1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (singleUrn_means hp).2.2.1
    · rintro rfl
      exact ⟨_, hm, (singleUrn_means hm).2.2.1⟩
  · ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, -, -, e, h1, h2⟩ := singleUrn_means hp
      dsimp only
      rw [e]
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      have h := singleUrnPriors_mem (t := 1 - t) (by linarith) (by linarith)
      refine ⟨_, h, ((singleUrn_means h).2.2.2.1).trans ?_⟩
      change 1 - (1 - t) = t
      ring

/-! ### Maxmin preferences explain the patterns -/

/-- A lower bound that is attained by a prior is the minimal expected value. -/
theorem minExp_eq_of_attained {S : Type*} [Fintype S] {C : Set (S → ℝ)}
    (hC : ∀ p ∈ C, IsProbVector p) {φ : S → ℝ} {v : ℝ} (h1 : ∀ p ∈ C, v ≤ priorMean p φ)
    {q : S → ℝ} (hq : q ∈ C) (h2 : priorMean q φ = v) : minExp C φ = v :=
  le_antisymm ((minExp_le hC φ hq).trans h2.le) (le_minExp ⟨q, hq⟩ h1)

theorem singleUrnPriors_isPriorSet : IsPriorSet singleUrnPriors ∧ Convex ℝ singleUrnPriors := by
  refine ⟨⟨⟨_, singleUrnPriors_mem le_rfl (by norm_num)⟩,
    isClosed_isProbVector.inter (isClosed_eq (continuous_apply 0) continuous_const),
    fun p hp => hp.1⟩, ?_⟩
  rintro p ⟨hp, hp0⟩ q ⟨hq, hq0⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
  change a * p 0 + b * q 0 = 1 / 3
  rw [hp0, hq0, ← add_mul, hab, one_mul]

/-- **Maxmin preferences explain the single-urn paradox**: with all probabilities that agree with
the information the four bets have the values `1/3`, `0`, `2/3` and `1/3`, so red is better than
blue and not-red is better than not-blue. -/
theorem claim_13_3_single_urn_maxmin :
    minExp singleUrnPriors (singleUrnBet 0) = 1 / 3 ∧
      minExp singleUrnPriors (singleUrnBet 1) = 0 ∧
      minExp singleUrnPriors (singleUrnBet 2) = 2 / 3 ∧
      minExp singleUrnPriors (singleUrnBet 3) = 1 / 3 := by
  have hC := singleUrnPriors_isPriorSet.1.prob
  have h0 := singleUrnPriors_mem (t := 0) le_rfl (by norm_num)
  have h1 := singleUrnPriors_mem (t := 2 / 3) (by norm_num) le_rfl
  refine ⟨minExp_eq_of_attained hC (fun p hp => (singleUrn_means hp).1.ge) h0
      (singleUrn_means h0).1,
    minExp_eq_of_attained hC (fun p hp => ?_) h0 (singleUrn_means h0).2.1,
    minExp_eq_of_attained hC (fun p hp => (singleUrn_means hp).2.2.1.ge) h0
      (singleUrn_means h0).2.2.1,
    minExp_eq_of_attained hC (fun p hp => ?_) h1 ((singleUrn_means h1).2.2.2.1.trans ?_)⟩
  · obtain ⟨-, e, -, -, h, -⟩ := singleUrn_means hp
    rwa [e]
  · obtain ⟨-, -, -, e, -, h⟩ := singleUrn_means hp
    rw [e]
    linarith
  · change (1 : ℝ) - 2 / 3 = 1 / 3
    norm_num

/-- The probabilities on the four states under which red has probability `1/2` in urn I; nothing is
assumed about urn II. -/
def twoUrnPriors : Set (UrnState → ℝ) := {p | IsProbVector p ∧ winProb p 0 true = 1 / 2}

/-- Sums over the four states. -/
theorem sum_urnState (F : UrnState → ℝ) : ∑ s, F s =
    F ![true, true] + F ![true, false] + F ![false, true] + F ![false, false] := by
  rw [← claim_13_3_two_urn_matrix.1.sum_comp F, Fin.sum_univ_four]
  rfl

/-- The prior with probability one half for each colour in urn I and colour `c` for sure in
urn II. -/
noncomputable def sureUrnPrior (c : Bool) (s : UrnState) : ℝ := if s 1 = c then 1 / 2 else 0

theorem sureUrnPrior_mem (c : Bool) : sureUrnPrior c ∈ twoUrnPriors ∧
    winProb (sureUrnPrior c) 1 (!c) = 0 := by
  refine ⟨⟨⟨fun s => ?_, ?_⟩, ?_⟩, ?_⟩
  · unfold sureUrnPrior
    split_ifs <;> norm_num
  · rw [sum_urnState]
    cases c <;> norm_num [sureUrnPrior]
  · rw [winProb, priorMean, sum_urnState]
    cases c <;> norm_num [sureUrnPrior, urnBet]
  · rw [winProb, priorMean, sum_urnState]
    cases c <;> norm_num [sureUrnPrior, urnBet]

theorem twoUrnPriors_isPriorSet : IsPriorSet twoUrnPriors ∧ Convex ℝ twoUrnPriors := by
  refine ⟨⟨⟨_, (sureUrnPrior_mem true).1⟩,
    isClosed_isProbVector.inter (isClosed_eq (priorMean_continuous _) continuous_const),
    fun p hp => hp.1⟩, ?_⟩
  rintro p ⟨hp, hp0⟩ q ⟨hq, hq0⟩ a b ha hb hab
  refine ⟨isProbVector_combo hp hq ha hb hab, ?_⟩
  rw [winProb] at hp0 hq0 ⊢
  rw [priorMean_combo, hp0, hq0, ← add_mul, hab, one_mul]

/-- **Maxmin preferences explain the two-urn paradox**: with all probabilities that give each colour
probability `1/2` in urn I, both bets on urn I have the value `1/2` and both bets on urn II have the
value `0`. This is the pattern `IR ∼ IB ≻ IIR ∼ IIB`. -/
theorem claim_13_3_two_urn_maxmin (c : Bool) :
    minExp twoUrnPriors (urnBet 0 c) = 1 / 2 ∧ minExp twoUrnPriors (urnBet 1 c) = 0 := by
  have hC := twoUrnPriors_isPriorSet.1.prob
  have h1 : ∀ p ∈ twoUrnPriors, priorMean p (urnBet 0 c) = 1 / 2 := by
    intro p hp
    have h2 := winProb_add hp.1 0
    rw [hp.2] at h2
    cases c
    · change winProb p 0 false = 1 / 2
      linarith
    · exact hp.2
  refine ⟨minExp_eq_of_attained hC (fun p hp => (h1 p hp).ge) (sureUrnPrior_mem true).1
    (h1 _ (sureUrnPrior_mem true).1), ?_⟩
  refine minExp_eq_of_attained hC (fun p hp => ?_) (sureUrnPrior_mem (!c)).1 ?_
  · refine Finset.sum_nonneg fun s _ => mul_nonneg (hp.1.nonneg s) ?_
    unfold urnBet
    split_ifs <;> norm_num
  · have h2 := (sureUrnPrior_mem (!c)).2
    rwa [Bool.not_not] at h2

/-- The maxmin relation of `claim_13_3_two_urn_maxmin` is an instance of the hypotheses of
`claim_13_3_two_urn_paradox`: it is transitive, shows the modal preferences, and violates P2. -/
theorem claim_13_3_two_urn_instance :
    let r : (UrnState → ℝ) → (UrnState → ℝ) → Prop := fun f g =>
      minExp twoUrnPriors g ≤ minExp twoUrnPriors f
    TransitiveRel r ∧ IndiffPart r (urnBet 0 true) (urnBet 0 false) ∧
      StrictPart r (urnBet 0 false) (urnBet 1 true) ∧
      IndiffPart r (urnBet 1 true) (urnBet 1 false) ∧ ¬ SureThing r := by
  intro r
  obtain ⟨a1, a2⟩ := claim_13_3_two_urn_maxmin true
  obtain ⟨b1, b2⟩ := claim_13_3_two_urn_maxmin false
  have ht : TransitiveRel r := fun _ _ _ h1 h2 => le_trans h2 h1
  have h1 : IndiffPart r (urnBet 0 true) (urnBet 0 false) :=
    ⟨(b1.trans a1.symm).le, (a1.trans b1.symm).le⟩
  have h2 : StrictPart r (urnBet 0 false) (urnBet 1 true) := by
    constructor
    · change minExp _ _ ≤ minExp _ _
      rw [b1, a2]
      norm_num
    · change ¬ minExp _ _ ≤ minExp _ _
      rw [b1, a2]
      norm_num
  have h3 : IndiffPart r (urnBet 1 true) (urnBet 1 false) :=
    ⟨(b2.trans a2.symm).le, (a2.trans b2.symm).le⟩
  exact ⟨ht, h1, h2, h3, claim_13_3_two_urn_paradox ht h1 h2 h3⟩

/-! ### Symmetric priors, larger models, and the number of states -/

/-- **Second-order probabilities** (Gilboa, pp. 194-195): with a symmetric prior `μ` over the number
`k` of red balls among the `n` balls of the unknown urn, the overall probability of red is `1/2`,
and so is the one of black. The book has `n = 100`. -/
theorem claim_13_3_symmetric_prior {n : ℕ} (hn : 0 < n) {μ : Fin (n + 1) → ℝ}
    (hμ : IsProbVector μ) (hs : ∀ k, μ (Fin.rev k) = μ k) :
    ∑ k, μ k * ((k : ℝ) / n) = 1 / 2 ∧ ∑ k, μ k * (((n : ℝ) - k) / n) = 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∑ k, μ k * ((k : ℝ) / n) = ∑ k, μ k * (((n : ℝ) - k) / n) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ((Fin.rev k : ℕ) : ℝ) = n - k := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Fin.revPerm_apply, hs, h2]
  have h2 : ∑ k, μ k * ((k : ℝ) / n) + ∑ k, μ k * (((n : ℝ) - k) / n) = 1 := by
    rw [← Finset.sum_add_distrib, ← hμ.total]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  constructor <;> linarith

/-- An instance of `claim_13_3_symmetric_prior`: the uniform prior over the compositions of the urn
with `100` balls. -/
theorem claim_13_3_symmetric_prior_instance :
    IsProbVector (fun _ : Fin 101 => (1 : ℝ) / 101) ∧
      ∀ k, (fun _ : Fin 101 => (1 : ℝ) / 101) (Fin.rev k) = (fun _ => 1 / 101) k :=
  ⟨⟨fun _ => by norm_num, by norm_num⟩, fun _ => rfl⟩

/-- **P2 in a larger model** (Gilboa, p. 196): the choices of the single-urn paradox do not satisfy
P2 in the model with states `R, B, Y`, but they can satisfy it in another model. Here a state only
says which of the four bets win, and the bets win on the events `{0, 1}`, `{0}`, `{0, 1, 2, 3}` and
`{0, 1, 2}` of a four-point space. There is a complete and transitive relation on all acts of this
model that satisfies P2 and has `red ≻ blue` and `not-red ≻ not-blue`. -/
theorem claim_13_3_larger_model :
    ∃ (e : Fin 4 → Fin 4 → ℝ) (r : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop),
      (∀ i s, e i s = 0 ∨ e i s = 1) ∧ IsPreference r ∧ SureThing r ∧
        StrictPart r (e 0) (e 1) ∧ StrictPart r (e 2) (e 3) := by
  refine ⟨![![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, 0]],
    fun f g => ∑ s, g s ≤ ∑ s, f s, fun i s => ?_,
    ⟨fun _ _ => le_total _ _, fun _ _ _ h1 h2 => le_trans h2 h1⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases s <;> simp
  · intro T a a' b b' h1 h2
    have key : ∑ s, a s - ∑ s, b s = ∑ s, a' s - ∑ s, b' s := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ T
      · rw [(h1 s hs).1, (h1 s hs).2]
      · rw [(h2 s hs).1, (h2 s hs).2, sub_self, sub_self]
    change ∑ s, b s ≤ ∑ s, a s ↔ ∑ s, b' s ≤ ∑ s, a' s
    rw [← sub_nonneg, key, sub_nonneg]
  · norm_num [StrictPart, Fin.sum_univ_four]
  · norm_num [StrictPart, Fin.sum_univ_four]

/-- **Exponential growth** (Gilboa, p. 196): `n` binary conditions give `2 ^ n` states, and `n`
candidate predictors give `2 ^ n` different regression models. -/
theorem claim_13_3_exponential (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n ∧ Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

end Gilboa.MaxminUtility
