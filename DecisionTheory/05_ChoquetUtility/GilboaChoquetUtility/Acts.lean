/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Relations
import ChoiceUnderUncertainty.AlternativeRepresentation
import ChoiceUnderUncertainty.HorseLotteries

/-!
# Acts and axioms of Anscombe-Aumann and Schmeidler

Gilboa, *Theory of Decision under Uncertainty*, Chapter 15 (pp. 203-205) and Section 16.4
(pp. 214-215).

Lotteries are Kreps's `SimpleLottery X` (probabilities on `X` with finite support, `X` arbitrary),
acts are his `HorseLottery S X`, and `Mix a f g` is the act `a f + (1 - a) g`, formed state by
state (`mix_act_apply`). A preference is a relation `R` on acts, `R f g` being `f ≽ g`; its strict
and indifference parts are those of `CEFoundations`. The axioms AA1-AA5 and Comonotonic
Independence are separate definitions, collected in `AnscombeAumannAxioms` and `SchmeidlerAxioms`.

AA5 is printed as "there exist `f, g ∈ X` such that `f ≻ g`". `ActNontrivial` reads it with acts;
`OutcomeNontrivial` reads it with outcomes. Both readings give the same theorems (see
`theorem_7_outcomes` and `theorem_8_outcomes`).
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*}

/-- An **act** (Gilboa, p. 203): a lottery over outcomes for every state. -/
abbrev Act (S X : Type*) := HorseLottery S X

/-- The constant act `f_P` of the lottery `P` (Gilboa, p. 204). -/
abbrev constAct (S : Type*) {X : Type*} (P : SimpleLottery X) : Act S X := fun _ => P

/-- The expected utility `E_{f(s)} u` of the act `f` in every state `s` (Gilboa, p. 204). -/
noncomputable def utilityOf (u : X → ℝ) (f : Act S X) : S → ℝ := fun s => ExpectedUtility u (f s)

/-- **AA1, Weak order** (Gilboa, p. 204): the preference is complete and transitive. -/
def ActWeakOrder (R : Act S X → Act S X → Prop) : Prop := IsPreference R

/-- **AA2, Continuity** (Gilboa, pp. 204-205): if `f ≻ g ≻ h`, there are `a, b ∈ (0, 1)` with
`a f + (1 - a) h ≻ g ≻ b f + (1 - b) h`. -/
def ActContinuity (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h, StrictPart R f g → StrictPart R g h → ∃ a b : Weight,
    (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
    StrictPart R (Mix a f h) g ∧ StrictPart R g (Mix b f h)

/-- **AA3, Independence** (Gilboa, p. 205): for all acts and all `a ∈ (0, 1)`, `f ≽ g` if and only
if `a f + (1 - a) h ≽ a g + (1 - a) h`. -/
def ActIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ (f g h : Act S X) (a : Weight), 0 < a.val → a.val < 1 →
    (R f g ↔ R (Mix a f h) (Mix a g h))

/-- **AA4, Monotonicity** (Gilboa, p. 205): if `f(s) ≽ g(s)` for all states `s`, then `f ≽ g`.
Lotteries are compared as constant acts. -/
def ActMonotonicity (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, (∀ s, R (constAct S (f s)) (constAct S (g s))) → R f g

/-- **AA5, Non-triviality** (Gilboa, p. 205), read with acts: `f ≻ g` for some acts. -/
def ActNontrivial (R : Act S X → Act S X → Prop) : Prop := ∃ f g, StrictPart R f g

/-- AA5 read with outcomes, as printed (Gilboa, p. 205): some outcome is strictly better than
another one, outcomes being identified with constant acts that pay them for sure. -/
def OutcomeNontrivial (R : Act S X → Act S X → Prop) : Prop :=
  ∃ x y : X, StrictPart R (constAct S (PureLottery x)) (constAct S (PureLottery y))

/-- **Comonotonic acts** (Gilboa, p. 214): there are no states `s`, `t` with `f(s) ≻ f(t)` and
`g(s) ≺ g(t)`. -/
def ActComonotonic (R : Act S X → Act S X → Prop) (f g : Act S X) : Prop :=
  ¬ ∃ s t, StrictPart R (constAct S (f s)) (constAct S (f t)) ∧
    StrictPart R (constAct S (g t)) (constAct S (g s))

/-- **Comonotonic Independence** (Gilboa, p. 215): Independence for acts `f`, `g`, `h` that are
pairwise comonotonic. -/
def ComonotonicIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, ActComonotonic R f g → ActComonotonic R f h → ActComonotonic R g h →
    ∀ a : Weight, 0 < a.val → a.val < 1 → (R f g ↔ R (Mix a f h) (Mix a g h))

/-- The axioms AA1-AA5 of Theorem 7 (Gilboa, pp. 204-205). -/
structure AnscombeAumannAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  independence : ActIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

/-- The axioms of Theorem 8 (Gilboa, p. 215): AA1, AA2, Comonotonic Independence, AA4, AA5. -/
structure SchmeidlerAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  comonotonicIndependence : ComonotonicIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

variable {R : Act S X → Act S X → Prop}

/-- Independence implies Comonotonic Independence (Gilboa, p. 215). -/
theorem ActIndependence.comonotonic (h : ActIndependence R) : ComonotonicIndependence R :=
  fun f g k _ _ _ => h f g k

/-- The axioms of Theorem 7 imply those of Theorem 8. -/
theorem AnscombeAumannAxioms.schmeidler (h : AnscombeAumannAxioms R) : SchmeidlerAxioms R :=
  ⟨h.weakOrder, h.continuity, h.independence.comonotonic, h.monotonicity, h.nontrivial⟩

/-- Mixtures of constant acts are constant. -/
theorem mix_constAct (a : Weight) (P Q : SimpleLottery X) :
    Mix a (constAct S P) (constAct S Q) = constAct S (Mix a P Q) :=
  funext fun s => mix_act_apply a _ _ s

/-- Expected utility in every state is affine in mixtures of acts. -/
theorem utilityOf_mix (u : X → ℝ) (a : Weight) (f g : Act S X) :
    utilityOf u (Mix a f g) =
      fun s => a.val * utilityOf u f s + (1 - a.val) * utilityOf u g s := by
  funext s
  rw [utilityOf, mix_act_apply, expectedUtility_affine u a]
  rfl

theorem ActComonotonic.symm {f g : Act S X} (h : ActComonotonic R f g) : ActComonotonic R g f :=
  fun ⟨s, t, h1, h2⟩ => h ⟨t, s, h2, h1⟩

/-- **A constant act is comonotonic with any other act** (Gilboa, p. 215); in particular constant
acts are pairwise comonotonic. -/
theorem claim_16_4_const_comonotonic (R : Act S X → Act S X → Prop) (P : SimpleLottery X)
    (g : Act S X) : ActComonotonic R (constAct S P) g :=
  fun ⟨_, _, h, _⟩ => h.2 h.1

/-- **Constant acts satisfy the vNM axioms** (Gilboa, p. 215): under AA1, AA2 and Comonotonic
Independence there is a utility on outcomes whose expectation represents the preference between
constant acts. -/
theorem claim_16_4_constant_acts (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : ComonotonicIndependence R) : ∃ u : X → ℝ,
      Represents (ExpectedUtility u) fun P Q => R (constAct S P) (constAct S Q) := by
  have hr : Rational fun P Q : SimpleLottery X => R (constAct S P) (constAct S Q) :=
    ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩
  have key : ∀ (P Q T : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      (R (constAct S P) (constAct S Q) ↔ R (constAct S (Mix a P T)) (constAct S (Mix a Q T))) := by
    intro P Q T a h0 h1
    rw [← mix_constAct, ← mix_constAct]
    exact h3 _ _ _ (claim_16_4_const_comonotonic R P _) (claim_16_4_const_comonotonic R P _)
      (claim_16_4_const_comonotonic R Q _) a h0 h1
  have h4 := (proposition_5_11 hr).2 ⟨fun P Q hPQ a h0 h1 T =>
    ⟨(key P Q T a h0 h1).1 hPQ.1, fun hn => hPQ.2 ((key Q P T a h0 h1).2 hn)⟩,
    fun P Q T hPQ hQT => by
      obtain ⟨a, b, ha, hb, h5, h6⟩ := h2 (constAct S P) (constAct S Q) (constAct S T) hPQ hQT
      rw [mix_constAct] at h5 h6
      exact ⟨a, b, ha, hb, h5, h6⟩⟩
  exact proposition_5_3.1 ⟨hr, h4.1, h4.2⟩

/-- Comonotonicity of acts in terms of a utility that represents the ranking of constant acts. -/
theorem actComonotonic_iff {u : X → ℝ}
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    (f g : Act S X) : ActComonotonic R f g ↔
      ¬ ∃ s t, utilityOf u f t < utilityOf u f s ∧ utilityOf u g s < utilityOf u g t := by
  have h : ∀ P Q, StrictPart R (constAct S P) (constAct S Q) ↔
      ExpectedUtility u Q < ExpectedUtility u P := fun P Q => by
    rw [StrictPart, hu, hu, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  simp only [ActComonotonic, h]
  rfl

end Gilboa.ChoquetUtility
