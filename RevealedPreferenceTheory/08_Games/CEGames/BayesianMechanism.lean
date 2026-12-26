/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bayesian rationalization of direct revelation mechanisms

Chambers and Echenique, *Revealed Preference Theory*, §10.2 (pp. 147-149).

Agents `ι` (finitely many), finite type spaces `Ty i`, any set `X` of outcomes. A direct revelation
mechanism is a function `g : (∀ i, Ty i) → X`. Theorem 10.7 (Ledyard): every direct mechanism is
strongly rationalized by some Bayesian environment. The book argues with a theorem of the
alternative; here the environment is explicit: every agent gets 1 if the outcome is the one that the
mechanism assigns to the true types, and 0 otherwise, and beliefs are uniform. So a
common prior with full support and identical utilities are possible as well.

Type spaces must be nonempty, which the book leaves implicit (`theorem_10_7_empty_types`).
-/

namespace CE.Games

variable {ι : Type*} {Ty : ι → Type*} {X : Type*}

/-- Type profiles `t_-i` of the agents other than `i`. -/
abbrev OtherTypes (Ty : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, Ty j

/-- The type profile `(t_i, t_-i)`. -/
def joinType [DecidableEq ι] (i : ι) (a : Ty i) (o : OtherTypes Ty i) : ∀ j, Ty j :=
  fun j => if h : j = i then h ▸ a else o ⟨j, h⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ty i)]

variable (ι Ty X)

/-- A **Bayesian environment** (p. 148): utilities `u_i(x, t)` that may depend on all types, and
beliefs `p_i(t_-i | t_i)`. No common prior is assumed. -/
structure BayesianEnv where
  utility : ι → X → (∀ j, Ty j) → ℝ
  belief : ∀ i, Ty i → OtherTypes Ty i → ℝ
  belief_nonneg : ∀ i a o, 0 ≤ belief i a o
  belief_sum : ∀ i a, ∑ o, belief i a o = 1

variable {ι Ty X}

/-- Expected utility of agent `i` of type `a` who reports `b` when the others are truthful: the sums
in (10.1). -/
def interim (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) : ℝ :=
  ∑ o, E.utility i (g (joinType i b o)) (joinType i a o) * E.belief i a o

/-- `b` is a report that changes the outcome for some types of the others: `b ∈ T_i'(a)`. -/
def Matters (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) : Prop :=
  ∃ o, g (joinType i a o) ≠ g (joinType i b o)

/-- `E` **strongly rationalizes** the direct mechanism `g` (p. 148, (10.1)). -/
def StronglyRationalizesMechanism (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) : Prop :=
  ∀ i a b, Matters g i a b → interim E g i a b < interim E g i a a

/-- Truth-telling, or any strategy profile `σ`, is a **Bayesian Nash equilibrium** of the direct
revelation game. -/
def IsBayesNash (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (σ : ∀ i, Ty i → Ty i) : Prop :=
  ∀ i a b, ∑ o, E.utility i (g (joinType i b fun j => σ j (o j))) (joinType i a o) *
      E.belief i a o ≤
    ∑ o, E.utility i (g (joinType i (σ i a) fun j => σ j (o j))) (joinType i a o) * E.belief i a o

/-- The environment used for Theorem 10.7: utility 1 for the outcome `g(t)`, uniform beliefs. -/
noncomputable def uniformEnv [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) : BayesianEnv ι Ty X where
  utility _ x t := by classical exact if x = g t then 1 else 0
  belief i _ _ := (Fintype.card (OtherTypes Ty i) : ℝ)⁻¹
  belief_nonneg _ _ _ := by positivity
  belief_sum i _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem uniformEnv_strong [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    StronglyRationalizesMechanism (uniformEnv g) g := by
  classical
  rintro i a b ⟨o, ho⟩
  have hpos : (0 : ℝ) < (Fintype.card (OtherTypes Ty i) : ℝ)⁻¹ := by
    have : 0 < Fintype.card (OtherTypes Ty i) := Fintype.card_pos
    positivity
  refine Finset.sum_lt_sum (fun o' _ => ?_) ⟨o, Finset.mem_univ _, ?_⟩
  · simp only [uniformEnv, ite_true]
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    split_ifs <;> norm_num
  · simp only [uniformEnv, ite_true, ho.symm, ite_false, zero_mul, one_mul]
    exact hpos

/-- **Theorem 10.7** (Ledyard; Chambers-Echenique, p. 148): for every direct revelation mechanism
there is a Bayesian environment that strongly rationalizes it. The set of outcomes may be infinite;
the type spaces are nonempty. -/
theorem theorem_10_7 [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    ∃ E : BayesianEnv ι Ty X, StronglyRationalizesMechanism E g := ⟨_, uniformEnv_strong g⟩

/-- A sharper form of Theorem 10.7. The book does not assume a common prior (p. 148); one can have
it: beliefs are the conditional probabilities of one prior `μ` with full support, and all agents
have the same utility function. -/
theorem theorem_10_7_common_prior [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) :
    ∃ E : BayesianEnv ι Ty X, StronglyRationalizesMechanism E g ∧
      (∀ i j, E.utility i = E.utility j) ∧
      ∃ μ : (∀ j, Ty j) → ℝ, (∀ t, 0 < μ t) ∧ ∑ t, μ t = 1 ∧
        ∀ i a o, E.belief i a o = μ (joinType i a o) / ∑ o', μ (joinType i a o') := by
  refine ⟨_, uniformEnv_strong g, fun _ _ => rfl,
    fun _ => (Fintype.card (∀ j, Ty j) : ℝ)⁻¹, fun _ => ?_, ?_, fun i a o => ?_⟩
  · have : 0 < Fintype.card (∀ j, Ty j) := Fintype.card_pos
    positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · have h1 : (Fintype.card (∀ j, Ty j) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := ∀ j, Ty j)).ne'
    have h2 : (Fintype.card (OtherTypes Ty i) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := OtherTypes Ty i)).ne'
    simp only [uniformEnv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- A strongly rationalizing environment makes truth-telling a Bayesian Nash equilibrium, and every
other best report gives the same outcomes (pp. 147-148). -/
theorem claim_10_2_truthful {E : BayesianEnv ι Ty X} {g : (∀ j, Ty j) → X}
    (h : StronglyRationalizesMechanism E g) : IsBayesNash E g (fun _ a => a) ∧
      ∀ i a b, interim E g i a a ≤ interim E g i a b →
        ∀ o, g (joinType i a o) = g (joinType i b o) := by
  refine ⟨fun i a b => ?_, fun i a b hle o => ?_⟩
  · by_cases hm : Matters g i a b
    · exact (h i a b hm).le
    · unfold Matters at hm
      push Not at hm
      refine (Finset.sum_congr rfl fun o _ => ?_).le
      change _ = E.utility i (g (joinType i a o)) _ * _
      rw [hm o]
  · by_contra hne
    exact absurd (h i a b ⟨o, hne⟩) (not_lt.2 hle)

/-- The question on p. 148, whether a mechanism can be the **unique** Bayesian Nash equilibrium of
the direct revelation game, has a negative answer in general, at the level of strategies: for this
mechanism every strongly rationalizing environment has a second equilibrium, in which both agents
always misreport. -/
theorem claim_10_2_not_unique :
    ∃ g : (Fin 2 → Bool) → Bool, ∀ E : BayesianEnv (Fin 2) (fun _ => Bool) Bool,
      StronglyRationalizesMechanism E g →
        IsBayesNash E g (fun _ a => a) ∧ IsBayesNash E g (fun _ a => !a) := by
  refine ⟨fun t => Bool.xor (t 0) (t 1), fun E hE => ⟨(claim_10_2_truthful hE).1, fun i a b => ?_⟩⟩
  let J := @joinType (Fin 2) (fun _ => Bool) _
  have key : ∀ (i : Fin 2) (b : Bool) (o : OtherTypes (fun _ : Fin 2 => Bool) i),
      Bool.xor (J i b (fun j => !(o j)) 0) (J i b (fun j => !(o j)) 1) =
        Bool.xor (J i (!b) o 0) (J i (!b) o 1) := by
    intro i b o
    fin_cases i <;> simp [J, joinType]
  have ht := (claim_10_2_truthful hE).1 i a (!b)
  simp only at ht ⊢
  simp only [J] at key
  simp only [key, Bool.not_not]
  exact ht

/-- With an empty type space there may be no Bayesian environment at all, so Theorem 10.7 needs
nonempty type spaces: here agent 0 has one type and agent 1 none. -/
theorem theorem_10_7_empty_types :
    IsEmpty (BayesianEnv (Fin 2) (fun i => {_n : Fin 1 // i = 0}) Bool) := by
  refine ⟨fun E => ?_⟩
  have h := E.belief_sum 0 ⟨0, rfl⟩
  have : IsEmpty (OtherTypes (fun i : Fin 2 => {_n : Fin 1 // i = 0}) 0) :=
    ⟨fun o => absurd (o ⟨1, by decide⟩).2 (by decide)⟩
  simp at h

/-! ### The steps of the proof in the book -/

variable [Fintype X] [DecidableEq X]

/-- The coefficients `1_{g(t_i, t_-i) = x} - 1_{g(t_i', t_-i) = x}` of (10.2) and (10.3). -/
def reportCoef (g : (∀ j, Ty j) → X) (i : ι) (a b : Ty i) (o : OtherTypes Ty i) (x : X) : ℝ :=
  (if g (joinType i a o) = x then 1 else 0) - if g (joinType i b o) = x then 1 else 0

/-- (10.1) is equivalent to (10.2), p. 148: the difference of the two sides. -/
theorem claim_10_2_display_10_2 (E : BayesianEnv ι Ty X) (g : (∀ j, Ty j) → X) (i : ι)
    (a b : Ty i) : interim E g i a a - interim E g i a b =
      ∑ o, ∑ x, E.utility i x (joinType i a o) * E.belief i a o * reportCoef g i a b o x := by
  unfold interim
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp [reportCoef, mul_sub, Finset.sum_sub_distrib]

omit [∀ i, Fintype (Ty i)] [Fintype ι] in
/-- The other coordinates of `(t_i, t_-i)` are `t_-i`. -/
theorem joinType_other (i : ι) (a : Ty i) (o : OtherTypes Ty i) :
    (fun j : {j // j ≠ i} => joinType i a o j) = o := by
  funext j
  simp [joinType, j.2]

/-- For a given type `t_i`, (10.2) is solvable in `u_i` and `p_i` iff (10.3) is solvable in
`w : X × T_-i → ℝ` (p. 148). -/
theorem claim_10_2_display_10_3 [∀ i, Nonempty (Ty i)] (g : (∀ j, Ty j) → X) (i : ι) (a : Ty i) :
    (∃ E : BayesianEnv ι Ty X, ∀ b, Matters g i a b →
      0 < ∑ o, ∑ x, E.utility i x (joinType i a o) * E.belief i a o * reportCoef g i a b o x) ↔
    ∃ w : X → OtherTypes Ty i → ℝ, ∀ b, Matters g i a b →
      0 < ∑ o, ∑ x, w x o * reportCoef g i a b o x := by
  refine ⟨fun ⟨E, hE⟩ => ⟨fun x o => E.utility i x (joinType i a o) * E.belief i a o, hE⟩, ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨{ uniformEnv g with
    utility := fun _ x t => w x (fun j => t j) * Fintype.card (OtherTypes Ty i) }, fun b hb => ?_⟩
  have h2 : (Fintype.card (OtherTypes Ty i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := OtherTypes Ty i)).ne'
  simpa only [uniformEnv, joinType_other, mul_assoc, mul_inv_cancel₀ h2, mul_one] using hw b hb

omit [Fintype ι] [Fintype X] in
/-- The certificate (10.4) of the theorem of the alternative does not exist (p. 149): nonnegative
weights on the reports that matter, for which all weighted coefficients cancel, are zero. -/
theorem claim_10_2_display_10_4 (g : (∀ j, Ty j) → X) (i : ι) (a : Ty i) (η : Ty i → ℝ)
    (h0 : ∀ b, 0 ≤ η b) (hsupp : ∀ b, ¬ Matters g i a b → η b = 0)
    (h : ∀ o x, ∑ b, η b * reportCoef g i a b o x = 0) : ∀ b, η b = 0 := by
  intro b
  by_cases hb : Matters g i a b
  · obtain ⟨o, ho⟩ := hb
    have hterm : ∀ b', 0 ≤ η b' * reportCoef g i a b' o (g (joinType i a o)) := fun b' => by
      refine mul_nonneg (h0 b') ?_
      unfold reportCoef
      split_ifs <;> simp_all
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hterm b').1 (h o _) b (Finset.mem_univ _)
    simpa [reportCoef, ho.symm] using this
  · exact hsupp b hb

end CE.Games
