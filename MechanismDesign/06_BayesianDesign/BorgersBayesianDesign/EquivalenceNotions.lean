/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CorrelatedBudgetBalance
import BorgersBayesianDesign.ProblemTwoBuyers

/-!
# An instance of Proposition 6.6, and the two meanings of "equivalent"

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 6.4.1 and 6.4.5 (pp. 121,
126-127) and note 1.

* `threeLaw`: three agents with two types each; a type vector has probability `1/6` if all types are
  equal and `1/9` otherwise. It satisfies the Crémer-McLean condition (`threeLaw_cremerMcLean`) and
  the identifiability condition (`threeLaw_identifiable`), so the assumptions of Proposition 6.6 are
  consistent (`proposition_6_6_instance`).
* `proposition_6_4_strong_false`, `proposition_6_6_strong_false`: note 1 and p. 127 refer to the
  notion of equivalence of Propositions 3.6 and 6.3, by which the expected payments agree for all
  *reports*. With this notion both propositions are false.
* `claim_6_4_5_no_straightforward_generalization`: Proposition 6.3 is false for correlated types
  (p. 126).
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne sum_glue)

/-! ## Three agents with two types -/



/-- The type vector in which agent `i` has the type `a`, and the next two agents, in cyclic order,
have the types `b` and `c`. -/
def tri (i : Fin 3) (a b c : Fin 2) : Fin 3 → Fin 2 := fun j =>
  if j = i then a else if j = i + 1 then b else c

/-- The types of the two agents after agent `i`, in cyclic order. -/
def otherTwo (i : Fin 3) (y : Fin 2 × Fin 2) : Others (fun _ : Fin 3 => Fin 2) i := fun j =>
  if (j : Fin 3) = i + 1 then y.1 else y.2

theorem glue_otherTwo (i : Fin 3) (a : Fin 2) (y : Fin 2 × Fin 2) :
    glue (X := fun _ : Fin 3 => Fin 2) i a (otherTwo i y) = tri i a y.1 y.2 := by
  funext j
  by_cases h : j = i
  · subst h; simp [tri]
  · refine (glue_ne (X := fun _ : Fin 3 => Fin 2) i a (otherTwo i y) ⟨j, h⟩).trans ?_
    simp [tri, h, otherTwo]

theorem otherTwo_bijective (i : Fin 3) : Function.Bijective (otherTwo i) := by
  have h1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
  have h2 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have h3 : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide
  have h4 : ∀ i j : Fin 3, j ≠ i → j ≠ i + 1 → j = i + 2 := by decide
  constructor
  · intro y y' h
    have e1 := congrFun h ⟨i + 1, h1 i⟩
    have e2 := congrFun h ⟨i + 2, h2 i⟩
    simp only [otherTwo, ↓reduceIte, h3 i] at e1 e2
    exact Prod.ext e1 e2
  · intro o
    refine ⟨(o ⟨i + 1, h1 i⟩, o ⟨i + 2, h2 i⟩), funext fun j => ?_⟩
    obtain ⟨j, hj⟩ := j
    by_cases h : j = i + 1
    · subst h; simp [otherTwo]
    · have h5 := h4 i j hj h
      subst h5
      simp [otherTwo, h3 i]

/-- Sums over the types of the two other agents. -/
theorem sum_otherTwo (i : Fin 3) (f : Others (fun _ : Fin 3 => Fin 2) i → ℝ) :
    ∑ o, f o = f (otherTwo i (0, 0)) + f (otherTwo i (0, 1)) + (f (otherTwo i (1, 0)) +
      f (otherTwo i (1, 1))) := by
  rw [← (otherTwo_bijective i).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

theorem sum_tri (i : Fin 3) (f : (Fin 3 → Fin 2) → ℝ) :
    ∑ θ, f θ = ∑ a, (f (tri i a 0 0) + f (tri i a 0 1) + (f (tri i a 1 0) + f (tri i a 1 1))) := by
  rw [sum_glue (X := fun _ : Fin 3 => Fin 2) i f]
  simp only [sum_otherTwo, glue_otherTwo]

theorem tri_allEqual (i : Fin 3) (a b c : Fin 2) :
    (tri i a b c 0 = tri i a b c 1 ∧ tri i a b c 1 = tri i a b c 2) ↔ (a = b ∧ b = c) := by
  revert i a b c
  decide

/-- **The instance for Proposition 6.6** (Börgers, p. 127): three agents with two types each. A type
vector has probability `1/6` if the three types are equal, and `1/9` otherwise. -/
noncomputable def threeLaw : SignalLaw fun _ : Fin 3 => Fin 2 where
  p θ := if θ 0 = θ 1 ∧ θ 1 = θ 2 then 1 / 6 else 1 / 9
  nonneg θ := by split_ifs <;> norm_num
  total := by
    rw [sum_tri 0]
    simp only [tri_allEqual, Fin.sum_univ_two]
    norm_num

theorem threeLaw_pos (θ : Fin 3 → Fin 2) : 0 < threeLaw.p θ := by
  change (0 : ℝ) < if θ 0 = θ 1 ∧ θ 1 = θ 2 then 1 / 6 else 1 / 9
  split_ifs <;> norm_num

theorem threeLaw_tri (i : Fin 3) (a b c : Fin 2) :
    threeLaw.p (tri i a b c) = if a = b ∧ b = c then 1 / 6 else 1 / 9 := by
  change (if tri i a b c 0 = tri i a b c 1 ∧ tri i a b c 1 = tri i a b c 2 then (1 : ℝ) / 6
    else 1 / 9) = _
  simp only [tri_allEqual]

theorem threeLaw_mean (i : Fin 3) (x : Fin 2) (f : Others (fun _ : Fin 3 => Fin 2) i → ℝ) :
    threeLaw.marginal i x * interimMean threeLaw i x f =
      (if x = 0 then 1 / 6 else 1 / 9) * f (otherTwo i (0, 0)) +
      1 / 9 * f (otherTwo i (0, 1)) + (1 / 9 * f (otherTwo i (1, 0)) +
      (if x = 1 then 1 / 6 else 1 / 9) * f (otherTwo i (1, 1))) := by
  rw [marginal_mul_interimMean, sum_otherTwo]
  simp only [glue_otherTwo, threeLaw_tri]
  fin_cases x <;> norm_num

/-- `threeLaw` satisfies the Crémer-McLean condition. -/
theorem threeLaw_cremerMcLean : CremerMcLean threeLaw := by
  have hpos := marginal_pos threeLaw_pos
  rw [cremerMcLean_iff_scheme hpos]
  intro i r
  refine ⟨fun o => if o = otherTwo i (r, r) then -2 else
    if o = otherTwo i (1 - r, 1 - r) then 3 else 0, ?_, fun x hx => ?_⟩
  · have h := threeLaw_mean i r fun o => if o = otherTwo i (r, r) then -2 else
      if o = otherTwo i (1 - r, 1 - r) then 3 else 0
    refine (mul_eq_zero.1 (h.trans ?_)).resolve_left (hpos i r).ne'
    simp only [(otherTwo_bijective i).injective.eq_iff, Prod.mk.injEq]
    fin_cases r <;> norm_num
  · have h := threeLaw_mean i x fun o => if o = otherTwo i (r, r) then -2 else
      if o = otherTwo i (1 - r, 1 - r) then 3 else 0
    refine (mul_pos_iff_of_pos_left (hpos i x)).1 (lt_of_lt_of_eq ?_ h.symm)
    simp only [(otherTwo_bijective i).injective.eq_iff, Prod.mk.injEq]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num

/-- `threeLaw` satisfies the identifiability condition. -/
theorem threeLaw_identifiable : Identifiable threeLaw := by
  have hpos := marginal_pos threeLaw_pos
  rw [identifiable_iff]
  intro Q hQ hR
  rw [reproducible_iff_joint hpos (marginal_pos hQ)] at hR
  have h1 : ∀ i r, ∃ c0 c1 : ℝ, 0 ≤ c0 ∧ 0 ≤ c1 ∧
      Q.p (tri i r 0 0) = c0 / 6 + c1 / 9 ∧ Q.p (tri i r 0 1) = c0 / 9 + c1 / 9 ∧
      Q.p (tri i r 1 0) = c0 / 9 + c1 / 9 ∧ Q.p (tri i r 1 1) = c0 / 9 + c1 / 6 := by
    intro i r
    obtain ⟨c, h0, hc⟩ := hR i r
    have h2 : ∀ y : Fin 2 × Fin 2, Q.p (tri i r y.1 y.2) = c 0 * threeLaw.p (tri i 0 y.1 y.2) +
        c 1 * threeLaw.p (tri i 1 y.1 y.2) := by
      intro y
      have := hc (otherTwo i y)
      rw [Fin.sum_univ_two] at this
      simpa only [glue_otherTwo] using this
    refine ⟨c 0, c 1, h0 0, h0 1, ?_, ?_, ?_, ?_⟩
    · rw [h2 (0, 0), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (0, 1), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (1, 0), threeLaw_tri, threeLaw_tri]; norm_num; ring
    · rw [h2 (1, 1), threeLaw_tri, threeLaw_tri]; norm_num; ring
  have e0 : ∀ a b c, tri 0 a b c = ![a, b, c] := by decide
  have e1 : ∀ a b c, tri 1 a b c = ![c, a, b] := by decide
  obtain ⟨a0, a1, ha0, ha1, a2, a3, a4, a5⟩ := h1 0 0
  obtain ⟨b0, b1, hb0, hb1, b2, b3, b4, b5⟩ := h1 0 1
  obtain ⟨c0, c1, -, -, c2, c3, c4, c5⟩ := h1 1 0
  obtain ⟨d0, d1, -, -, d2, d3, d4, d5⟩ := h1 1 1
  have ht := Q.total
  rw [sum_tri 0, Fin.sum_univ_two] at ht
  simp only [e0, e1] at a2 a3 a4 a5 b2 b3 b4 b5 c2 c3 c4 c5 d2 d3 d4 d5 ht
  have hs : ∀ x y z, Q.p ![x, y, z] = threeLaw.p ![x, y, z] := by
    intro x y z
    rw [← e0, threeLaw_tri, e0]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num <;> linarith
  funext θ
  have hθ : θ = ![θ 0, θ 1, θ 2] := by
    funext j; fin_cases j <;> rfl
  rw [hθ]
  exact hs _ _ _

/-- **The assumptions of Proposition 6.6 are consistent** (Börgers, p. 127): `threeLaw` has full
support, and satisfies the Crémer-McLean and the identifiability condition. So every ex ante budget
balanced mechanism has an incentive-compatible and ex post budget balanced equivalent. -/
theorem proposition_6_6_instance :
    (∀ θ, 0 < threeLaw.p θ) ∧ CremerMcLean threeLaw ∧ Identifiable threeLaw ∧
      ∀ (A : Type) (u : Fin 3 → A → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → A)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ), IsExAnteBBFin threeLaw t →
          ∃ t' : Fin 3 → (Fin 3 → Fin 2) → ℝ, IsInterimEquivalentFin threeLaw q t q t' ∧
            IsBICFin threeLaw u q t' ∧ IsExPostBB t' :=
  ⟨threeLaw_pos, threeLaw_cremerMcLean, threeLaw_identifiable, fun _ u q _ h =>
    proposition_6_6 threeLaw_pos threeLaw_cremerMcLean threeLaw_identifiable u q h⟩

/-! ## The stronger notion of equivalence -/

/-- A rule that agent 1 wants to manipulate: the decision is `true` if agent 1 reports the type 0,
and agent 1 gets one unit from it, whatever the type; there are no payments. -/
theorem manipulable_rule :
    ¬ IsBICFin threeLaw (fun i a _ => if i = 0 ∧ a = true then 1 else 0)
      (fun θ : Fin 3 → Fin 2 => decide (θ 0 = 0)) fun _ _ => 0 := by
  intro h
  have h1 := h 0 1 0
  simp only [glue_self, one_ne_zero, decide_true, decide_false, and_self, ↓reduceIte,
    Bool.false_eq_true, and_false, sub_zero] at h1
  rw [interimMean_const (marginal_pos threeLaw_pos 0 1).ne',
    interimMean_const (marginal_pos threeLaw_pos 0 1).ne'] at h1
  norm_num at h1

/-- **Proposition 6.4 is false with the notion of equivalence of note 1** (Börgers, pp. 118, 121 and
129), by which the expected payments agree for all types *and all reports*: that notion preserves
incentive compatibility and its failure. Only the interim payments of truthful agents are kept. -/
theorem proposition_6_4_strong_false :
    ∃ P : SignalLaw fun _ : Fin 3 => Fin 2, (∀ θ, 0 < P.p θ) ∧ CremerMcLean P ∧
      ∃ (u : Fin 3 → Bool → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → Bool)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ),
        ¬ ∃ t', IsEquivalentFin P q t q t' ∧ IsBICFin P u q t' :=
  ⟨threeLaw, threeLaw_pos, threeLaw_cremerMcLean, _, _, _, fun ⟨_, h1, h2⟩ =>
    manipulable_rule (h1.isBICFin_iff.1 h2)⟩

/-- **Proposition 6.6 is false with the notion of equivalence of Proposition 6.3**, to which p. 127
of the book refers (Börgers, pp. 118 and 127). -/
theorem proposition_6_6_strong_false :
    ∃ P : SignalLaw fun _ : Fin 3 => Fin 2, (∀ θ, 0 < P.p θ) ∧ CremerMcLean P ∧ Identifiable P ∧
      ∃ (u : Fin 3 → Bool → Fin 2 → ℝ) (q : (Fin 3 → Fin 2) → Bool)
        (t : Fin 3 → (Fin 3 → Fin 2) → ℝ), IsExAnteBBFin P t ∧
        ¬ ∃ t', IsEquivalentFin P q t q t' ∧ IsBICFin P u q t' ∧ IsExPostBB t' :=
  ⟨threeLaw, threeLaw_pos, threeLaw_cremerMcLean, threeLaw_identifiable, _, _, fun _ _ => 0,
    by simp [IsExAnteBBFin], fun ⟨_, h1, h2, _⟩ => manipulable_rule (h1.isBICFin_iff.1 h2)⟩

/-- **Proposition 6.3 does not extend to correlated types** (Börgers, p. 126). With the prior of
Figure 6.6 the expected payments for all types and reports determine the payments themselves. So the
ex ante budget balanced payments by which agent 1 pays 1 or receives 1, according to the own type,
have no equivalent ex post budget balanced ones, whatever the decision rule is. -/
theorem claim_6_4_5_no_straightforward_generalization {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4) :
    (∀ (A : Type) (q : (Fin 2 → Fin 2) → A) (t t' : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      IsEquivalentFin (buyersPrior ε h) q t q t' → t' = t) ∧
    ∃ t : Fin 2 → (Fin 2 → Fin 2) → ℝ, IsExAnteBBFin (buyersPrior ε h) t ∧
      ∀ (A : Type) (q : (Fin 2 → Fin 2) → A), ¬ ∃ t' : Fin 2 → (Fin 2 → Fin 2) → ℝ,
        IsEquivalentFin (buyersPrior ε h) q t q t' ∧ IsExPostBB t' := by
  have key : ∀ (A : Type) (q : (Fin 2 → Fin 2) → A) (t t' : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      IsEquivalentFin (buyersPrior ε h) q t q t' → t' = t := by
    rintro A q t t' ⟨-, h1⟩
    have h2 : ∀ i r y, t' i (pair i r y) = t i (pair i r y) := by
      intro i r y
      have e0 := h1 i 0 r
      have e1 := h1 i 1 r
      rw [buyersPrior_mean, buyersPrior_mean] at e0 e1
      simp only [glue_otherType, sub_zero, sub_self] at e0 e1
      have hε := h.1.ne'
      have d0 : ε * (t' i (pair i r 0) - t i (pair i r 0)) = 0 := by
        linear_combination (1 / 2 + 2 * ε) / 4 * e0 - (1 / 2 - 2 * ε) / 4 * e1
      have d1 : ε * (t' i (pair i r 1) - t i (pair i r 1)) = 0 := by
        linear_combination (1 / 2 + 2 * ε) / 4 * e1 - (1 / 2 - 2 * ε) / 4 * e0
      fin_cases y
      · exact sub_eq_zero.1 ((mul_eq_zero.1 d0).resolve_left hε)
      · exact sub_eq_zero.1 ((mul_eq_zero.1 d1).resolve_left hε)
    funext i θ
    have hθ : θ = pair i (θ i) (θ (1 - i)) := by
      have hd : ∀ i j : Fin 2, j = i ∨ j = 1 - i := by decide
      funext j
      rcases hd i j with hj | hj
      · rw [hj, pair_self]
      · rw [hj, pair_other]
    rw [hθ]
    exact h2 _ _ _
  refine ⟨key, fun i θ => if i = 0 then (if θ 0 = 0 then 1 else -1) else 0, ?_, fun A q => ?_⟩
  · rw [IsExAnteBBFin, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, Fin.sum_univ_two]
    norm_num
    ring
  · rintro ⟨t', h1, h2⟩
    have h3 := h2 ![0, 0]
    rw [key A q _ _ h1, Fin.sum_univ_two] at h3
    norm_num at h3

end Borgers.BayesianDesign
