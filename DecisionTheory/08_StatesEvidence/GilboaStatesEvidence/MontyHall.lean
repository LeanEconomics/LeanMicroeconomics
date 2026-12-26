/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.Indifference
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The three doors of Monty Hall

Gilboa, Section 12.3 (pp. 172-175). The contestant names door A and the moderator opens another door
that does not hide the prize. The states are pairs (where the prize is, which door is opened), with
`0, 1, 2` for A, B, C. The module proves the table and all the probabilities of the text, for every
probability with which the moderator uses his only freedom; treats any number of doors and any rule
of the moderator, with the likelihoods for 100 doors; and gives the value of the game in
footnote 92.
-/

namespace Gilboa.StatesEvidence

/-- **The wrong model** (Gilboa, p. 173). With the three equally likely states that say where the
prize is, crossing out B leaves A and C with probability 1/2 each. -/
theorem claim_12_3_wrong_model :
    (uniformPrior (Fin 3)).condProb (fun d ↦ d = 0) (fun d ↦ d ≠ 1) = 1 / 2 ∧
      (uniformPrior (Fin 3)).condProb (fun d ↦ d = 2) (fun d ↦ d ≠ 1) = 1 / 2 := by
  simp only [Prior.condProb, uniformPrior_prob,
    show (Finset.univ.filter fun d : Fin 3 ↦ d = 0 ∧ d ≠ 1).card = 1 by decide,
    show (Finset.univ.filter fun d : Fin 3 ↦ d = 2 ∧ d ≠ 1).card = 1 by decide,
    show (Finset.univ.filter fun d : Fin 3 ↦ d ≠ 1).card = 2 by decide]
  norm_num

/-- The matrix of p. 175: `x` is the probability that the prize is behind A and B is opened. The
first index is the prize, the second the opened door. -/
noncomputable def montyMatrix (x : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x, 1 / 3 - x], ![0, 0, 1 / 3], ![0, 1 / 3, 0]]

/-- The probability on the nine states. -/
noncomputable def montyPrior (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) : Prior (Fin 3 × Fin 3) where
  weight s := montyMatrix x s.1 s.2
  weight_nonneg s := by
    rcases s with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [montyMatrix] <;> linarith
  weight_sum := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, montyMatrix, Matrix.cons_val]
    ring

theorem montyPrior_prob {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) (D : Fin 3 × Fin 3 → Prop)
    [DecidablePred D] :
    (montyPrior x h0 h1).prob D = (if D (0, 1) then x else 0) +
      (if D (0, 2) then 1 / 3 - x else 0) + (if D (1, 2) then 1 / 3 else 0) +
      if D (2, 1) then 1 / 3 else 0 := by
  rw [Prior.prior_prob_eq_sum_ite]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, montyPrior, montyMatrix, Matrix.cons_val,
    ite_self]
  ring

/-- **The marginals of the matrix** (Gilboa, pp. 174-175): 1/3 for each place of the prize, and
`0`, `1/3 + x` and `2/3 - x` for the opened doors. -/
theorem claim_12_3_marginals {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    (∀ d, (montyPrior x h0 h1).prob (fun s ↦ s.1 = d) = 1 / 3) ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 0) = 0 ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 1) = 1 / 3 + x ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 2) = 2 / 3 - x := by
  refine ⟨fun d ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases d <;> rw [montyPrior_prob] <;> simp
  all_goals rw [montyPrior_prob]
  · simp
  · simp
    ring
  · simp
    ring

/-- **The only freedom** (Gilboa, p. 174). Every probability on the nine states with equally likely
places of the prize, in which the moderator opens neither the door of the prize nor the door
named, is given by the matrix for some `x` in `[0, 1/3]`. -/
theorem claim_12_3_only_freedom (P : Prior (Fin 3 × Fin 3))
    (hprize : ∀ d, P.prob (fun s ↦ s.1 = d) = 1 / 3)
    (hrule : ∀ d e, e = 0 ∨ e = d → P.weight (d, e) = 0) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 / 3 ∧ ∀ s, P.weight s = montyMatrix x s.1 s.2 := by
  have hrow : ∀ d, P.weight (d, 0) + P.weight (d, 1) + P.weight (d, 2) = 1 / 3 := by
    intro d
    rw [← hprize d, Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type,
      Finset.sum_eq_single d (fun b _ hb ↦ by simp [hb]) (by simp), Fin.sum_univ_three]
    simp
  have h00 := hrule 0 0 (Or.inl rfl)
  have h10 := hrule 1 0 (Or.inl rfl)
  have h20 := hrule 2 0 (Or.inl rfl)
  have h11 := hrule 1 1 (Or.inr rfl)
  have h22 := hrule 2 2 (Or.inr rfl)
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have hn := P.weight_nonneg (0, 2)
  refine ⟨P.weight (0, 1), P.weight_nonneg _, by linarith, fun s ↦ ?_⟩
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [montyMatrix] <;> linarith

/-- **Conditioning in the right model** (Gilboa, pp. 174-175). "The prize is not behind B" still
gives A and C probability 1/2. "B was opened" gives A probability `x / (1/3 + x)` and C probability
`(1/3) / (1/3 + x)`; "C was opened" gives B probability `(1/3) / (2/3 - x)`. -/
theorem claim_12_3_conditional {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    ((montyPrior x h0 h1).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.1 ≠ 1) = 1 / 2 ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.1 ≠ 1) = 1 / 2) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.2 = 1) = x / (1 / 3 + x) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) =
        1 / 3 / (1 / 3 + x) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2) =
        1 / 3 / (2 / 3 - x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [Prior.condProb, montyPrior_prob] <;>
    simp (decide := true) only [ite_true, ite_false]
  · norm_num
  · norm_num
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring

/-- **The random moderator** (Gilboa, p. 174): `x = 1/6`. The matrix has the entries 1/6 and 1/3,
the doors B and C are opened with probability 1/2 each, and given that B is opened the prize is
behind A with probability 1/3 and behind C with probability 2/3. -/
theorem claim_12_3_random_moderator :
    montyMatrix (1 / 6) = ![![0, 1 / 6, 1 / 6], ![0, 0, 1 / 3], ![0, 1 / 3, 0]] ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).prob (fun s ↦ s.2 = 1) = 1 / 2 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).prob (fun s ↦ s.2 = 2) = 1 / 2 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).condProb (fun s ↦ s.1 = 0)
        (fun s ↦ s.2 = 1) = 1 / 3 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).condProb (fun s ↦ s.1 = 2)
        (fun s ↦ s.2 = 1) = 2 / 3 := by
  have h0 : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have h1 : (1 / 6 : ℝ) ≤ 1 / 3 := by norm_num
  have hm := claim_12_3_marginals h0 h1
  have hc := claim_12_3_conditional h0 h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [montyMatrix]
    norm_num
  · rw [hm.2.2.1]
    norm_num
  · rw [hm.2.2.2]
    norm_num
  · rw [hc.2.1]
    norm_num
  · rw [hc.2.2.1]
    norm_num

/-- The door that is neither A nor the opened door `e`, for `e` equal to B or C. -/
def otherDoor (e : Fin 3) : Fin 3 := if e = 1 then 2 else 1

/-- **Switching** (Gilboa, pp. 172, 174-175). Whatever the rule of the moderator, the strategy
"switch" wins with probability 2/3 and "do not switch" with probability 1/3. After either door is
opened, switching wins with conditional probability at least 1/2, and more than 1/2 if the
moderator opens each of B and C with positive probability when the prize is behind A. -/
theorem claim_12_3_switching {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    (montyPrior x h0 h1).prob (fun s ↦ s.1 = otherDoor s.2) = 2 / 3 ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.1 = 0) = 1 / 3 ∧
      (1 / 2 ≤ (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) ∧
        1 / 2 ≤ (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2)) ∧
      (0 < x → x < 1 / 3 →
        1 / 2 < (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) ∧
          1 / 2 < (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2)) := by
  rw [(claim_12_3_conditional h0 h1).2.2.1, (claim_12_3_conditional h0 h1).2.2.2]
  have h2 : 0 < 1 / 3 + x := by linarith
  have h3 : 0 < 2 / 3 - x := by linarith
  refine ⟨?_, (claim_12_3_marginals h0 h1).1 0, ⟨?_, ?_⟩, fun h4 h5 ↦ ⟨?_, ?_⟩⟩
  · rw [montyPrior_prob]
    simp (decide := true) only [ite_true, ite_false]
    norm_num
  · rw [le_div_iff₀ h2]
    linarith
  · rw [le_div_iff₀ h3]
    linarith
  · rw [lt_div_iff₀ h2]
    linarith
  · rw [lt_div_iff₀ h3]
    linarith

/-- **The extreme rule** (Gilboa, p. 175): `x = 1/3`. If B is opened, A and C are equally likely and
there is no reason to switch; if C is opened, the prize is behind B for sure. -/
theorem claim_12_3_extreme_rule :
    (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.2 = 1) =
        1 / 2 ∧
      (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) =
        1 / 2 ∧
      (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2) =
        1 := by
  have h := claim_12_3_conditional (x := 1 / 3) (by norm_num) le_rfl
  refine ⟨h.2.1.trans ?_, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩ <;> norm_num

/-- **The displayed identity** (Gilboa, p. 175): the prior probability 2/3 of winning by switching
is the expected value of the conditional probabilities. -/
theorem claim_12_3_displayed_identity {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    2 / 3 = (1 / 3 + x) * (1 / 3 / (1 / 3 + x)) + (2 / 3 - x) * (1 / 3 / (2 / 3 - x)) := by
  have h2 : 1 / 3 + x ≠ 0 := by linarith
  have h3 : 2 / 3 - x ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h3]
  norm_num

/-- Any number of doors (Gilboa, p. 173). The contestant names `a`; the moderator leaves shut `a`
and one more door. The state is (the prize, the other door left shut): this is the door of the
prize unless the prize is behind `a`, in which case it is `j` with probability `r j`. -/
noncomputable def manyDoors {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] (a : D)
    (r : Prior D) : Prior (D × D) where
  weight s := (if s.1 = a then r.weight s.2 else if s.2 = s.1 then 1 else 0) / Fintype.card D
  weight_nonneg s := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact r.weight_nonneg _
    · exact zero_le_one
    · exact le_rfl
  weight_sum := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have h : ∀ k, ∑ j, (if k = a then r.weight j else if j = k then (1 : ℝ) else 0) = 1 := by
      intro k
      by_cases hk : k = a
      · simp [hk, r.weight_sum]
      · simp [hk]
    simp [h]

/-- **Many doors, any rule** (Gilboa, p. 173). When the door `j` stays shut together with the named
door `a`, the likelihood of this is 1 if the prize is behind `j` and `r j` if it is behind `a`,
so the probability of `j` is `1 / (1 + r j)` and that of `a` is `r j / (1 + r j)`. Before the doors
are opened, switching wins with probability `1 - 1/n`. -/
theorem claim_12_3_many_doors {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {a : D}
    {r : Prior D} (hr : r.weight a = 0) :
    (∀ j, j ≠ a →
      (manyDoors a r).condProb (fun s ↦ s.2 = j) (fun s ↦ s.1 = j) = 1 ∧
      (manyDoors a r).condProb (fun s ↦ s.2 = j) (fun s ↦ s.1 = a) = r.weight j ∧
      (manyDoors a r).condProb (fun s ↦ s.1 = j) (fun s ↦ s.2 = j) = 1 / (1 + r.weight j) ∧
      (manyDoors a r).condProb (fun s ↦ s.1 = a) (fun s ↦ s.2 = j) =
        r.weight j / (1 + r.weight j)) ∧
      (manyDoors a r).prob (fun s ↦ s.1 = s.2) = 1 - 1 / Fintype.card D := by
  have hN : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hprize : ∀ k, (manyDoors a r).prob (fun s ↦ s.1 = k) = 1 / Fintype.card D := by
    intro k
    rw [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type,
      Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (by simp)]
    by_cases hk : k = a
    · simp [manyDoors, hk, ← Finset.sum_div, r.weight_sum]
    · simp [manyDoors, hk, ← Finset.sum_div]
  have hpoint : ∀ k j, (manyDoors a r).prob (fun s ↦ s.1 = k ∧ s.2 = j) =
      (manyDoors a r).weight (k, j) := by
    intro k j
    rw [Prior.prior_prob_eq_sum_ite, Finset.sum_eq_single (k, j)]
    · simp
    · rintro ⟨k', j'⟩ _ h
      exact ite_eq_right fun h1 ↦ h (Prod.ext h1.1 h1.2)
    · simp
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have h1 : (manyDoors a r).weight (j, j) = 1 / Fintype.card D := by simp [manyDoors, hj]
    have h2 : (manyDoors a r).weight (a, j) = r.weight j / Fintype.card D := by simp [manyDoors]
    have h3 : (manyDoors a r).prob (fun s ↦ s.2 = j) = (1 + r.weight j) / Fintype.card D := by
      rw [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]
      have h4 : ∀ k, ∑ j', (if j' = j then (manyDoors a r).weight (k, j') else 0) =
          (if k = a then r.weight j / Fintype.card D else 0) +
            if k = j then 1 / (Fintype.card D : ℝ) else 0 := by
        intro k
        rw [Finset.sum_ite_eq' Finset.univ j]
        by_cases hk : k = a
        · simp [manyDoors, hk, Ne.symm hj]
        · by_cases hk' : k = j
          · simp [manyDoors, hk', hj]
          · simp [manyDoors, hk, hk', Ne.symm hk']
      simp only [h4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have h5 : 0 < 1 + r.weight j := by linarith [r.weight_nonneg j]
    have hswap : ∀ k, (manyDoors a r).prob (fun s ↦ s.2 = j ∧ s.1 = k) =
        (manyDoors a r).weight (k, j) := fun k ↦ by
      rw [← hpoint]
      exact Prior.prior_prob_congr _ fun s ↦ and_comm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Prior.condProb]
    · rw [hswap, hprize, h1, div_self (one_div_ne_zero hN)]
    · rw [hswap, hprize, h2]
      field_simp
    · rw [hpoint, h1, h3]
      field_simp
    · rw [hpoint, h2, h3]
      field_simp
  · have h1 := (manyDoors a r).prior_prob_split (fun s ↦ s.1 = s.2) (fun s ↦ s.1 = a)
    have h2 := (manyDoors a r).prior_prob_not fun s ↦ s.1 = a
    have h3 : (manyDoors a r).prob (fun s ↦ s.1 = s.2 ∧ s.1 = a) = 0 := by
      rw [Prior.prior_prob_congr (B := fun s ↦ s.1 = a ∧ s.2 = a) _ fun s ↦
        ⟨fun h ↦ ⟨h.2, h.1 ▸ h.2⟩, fun h ↦ ⟨h.1.trans h.2.symm, h.1⟩⟩, hpoint]
      simp [manyDoors, hr]
    have h4 : (manyDoors a r).prob (fun s ↦ s.1 = s.2 ∧ ¬ s.1 = a) =
        (manyDoors a r).prob (fun s ↦ ¬ s.1 = a) := by
      rw [Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h5 : s.1 = a
      · simp [h5]
      · by_cases h6 : s.1 = s.2
        · simp [h6]
        · simp [manyDoors, h5, h6, Ne.symm h6]
    rw [h1, h3, h4, h2, hprize, zero_add]

/-- The rule of a moderator who chooses at random among the doors other than `a`. -/
noncomputable def randomDoor {D : Type*} [Fintype D] [DecidableEq D] (a : D)
    (hD : 1 < Fintype.card D) : Prior D where
  weight j := if j = a then 0 else 1 / (Fintype.card D - 1)
  weight_nonneg j := by
    have : (1 : ℝ) < Fintype.card D := by exact_mod_cast hD
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
  weight_sum := by
    have h : (1 : ℝ) < Fintype.card D := by exact_mod_cast hD
    have h1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun j : D ↦ ¬ j = a) = Finset.univ.erase a by ext j; simp,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Nat.cast_sub hD.le, Nat.cast_one]
    field_simp

/-- **One hundred doors** (Gilboa, p. 173). The contestant names door 17 and the doors 17 and 82 are
left shut by a moderator who chooses at random when he has a choice. The likelihood of this is 1
if the prize is behind 82 and 1/99 if it is behind 17, a ratio of 99. So the probability of 82 is
99/100. Doors are numbered from zero here, so door 17 is `16`. -/
theorem claim_12_3_hundred_doors :
    let P := manyDoors (16 : Fin 100) (randomDoor 16 (by simp))
    P.condProb (fun s ↦ s.2 = 81) (fun s ↦ s.1 = 81) = 1 ∧
      P.condProb (fun s ↦ s.2 = 81) (fun s ↦ s.1 = 16) = 1 / 99 ∧
      P.condProb (fun s ↦ s.1 = 81) (fun s ↦ s.2 = 81) = 99 / 100 ∧
      P.condProb (fun s ↦ s.1 = 16) (fun s ↦ s.2 = 81) = 1 / 100 := by
  have h := (claim_12_3_many_doors (a := (16 : Fin 100)) (r := randomDoor 16 (by simp))
    (by simp [randomDoor])).1 81 (by decide)
  have hw : (randomDoor (16 : Fin 100) (by simp)).weight 81 = 1 / 99 := by
    simp only [randomDoor, Fintype.card_fin]
    rw [ite_eq_right (by decide)]
    norm_num
  rw [hw] at h
  refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩ <;> norm_num

/-- The probability that the contestant wins in the game of footnote 92 (Gilboa, p. 172). The first
guess is right with probability 1/3. The moderator opens an empty door with probability `p` if the
guess is right and `q` if it is wrong. The contestant switches with probability `y` if a door is
opened, and with probability `z`, to one of the two other doors at random, if none is opened. -/
noncomputable def montyGame (p q y z : ℝ) : ℝ :=
  1 / 3 * (p * (1 - y) + (1 - p) * (1 - z)) + 2 / 3 * (q * y + (1 - q) * (z / 2))

/-- **The value of the game is 1/3** (Gilboa, footnote 92, p. 172). A contestant who never switches
wins with probability 1/3 whatever the moderator does, and a moderator who never opens a door
keeps every contestant at 1/3. So this pair of strategies is a saddle point. -/
theorem claim_12_3_game_value :
    (∀ p q, montyGame p q 0 0 = 1 / 3) ∧ ∀ y z, montyGame 0 0 y z = 1 / 3 := by
  constructor <;> intro _ _ <;> simp only [montyGame] <;> ring

/-- **What the moderator gains by not having to open a door** (Gilboa, footnote 92, p. 172). If he
must open a door, switching wins with probability 2/3. If he opens one only when the first guess is
right, a contestant who switches only after a door is opened never wins. -/
theorem claim_12_3_game_other_strategies (z : ℝ) :
    montyGame 1 1 1 z = 2 / 3 ∧ montyGame 1 0 1 0 = 0 := by
  constructor <;> simp only [montyGame] <;> ring

end Gilboa.StatesEvidence
