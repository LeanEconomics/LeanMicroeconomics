/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt

/-!
# Two examples of quantifier elimination

Chambers and Echenique, *Revealed Preference Theory*, §9.3, pp. 138-139. Systems of polynomial
inequalities with parameters `a` and unknowns `x`, and what it means that finitely many systems in
`a` alone describe the parameters for which the system has a solution (`EliminatesQuantifiers`, the
conclusion of Theorem 9.7). The general theorem of Tarski and Seidenberg is not proved here. The two
examples of the book are:

* `claim_9_3_quadratic`, `claim_9_3_quadratic_elimination`: a quadratic equation with nonzero
  leading coefficient has a real root iff its discriminant is nonnegative;
* `claim_9_3_selection`, `claim_9_3_afriat_elimination`: the Afriat inequalities have a solution iff
  the data satisfy one of the systems `J_l`, where `l` selects one inequality for every sequence of
  distinct observations.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations CE.RationalDemand Relation

/-! ### Systems of polynomial inequalities -/

/-- A polynomial with one of the relations `≥ 0`, `= 0`, `> 0`, `≠ 0`, numbered `0, 1, 2, 3`. -/
structure PolyCondition (σ : Type*) where
  /-- the polynomial -/
  poly : MvPolynomial σ ℝ
  /-- the number of the relation -/
  rel : Fin 4

/-- The condition holds at the point `v`. -/
def PolyCondition.Holds {σ : Type*} (c : PolyCondition σ) (v : σ → ℝ) : Prop :=
  ![0 ≤ MvPolynomial.eval v c.poly, MvPolynomial.eval v c.poly = 0,
    0 < MvPolynomial.eval v c.poly, MvPolynomial.eval v c.poly ≠ 0] c.rel

/-- The point `v` solves a (finite) system of polynomial inequalities, p. 138. -/
def SolvesSystem {σ : Type*} (S : List (PolyCondition σ)) (v : σ → ℝ) : Prop :=
  ∀ c ∈ S, c.Holds v

/-- The conclusion of Theorem 9.7 for given systems: for every parameter `a` the system `S` has a
solution `x` iff `a` solves one of the systems in the list `J`. -/
def EliminatesQuantifiers {A X : Type*} (S : List (PolyCondition (A ⊕ X)))
    (J : List (List (PolyCondition A))) : Prop :=
  ∀ a : A → ℝ, (∃ x : X → ℝ, SolvesSystem S (Sum.elim a x)) ↔ ∃ T ∈ J, SolvesSystem T a

/-! ### The quadratic equation -/

/-- **The first example** of p. 138: for `a ≠ 0` the equation `a x² + b x + c = 0` has a real
solution iff `b² - 4ac ≥ 0`. -/
theorem claim_9_3_quadratic {a b c : ℝ} (ha : a ≠ 0) :
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔ b ^ 2 - 4 * a * c ≥ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have : b ^ 2 - 4 * a * c = (2 * a * x + b) ^ 2 := by linear_combination (-4 * a) * hx
    exact this ▸ sq_nonneg _
  · intro h
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha
      ⟨√(b ^ 2 - 4 * a * c), (Real.mul_self_sqrt h).symm⟩
    exact ⟨x, by linear_combination hx⟩

/-- The condition `a ≠ 0` is needed in the first example: `0 x² + 0 x + 1 = 0`. -/
theorem claim_9_3_quadratic_needs_ne_zero :
    ∃ a b c : ℝ, b ^ 2 - 4 * a * c ≥ 0 ∧ ¬ ∃ x : ℝ, a * x ^ 2 + b * x + c = 0 :=
  ⟨0, 0, 1, by norm_num, by simp⟩

/-- The system `a x² + b x + c = 0`, `a ≠ 0` with parameters `(a, b, c)` and unknown `x`. -/
noncomputable def quadraticSystem : List (PolyCondition (Fin 3 ⊕ Fin 1)) :=
  [⟨.X (.inl 0) * .X (.inr 0) ^ 2 + .X (.inl 1) * .X (.inr 0) + .X (.inl 2), 1⟩,
    ⟨.X (.inl 0), 3⟩]

/-- The system `b² - 4ac ≥ 0`, `a ≠ 0`. -/
noncomputable def discriminantSystem : List (PolyCondition (Fin 3)) :=
  [⟨.X 1 ^ 2 - .C 4 * .X 0 * .X 2, 0⟩, ⟨.X 0, 3⟩]

/-- **Footnote 3**, p. 139: the first example in the form of Theorem 9.7, with `a ≠ 0` as a
condition of the original system and of the system without `x`. -/
theorem claim_9_3_quadratic_elimination :
    EliminatesQuantifiers quadraticSystem [discriminantSystem] := by
  intro a
  have h1 : ∀ x : Fin 1 → ℝ, SolvesSystem quadraticSystem (Sum.elim a x) ↔
      a 0 * x 0 ^ 2 + a 1 * x 0 + a 2 = 0 ∧ a 0 ≠ 0 := by
    intro x
    simp [SolvesSystem, quadraticSystem, PolyCondition.Holds]
  have h2 : SolvesSystem discriminantSystem a ↔ 0 ≤ a 1 ^ 2 - 4 * a 0 * a 2 ∧ a 0 ≠ 0 := by
    simp [SolvesSystem, discriminantSystem, PolyCondition.Holds]
  simp only [h1, List.mem_singleton, exists_eq_left, h2]
  constructor
  · rintro ⟨x, hx, ha⟩
    exact ⟨(claim_9_3_quadratic ha).1 ⟨x 0, hx⟩, ha⟩
  · rintro ⟨h, ha⟩
    obtain ⟨x, hx⟩ := (claim_9_3_quadratic ha).2 h
    exact ⟨fun _ => x, hx, ha⟩

/-! ### Sequences of distinct observations -/

/-- The set `Σ` of p. 139: sequences of distinct observations. A sequence of length `H + 1` is an
injective function on `Fin (H + 1)`, with `H + 1` at most the number of observations. -/
abbrev DistinctSeq (κ : Type*) [Fintype κ] : Type _ :=
  (H : Fin (Fintype.card κ)) × (Fin (H + 1) ↪ κ)

variable {κ : Type*} [Fintype κ]

/-- The inequality with number `i` for the sequence `s` in terms of the numbers
`a k l = p k · (x l - x k)`: for `i` before the last one it is `r_s^i`, that the next bundle is not
affordable, and for the last one it is `q_s`, that the first bundle is not strictly cheaper. -/
def SelectedIneq (a : κ → κ → ℝ) (s : DistinctSeq κ) (i : Fin (s.1 + 1)) : Prop :=
  if h : (i : ℕ) < s.1 then 0 < a (s.2 i) (s.2 ⟨i + 1, by lia⟩)
  else 0 ≤ a (s.2 (Fin.last s.1)) (s.2 0)

/-- A chain of comparisons can be shortened to one without repetitions. -/
theorem quantifier_exists_distinct {R : κ → κ → Prop} {x y : κ} (h : ReflTransGen R x y) :
    ∃ s : DistinctSeq κ, s.2 0 = x ∧ s.2 (Fin.last s.1) = y ∧
      ∀ (i : ℕ) (hi : i < s.1), R (s.2 ⟨i, by lia⟩) (s.2 ⟨i + 1, by lia⟩) := by
  classical
  have hex : ∃ n, ∃ t : ℕ → κ, t 0 = x ∧ t n = y ∧ ∀ i < n, R (t i) (t (i + 1)) :=
    reflTransGen_iff_seq.1 h
  obtain ⟨t, h0, hn, ht⟩ := Nat.find_spec hex
  set n := Nat.find hex with hndef
  have hinj : ∀ i j, i < j → j ≤ n → t i ≠ t j := by
    intro i j hij hj he
    refine Nat.find_min hex (m := n - (j - i)) (by lia)
      ⟨fun m => if m ≤ i then t m else t (m + (j - i)), by simp [h0], ?_, fun m hm => ?_⟩
    · by_cases hc : n - (j - i) ≤ i
      · have h1 : n - (j - i) = i := by lia
        have h2 : n = j := by lia
        simp only [h1, le_refl, ↓reduceIte]
        rw [he, ← h2, hn]
      · simp only [hc, ↓reduceIte]
        rw [← hn]
        congr 1
        lia
    · rcases lt_trichotomy m i with h1 | h1 | h1
      · simpa [h1.le, Nat.succ_le_of_lt h1] using ht m (by lia)
      · subst h1
        have := ht j (by lia)
        simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, he]
        convert this using 2
        lia
      · have := ht (m + (j - i)) (by lia)
        simp only [not_le.2 h1, ↓reduceIte, not_le.2 (h1.trans m.lt_succ_self)]
        convert this using 2
        lia
  let f : Fin (n + 1) ↪ κ := ⟨fun i => t i, fun i j hij => by
    rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
    · exact absurd hij (hinj i j h1 (by lia))
    · exact Fin.ext h1
    · exact absurd hij.symm (hinj j i h1 (by lia))⟩
  have hcard : n < Fintype.card κ := by
    have := Fintype.card_le_of_embedding f
    rw [Fintype.card_fin] at this
    lia
  exact ⟨⟨⟨n, hcard⟩, f⟩, h0, hn, fun i hi => ht i hi⟩

/-- **GARP by distinct observations**, p. 139, in matrix form: GARP holds iff in every sequence of
distinct observations one of the inequalities `r_s^i`, `q_s` is satisfied. -/
theorem claim_9_3_matrixGARP_distinct (a : κ → κ → ℝ) :
    MatrixGARP a ↔ ∀ s : DistinctSeq κ, ∃ i, SelectedIneq a s i := by
  constructor
  · intro h s
    by_contra hc
    simp only [not_exists] at hc
    have hr : ∀ (i : ℕ) (hi : i < s.1), a (s.2 ⟨i, by lia⟩) (s.2 ⟨i + 1, by lia⟩) ≤ 0 := by
      intro i hi
      have := hc ⟨i, by lia⟩
      simpa [SelectedIneq, hi] using this
    have hq : a (s.2 (Fin.last s.1)) (s.2 0) < 0 := by
      simpa [SelectedIneq] using hc (Fin.last s.1)
    refine h _ _ ?_ hq
    have key : ∀ (i : ℕ) (hi : i < s.1 + 1),
        ReflTransGen (fun k l => a k l ≤ 0) (s.2 0) (s.2 ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero => exact fun _ => ReflTransGen.refl
      | succ i ih => exact fun hi => (ih (by lia)).tail (hr i (by lia))
    exact key s.1 (by lia)
  · intro h x y hxy hP
    obtain ⟨s, h0, h1, hs⟩ := quantifier_exists_distinct hxy
    obtain ⟨i, hi⟩ := h s
    unfold SelectedIneq at hi
    split_ifs at hi with hlt
    · exact (hs i hlt).not_gt hi
    · rw [h0, h1] at hi
      exact hP.not_ge hi

variable {ι : Type*} [Fintype ι]

/-- The set `L` of p. 139: `l` selects one inequality for every sequence of distinct
observations. -/
abbrev Selection (κ : Type*) [Fintype κ] : Type _ := (s : DistinctSeq κ) → Fin (s.1 + 1)

/-- The inequality with number `i` for the sequence `s` in the data `(x, p)`, p. 139: `r_s^i` is
`p · x < p · x'` for the bundle `x` with number `i` and the next bundle `x'`, and `q_s` is
`p · x ≤ p · x'` for the last bundle `x` and the first bundle `x'`. -/
def DataIneq (x p : κ → ι → ℝ) (s : DistinctSeq κ) (i : Fin (s.1 + 1)) : Prop :=
  if h : (i : ℕ) < s.1 then p (s.2 i) ⬝ᵥ x (s.2 i) < p (s.2 i) ⬝ᵥ x (s.2 ⟨i + 1, by lia⟩)
  else p (s.2 (Fin.last s.1)) ⬝ᵥ x (s.2 (Fin.last s.1)) ≤ p (s.2 (Fin.last s.1)) ⬝ᵥ x (s.2 0)

/-- The data satisfy the system `J_l`, p. 139. -/
def SatisfiesSelection (x p : κ → ι → ℝ) (l : Selection κ) : Prop :=
  ∀ s, DataIneq x p s (l s)

theorem dataIneq_iff (x p : κ → ι → ℝ) (s : DistinctSeq κ) (i : Fin (s.1 + 1)) :
    DataIneq x p s i ↔ SelectedIneq (fun k l => p k ⬝ᵥ (x l - x k)) s i := by
  unfold DataIneq SelectedIneq
  split_ifs <;> simp [dotProduct_sub]

theorem matrixGARP_iff_selection (x p : κ → ι → ℝ) :
    MatrixGARP (fun k l => p k ⬝ᵥ (x l - x k)) ↔ ∃ l : Selection κ, SatisfiesSelection x p l := by
  rw [claim_9_3_matrixGARP_distinct]
  simp only [← dataIneq_iff]
  exact Classical.skolem

/-- **GARP as printed on p. 139**: for every sequence of distinct observations, if every bundle but
the last is weakly revealed preferred to the next one, the last costs at most as much as the first
at the last prices. This is GARP of p. 37. -/
theorem claim_9_3_garp_distinct {X : Set (ι → ℝ)} (D : Dataset κ X) :
    D.GARP ↔ ∀ s : DistinctSeq κ, (∀ (i : ℕ) (hi : i < s.1),
      D.p (s.2 ⟨i, by lia⟩) ⬝ᵥ D.x (s.2 ⟨i, by lia⟩) ≥
        D.p (s.2 ⟨i, by lia⟩) ⬝ᵥ D.x (s.2 ⟨i + 1, by lia⟩)) →
      D.p (s.2 (Fin.last s.1)) ⬝ᵥ D.x (s.2 (Fin.last s.1)) ≤
        D.p (s.2 (Fin.last s.1)) ⬝ᵥ D.x (s.2 0) := by
  have h0 : D.GARP ↔ ∀ s : DistinctSeq κ, ∃ i, DataIneq D.x D.p s i := by
    rw [Dataset.garp_iff_matrixGARP]
    simp only [dataIneq_iff]
    exact claim_9_3_matrixGARP_distinct _
  rw [h0]
  refine forall_congr' fun s => ⟨fun ⟨i, hi⟩ h => ?_, fun h => ?_⟩
  · unfold DataIneq at hi
    split_ifs at hi with hlt
    · exact absurd hi (h i hlt).not_gt
    · exact hi
  · by_contra hc
    simp only [not_exists] at hc
    refine hc (Fin.last s.1) ?_
    simp only [DataIneq, Fin.val_last, lt_irrefl, ↓reduceDIte]
    refine h fun i hi => ?_
    simpa [DataIneq, hi] using hc ⟨i, by lia⟩

/-- **The second example** of p. 139: a consumption dataset satisfies GARP iff it satisfies one of
the systems `J_l`. -/
theorem claim_9_3_selection {X : Set (ι → ℝ)} (D : Dataset κ X) :
    D.GARP ↔ ∃ l : Selection κ, SatisfiesSelection D.x D.p l := by
  rw [Dataset.garp_iff_matrixGARP]
  exact matrixGARP_iff_selection D.x D.p

/-- Solvability of the Afriat inequalities for arbitrary vectors `x k`, `p k`: the inequalities are
needed for `k ≠ l` only, and the signs of `x` and `p` play no role. -/
theorem afriat_solvable_iff_selection (x p : κ → ι → ℝ) :
    (∃ U lam : κ → ℝ, (∀ k l, k ≠ l → U k ≤ U l + lam l * (p l ⬝ᵥ (x k - x l))) ∧
      ∀ k, 0 < lam k) ↔ ∃ l : Selection κ, SatisfiesSelection x p l := by
  rw [← matrixGARP_iff_selection]
  constructor
  · rintro ⟨U, lam, h, hlam⟩
    refine matrixGARP_of_reduced (U := U) (lam := lam) hlam fun k l _ => ?_
    by_cases hkl : l = k
    · simp [hkl]
    · exact h l k hkl
  · intro h
    obtain ⟨U, lam, h⟩ := (matrixGARP_iff_afriatNumbers _).1 h
    exact ⟨U, lam, fun k l _ => h.ineq l k, h.mult_pos⟩

/-- **Afriat's Theorem as quantifier elimination**, p. 139: the system of Afriat inequalities has a
solution iff the data satisfy the system `J_l` for some `l`. -/
theorem claim_9_3_afriat_selection {X : Set (ι → ℝ)} (D : Dataset κ X) :
    (∃ U lam : κ → ℝ, (∀ k l, k ≠ l → U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) ∧
      ∀ k, 0 < lam k) ↔ ∃ l : Selection κ, SatisfiesSelection D.x D.p l :=
  afriat_solvable_iff_selection D.x D.p

/-- With a single observation there is one sequence, of length one, one selection, and its
inequality `p · x ≤ p · x` always holds. -/
theorem claim_9_3_single_observation (x p : Fin 1 → ι → ℝ) (l : Selection (Fin 1)) :
    SatisfiesSelection x p l := by
  rintro ⟨H, s⟩
  have hH : (H : ℕ) = 0 := by
    have := H.2
    simp only [Fintype.card_fin] at this
    lia
  simp only [DataIneq, hH, not_lt_zero, ↓reduceDIte]
  rw [Subsingleton.elim (s (Fin.last H)) (s 0)]

/-! ### The second example in the form of Theorem 9.7 -/

/-- The polynomial `p k · x l` in the data, whose coordinates are the entries of `x` (left) and of
`p` (right). -/
noncomputable def costPoly (k l : κ) : MvPolynomial ((κ × ι) ⊕ (κ × ι)) ℝ :=
  ∑ j, .X (.inr (k, j)) * .X (.inl (l, j))

omit [Fintype κ] in
theorem eval_costPoly (x p : κ × ι → ℝ) (k l : κ) :
    MvPolynomial.eval (Sum.elim x p) (costPoly k l) =
      (fun j => p (k, j)) ⬝ᵥ fun j => x (l, j) := by
  simp [costPoly, dotProduct]

open Classical in
/-- The system of Afriat inequalities as a system of polynomial inequalities: the parameters are the
data, the unknowns are `U` (left) and `lam` (right). -/
noncomputable def afriatSystem (κ ι : Type*) [Fintype κ] [Fintype ι] :
    List (PolyCondition (((κ × ι) ⊕ (κ × ι)) ⊕ (κ ⊕ κ))) :=
  ((Finset.univ : Finset (κ × κ)).toList.filter fun q => q.1 ≠ q.2).map (fun q =>
    ⟨.X (.inr (.inl q.2)) + .X (.inr (.inr q.2)) *
      (MvPolynomial.rename Sum.inl (costPoly q.2 q.1) -
        MvPolynomial.rename Sum.inl (costPoly q.2 q.2)) - .X (.inr (.inl q.1)), 0⟩) ++
  (Finset.univ : Finset κ).toList.map fun k => ⟨.X (.inr (.inr k)), 2⟩

/-- The polynomial condition selected by the number `i` for the sequence `s`. -/
noncomputable def selectedCondition (ι : Type*) [Fintype ι] (s : DistinctSeq κ)
    (i : Fin (s.1 + 1)) : PolyCondition ((κ × ι) ⊕ (κ × ι)) :=
  if h : (i : ℕ) < s.1 then
    ⟨costPoly (s.2 i) (s.2 ⟨i + 1, by lia⟩) - costPoly (s.2 i) (s.2 i), 2⟩
  else ⟨costPoly (s.2 (Fin.last s.1)) (s.2 0) -
    costPoly (s.2 (Fin.last s.1)) (s.2 (Fin.last s.1)), 0⟩

open Classical in
/-- The list of the systems `J_l`, `l ∈ L`, p. 139. -/
noncomputable def selectionSystems (κ ι : Type*) [Fintype κ] [Fintype ι] :
    List (List (PolyCondition ((κ × ι) ⊕ (κ × ι)))) :=
  (Finset.univ : Finset (Selection κ)).toList.map fun l =>
    (Finset.univ : Finset (DistinctSeq κ)).toList.map fun s => selectedCondition ι s (l s)

theorem selectedCondition_holds (x p : κ × ι → ℝ) (s : DistinctSeq κ) (i : Fin (s.1 + 1)) :
    (selectedCondition ι s i).Holds (Sum.elim x p) ↔
      DataIneq (fun k j => x (k, j)) (fun k j => p (k, j)) s i := by
  unfold selectedCondition DataIneq
  split_ifs <;> simp [PolyCondition.Holds, eval_costPoly]

/-- **Afriat's Theorem is an instance of the conclusion of Theorem 9.7**, p. 139: the finitely many
systems `J_l` eliminate the unknowns `U`, `lam` from the system of Afriat inequalities. -/
theorem claim_9_3_afriat_elimination (κ ι : Type*) [Fintype κ] [Fintype ι] :
    EliminatesQuantifiers (afriatSystem κ ι) (selectionSystems κ ι) := by
  classical
  intro a
  obtain ⟨x, p, rfl⟩ : ∃ x p : κ × ι → ℝ, a = Sum.elim x p :=
    ⟨_, _, (Sum.elim_comp_inl_inr a).symm⟩
  have h1 : (∃ T ∈ selectionSystems κ ι, SolvesSystem T (Sum.elim x p)) ↔
      ∃ l : Selection κ, SatisfiesSelection (fun k j => x (k, j)) (fun k j => p (k, j)) l := by
    simp only [selectionSystems, List.mem_map, exists_exists_eq_and, SolvesSystem,
      Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      selectedCondition_holds, SatisfiesSelection]
  have h2 : ∀ v : κ ⊕ κ → ℝ, SolvesSystem (afriatSystem κ ι) (Sum.elim (Sum.elim x p) v) ↔
      (∀ k l, k ≠ l → v (.inl k) ≤ v (.inl l) + v (.inr l) *
        ((fun j => p (l, j)) ⬝ᵥ ((fun j => x (k, j)) - fun j => x (l, j)))) ∧
        ∀ k, 0 < v (.inr k) := by
    intro v
    simp only [SolvesSystem, afriatSystem, List.forall_mem_append, List.forall_mem_map,
      List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, forall_const,
      decide_eq_true_eq, Prod.forall]
    refine and_congr (forall_congr' fun k => forall_congr' fun l => imp_congr_right fun _ => ?_)
      (forall_congr' fun k => ?_)
    · simp [PolyCondition.Holds, MvPolynomial.eval_rename, eval_costPoly, dotProduct_sub]
    · simp [PolyCondition.Holds]
  rw [h1, ← afriat_solvable_iff_selection]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun k => v (.inl k), fun k => v (.inr k), (h2 v).1 hv⟩
  · rintro ⟨U, lam, h⟩
    exact ⟨Sum.elim U lam, (h2 _).2 h⟩

end CE.GeneralEquilibrium
