/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.RealWeights
import Mathlib.Data.Finset.Sort

/-!
# Diversity of rankings and diversified matrices

Gilboa, pp. 242-243. The Diversity axiom A4 distinguishes sets with at least four alternatives from
smaller ones. It is equivalent to one condition: every list of at most four distinct alternatives
is ranked strictly in its order by some database. For rankings that are represented by a matrix as
in (27), A4 holds exactly when the matrix is diversified. The step from the matrix to the databases
needs a theorem of the alternative over a possibly infinite set of observations.
-/

namespace Gilboa.CaseBased

variable {A X : Type*} {r : RankingFamily A X}

/-- Every list of at most four distinct alternatives is ranked strictly in its order by some
database. -/
def ListDiversity (r : RankingFamily A X) : Prop :=
  ∀ l : List A, l.Nodup → l.length ≤ 4 → ∃ I, l.Pairwise (StrictAt r I)

/-- Strict rankings are transitive. -/
theorem strictAt_trans (h1 : OrderAxiom r) {I : Database X} {a b c : A}
    (hab : StrictAt r I a b) (hbc : StrictAt r I b c) : StrictAt r I a c :=
  ⟨(h1 I).2 _ _ _ hab.1 hbc.1, fun h => hab.2 ((h1 I).2 _ _ _ hbc.1 h)⟩

/-- With at least four alternatives, a list with fewer than four entries misses one. -/
theorem diversity_exists_notMem (h : ¬ ENat.card A < 4) (l : List A) (hl : l.length < 4) :
    ∃ a, a ∉ l := by
  classical
  by_contra hc
  push Not at hc
  refine h ?_
  have : Fintype A := ⟨l.toFinset, fun a => List.mem_toFinset.mpr (hc a)⟩
  have h1 : Fintype.card A ≤ l.length := by
    rw [← Finset.card_univ, show (Finset.univ : Finset A) = l.toFinset by ext a; simp [hc a]]
    exact l.toFinset_card_le
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast h1.trans_lt hl

/-- With at least four alternatives, a list of at most four distinct ones extends to one of
four. -/
theorem diversity_extend (h : ¬ ENat.card A < 4) (k : ℕ) :
    ∀ l : List A, l.Nodup → l.length + k = 4 → ∃ m, (l ++ m).Nodup ∧ (l ++ m).length = 4 := by
  induction k with
  | zero => exact fun l hl h4 => ⟨[], by simpa using hl, by simpa using h4⟩
  | succ k ih =>
    intro l hl h4
    obtain ⟨a, ha⟩ := diversity_exists_notMem h l (by omega)
    obtain ⟨m, hm1, hm2⟩ := ih (l ++ [a]) (by
      rw [List.nodup_append]
      exact ⟨hl, by simp, by
        rintro x hx y hy rfl
        exact ha (List.mem_singleton.mp hy ▸ hx)⟩)
      (by simp; omega)
    exact ⟨a :: m, by simpa using hm1, by simpa using hm2⟩

/-- **A4** gives a database for every list of at most four distinct alternatives. -/
theorem listDiversity_of_diversity (h1 : OrderAxiom r) (h4 : DiversityAxiom r) :
    ListDiversity r := by
  classical
  intro l hl hlen
  by_cases hA : ENat.card A < 4
  · have hfin : Finite A := by
      rw [← ENat.card_lt_top]
      exact hA.trans (ENat.natCast_lt_top 4)
    obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin A
    let s : A → A → Prop := fun a b =>
      l.idxOf a < l.idxOf b ∨ (l.idxOf a = l.idxOf b ∧ f a < f b)
    have hs : IsStrictTotalOrder A s :=
      { irrefl := fun a h => by
          rcases h with h | h
          · exact lt_irrefl _ h
          · exact lt_irrefl _ h.2
        trans := fun a b c h h' => by
          rcases h with h | h <;> rcases h' with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inl (h'.1 ▸ h)
          · exact Or.inl (h.1 ▸ h')
          · exact Or.inr ⟨h.1.trans h'.1, h.2.trans h'.2⟩
        trichotomous := fun a b h h' => by
          simp only [s, not_or, not_and, not_lt] at h h'
          have h2 : l.idxOf a = l.idxOf b := le_antisymm h'.1 h.1
          exact f.injective (le_antisymm (h'.2 h2.symm) (h.2 h2)) }
    obtain ⟨I, hI⟩ := h4.2 hA s hs
    refine ⟨I, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hI]
    left
    rwa [hl.idxOf_getElem, hl.idxOf_getElem]
  · obtain ⟨m, hm1, hm2⟩ := diversity_extend hA (4 - l.length) l hl (by omega)
    obtain ⟨a, b, c, d, he⟩ := List.length_eq_four.mp hm2
    rw [he] at hm1
    obtain ⟨I, hab, hbc, hcd⟩ := h4.1 a b c d hm1
    have h5 : (l ++ m).Pairwise (StrictAt r I) := by
      have hac := strictAt_trans h1 hab hbc
      have hbd := strictAt_trans h1 hbc hcd
      have had := strictAt_trans h1 hab hbd
      rw [he]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩
    exact ⟨I, (List.pairwise_append.mp h5).1⟩

/-- The list form gives back **A4**. -/
theorem diversity_of_listDiversity (h : ListDiversity r) : DiversityAxiom r := by
  classical
  refine ⟨fun a b c d hl => ?_, fun hA s hs => ?_⟩
  · obtain ⟨I, hI⟩ := h _ hl le_rfl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hI
    exact ⟨I, hI.1.1, hI.2.1.1, hI.2.2.1⟩
  · have hfin : Finite A := by
      rw [← ENat.card_lt_top]
      exact hA.trans (ENat.natCast_lt_top 4)
    have := Fintype.ofFinite A
    let := linearOrderOfSTO s
    let l := (Finset.univ : Finset A).sort (· ≤ ·)
    have hlt : l.Pairwise s := (Finset.univ : Finset A).sortedLT_sort.pairwise
    have hmem : ∀ a, a ∈ l := fun a => by simp [l]
    have hlen : l.length ≤ 4 := by
      rw [Finset.length_sort, Finset.card_univ]
      rw [ENat.card_eq_coe_fintype_card] at hA
      exact le_of_lt (by exact_mod_cast hA)
    obtain ⟨I, hI⟩ := h l (Finset.sort_nodup _ _) hlen
    have key : ∀ a b, s a b → StrictAt r I a b := by
      intro a b hab
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem a)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem b)
      rcases lt_trichotomy i j with hij | hij | hij
      · exact List.pairwise_iff_getElem.mp hI i j hi hj hij
      · subst hij
        exact absurd hab (hs.irrefl _)
      · exact absurd (hs.trans _ _ _ hab (List.pairwise_iff_getElem.mp hlt j i hj hi hij))
          (hs.irrefl _)
    refine ⟨I, fun a b => ⟨fun hab => ?_, key a b⟩⟩
    by_contra hn
    by_cases hba : s b a
    · exact hab.2 (key b a hba).1
    · have hEq := hs.trichotomous a b hn hba
      subst hEq
      exact hab.2 hab.1

/-- Given a base alternative and at most three others, some database places any chosen ones of them
above the base and the rest below it. -/
theorem diversity_sign_pattern (h : ListDiversity r) (S : Finset A) (hS : S.card ≤ 3) {e : A}
    (he : e ∉ S) (p : A → Prop) :
    ∃ I, (∀ x ∈ S, p x → StrictAt r I x e) ∧ ∀ x ∈ S, ¬ p x → StrictAt r I e x := by
  classical
  let l := (S.filter p).toList ++ e :: (S.filter fun x => ¬ p x).toList
  have hl : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_cons.mpr ⟨by simp [he], Finset.nodup_toList _⟩, ?_⟩
    rintro x hx y hy rfl
    simp only [Finset.mem_toList, Finset.mem_filter, List.mem_cons] at hx hy
    rcases hy with rfl | hy
    · exact he hx.1
    · exact hy.2 hx.2
  have hlen : l.length ≤ 4 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) p
    simp only [l, List.length_append, List.length_cons, Finset.length_toList]
    omega
  obtain ⟨I, hI⟩ := h l hl hlen
  rw [List.pairwise_append] at hI
  refine ⟨I, fun x hx hp => ?_, fun x hx hp => ?_⟩
  · exact hI.2.2 x (by simp [hx, hp]) e (by simp)
  · exact (List.pairwise_cons.mp hI.2.1).1 x (by simp [hx, hp])

/-- A matrix that represents diverse rankings is diversified. -/
theorem diversified_of_listDiversity {v : A → X → ℝ} (hv : RepresentsRankings v r)
    (h : ListDiversity r) : Diversified v := by
  classical
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, hle⟩
  let S : Finset A := {b, c, d}
  let W : A → ℝ := fun x =>
    (if x = b then l else 0) + (if x = c then m else 0) + (if x = d then t else 0)
  have hW : ∀ y : A → ℝ, ∑ x ∈ S, W x * y x = l * y b + m * y c + t * y d := by
    intro y
    simp [W, S, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq']
  obtain ⟨I, hI1, hI2⟩ := diversity_sign_pattern h S Finset.card_le_three (e := a)
    (by simp [S, hb.symm, hc.symm, hd.symm]) fun x => W x ≤ 0
  have h1 := total_mono hle I
  have h2 : total (fun x => l * v b x + m * v c x + t * v d x) I =
      l * total (v b) I + m * total (v c) I + t * total (v d) I := by
    rw [total_add_fun (fun x => l * v b x + m * v c x), total_add_fun, total_const_mul,
      total_const_mul, total_const_mul]
  rw [h2] at h1
  have h3 := hW fun x => total (v x) I - total (v a) I
  have h4 : ∑ x ∈ S, W x * (total (v x) I - total (v a) I) < ∑ x ∈ S, (0 : ℝ) := by
    have hterm : ∀ x ∈ S, 0 < W x → total (v x) I < total (v a) I := fun x hx hx' =>
      (strictAt_iff hv I a x).mp (hI2 x hx (not_le.mpr hx'))
    refine Finset.sum_lt_sum (fun x hx => ?_) ?_
    · by_cases hx' : W x ≤ 0
      · have := (strictAt_iff hv I x a).mp (hI1 x hx hx')
        exact mul_nonpos_of_nonpos_of_nonneg hx' (by linarith)
      · have := hterm x hx (not_le.mp hx')
        exact mul_nonpos_of_nonneg_of_nonpos (not_le.mp hx').le (by linarith)
    · by_contra hcon
      push Not at hcon
      have h5 : ∑ x ∈ S, W x * 1 ≤ 0 := Finset.sum_nonpos fun x hx => by
        by_contra hx'
        rw [mul_one, not_le] at hx'
        have h6 := hterm x hx hx'
        have h7 := hcon x hx
        nlinarith
      rw [hW fun _ => 1] at h5
      linarith
  rw [h3, Finset.sum_const_zero] at h4
  have h5 : l * total (v a) I + m * total (v a) I + t * total (v a) I = total (v a) I := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  linarith

/-- No row of a diversified matrix is dominated by another row. -/
theorem diversified_two {v : A → X → ℝ} (h : Diversified v) {a b : A} (hb : b ≠ a) :
    ¬ ∀ x, v a x ≤ v b x := fun hle =>
  h ⟨a, b, b, b, 1, 0, 0, hb, hb, hb, by norm_num, fun x => by simpa using hle x⟩

/-- The rankings of a diversified matrix are diverse. -/
theorem listDiversity_of_diversified {v : A → X → ℝ} (hv : RepresentsRankings v r)
    (h : Diversified v) : ListDiversity r := by
  intro l hl hlen
  match l, hl, hlen with
  | [], _, _ => exact ⟨0, by simp⟩
  | [a], _, _ => exact ⟨0, by simp⟩
  | [a, b], hl, _ =>
    have hab : b ≠ a := fun h => (List.nodup_cons.mp hl).1 (by simp [h])
    by_contra hc
    obtain ⟨k, _, ⟨i, hi⟩, hk⟩ := database_alternative (fun _ : Fin 1 => fun x => v a x - v b x)
      (by
        rintro ⟨I, hI⟩
        refine hc ⟨I, ?_⟩
        have h1 := hI 0
        rw [total_sub_fun] at h1
        simpa using (strictAt_iff hv I a b).mpr (by linarith))
    refine diversified_two h hab fun x => ?_
    have h1 := hk x
    rw [Fin.sum_univ_one] at h1
    rw [Subsingleton.elim i 0] at hi
    by_contra h2
    push Not at h2
    linarith [mul_pos hi (sub_pos.mpr h2)]
  | [a, b, c], hl, _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hl
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hl
    by_contra hc
    obtain ⟨k, hk0, ⟨i, hi⟩, hk⟩ := database_alternative
      (![fun x => v a x - v b x, fun x => v b x - v c x] : Fin 2 → X → ℝ) (by
        rintro ⟨I, hI⟩
        have h1 := hI 0
        have h2 := hI 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, total_sub_fun] at h1 h2
        refine hc ⟨I, ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_true, strictAt_iff hv]
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
    rcases (hk0 0).lt_or_eq with h0 | h0
    · refine h ⟨a, b, c, c, 1 - k 1 / k 0, k 1 / k 0, 0, Ne.symm hab, Ne.symm hac,
        Ne.symm hac, by ring,
        fun x => ?_⟩
      have h1 := hk x
      have h2 : v a x - ((1 - k 1 / k 0) * v b x + k 1 / k 0 * v c x + 0 * v c x) =
          (k 0 * (v a x - v b x) + k 1 * (v b x - v c x)) / k 0 := by field_simp; ring
      have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0.le
      linarith
    · have hk1 : 0 < k 1 := by
        fin_cases i
        · exact absurd hi (by simp [← h0])
        · exact hi
      refine diversified_two h (Ne.symm hbc) fun x => ?_
      have h1 := hk x
      rw [← h0] at h1
      by_contra h2
      push Not at h2
      linarith [mul_pos hk1 (sub_pos.mpr h2)]
  | [a, b, c, d], hl, _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hl
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hl
    by_contra hc
    obtain ⟨k, hk0, ⟨i, hi⟩, hk⟩ := database_alternative
      (![fun x => v a x - v b x, fun x => v b x - v c x, fun x => v c x - v d x] :
        Fin 3 → X → ℝ) (by
        rintro ⟨I, hI⟩
        have h1 := hI 0
        have h2 := hI 1
        have h3 := hI 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          total_sub_fun] at h1 h2 h3
        refine hc ⟨I, ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
          and_true, strictAt_iff hv]
        exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hk
    rcases (hk0 0).lt_or_eq with h0 | h0
    · refine h ⟨a, b, c, d, 1 - k 1 / k 0, k 1 / k 0 - k 2 / k 0, k 2 / k 0, Ne.symm hab,
        Ne.symm hac, Ne.symm had, by ring, fun x => ?_⟩
      have h1 := hk x
      have h2 : v a x - ((1 - k 1 / k 0) * v b x + (k 1 / k 0 - k 2 / k 0) * v c x +
          k 2 / k 0 * v d x) = (k 0 * (v a x - v b x) + k 1 * (v b x - v c x) +
            k 2 * (v c x - v d x)) / k 0 := by field_simp; ring
      have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0.le
      linarith
    · rcases (hk0 1).lt_or_eq with h0' | h0'
      · refine h ⟨b, c, d, d, 1 - k 2 / k 1, k 2 / k 1, 0, Ne.symm hbc, Ne.symm hbd, Ne.symm hbd,
          by ring, fun x => ?_⟩
        have h1 := hk x
        rw [← h0] at h1
        have h2 : v b x - ((1 - k 2 / k 1) * v c x + k 2 / k 1 * v d x + 0 * v d x) =
            (0 * (v a x - v b x) + k 1 * (v b x - v c x) + k 2 * (v c x - v d x)) / k 1 := by
          field_simp; ring
        have h3 := div_nonpos_of_nonpos_of_nonneg h1 h0'.le
        linarith
      · have hk1 : 0 < k 2 := by
          fin_cases i
          · exact absurd hi (by simp [← h0])
          · exact absurd hi (by simp [← h0'])
          · exact hi
        refine diversified_two h (Ne.symm hcd) fun x => ?_
        have h1 := hk x
        rw [← h0, ← h0'] at h1
        by_contra h2
        push Not at h2
        linarith [mul_pos hk1 (sub_pos.mpr h2)]
  | _ :: _ :: _ :: _ :: _ :: _, _, hlen =>
    simp only [List.length_cons] at hlen
    omega

/-- **Diversity and diversified matrices** (Gilboa, pp. 242-243): for rankings that are represented
by a matrix as in (27), A4 holds if and only if the matrix is diversified. -/
theorem claim_19_1_diversity_iff {v : A → X → ℝ} (hv : RepresentsRankings v r) :
    DiversityAxiom r ↔ Diversified v :=
  ⟨fun h => diversified_of_listDiversity hv (listDiversity_of_diversity (claim_19_1_order hv) h),
    fun h => diversity_of_listDiversity (listDiversity_of_diversified hv h)⟩

end Gilboa.CaseBased
