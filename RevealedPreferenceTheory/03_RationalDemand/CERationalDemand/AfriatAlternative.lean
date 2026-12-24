/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatInequalities
import CEFoundations.LinearAlternative
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Afriat inequalities by the Theorem of the Alternative

Chambers and Echenique, *Revealed Preference Theory*, §3.1.1, pp. 42-44 (and p. 47 for general
budget sets): the proof that GARP gives a solution of the Afriat inequalities by linear duality.

* `afriatRow`, `multRow`: the rows of the matrix `B` of pp. 42-43; `afriat_rows_iff`.
* `AfriatMultipliers a η ζ`: the weights `η`, `ζ` with (3.1) and (3.2), written out column by column
  (`multipliers_iff_rows`).
* `afriat_alternative`: the inequalities have no solution iff such weights exist.
* `AfriatMultipliers.start`, `AfriatMultipliers.step` (display (3.3)), `AfriatMultipliers.cancel`
  (the weights `η'` of p. 44), and `AfriatMultipliers.not_matrixGARP`: the weights yield a cycle.

**Correction.** The text takes weights with the *minimum* number of zero entries. The argument needs
the *maximum* number: `claim_3_1_1_maximum_zeros` proves the step with the maximum, and
`claim_3_1_1_minimum_zeros_printed_false` gives data on which weights with the minimum number of
zeros do carry a cycle without strict comparison.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

variable {κ F : Type*} [Field F] [LinearOrder F]

/-- The row `(i, j)` of `B` (p. 42): `1_i - 1_j` in the first `K` columns and `a i j` in column `i'`
among the last `K`. -/
def afriatRow [DecidableEq κ] (a : κ → κ → F) (i j : κ) : κ ⊕ κ → F :=
  Sum.elim (fun k => (if k = i then 1 else 0) - if k = j then 1 else 0)
    fun k => if k = i then a i j else 0

/-- The row `i` among the last `K` rows of `B` (p. 43): `1` in column `i'`. -/
def multRow [DecidableEq κ] (F : Type*) [Field F] (i : κ) : κ ⊕ κ → F :=
  Sum.elim (fun _ => 0) fun k => if k = i then 1 else 0

/-- The weights of (3.1) and (3.2), p. 43. The pairs `(i, i)` do not belong to the index set `A`, so
their weight is zero. `col` is (3.1) in the columns `i` and `col'` is (3.1) in the columns `i'`. -/
structure AfriatMultipliers [Fintype κ] (a η : κ → κ → F) (ζ : κ → F) : Prop where
  nonneg : ∀ i j, 0 ≤ η i j
  diag : ∀ i, η i i = 0
  nonneg' : ∀ i, 0 ≤ ζ i
  pos : ∃ h, 0 < ζ h
  col : ∀ i, ∑ j, η i j = ∑ j, η j i
  col' : ∀ i, ζ i + ∑ j, η i j * a i j = 0

variable [Fintype κ] {a η : κ → κ → F} {ζ : κ → F}

omit [LinearOrder F] in
/-- The vector `(U, lam)` satisfies the inequalities in (III) iff `B_{(i,j)} · (U, lam) ≥ 0` and
`B_i · (U, lam) > 0`, p. 43: the values of the rows. -/
theorem afriat_rows_iff [DecidableEq κ] (a : κ → κ → F) (U lam : κ → F) (i j : κ) :
    afriatRow a i j ⬝ᵥ Sum.elim U lam = U i + lam i * a i j - U j ∧
      multRow F i ⬝ᵥ Sum.elim U lam = lam i := by
  constructor
  · simp only [afriatRow, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  · simp [multRow, dotProduct]

omit [LinearOrder F] in
/-- Equation (3.1), `∑ η_{(i,j)} B_{(i,j)} + ∑ ζ_h B_h = 0`, column by column. -/
theorem multipliers_iff_rows [DecidableEq κ] (a η : κ → κ → F) (ζ : κ → F) :
    (∀ c, ∑ h, ζ h * multRow F h c + ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 c = 0) ↔
      (∀ i, ∑ j, η i j = ∑ j, η j i) ∧ ∀ i, ζ i + ∑ j, η i j * a i j = 0 := by
  rw [Sum.forall]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · have : ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 (Sum.inl i) =
        ∑ j, η i j - ∑ j, η j i := by
      simp only [Fintype.sum_prod_type, afriatRow, Sum.elim_inl, mul_sub, mul_ite, mul_one,
        mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.sum_comm]
      simp
    rw [this]
    simp [multRow, sub_eq_zero]
  · have : ∑ p : κ × κ, η p.1 p.2 * afriatRow a p.1 p.2 (Sum.inr i) = ∑ j, η i j * a i j := by
      simp only [Fintype.sum_prod_type, afriatRow, Sum.elim_inr, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    rw [this]
    simp [multRow]

variable [IsStrictOrderedRing F]

/-! ### From weights to a cycle -/

/-- A positive weight `ζ i` leads to a strict comparison, p. 43. -/
theorem AfriatMultipliers.start (h : AfriatMultipliers a η ζ) {i : κ} (hi : 0 < ζ i) :
    ∃ j, 0 < η i j ∧ a i j < 0 := by
  by_contra hn
  have : 0 ≤ ∑ j, η i j * a i j := Finset.sum_nonneg fun j _ => by
    rcases (h.nonneg i j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (not_lt.1 fun hc => hn ⟨j, h0, hc⟩)
  linarith [h.col' i]

/-- **Display (3.3)** (Chambers-Echenique, p. 43): a positive weight on `(i, j)` is followed by a
positive weight on some `(j, k)` with `j` revealed preferred to `k`. -/
theorem AfriatMultipliers.step (h : AfriatMultipliers a η ζ) {i j : κ} (hij : 0 < η i j) :
    ∃ k, 0 < η j k ∧ a j k ≤ 0 := by
  by_contra hn
  have h1 : 0 < ∑ k, η j k := by
    rw [h.col j]
    exact Finset.sum_pos' (fun k _ => h.nonneg k j) ⟨i, Finset.mem_univ i, hij⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : F))
    (g := fun k => η j k) (by simpa using h1)
  have h2 : 0 < ∑ k, η j k * a j k := by
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ k,
      mul_pos hk (not_le.1 fun hc => hn ⟨k, hk, hc⟩)⟩
    rcases (h.nonneg j l).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (not_le.1 fun hc => hn ⟨l, h0, hc⟩).le
  linarith [h.col' j, h.nonneg' j]

/-- The number of entries of `(η, ζ)` that equal zero, among the pairs `i ≠ j` and the last `K`. -/
noncomputable def zeroCount (η : κ → κ → F) (ζ : κ → F) : ℕ :=
  letI := Classical.decEq κ
  (Finset.univ.filter fun p : κ × κ => p.1 ≠ p.2 ∧ η p.1 p.2 = 0).card +
    (Finset.univ.filter fun h => ζ h = 0).card

/-- **The weights `η'` of p. 44.** A cycle, given by the set `O` of its members and the successor
map `f`, along which all weights are positive and all comparisons are equalities, can be subtracted;
the new weights have a zero entry on the cycle. -/
theorem AfriatMultipliers.cancel (h : AfriatMultipliers a η ζ) {O : Finset κ} {f : κ → κ}
    (hO : O.Nonempty) (hf : ∀ i ∈ O, f i ∈ O) (hinj : Set.InjOn f O)
    (hpos : ∀ i ∈ O, 0 < η i (f i)) (hzero : ∀ i ∈ O, a i (f i) = 0) :
    ∃ η' : κ → κ → F, AfriatMultipliers a η' ζ ∧ (∀ i j, η' i j ≤ η i j) ∧
      ∃ i ∈ O, η' i (f i) = 0 := by
  classical
  obtain ⟨m, hm, hmin⟩ := O.exists_min_image (fun i => η i (f i)) hO
  set t := η m (f m) with ht
  have ht0 : 0 < t := hpos m hm
  let e : κ → κ → F := fun i j => if i ∈ O ∧ j = f i then t else 0
  have he0 : ∀ i j, 0 ≤ e i j := fun i j => by
    simp only [e]
    split_ifs <;> [exact ht0.le; exact le_rfl]
  have hrow : ∀ i, ∑ j, e i j = if i ∈ O then t else 0 := fun i => by
    by_cases hi : i ∈ O <;> simp [e, hi]
  have himg : O.image f = O := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hf) (Finset.card_image_of_injOn hinj).ge
  have hcol : ∀ i, ∑ j, e j i = if i ∈ O then t else 0 := fun i => by
    by_cases hi : i ∈ O
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (himg.symm ▸ hi)
      rw [Finset.sum_eq_single j]
      · simp [e, hj, hi]
      · intro k _ hk
        have : ¬ (k ∈ O ∧ f j = f k) := fun hc => hk (hinj hc.1 hj hc.2.symm)
        simp only [e, this, ↓reduceIte]
      · exact fun hc => absurd (Finset.mem_univ j) hc
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (j ∈ O ∧ i = f j) := fun hc => hi (hc.2 ▸ hf j hc.1)
      simp only [e, this, ↓reduceIte]
  refine ⟨fun i j => η i j - e i j, ⟨fun i j => ?_, fun i => ?_, h.nonneg', h.pos, fun i => ?_,
    fun i => ?_⟩, fun i j => sub_le_self _ (he0 i j), m, hm, by simp [e, hm, ht]⟩
  · by_cases hij : i ∈ O ∧ j = f i
    · obtain ⟨hi, rfl⟩ := hij
      simpa [e, hi] using hmin i hi
    · simpa only [e, hij, ↓reduceIte, sub_zero] using h.nonneg i j
  · have : ¬ (i ∈ O ∧ i = f i) := fun hc => by
      have := hpos i hc.1
      rw [← hc.2, h.diag i] at this
      exact this.false
    simp only [e, this, ↓reduceIte, sub_zero, h.diag i]
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrow, hcol, h.col i]
  · rw [← h.col' i]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ O ∧ j = f i
    · obtain ⟨hi, rfl⟩ := hij
      rw [hzero i hi, mul_zero, mul_zero]
    · simp only [e, hij, ↓reduceIte, sub_zero]

/-- The step on p. 44, corrected: weights with the **maximum** number of zero entries carry no cycle
of equalities. The book prints "minimum". -/
theorem claim_3_1_1_maximum_zeros (h : AfriatMultipliers a η ζ)
    (hmax : ∀ η' ζ', AfriatMultipliers a η' ζ' → zeroCount η' ζ' ≤ zeroCount η ζ)
    {O : Finset κ} {f : κ → κ} (hO : O.Nonempty) (hf : ∀ i ∈ O, f i ∈ O) (hinj : Set.InjOn f O)
    (hpos : ∀ i ∈ O, 0 < η i (f i)) : ∃ i ∈ O, a i (f i) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨η', h', hle, m, hm, hz⟩ := h.cancel hO hf hinj hpos hn
  refine (hmax η' ζ h').not_gt (Nat.add_lt_add_right (Finset.card_lt_card ?_) _)
  refine Finset.ssubset_iff_of_subset (fun p hp => ?_) |>.2 ⟨(m, f m), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, le_antisymm ((hle _ _).trans hp.2.le) (h'.nonneg _ _)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hc => ?_, hz⟩
    have := hpos m hm
    rw [← hc, h.diag m] at this
    exact this.false
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ => (hpos m hm).ne'

omit [IsStrictOrderedRing F] in
/-- There are weights with the maximum number of zero entries. -/
theorem AfriatMultipliers.exists_max (h : AfriatMultipliers a η ζ) :
    ∃ η' ζ', AfriatMultipliers a η' ζ' ∧
      ∀ η'' ζ'', AfriatMultipliers a η'' ζ'' → zeroCount η'' ζ'' ≤ zeroCount η' ζ' := by
  classical
  let S : Set ℕ := {n | ∃ η' ζ', AfriatMultipliers a η' ζ' ∧ zeroCount η' ζ' = n}
  have hb : BddAbove S := by
    refine ⟨Fintype.card (κ × κ) + Fintype.card κ, ?_⟩
    rintro _ ⟨η', ζ', -, rfl⟩
    exact add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)
  obtain ⟨η', ζ', h', he⟩ := Nat.sSup_mem (s := S) ⟨_, η, ζ, h, rfl⟩ hb
  exact ⟨η', ζ', h', fun η'' ζ'' h'' => he ▸ le_csSup hb ⟨η'', ζ'', h'', rfl⟩⟩

/-- **The proof on pp. 43-44**: weights satisfying (3.1) and (3.2) yield a violation of GARP. Take
weights with the maximum number of zeros, follow (3.3) until an observation repeats, and use that
the resulting cycle must contain a strict comparison. -/
theorem AfriatMultipliers.not_matrixGARP (h : AfriatMultipliers a η ζ) : ¬ MatrixGARP a := by
  classical
  intro hG
  obtain ⟨η, ζ, h, hmax⟩ := h.exists_max
  let S := {j : κ // ∃ i, 0 < η i j}
  have hstep : ∀ j : S, ∃ k : S, 0 < η j.1 k.1 ∧ a j.1 k.1 ≤ 0 := by
    rintro ⟨j, i, hij⟩
    obtain ⟨k, hk, hak⟩ := h.step hij
    exact ⟨⟨k, j, hk⟩, hk, hak⟩
  choose g hg using hstep
  obtain ⟨i₀, hi₀⟩ := h.pos
  obtain ⟨j₀, hj₀, -⟩ := h.start hi₀
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => g^[n] ⟨j₀, i₀, hj₀⟩
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + m := ⟨n - m - 1, by lia⟩
  set q := g^[m] ⟨j₀, i₀, hj₀⟩ with hq
  have hper : g^[N + 1] q = q := by
    rw [hq, ← Function.iterate_add_apply]
    exact he.symm
  let f : κ → κ := fun k => if hk : ∃ i, 0 < η i k then (g ⟨k, hk⟩).1 else k
  have hfg : ∀ s : S, f s.1 = (g s).1 := fun s => dite_eq_left s.2
  let T : Finset S := (Finset.range (N + 1)).image fun i => g^[i] q
  have hTper : ∀ s ∈ T, g^[N + 1] s = s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hTg : ∀ s ∈ T, g s ∈ T := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    rw [← Function.iterate_succ_apply' g]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi)) with h1 | h1
    · exact Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h1, rfl⟩
    · refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 N.succ_pos, ?_⟩
      have h1 : i + 1 = N + 1 := h1
      simp only [Function.iterate_zero, id_eq, Nat.succ_eq_add_one, h1, hper]
  obtain ⟨i, hi, hne⟩ := claim_3_1_1_maximum_zeros h hmax (O := T.image Subtype.val) (f := f)
    ⟨q.1, Finset.mem_image.2 ⟨q, Finset.mem_image.2 ⟨0, by simp, rfl⟩, rfl⟩⟩ (by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      exact hfg s ▸ Finset.mem_image.2 ⟨g s, hTg s hs, rfl⟩) (by
      intro i hi j hj hij
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
      rw [hfg, hfg] at hij
      rw [← hTper s hs, ← hTper t ht, Function.iterate_succ_apply, Function.iterate_succ_apply,
        Subtype.ext hij]) (by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      exact hfg s ▸ (hg s).1)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
  rw [hfg] at hne
  refine hG (g s).1 s.1 ?_ (lt_of_le_of_ne (hg s).2 hne)
  refine reflTransGen_iff_seq.2 ⟨N, fun i => (g^[i] (g s)).1, rfl, ?_, fun i _ => ?_⟩
  · exact congrArg Subtype.val (hTper s hs)
  · have := (hg (g^[i] (g s))).2
    rwa [← Function.iterate_succ_apply' g] at this

/-! ### Duality -/

/-- **The consequence of Lemma 1.12 on p. 43**: when the diagonal is nonnegative (it is zero for
demand data), the Afriat inequalities have no solution iff there are weights with (3.1), (3.2). -/
theorem afriat_alternative (ha : ∀ k, 0 ≤ a k k) :
    (¬ ∃ U lam, AfriatNumbers a U lam) ↔ ∃ η ζ, AfriatMultipliers a η ζ := by
  classical
  refine ⟨fun hn => ?_, fun ⟨η, ζ, h⟩ ⟨U, lam, h'⟩ => h.not_matrixGARP h'.matrixGARP⟩
  have hsol : ¬ ∃ θ : κ ⊕ κ → F, (∀ i, 0 < multRow F i ⬝ᵥ θ) ∧
      ∀ p : κ × κ, 0 ≤ (if p.1 = p.2 then 0 else afriatRow a p.1 p.2) ⬝ᵥ θ := by
    rintro ⟨θ, h1, h2⟩
    have hθ : θ = Sum.elim (θ ∘ Sum.inl) (θ ∘ Sum.inr) := (Sum.elim_comp_inl_inr θ).symm
    have hlam : ∀ i, 0 < θ (Sum.inr i) := fun i => by
      have := h1 i
      rwa [hθ, (afriat_rows_iff a _ _ i i).2] at this
    obtain ⟨c, hc⟩ := exists_afriatNumbers_of_ineq (a := a) (U := θ ∘ Sum.inl)
      (lam := θ ∘ Sum.inr) hlam fun k l => by
        by_cases hkl : k = l
        · subst hkl
          exact le_add_of_nonneg_right (mul_nonneg (hlam k).le (ha k))
        · have := h2 (k, l)
          simp only [hkl, ↓reduceIte] at this
          rw [hθ, (afriat_rows_iff a _ _ k l).1] at this
          linarith
    exact hn ⟨_, _, hc⟩
  rw [motzkin_strict_weak, not_not] at hsol
  obtain ⟨ζ, μ, hζ, hμ, hpos, h0⟩ := hsol
  let η : κ → κ → F := fun i j => if i = j then 0 else μ (i, j)
  have h1 := (multipliers_iff_rows a η ζ).1 fun c => by
    rw [← h0 c]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2 <;> simp [η, hp]
  refine ⟨η, ζ, fun i j => ?_, fun i => by simp [η], hζ, hpos, h1.1, h1.2⟩
  by_cases hij : i = j
  · simp [η, hij]
  · simpa [η, hij] using hμ (i, j)

omit [Fintype κ] in
/-- The implication (II) ⇒ (III) of Afriat's theorem by the proof of §3.1.1. -/
theorem MatrixGARP.exists_afriatNumbers_by_duality [Finite κ] (h : MatrixGARP a) :
    ∃ U lam, AfriatNumbers a U lam := by
  have := Fintype.ofFinite κ
  by_contra hn
  obtain ⟨η, ζ, hm⟩ := (afriat_alternative h.diag_nonneg).1 hn
  exact hm.not_matrixGARP h

/-- GARP fails iff weights with (3.1) and (3.2) exist. -/
theorem not_matrixGARP_iff_multipliers (ha : ∀ k, 0 ≤ a k k) :
    ¬ MatrixGARP a ↔ ∃ η ζ, AfriatMultipliers a η ζ := by
  rw [← afriat_alternative ha, matrixGARP_iff_afriatNumbers]

/-- **The choice printed on p. 43 fails.** Three bundles at prices `(1,1)`, `(1,1)`, `(5,1)`: the
weights `η ≡ 1` have no zero entry, hence the minimum number of zeros, but the first two
observations form a cycle with positive weights and no strict comparison. -/
theorem claim_3_1_1_minimum_zeros_printed_false :
    ∃ (x p : Fin 3 → Fin 2 → ℝ) (η : Fin 3 → Fin 3 → ℝ) (ζ : Fin 3 → ℝ),
      (∀ k i, 0 ≤ x k i) ∧ (∀ k i, 0 < p k i) ∧
      AfriatMultipliers (fun k l => p k ⬝ᵥ (x l - x k)) η ζ ∧
      (∀ η' ζ', AfriatMultipliers (fun k l => p k ⬝ᵥ (x l - x k)) η' ζ' →
        zeroCount η ζ ≤ zeroCount η' ζ') ∧
      ∃ (O : Finset (Fin 3)) (f : Fin 3 → Fin 3), O.Nonempty ∧ (∀ i ∈ O, f i ∈ O) ∧
        Set.InjOn f O ∧ (∀ i ∈ O, 0 < η i (f i)) ∧ ∀ i ∈ O, p i ⬝ᵥ (x (f i) - x i) = 0 := by
  let x : Fin 3 → Fin 2 → ℝ := ![![1, 4], ![2, 3], ![4, 0]]
  let p : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, 1], ![5, 1]]
  let η : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  let ζ : Fin 3 → ℝ := ![1, 1, 18]
  have hη : ∀ i j, i ≠ j → η i j = 1 := by simp [Fin.forall_fin_succ, η]
  have hs : ∀ i j, η i j = η j i := by simp [Fin.forall_fin_succ, η]
  have hζ : ∀ i, 0 < ζ i := by simp [Fin.forall_fin_succ, ζ]
  have ht : ∀ i j, p i ⬝ᵥ (x j - x i) =
      (![![0, 0, -1], ![0, 0, -1], ![-11, -7, 0]] : Fin 3 → Fin 3 → ℝ) i j := by
    intro i j
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    revert i j
    simp [Fin.forall_fin_succ, x, p]
    norm_num
  refine ⟨x, p, η, ζ, by simp [Fin.forall_fin_succ, x], by simp [Fin.forall_fin_succ, p],
    ⟨by simp [Fin.forall_fin_succ, η], by simp [Fin.forall_fin_succ, η], fun i => (hζ i).le,
      ⟨0, hζ 0⟩, fun i => Finset.sum_congr rfl fun j _ => hs i j, ?_⟩, fun η' ζ' _ => ?_,
    {0, 1}, ![1, 0, 2], ⟨0, by simp⟩, by decide, ?_, ?_, ?_⟩
  · simp only [ht, Fin.sum_univ_three]
    simp [Fin.forall_fin_succ, ζ, η]
    norm_num
  · have : zeroCount η ζ = 0 := by
      simp only [zeroCount, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_const]
      exact ⟨fun q hq => one_ne_zero ((hη _ _ hq.1).symm.trans hq.2), fun i => (hζ i).ne'⟩
    rw [this]
    exact Nat.zero_le _
  · intro i _ j _
    revert i j
    decide
  · intro i hi
    rw [hη _ _ (by revert i; decide)]
    exact one_pos
  · intro i hi
    rw [ht]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp
    · rw [Finset.mem_singleton.1 hi]
      simp

end CE.RationalDemand
