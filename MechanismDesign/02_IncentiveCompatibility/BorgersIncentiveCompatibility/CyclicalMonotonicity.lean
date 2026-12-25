/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.DirectMechanisms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Cyclical monotonicity and Rochet's theorem

Börgers, Section 5.4 (pp. 99-102). A decision rule is implementable if and only if it is cyclically
monotone, for arbitrary sets of alternatives and types. The proof follows the book: the indirect
utility `rochetValue u q θ₀ θ` is the supremum over all finite sequences of types from `θ₀` to `θ`
of the utility changes along the sequence; it is finite, vanishes at `θ₀`, and the transfer
`u (q θ) θ - rochetValue u q θ₀ θ` makes truthful reports optimal.

A sequence of the book's length `k + 1` is a function `s : ℕ → Θ` of which only `s 0, …, s k`
matter.

For later use the module also proves that sequences without repetitions suffice, a form with
permutations for finite type spaces, that implementability is a property of the finite subsets of
the type space, and that `rochetValue` is the smallest indirect utility which vanishes at `θ₀`.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- The sum of the utility changes when the type moves along `s 0, …, s k` and the alternative is
in each step the one chosen for the earlier type (Börgers, p. 99). -/
def pathSum (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (u (q (s i)) (s (i + 1)) - u (q (s i)) (s i))

/-- Cyclical monotonicity in terms of `pathSum`. -/
theorem cyclicallyMonotone_iff_pathSum {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔ ∀ (k : ℕ) (s : ℕ → Θ), s k = s 0 → pathSum u q s k ≤ 0 :=
  Iff.rfl

theorem pathSum_congr {u : A → Θ → ℝ} {q : Θ → A} {s s' : ℕ → Θ} {k : ℕ}
    (h : ∀ i ≤ k, s i = s' i) : pathSum u q s k = pathSum u q s' k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h i hi.le, h (i + 1) hi]

/-- Appending the type `θ` to a sequence. -/
theorem pathSum_append (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (k : ℕ) (θ : Θ) :
    pathSum u q (fun i => if i ≤ k then s i else θ) (k + 1) =
      pathSum u q s k + (u (q (s k)) θ - u (q (s k)) (s k)) := by
  unfold pathSum
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp [hi.le, Nat.succ_le_of_lt hi]
  · simp

/-- Text after Definition 5.5 (Börgers, p. 99): weak monotonicity is the condition of cyclical
monotonicity for sequences of length three. -/
theorem claim_5_4_length_three {u : A → Θ → ℝ} {q : Θ → A} :
    WeaklyMonotone u q ↔ ∀ s : ℕ → Θ, s 2 = s 0 → pathSum u q s 2 ≤ 0 := by
  rw [weaklyMonotone_iff_sum]
  constructor
  · intro h s hs
    have := h (s 0) (s 1)
    simp only [pathSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hs,
      Nat.reduceAdd]
    exact this
  · intro h θ₁ θ₂
    have := h (fun i => if i = 1 then θ₂ else θ₁) (by simp)
    simp [pathSum, Finset.sum_range_succ] at this
    linarith

/-- A cyclically monotone decision rule is weakly monotone (Börgers, p. 99). -/
theorem CyclicallyMonotone.weaklyMonotone {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q) : WeaklyMonotone u q :=
  claim_5_4_length_three.2 fun s hs => h 2 s hs

/-- Along any sequence the sum of the utility changes is at most the change of the indirect utility
of an incentive-compatible mechanism: the sum of the inequalities (5.9) (Börgers, p. 100). -/
theorem pathSum_le_indirect {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) (s : ℕ → Θ) (k : ℕ) :
    pathSum u q s k ≤ (u (q (s k)) (s k) - t (s k)) - (u (q (s 0)) (s 0) - t (s 0)) := by
  induction k with
  | zero => simp [pathSum]
  | succ k ih =>
    unfold pathSum at ih ⊢
    rw [Finset.sum_range_succ]
    linarith [h (s (k + 1)) (s k)]

/-- **Proposition 5.2**, necessity (Börgers, p. 100): an implementable rule is cyclically
monotone. -/
theorem proposition_5_2_necessity {u : A → Θ → ℝ} {q : Θ → A} (h : Implementable u q) :
    CyclicallyMonotone u q := by
  obtain ⟨t, ht⟩ := h
  intro k s hs
  have := pathSum_le_indirect ht s k
  rw [hs, sub_self] at this
  exact this

/-- The sums in the definition (5.12) of `V θ`: over the sequences with at least two members which
start at `θ₀` and end at `θ` (Börgers, p. 101). -/
def pathValues (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : Set ℝ :=
  {w | ∃ (k : ℕ) (s : ℕ → Θ), 1 ≤ k ∧ s 0 = θ₀ ∧ s k = θ ∧ pathSum u q s k = w}

/-- **The function `V` of (5.12)** (Börgers, p. 101), for the fixed type `θ₀`. -/
noncomputable def rochetValue (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : ℝ :=
  sSup (pathValues u q θ₀ θ)

/-- The sequence `(θ₀, θ)` contributes the utility change of its single step. -/
theorem direct_mem_pathValues (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) :
    u (q θ₀) θ - u (q θ₀) θ₀ ∈ pathValues u q θ₀ θ :=
  ⟨1, fun i => if i = 0 then θ₀ else θ, le_rfl, by simp, by simp, by simp [pathSum]⟩

/-- Extension of a sequence which ends at `θ'` by one more type `θ`. -/
theorem append_mem_pathValues {u : A → Θ → ℝ} {q : Θ → A} {θ₀ θ' : Θ} {w : ℝ}
    (hw : w ∈ pathValues u q θ₀ θ') (θ : Θ) :
    w + (u (q θ') θ - u (q θ') θ') ∈ pathValues u q θ₀ θ := by
  obtain ⟨k, s, hk, h0, h1, rfl⟩ := hw
  refine ⟨k + 1, fun i => if i ≤ k then s i else θ, by omega, by simpa using h0, by simp, ?_⟩
  rw [pathSum_append, h1]

/-- **Display (5.15)** (Börgers, p. 101): under cyclical monotonicity the sums which define `V θ`
are bounded above by `u (q θ) θ - u (q θ) θ₀`. -/
theorem equation_5_15 {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) {θ₀ θ : Θ} {w : ℝ}
    (hw : w ∈ pathValues u q θ₀ θ) : w ≤ u (q θ) θ - u (q θ) θ₀ := by
  obtain ⟨k, s, -, h0, h1, h2⟩ := append_mem_pathValues hw θ₀
  have := h k s (h1.trans h0.symm)
  change pathSum u q s k ≤ 0 at this
  linarith

/-- The function `V` is well defined (Börgers, p. 101): the sums are bounded above. -/
theorem claim_5_4_value_finite {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (θ₀ θ : Θ) : (pathValues u q θ₀ θ).Nonempty ∧ BddAbove (pathValues u q θ₀ θ) :=
  ⟨⟨_, direct_mem_pathValues u q θ₀ θ⟩, ⟨_, fun _ hw => equation_5_15 h hw⟩⟩

/-- `V` vanishes at the fixed type (Börgers, p. 101). -/
theorem claim_5_4_value_zero {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) (θ₀ : Θ) :
    rochetValue u q θ₀ θ₀ = 0 := by
  apply le_antisymm
  · refine csSup_le (claim_5_4_value_finite h θ₀ θ₀).1 fun w hw => ?_
    simpa using equation_5_15 h hw
  · refine le_csSup (claim_5_4_value_finite h θ₀ θ₀).2 ?_
    simpa using direct_mem_pathValues u q θ₀ θ₀

/-- **Display (5.17)** (Börgers, p. 102): the inequality of `V` which is equivalent to incentive
compatibility. -/
theorem equation_5_17 {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) (θ₀ θ θ' : Θ) :
    rochetValue u q θ₀ θ' + u (q θ') θ - u (q θ') θ' ≤ rochetValue u q θ₀ θ := by
  have : rochetValue u q θ₀ θ' ≤ rochetValue u q θ₀ θ - (u (q θ') θ - u (q θ') θ') := by
    refine csSup_le (claim_5_4_value_finite h θ₀ θ').1 fun w hw => ?_
    have := le_csSup (claim_5_4_value_finite h θ₀ θ).2 (append_mem_pathValues hw θ)
    unfold rochetValue
    linarith
  linarith

/-- **The transfers (5.16)** of Rochet's proof (Börgers, p. 102). -/
noncomputable def rochetTransfer (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : ℝ :=
  u (q θ) θ - rochetValue u q θ₀ θ

/-- With the transfers (5.16) the utility of a truthful report is `V θ` (Börgers, p. 102). -/
theorem equation_5_16 (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) :
    u (q θ) θ - rochetTransfer u q θ₀ θ = rochetValue u q θ₀ θ := by
  unfold rochetTransfer
  ring

/-- **Proposition 5.2**, sufficiency with the book's transfers (Börgers, pp. 101-102): if `q` is
cyclically monotone, the transfers (5.16) make it incentive-compatible. -/
theorem proposition_5_2_sufficiency {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (θ₀ : Θ) : IsIncentiveCompatible u q (rochetTransfer u q θ₀) := by
  intro θ θ'
  have := equation_5_17 h θ₀ θ θ'
  unfold rochetTransfer
  linarith

/-- **Proposition 5.2** (Rochet; Börgers, p. 100). A decision rule is implementable if and only if
it is cyclically monotone. Nothing is assumed about the alternatives and the types. -/
theorem proposition_5_2 (u : A → Θ → ℝ) (q : Θ → A) :
    Implementable u q ↔ CyclicallyMonotone u q := by
  refine ⟨proposition_5_2_necessity, fun h => ?_⟩
  rcases isEmpty_or_nonempty Θ with _ | ⟨⟨θ₀⟩⟩
  · exact ⟨fun _ => 0, fun θ => isEmptyElim θ⟩
  · exact ⟨_, proposition_5_2_sufficiency h θ₀⟩

/-- The function `V` is the smallest indirect utility: in every incentive-compatible mechanism with
rule `q` the utility of `θ` exceeds that of `θ₀` by at least `V θ`. -/
theorem rochetValue_le {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ} (h : IsIncentiveCompatible u q t)
    (θ₀ θ : Θ) : rochetValue u q θ₀ θ ≤ (u (q θ) θ - t θ) - (u (q θ₀) θ₀ - t θ₀) := by
  refine csSup_le ⟨_, direct_mem_pathValues u q θ₀ θ⟩ ?_
  rintro w ⟨k, s, -, h0, h1, rfl⟩
  simpa only [h0, h1] using pathSum_le_indirect h s k

/-- The upper bound which corresponds to `rochetValue_le`, with the roles of the two types
exchanged. -/
theorem le_neg_rochetValue {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) (θ₀ θ : Θ) :
    (u (q θ) θ - t θ) - (u (q θ₀) θ₀ - t θ₀) ≤ -rochetValue u q θ θ₀ := by
  linarith [rochetValue_le h θ θ₀]

/-- **Display (5.8)** (Börgers, p. 100): in the example of Figure 5.1 the sum along the sequence
`θ¹, θ³, θ², θ¹` is `3`. -/
theorem equation_5_8 :
    pathSum (figureUtility 1) middleRule (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) 3 = 3 := by
  simp only [pathSum, Finset.sum_range_succ, Finset.sum_range_zero]
  change (0 : ℝ) + (1 - 0) + (1 - 0) + (1 - 0) = 3
  norm_num

/-- The rule of Figure 5.1 is not cyclically monotone (Börgers, p. 100). -/
theorem claim_5_4_example_not_cyclicallyMonotone :
    ¬ CyclicallyMonotone (figureUtility 1) middleRule := by
  intro h
  have := h 3 (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) rfl
  have h' := equation_5_8
  unfold pathSum at h'
  linarith

/-- If a sequence takes the same value at the positions `i` and `i + d`, its sum splits into the sum
of the shorter sequence without the detour and the sum of the detour. -/
theorem pathSum_split (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (i d r : ℕ) (h : s i = s (i + d)) :
    pathSum u q s (i + d + r) =
      pathSum u q (fun m => if m ≤ i then s m else s (m + d)) (i + r) +
        pathSum u q (fun m => s (i + m)) d := by
  unfold pathSum
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range i,
      (u (q ((fun m => if m ≤ i then s m else s (m + d)) x))
          ((fun m => if m ≤ i then s m else s (m + d)) (x + 1)) -
        u (q ((fun m => if m ≤ i then s m else s (m + d)) x))
          ((fun m => if m ≤ i then s m else s (m + d)) x)) =
      ∑ x ∈ Finset.range i, (u (q (s x)) (s (x + 1)) - u (q (s x)) (s x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    simp [hx.le, Nat.succ_le_of_lt hx]
  have h2 : ∀ x, (fun m => if m ≤ i then s m else s (m + d)) (i + x) = s (i + d + x) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simpa using h
    · have : ¬ i + x ≤ i := by omega
      simp only [this, ite_false]
      congr 1
      omega
  have h3 : ∑ x ∈ Finset.range r,
      (u (q ((fun m => if m ≤ i then s m else s (m + d)) (i + x)))
          ((fun m => if m ≤ i then s m else s (m + d)) (i + x + 1)) -
        u (q ((fun m => if m ≤ i then s m else s (m + d)) (i + x)))
          ((fun m => if m ≤ i then s m else s (m + d)) (i + x))) =
      ∑ x ∈ Finset.range r,
        (u (q (s (i + d + x))) (s (i + d + x + 1)) - u (q (s (i + d + x))) (s (i + d + x))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h2 x, show i + x + 1 = i + (x + 1) by omega, h2 (x + 1)]
    rfl
  rw [h1, h3]
  simp only [Nat.add_assoc]
  ring

/-- **Cycles without repetitions suffice**: the inequality of cyclical monotonicity needs to be
checked only for sequences whose members, except the last one, are different. -/
theorem cyclicallyMonotone_iff_injective {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔ ∀ (k : ℕ) (s : ℕ → Θ), s k = s 0 →
      (∀ i < k, ∀ j < k, s i = s j → i = j) → pathSum u q s k ≤ 0 := by
  refine ⟨fun h k s hs _ => h k s hs, fun h k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    change pathSum u q s k ≤ 0
    by_cases hinj : ∀ i < k, ∀ j < k, s i = s j → i = j
    · exact h k s hs hinj
    push Not at hinj
    have : ∃ i j, i < j ∧ j < k ∧ s i = s j := by
      obtain ⟨i, hi, j, hj, he, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨i, j, hlt, hj, he⟩
      · exact ⟨j, i, hlt, hi, he.symm⟩
    obtain ⟨i, j, hij, hjk, he⟩ := this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have he' : s i = s (i + (d + 1)) := he
    have e : i + d + 1 + r + 1 = i + (d + 1) + (r + 1) := by omega
    rw [e, pathSum_split u q s i (d + 1) (r + 1) he']
    have h1 := ih (d + 1) (by omega) (fun m => s (i + m)) (by simpa using he'.symm)
    have h2 := ih (i + (r + 1)) (by omega) (fun m => if m ≤ i then s m else s (m + (d + 1))) (by
      have : ¬ i + (r + 1) ≤ i := by omega
      simp only [this, ite_false, Nat.zero_le, ite_true]
      rw [← hs]
      congr 1
      omega)
    exact add_nonpos h2 h1

/-- **Permutation form** for a finite type space: a rule is cyclically monotone if and only if no
permutation of the types increases the sum of the utilities of the assigned alternatives. -/
theorem cyclicallyMonotone_iff_perm [Fintype Θ] {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔
      ∀ σ : Equiv.Perm Θ, ∑ θ, u (q θ) (σ θ) ≤ ∑ θ, u (q θ) θ := by
  classical
  constructor
  · intro h σ
    obtain ⟨t, ht⟩ := (proposition_5_2 u q).2 h
    have h1 : ∑ θ, (u (q θ) (σ θ) - t θ) ≤ ∑ θ, (u (q (σ θ)) (σ θ) - t (σ θ)) :=
      Finset.sum_le_sum fun θ _ => ht (σ θ) θ
    rw [Equiv.sum_comp σ (fun θ => u (q θ) θ - t θ), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib] at h1
    linarith
  · intro h
    rw [cyclicallyMonotone_iff_injective]
    intro k s hs hinj
    rcases k with _ | n
    · simp [pathSum]
    let e : Fin (n + 1) ↪ Θ := ⟨fun i => s i, fun i j hij => Fin.ext (hinj i i.2 j j.2 hij)⟩
    have hσ := h ((finRotate (n + 1)).viaEmbedding e)
    rw [← sub_nonpos, ← Finset.sum_sub_distrib] at hσ
    have key : pathSum u q s (n + 1) =
        ∑ θ, (u (q θ) ((finRotate (n + 1)).viaEmbedding e θ) - u (q θ) θ) := by
      unfold pathSum
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => u (q (s i)) (s (i + 1)) - u (q (s i)) (s i)) (n + 1)]
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro θ hθ
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hθ, sub_self]
      · intro i
        rw [Equiv.Perm.viaEmbedding_apply]
        have : s ((i : ℕ) + 1) = e (finRotate (n + 1) i) := by
          change _ = s (finRotate (n + 1) i : Fin (n + 1))
          rw [coe_finRotate]
          split_ifs with hi
          · rw [hi, Fin.val_last, hs]
          · rfl
        rw [this]
        rfl
    rw [key]
    exact hσ

/-- **Implementability is a property of the finite sets of types**: a rule is implementable if and
only if its restriction to every finite set of types is implementable. -/
theorem implementable_iff_finite_subsets {u : A → Θ → ℝ} {q : Θ → A} :
    Implementable u q ↔ ∀ F : Finset Θ, Implementable (fun a (θ : F) => u a θ) (fun θ => q θ) := by
  classical
  refine ⟨fun h F => h.comp Subtype.val, fun h => (proposition_5_2 u q).2 fun k s hs => ?_⟩
  let F : Finset Θ := (Finset.range (k + 1)).image s
  have hF : ∀ i, s (min i k) ∈ F := fun i =>
    Finset.mem_image_of_mem s (Finset.mem_range.2 (by omega))
  have h1 := (proposition_5_2 _ _).1 (h F) k (fun i => ⟨s (min i k), hF i⟩)
    (Subtype.ext (by simpa using hs))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
  have hi := Finset.mem_range.1 hi
  simp [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]

end Borgers.IncentiveCompatibility
