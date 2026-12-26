/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.PaymentScheme
import Mathlib.Data.Set.Finite.Lattice

/-!
# Problems (a)-(d) of Section 5.11

Börgers, p. 112. Problem (a): the modified example of Figure 5.1 is cyclically monotone exactly if
the entry `x` is at most `-2`. Problem (b): the function `V` of Rochet's proof for these values.
Problem (d): the type space with two marginal values is never one-dimensional.

Problem (c) asks to replace the "inf" in the definition of `V` by a "min" if the set of alternatives
is finite. The definition (5.12) has a supremum, so a maximum is meant. The statement is false for
finitely many alternatives and infinitely many types, see `problem_5_c_printed_false`; the infimum
in the payments (5.26) need not be attained either. The supremum is a maximum if the set of types is
finite, or if the set of alternatives is finite and, for each pair of alternatives, a least utility
difference is attained among the types which receive the second one.

Problem (e) is in the module `AppliedModels`.
-/

namespace Borgers.IncentiveCompatibility

/-- The transfers `0, 1, 2` implement the rule of the modified Figure 5.1 if `x ≤ -2`. -/
theorem figure_transfers {x : ℝ} (hx : x ≤ -2) :
    IsIncentiveCompatible (figureUtility x) middleRule ![0, 1, 2] := by
  intro θ θ'
  fin_cases θ <;> fin_cases θ' <;> simp [figureUtility, middleRule] <;> linarith

/-- **Problem (a)** of Section 5.11 (Börgers, p. 112): if the entry of alternative `a` and type `θ³`
in Figure 5.1 is `x`, the decision rule of Section 5.3 is cyclically monotone if and only if
`x ≤ -2`. -/
theorem problem_5_a (x : ℝ) : CyclicallyMonotone (figureUtility x) middleRule ↔ x ≤ -2 := by
  constructor
  · intro h
    have h1 := h 3 (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    have h2 : (0 : ℝ) + (x - 0) + (1 - 0) + (1 - 0) ≤ 0 := h1
    linarith
  · exact fun hx => proposition_5_2_necessity ⟨_, figure_transfers hx⟩

/-- For `-2 < x ≤ 1` the rule of the modified example is weakly but not cyclically monotone. -/
theorem problem_5_a_weakly_not_cyclically {x : ℝ} (h1 : -2 < x) (h2 : x ≤ 1) :
    WeaklyMonotone (figureUtility x) middleRule ∧
      ¬ CyclicallyMonotone (figureUtility x) middleRule :=
  ⟨(figure_weaklyMonotone_iff x).2 h2, fun h => absurd ((problem_5_a x).1 h) (not_le.2 h1)⟩

/-- **Problem (b)** of Section 5.11 (Börgers, p. 112): for the values `x ≤ -2` of Problem (a) the
function `V` of the proof of Proposition 5.2 is `V θʲ = i - j` if the fixed type is `θⁱ`. It does
not depend on `x`. -/
theorem problem_5_b {x : ℝ} (hx : x ≤ -2) (i j : Fin 3) :
    rochetValue (figureUtility x) middleRule i j = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
  have hc := (problem_5_a x).2 hx
  have h0 : ∀ i, rochetValue (figureUtility x) middleRule i i = 0 := claim_5_4_value_zero hc
  have up : ∀ i j, rochetValue (figureUtility x) middleRule i j ≤
      (0 - (![0, 1, 2] : Fin 3 → ℝ) j) - (0 - (![0, 1, 2] : Fin 3 → ℝ) i) := by
    intro i j
    have h := rochetValue_le (figure_transfers hx) i j
    have e : ∀ k, figureUtility x (middleRule k) k = 0 := by
      intro k
      fin_cases k <;> rfl
    rwa [e, e] at h
  have s01 : ∀ i, rochetValue (figureUtility x) middleRule i 0 + (-1) - 0 ≤
      rochetValue (figureUtility x) middleRule i 1 := fun i => equation_5_17 hc i 1 0
  have s12 : ∀ i, rochetValue (figureUtility x) middleRule i 1 + (-1) - 0 ≤
      rochetValue (figureUtility x) middleRule i 2 := fun i => equation_5_17 hc i 2 1
  have s10 : ∀ i, rochetValue (figureUtility x) middleRule i 1 + 1 - 0 ≤
      rochetValue (figureUtility x) middleRule i 0 := fun i => equation_5_17 hc i 0 1
  have s21 : ∀ i, rochetValue (figureUtility x) middleRule i 2 + 1 - 0 ≤
      rochetValue (figureUtility x) middleRule i 1 := fun i => equation_5_17 hc i 1 2
  have hi := h0 i
  have a := s01 i
  have b := s12 i
  have c := s10 i
  have d := s21 i
  have hu := up i j
  fin_cases i <;> fin_cases j <;> simp at hi a b c d hu ⊢ <;> linarith

/-- Problem (b), the transfers (5.16) which belong to the function `V` with fixed type `θ¹`: the
three types pay `0, 1, 2` (Börgers, pp. 102 and 112). -/
theorem problem_5_b_transfers {x : ℝ} (hx : x ≤ -2) (j : Fin 3) :
    rochetTransfer (figureUtility x) middleRule 0 j = ((j : ℕ) : ℝ) := by
  have e : figureUtility x (middleRule j) j = 0 := by
    fin_cases j <;> rfl
  rw [rochetTransfer, problem_5_b hx, e]
  simp

variable {A Θ : Type*}

/-- Under cyclical monotonicity, a sequence of types can be replaced by one with at most
`card Θ` steps, the same ends and at least the same sum. -/
theorem exists_short_path [Fintype Θ] {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (k : ℕ) (s : ℕ → Θ) : ∃ k' ≤ Fintype.card Θ, ∃ s' : ℕ → Θ,
      s' 0 = s 0 ∧ s' k' = s k ∧ pathSum u q s k ≤ pathSum u q s' k' := by
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hk : k ≤ Fintype.card Θ
    · exact ⟨k, hk, s, rfl, rfl, le_rfl⟩
    have : ∃ i j : ℕ, i < j ∧ j ≤ k ∧ s i = s j := by
      obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (k + 1) => s i) (by rw [Fintype.card_fin]; omega)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨i, j, hlt, by omega, he⟩
      · exact ⟨j, i, hlt, by omega, he.symm⟩
    obtain ⟨i, j, hij, hjk, he⟩ := this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have hsplit := pathSum_split u q s i d r he
    have hcyc : pathSum u q (fun m => s (i + m)) d ≤ 0 := h d _ (by simpa using he.symm)
    obtain ⟨k', hk', s', h0, h1, h2⟩ :=
      ih (i + r) (by omega) (fun m => if m ≤ i then s m else s (m + d))
    refine ⟨k', hk', s', by simpa using h0, ?_, by linarith⟩
    rw [h1]
    by_cases hr : r = 0
    · subst hr
      simpa using he
    · have : ¬ i + r ≤ i := by omega
      simp only [this, ite_false]
      congr 1
      omega

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112), corrected version for finitely many types: if
the type space is finite and the rule is cyclically monotone, the supremum in the definition (5.12)
of `V θ` is a maximum. -/
theorem problem_5_c_finite_types [Finite Θ] {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q) (θ₀ θ : Θ) :
    IsGreatest (pathValues u q θ₀ θ) (rochetValue u q θ₀ θ) := by
  classical
  have := Fintype.ofFinite Θ
  let N := Fintype.card Θ + 1
  let B : Set ℝ := {w | ∃ k ≤ N, ∃ s : ℕ → Θ, 1 ≤ k ∧ s 0 = θ₀ ∧ s k = θ ∧ pathSum u q s k = w}
  have hfin : B.Finite := by
    refine (Set.finite_range fun p : Fin (N + 1) × (Fin (N + 1) → Θ) =>
      pathSum u q (fun i => p.2 ⟨min i N, by omega⟩) p.1).subset ?_
    rintro w ⟨k, hk, s, -, -, -, rfl⟩
    refine ⟨(⟨k, by omega⟩, fun i => s i), pathSum_congr fun i hi => ?_⟩
    simp [min_eq_left (hi.trans hk)]
  have hne : B.Nonempty :=
    ⟨_, 1, by omega, fun i => if i = 0 then θ₀ else θ, le_rfl, by simp, by simp, rfl⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image B id hfin hne
  have hgr : IsGreatest (pathValues u q θ₀ θ) m := by
    constructor
    · obtain ⟨k, -, s, h1⟩ := hm
      exact ⟨k, s, h1⟩
    · rintro _ ⟨k, s, -, h0, h1, rfl⟩
      obtain ⟨k', hk', s', h0', h1', h2⟩ := exists_short_path h k s
      refine h2.trans ?_
      rcases Nat.eq_zero_or_pos k' with rfl | hpos
      · have he : θ₀ = θ := by rw [← h0, ← h1, ← h1', h0']
        refine le_trans ?_ (hmax _ ⟨1, by omega, fun _ => θ, le_rfl, he.symm, rfl, rfl⟩)
        simp [pathSum]
      · exact hmax _ ⟨k', by omega, s', hpos, h0'.trans h0, h1'.trans h1, rfl⟩
  have e : rochetValue u q θ₀ θ = m := hgr.csSup_eq
  rwa [e]

/-- The sum along a sequence, ordered by the types at which the alternative changes. -/
theorem pathSum_succ_eq (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (n : ℕ) :
    pathSum u q s (n + 1) = u (q (s n)) (s (n + 1)) - u (q (s 0)) (s 0) +
      ∑ i ∈ Finset.range n,
        (u (q (s i)) (s (i + 1)) - u (q (s (i + 1))) (s (i + 1))) := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    unfold pathSum at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112), corrected version for finitely many
alternatives: the supremum in the definition (5.12) of `V θ` is a maximum if, in addition, for all
alternatives `a` and `b` in the range of the rule some type with alternative `b` has the least
utility difference between `b` and `a` among all types with alternative `b`. -/
theorem problem_5_c_finite_alternatives [Finite A] {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q)
    (hatt : ∀ a ∈ Set.range q, ∀ b ∈ Set.range q, ∃ θ', q θ' = b ∧
      ∀ θ'', q θ'' = b → u b θ' - u a θ' ≤ u b θ'' - u a θ'') (θ₀ θ : Θ) :
    IsGreatest (pathValues u q θ₀ θ) (rochetValue u q θ₀ θ) := by
  classical
  have hatt' : ∀ p : Set.range q × Set.range q, ∃ θ', q θ' = p.2 ∧
      ∀ θ'', q θ'' = p.2 → u p.2 θ' - u p.1 θ' ≤ u p.2 θ'' - u p.1 θ'' :=
    fun p => hatt p.1 p.1.2 p.2 p.2.2
  choose r hr hr' using hatt'
  let F : Set Θ := insert θ₀ (insert θ (Set.range r))
  have hF : F.Finite := ((Set.finite_range r).insert θ).insert θ₀
  have : Finite F := hF.to_subtype
  have hcF : CyclicallyMonotone (fun a (θ : F) => u a θ) (fun θ => q θ) :=
    fun k s hs => h k (fun i => s i) (congrArg Subtype.val hs)
  let t₀ : F := ⟨θ₀, by simp [F]⟩
  let t₁ : F := ⟨θ, by simp [F]⟩
  have hm := problem_5_c_finite_types hcF t₀ t₁
  have hgr : IsGreatest (pathValues u q θ₀ θ)
      (rochetValue (fun a (θ : F) => u a θ) (fun θ => q θ) t₀ t₁) := by
    constructor
    · obtain ⟨k, s, hk, h0, h1, h2⟩ := hm.1
      exact ⟨k, fun i => s i, hk, congrArg Subtype.val h0, congrArg Subtype.val h1, h2⟩
    · rintro _ ⟨k, s, hk, h0, h1, rfl⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      let s' : ℕ → F := fun i => if i = 0 then t₀ else if n + 1 ≤ i then t₁ else
        ⟨r (⟨q (s (i - 1)), s (i - 1), rfl⟩, ⟨q (s i), s i, rfl⟩), by simp [F]⟩
      have e0 : (s' 0 : Θ) = s 0 := by simp [s', t₀, h0]
      have e1 : (s' (n + 1) : Θ) = s (n + 1) := by simp [s', t₁, h1]
      have e2 : ∀ i < n, s' (i + 1) =
          ⟨r (⟨q (s i), s i, rfl⟩, ⟨q (s (i + 1)), s (i + 1), rfl⟩), by simp [F]⟩ := by
        intro i hi
        have : ¬ n ≤ i := by omega
        simp [s', this]
      have eq : ∀ i ≤ n, q (s' i) = q (s i) := by
        intro i hi
        rcases i with _ | i
        · rw [e0]
        · rw [e2 i hi]
          exact hr _
      have h3 : pathSum (fun a (θ : F) => u a θ) (fun θ => q θ) s' (n + 1) ∈
          pathValues (fun a (θ : F) => u a θ) (fun θ => q θ) t₀ t₁ :=
        ⟨n + 1, s', hk, by simp [s'], by simp [s'], rfl⟩
      refine le_trans ?_ (hm.2 h3)
      rw [pathSum_succ_eq, pathSum_succ_eq]
      simp only [e0, e1, eq n le_rfl]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [eq i hi.le, eq (i + 1) hi, e2 i hi]
      have := hr' (⟨q (s i), s i, rfl⟩, ⟨q (s (i + 1)), s (i + 1), rfl⟩) (s (i + 1)) rfl
      simp only at this ⊢
      linarith
  have e := hgr.csSup_eq
  change rochetValue u q θ₀ θ = _ at e
  rwa [e]

/-- A rule on infinitely many types with two alternatives: `1` for the types in `[1/2, 1]`. -/
noncomputable def upperHalfRule (θ : Set.Icc (0 : ℝ) 1) : Fin 2 := if θ.1 < 1 / 2 then 0 else 1

/-- A utility for which only the half of `[0, 1]` in which the type lies matters. -/
noncomputable def upperHalfUtility (a : Fin 2) (θ : Set.Icc (0 : ℝ) 1) : ℝ :=
  ((a : ℕ) : ℝ) * ((upperHalfRule θ : ℕ) : ℝ)

/-- A concrete case of the hypotheses of `problem_5_c_finite_alternatives` with infinitely many
types, in which both alternatives are chosen. -/
theorem problem_5_c_finite_alternatives_instance :
    CyclicallyMonotone upperHalfUtility upperHalfRule ∧ Function.Surjective upperHalfRule ∧
      ∀ a ∈ Set.range upperHalfRule, ∀ b ∈ Set.range upperHalfRule, ∃ θ', upperHalfRule θ' = b ∧
        ∀ θ'', upperHalfRule θ'' = b → upperHalfUtility b θ' - upperHalfUtility a θ' ≤
          upperHalfUtility b θ'' - upperHalfUtility a θ'' := by
  refine ⟨proposition_5_2_necessity ⟨fun _ => 0, fun θ θ' => ?_⟩, fun a => ?_, ?_⟩
  · unfold upperHalfUtility
    generalize upperHalfRule θ = a
    generalize upperHalfRule θ' = b
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a
    · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num [upperHalfRule]⟩
    · exact ⟨⟨1, by norm_num, by norm_num⟩, by norm_num [upperHalfRule]⟩
  · rintro a - _ ⟨θ, rfl⟩
    refine ⟨θ, rfl, fun θ' h => ?_⟩
    unfold upperHalfUtility
    rw [h]

/-- The utility `a θ` of the alternatives `0` and `1` for types in `[0, 1]`. -/
def unitUtility (a : Fin 2) (θ : Set.Icc (0 : ℝ) 1) : ℝ := ((a : ℕ) : ℝ) * θ.1

/-- The rule which gives the alternative `1` to all types except `0`. -/
noncomputable def positiveRule (θ : Set.Icc (0 : ℝ) 1) : Fin 2 := if θ.1 = 0 then 0 else 1

theorem positiveRule_ic : IsIncentiveCompatible unitUtility positiveRule fun _ => 0 := by
  intro θ θ'
  have h := θ.2.1
  by_cases h1 : θ.1 = 0
  · simp [unitUtility, h1]
  · by_cases h2 : θ'.1 = 0 <;> simp [unitUtility, positiveRule, h1, h2, h]

/-- Along a sequence of types which starts at `0`, the sum of the utility changes stays below the
current type, strictly if this type is positive. -/
theorem positiveRule_pathSum (s : ℕ → Set.Icc (0 : ℝ) 1) (h0 : (s 0).1 = 0) (k : ℕ) :
    ((s k).1 = 0 ∧ pathSum unitUtility positiveRule s k ≤ 0) ∨
      (0 < (s k).1 ∧ pathSum unitUtility positiveRule s k < (s k).1) := by
  induction k with
  | zero => exact Or.inl ⟨h0, by simp [pathSum]⟩
  | succ k ih =>
    have e : pathSum unitUtility positiveRule s (k + 1) = pathSum unitUtility positiveRule s k +
        (unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k)) := by
      unfold pathSum
      rw [Finset.sum_range_succ]
    have hnn := (s (k + 1)).2.1
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e' : unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k) = 0 := by
        simp [unitUtility, positiveRule, h1]
      rw [e, e', add_zero]
      rcases hnn.eq_or_lt with h3 | h3
      · exact Or.inl ⟨h3.symm, h2⟩
      · exact Or.inr ⟨h3, h2.trans_lt h3⟩
    · have e' : unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k) = (s (k + 1)).1 - (s k).1 := by
        simp [unitUtility, positiveRule, h1.ne']
      rw [e, e']
      rcases hnn.eq_or_lt with h3 | h3
      · exact Or.inl ⟨h3.symm, by linarith⟩
      · exact Or.inr ⟨h3, by linarith⟩

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112) **is false as printed**: there are two
alternatives and a cyclically monotone rule for which the supremum in the definition (5.12) of `V`
is not a maximum. The types are the numbers in `[0, 1]`, the utility is `a θ` for `a = 0, 1`, and
all types except `0` receive `1`; the sum along `0, ε, 1` is `1 - ε`, and no sum reaches `1`. -/
theorem problem_5_c_printed_false :
    CyclicallyMonotone unitUtility positiveRule ∧
      ¬ ∃ m, IsGreatest (pathValues unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩) m := by
  refine ⟨proposition_5_2_necessity ⟨_, positiveRule_ic⟩, ?_⟩
  rintro ⟨m, ⟨k, s, -, h0, h1, hm⟩, hmax⟩
  have hlt : m < 1 := by
    rcases positiveRule_pathSum s (by rw [h0]) k with h | h
    · rw [h1] at h
      exact absurd h.1 one_ne_zero
    · rw [h1, hm] at h
      exact h.2
  have h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1 - ε ≤ m := by
    intro ε hε hε1
    have h3 := append_mem_pathValues
      (direct_mem_pathValues unitUtility positiveRule ⟨0, by simp⟩ ⟨ε, hε.le, hε1⟩) ⟨1, by simp⟩
    have h4 := hmax h3
    simpa [unitUtility, positiveRule, hε.ne'] using h4
  have h5 := h2 1 one_pos le_rfl
  have h6 := h2 ((1 - m) / 2) (by linarith) (by linarith)
  linarith

/-- In the example of `problem_5_c_printed_false` the value `V 1` is `1`, the bound which no
sequence attains. -/
theorem problem_5_c_counterexample_value :
    rochetValue unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩ = 1 := by
  have hc := problem_5_c_printed_false.1
  apply le_antisymm
  · refine (rochetValue_le positiveRule_ic _ _).trans ?_
    simp [unitUtility, positiveRule]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm : 0 < min ε 1 := lt_min hε one_pos
    have h3 := append_mem_pathValues
      (direct_mem_pathValues unitUtility positiveRule ⟨0, by simp⟩
        ⟨min ε 1, hm.le, min_le_right _ _⟩) ⟨1, by simp⟩
    have e : unitUtility (positiveRule ⟨0, by simp⟩) ⟨min ε 1, hm.le, min_le_right _ _⟩ -
        unitUtility (positiveRule ⟨0, by simp⟩) ⟨0, by simp⟩ +
          (unitUtility (positiveRule ⟨min ε 1, hm.le, min_le_right _ _⟩) ⟨1, by simp⟩ -
            unitUtility (positiveRule ⟨min ε 1, hm.le, min_le_right _ _⟩)
              ⟨min ε 1, hm.le, min_le_right _ _⟩) = 1 - min ε 1 := by
      simp [unitUtility, positiveRule, hm.ne']
    rw [e] at h3
    have h4 : 1 - min ε 1 ≤ rochetValue unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩ :=
      le_csSup (claim_5_4_value_finite hc _ _).2 h3
    linarith [min_le_left ε 1]

/-- The other reading of Problem (c) (Börgers, pp. 107 and 112) also fails: the infimum (5.26) in
the payment scheme of Proposition 5.6 need not be attained if the set of alternatives is finite. In
the same example the infimum of the values of `1` instead of `0` to the types with alternative `1`
is not attained. -/
theorem problem_5_c_payment_infimum :
    ¬ ∃ m, IsLeast {x | ∃ θ, positiveRule θ = 1 ∧ x = unitUtility 1 θ - unitUtility 0 θ} m := by
  have key : ∀ θ, positiveRule θ = 1 ↔ θ.1 ≠ 0 := by
    intro θ
    by_cases h : θ.1 = 0 <;> simp [positiveRule, h]
  rintro ⟨m, ⟨θ, hθ, rfl⟩, hmin⟩
  have h1 : 0 < θ.1 := lt_of_le_of_ne θ.2.1 ((key θ).1 hθ).symm
  have h2 := hmin ⟨⟨θ.1 / 2, by linarith, by linarith [θ.2.2]⟩,
    (key _).2 (by simpa using h1.ne'), rfl⟩
  simp [unitUtility] at h2
  linarith

/-- The utility of Problem (d): the alternatives are pairs of numbers in `{1, 2, 3}`, the type is a
pair of marginal values (Börgers, p. 112). -/
def twoGoodUtility (Θ : Set (ℝ × ℝ)) (x : Fin 3 × Fin 3) (θ : Θ) : ℝ :=
  θ.1.1 * (((x.1 : ℕ) : ℝ) + 1) + θ.1.2 * (((x.2 : ℕ) : ℝ) + 1)

/-- If two comparable types value a change of the alternative equally, they are indifferent. -/
theorem HigherType.diff_eq_zero {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    {θ θ' : Θ} (h : HigherType u R θ θ') {a a' : A}
    (he : u a θ - u a' θ = u a θ' - u a' θ') : u a θ - u a' θ = 0 := by
  by_cases h1 : R a a'
  · by_cases h2 : R a' a
    · rw [he]
      exact (h.2 _ _ ⟨h1, h2⟩).2
    · exact absurd he (h.1 _ _ ⟨h1, h2⟩).ne'
  · have := h.1 _ _ (hR.strict_of_not h1)
    linarith

/-- **Problem (d)** of Section 5.11 (Börgers, p. 112), with degenerate intervals allowed: the type
space is one-dimensional with respect to some order of the alternatives if and only if both
intervals are single points. -/
theorem problem_5_d_iff {la ha lb hb : ℝ} (hla : 0 < la) (hab : la ≤ ha) (hlb : 0 < lb)
    (hbb : lb ≤ hb) :
    (∃ R : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Prop, IsCompleteTransitive R ∧
      OneDimensional (twoGoodUtility (Set.Icc la ha ×ˢ Set.Icc lb hb)) R) ↔
        la = ha ∧ lb = hb := by
  constructor
  · rintro ⟨R, hR, h1⟩
    let p : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(la, lb), ⟨le_rfl, hab⟩, le_rfl, hbb⟩
    let p₁ : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(ha, lb), ⟨hab, le_rfl⟩, le_rfl, hbb⟩
    let p₂ : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(la, hb), ⟨le_rfl, hab⟩, hbb, le_rfl⟩
    constructor
    · by_contra hne
      have hp : p ≠ p₁ := fun h => hne (congrArg (fun z => z.1.1) h)
      rcases h1 p p₁ hp with h | h
      · have := h.diff_eq_zero hR (a := (0, 1)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₁])
        simp [twoGoodUtility, p] at this
        linarith
      · have := h.diff_eq_zero hR (a := (0, 1)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₁])
        simp [twoGoodUtility, p₁] at this
        linarith
    · by_contra hne
      have hp : p ≠ p₂ := fun h => hne (congrArg (fun z => z.1.2) h)
      rcases h1 p p₂ hp with h | h
      · have := h.diff_eq_zero hR (a := (1, 0)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₂])
        simp [twoGoodUtility, p] at this
        linarith
      · have := h.diff_eq_zero hR (a := (1, 0)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₂])
        simp [twoGoodUtility, p₂] at this
        linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩, ?_⟩
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ hne
    refine absurd (Subtype.ext (Prod.ext ?_ ?_)) hne
    · exact (le_antisymm h.1.2 h.1.1).trans (le_antisymm h'.1.2 h'.1.1).symm
    · exact (le_antisymm h.2.2 h.2.1).trans (le_antisymm h'.2.2 h'.2.1).symm

/-- **Problem (d)** of Section 5.11 (Börgers, p. 112): for `0 < θ_a < θ̄_a` and `0 < θ_b < θ̄_b`, as
in the problem, the type space is one-dimensional for no values of the bounds, whatever the order of
the alternatives. -/
theorem problem_5_d {la ha lb hb : ℝ} (hla : 0 < la) (hab : la < ha) (hlb : 0 < lb) (hbb : lb < hb)
    (R : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Prop) (hR : IsCompleteTransitive R) :
    ¬ OneDimensional (twoGoodUtility (Set.Icc la ha ×ˢ Set.Icc lb hb)) R :=
  fun h => hab.ne ((problem_5_d_iff hla hab.le hlb hbb.le).1 ⟨R, hR, h⟩).1

end Borgers.IncentiveCompatibility
