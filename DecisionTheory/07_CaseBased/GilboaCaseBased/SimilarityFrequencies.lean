/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.ConcatenationAxiom

/-!
# Similarity-weighted frequencies and perspective

Gilboa, sections 20.1 to 20.3 (pp. 251-257). Formula (28) weights past successes by similarity. It
is the relative frequency for a constant similarity function and the conditional relative frequency
for the indicator of equality. For cases that consist of characteristics and an outcome, two
further axioms turn formula (∗) of Theorem 11 into (28). The last part makes the remarks on
projective geometry precise: formula (∗) maps segments onto segments, and it is the radial
projection onto the simplex of a simple average.
-/

namespace Gilboa.CaseBased

variable {Z W : Type*}

/-- **Similarity-weighted empirical frequency**, formula (28) (Gilboa, p. 252): the predicted
probability of a success for a new case with characteristics `z`. -/
noncomputable def similarityFrequency {n : ℕ} (s : Z → Z → ℝ) (x : Fin n → Z) (y : Fin n → ℝ)
    (z : Z) : ℝ :=
  (∑ i, s (x i) z * y i) / ∑ i, s (x i) z

/-- With a positive similarity function and at least one case, (28) is a probability. -/
theorem claim_20_1_probability {n : ℕ} (hn : 0 < n) {s : Z → Z → ℝ} (hs : ∀ x z, 0 < s x z)
    (x : Fin n → Z) {y : Fin n → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    0 ≤ similarityFrequency s x y z ∧ similarityFrequency s x y z ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h1 : 0 < ∑ i, s (x i) z := Finset.sum_pos (fun i _ => hs _ _) hne
  have h2 : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i => by rcases hy i with h | h <;> rw [h] <;> norm_num
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hs _ _).le (h2 i).1) h1.le, ?_⟩
  rw [similarityFrequency, div_le_one h1]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs _ _).le (h2 i).2

/-- **Constant similarity** (Gilboa, p. 252): formula (28) is the relative frequency of successes
in the whole database. -/
theorem claim_20_2_constant {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → Z) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    similarityFrequency (fun _ _ => c) x y z =
      ((Finset.univ.filter fun i => y i = 1).card : ℝ) / n := by
  have h1 : ∑ i, y i = ((Finset.univ.filter fun i => y i = 1).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hy i with h | h <;> simp [h]
  simp only [similarityFrequency, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (n : ℝ) c, mul_div_mul_left _ _ hc]

/-- **Indicator similarity** (Gilboa, p. 252): formula (28) is the relative frequency of successes
among the cases with the same characteristics. If there is no such case, both sides are quotients
with denominator zero. -/
theorem claim_20_2_indicator [DecidableEq Z] {n : ℕ} (x : Fin n → Z) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (z : Z) :
    similarityFrequency (fun a b => if a = b then 1 else 0) x y z =
      ((Finset.univ.filter fun i => x i = z ∧ y i = 1).card : ℝ) /
        ((Finset.univ.filter fun i => x i = z).card : ℝ) := by
  have h1 : ∑ i, (if x i = z then (1 : ℝ) else 0) * y i =
      ((Finset.univ.filter fun i => x i = z ∧ y i = 1).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i = z <;> rcases hy i with h | h <;> simp [h, hx]
  have h2 : ∑ i, (if x i = z then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i => x i = z).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [similarityFrequency, h1, h2]

/-- The vertices of a simplex with at least three states are not collinear. -/
theorem vertices_not_collinear [Fintype W] [DecidableEq W] (hW : 3 ≤ Fintype.card W) :
    ¬ Collinear ℝ (Set.range fun v : W => fun w : W => if w = v then (1 : ℝ) else 0) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hW
  intro h
  rw [collinear_iff_of_mem (Set.mem_range_self a)] at h
  obtain ⟨d, hd⟩ := h
  obtain ⟨k, hk⟩ := hd _ (Set.mem_range_self b)
  obtain ⟨m, hm⟩ := hd _ (Set.mem_range_self c)
  have e1 : k * d b = 1 := by simpa [hab.symm] using (congrFun hk b).symm
  have e2 : k * d c = 0 := by simpa [hac.symm, hbc.symm] using (congrFun hk c).symm
  have e3 : m * d b = 0 := by simpa [hab.symm, hbc] using (congrFun hm b).symm
  have e4 : m * d c = 1 := by simpa [hac.symm] using (congrFun hm c).symm
  have e5 : (k * d b) * (m * d c) = (k * d c) * (m * d b) := by ring
  rw [e1, e2, e3, e4] at e5
  norm_num at e5

/-- **From formula (∗) to formula (28)** (Gilboa, p. 256). A case consists of characteristics and an
outcome. Add to the conditions of Theorem 11 that a single case gives probability one to its own
outcome, and that two cases with the same characteristics and different outcomes count equally.
Together they hold if and only if beliefs are similarity-weighted frequencies, with a similarity
that depends on the characteristics only. -/
theorem claim_20_3_similarity_frequencies [Fintype W] [DecidableEq W] [Nonempty Z]
    (hW : 3 ≤ Fintype.card W) (p : CaseSeq 1 (Z × W) → ProbVector W) :
    (Invariance p ∧ Concatenation (fun D => (p D : W → ℝ)) ∧
      ¬ Collinear ℝ (Set.range fun D => (p D : W → ℝ)) ∧
      (∀ (c : Z × W) (w : W), (p ⟨[c], by simp⟩ : W → ℝ) w = if w = c.2 then 1 else 0) ∧
      ∀ (x : Z) (v w : W), v ≠ w → (p ⟨[(x, v), (x, w)], by simp⟩ : W → ℝ) v = 1 / 2) ↔
      ∃ s : Z → ℝ, (∀ x, 0 < s x) ∧ ∀ (D : CaseSeq 1 (Z × W)) (w : W), (p D : W → ℝ) w =
        (D.1.map fun c => s c.1 * if w = c.2 then 1 else 0).sum /
          (D.1.map fun c => s c.1).sum := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨q, s, _, hs, h⟩ := (theorem_11 p).mp ⟨h1, h2, h3⟩
    have hq : ∀ c w, (q c).1 w = if w = c.2 then 1 else 0 := by
      intro c w
      rw [← h4 c w, h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mul_div_cancel_left₀ _ (hs c).ne']
    have hpair : ∀ x v w, s (x, v) = s (x, w) := by
      intro x v w
      by_cases hvw : v = w
      · rw [hvw]
      · have h6 := h5 x v w hvw
        rw [h] at h6
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hq,
          hvw, ↓reduceIte, mul_one, mul_zero] at h6
        have h7 := add_pos (hs (x, v)) (hs (x, w))
        rw [div_eq_div_iff h7.ne' (by norm_num)] at h6
        linarith
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    refine ⟨fun x => s (x, v₀), fun x => hs _, fun D w => ?_⟩
    rw [h]
    simp only [hq]
    have h8 : ∀ c : Z × W, s c = s (c.1, v₀) := fun c => hpair c.1 c.2 v₀
    rw [List.map_congr_left fun c _ => by rw [h8 c], List.map_congr_left fun c _ => h8 c]
  · rintro ⟨s, hs, h⟩
    let q : Z × W → ProbVector W := fun c =>
      ⟨fun w => if w = c.2 then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩
    obtain ⟨h1, h2, h3⟩ := (theorem_11 p).mpr ⟨q, fun c => s c.1, fun hc => by
      refine vertices_not_collinear hW (hc.subset ?_)
      rintro _ ⟨v, rfl⟩
      exact ⟨(Classical.arbitrary Z, v), rfl⟩, fun c => hs _, h⟩
    refine ⟨h1, h2, h3, fun c w => ?_, fun x v w hvw => ?_⟩
    · rw [h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mul_div_cancel_left₀ _ (hs _).ne']
    · rw [h]
      have h6 := (hs x).ne'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hvw,
        ↓reduceIte, mul_one, mul_zero]
      field_simp
      norm_num

/-- Beliefs with the properties of `claim_20_3_similarity_frequencies` exist for every positive
similarity function on the characteristics. -/
theorem claim_20_3_similarity_frequencies_instance [Fintype W] [DecidableEq W] {s : Z → ℝ}
    (hs : ∀ x, 0 < s x) :
    ∃ p : CaseSeq 1 (Z × W) → ProbVector W, ∀ (D : CaseSeq 1 (Z × W)) (w : W),
      (p D : W → ℝ) w = (D.1.map fun c => s c.1 * if w = c.2 then 1 else 0).sum /
        (D.1.map fun c => s c.1).sum :=
  similarity_beliefs_exist (s := fun c : Z × W => s c.1) (fun c => hs c.1) fun c =>
    ⟨fun w => if w = c.2 then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩

/-- For two outcomes coded by zero and one, the similarity-weighted frequencies of the previous
theorem are formula (28). -/
theorem claim_20_3_formula_28 {n : ℕ} (s : Z → Z → ℝ) (z : Z) (x : Fin n → Z) (y : Fin n → Bool) :
    ((List.ofFn fun i => (x i, y i)).map fun c => s c.1 z * if true = c.2 then 1 else 0).sum /
        ((List.ofFn fun i => (x i, y i)).map fun c => s c.1 z).sum =
      similarityFrequency s x (fun i => if y i = true then 1 else 0) z := by
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, similarityFrequency, eq_comm]

/-- **Segments go to segments** (Gilboa, p. 256). A map that divides a linear map by a positive
linear functional sends the segment between two points onto the segment between their images. -/
theorem claim_20_3_projective {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (L : V →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] E) {x y : V} (hx : 0 < L x) (hy : 0 < L y) :
    (fun v => (L v)⁻¹ • F v) '' segment ℝ x y =
      segment ℝ ((L x)⁻¹ • F x) ((L y)⁻¹ • F y) := by
  ext e
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have h1 : 0 < a * L x + b * L y := by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
      · rw [← h, zero_mul, zero_add]
        exact mul_pos (by linarith) hy
    refine ⟨a * L x / (a * L x + b * L y), b * L y / (a * L x + b * L y),
      div_nonneg (mul_nonneg ha hx.le) h1.le, div_nonneg (mul_nonneg hb hy.le) h1.le, ?_, ?_⟩
    · rw [← add_div, div_self h1.ne']
    · simp only [map_add, map_smul, smul_eq_mul, smul_add, smul_smul]
      congr 2
      · field_simp
      · field_simp
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : 0 < a / L x + b / L y := by
      rcases ha.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos h hx) (div_nonneg hb hy.le)
      · rw [← h, zero_div, zero_add]
        exact div_pos (by linarith) hy
    refine ⟨(a / L x / (a / L x + b / L y)) • x + (b / L y / (a / L x + b / L y)) • y,
      ⟨_, _, div_nonneg (div_nonneg ha hx.le) h1.le, div_nonneg (div_nonneg hb hy.le) h1.le, ?_,
        rfl⟩, ?_⟩
    · rw [← add_div, div_self h1.ne']
    · have h2 : L ((a / L x / (a / L x + b / L y)) • x + (b / L y / (a / L x + b / L y)) • y) =
          (a / L x + b / L y)⁻¹ := by
        simp only [map_add, map_smul, smul_eq_mul]
        have h3 : a / L x / (a / L x + b / L y) * L x + b / L y / (a / L x + b / L y) * L y =
            (a + b) / (a / L x + b / L y) := by
          field_simp
        rw [h3, hab, one_div]
      change (L _)⁻¹ • F _ = _
      rw [h2, inv_inv]
      simp only [map_add, map_smul, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h1.ne', div_eq_mul_inv, div_eq_mul_inv]

/-- The belief given real weights on the cases, which extends formula (∗) to the convex set of
weighted databases. -/
noncomputable def weightedBelief {C E : Type*} [AddCommGroup E] [Module ℝ E] (s : C → ℝ)
    (q : C → E) (w : C →₀ ℝ) : E :=
  (Finsupp.linearCombination ℝ s w)⁻¹ • Finsupp.linearCombination ℝ (fun c => s c • q c) w

/-- Formula (∗) is the belief given the number of occurrences of each case. -/
theorem weightedBelief_database {C E : Type*} [AddCommGroup E] [Module ℝ E] (s : C → ℝ)
    (q : C → E) (l : List C) :
    weightedBelief s q (l.map fun c => Finsupp.single c (1 : ℝ)).sum = similarityAverage s q l := by
  simp only [weightedBelief, similarityAverage, map_list_sum, List.map_map, Function.comp_def,
    Finsupp.linearCombination_single, one_smul]

/-- **Formula (∗) is a projective map** (Gilboa, p. 256): it sends the segment between two weighted
databases onto the segment between the beliefs given each of them. -/
theorem claim_20_3_segments {C E : Type*} [AddCommGroup E] [Module ℝ E] {s : C → ℝ}
    (hs : ∀ c, 0 < s c) (q : C → E) {w u : C →₀ ℝ} (hw : ∀ c, 0 ≤ w c) (hw0 : w ≠ 0)
    (hu : ∀ c, 0 ≤ u c) (hu0 : u ≠ 0) :
    weightedBelief s q '' segment ℝ w u =
      segment ℝ (weightedBelief s q w) (weightedBelief s q u) := by
  have hpos : ∀ w : C →₀ ℝ, (∀ c, 0 ≤ w c) → w ≠ 0 → 0 < Finsupp.linearCombination ℝ s w := by
    intro w hw h0
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_pos (fun c hc => ?_) (Finsupp.support_nonempty_iff.mpr h0)
    exact mul_pos ((hw c).lt_of_ne (Finsupp.mem_support_iff.mp hc).symm) (hs c)
  exact claim_20_3_projective _ _ (hpos w hw hw0) (hpos u hu hu0)

/-- Projection of a vector from the origin onto the hyperplane that contains the simplex. -/
noncomputable def radialProjection [Fintype W] (x : W → ℝ) : W → ℝ := (∑ w, x w)⁻¹ • x

/-- **Frequencies viewed in perspective** (Gilboa, pp. 256-257). Stretch the vector of each case by
its similarity. Seen from the origin, each stretched vector appears at the vector of its case, and
the simple average of the stretched vectors appears at the similarity-weighted average. -/
theorem claim_20_3_perspective [Fintype W] {C : Type*} {s : C → ℝ} (hs : ∀ c, 0 < s c)
    (q : C → ProbVector W) {l : List C} (hl : l ≠ []) :
    (∀ c, radialProjection (s c • (q c).1) = (q c).1) ∧
      radialProjection ((1 / (l.length : ℝ)) • (l.map fun c => s c • (q c).1).sum) =
        similarityAverage s (fun c => (q c).1) l := by
  constructor
  · intro c
    have h1 : ∑ w, (s c • (q c).1) w = s c := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (q c).2.2, mul_one]
    rw [radialProjection, h1, smul_smul, inv_mul_cancel₀ (hs c).ne', one_smul]
  · have h1 : ∀ l : List C, ∑ w, (l.map fun c => s c • (q c).1).sum w = (l.map s).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib, ih,
          Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (q c).2.2, mul_one]
    have h2 : (0 : ℝ) < 1 / l.length :=
      one_div_pos.mpr (Nat.cast_pos.mpr (List.length_pos_iff.mpr hl))
    have h3 : ∑ w, ((1 / (l.length : ℝ)) • (l.map fun c => s c • (q c).1).sum) w =
        1 / (l.length : ℝ) * (l.map s).sum := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1]
    rw [radialProjection, h3, smul_smul, similarityAverage, mul_inv, mul_right_comm,
      inv_mul_cancel₀ h2.ne', one_mul]

end Gilboa.CaseBased
