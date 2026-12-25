/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import CESocialChoice.EuclideanProfiles
import CESocialChoice.VotingRecords

/-!
# Voting records and Euclidean or linear preferences: Theorem 11.11, Remark 11.12

Chambers and Echenique, *Revealed Preference Theory*, §11.2.2, pp. 171-172: when policy positions
are observed, a voting record `(y₁, n₁), …, (y_K, n_K)` is strongly rationalized by a Euclidean
preference iff, whenever a weighted average of the `y_k` equals the same weighted average of the
`n_k`, the weighted average of `‖y_k‖²` is less than that of `‖n_k‖²` (`theorem_11_11`). For linear
preferences the two weighted averages must never coincide (`remark_11_12`).

Records are families indexed by `k = 1, …, K` here, as in the book, because the conditions sum over
`k`. The assumption `y_k ≠ n_k` is not needed: both sides fail without it. Both results follow from
the theorem of the alternative of Chapter 1.
-/

namespace CE.SocialChoice

open CE.Foundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean preference with ideal point `b` strongly rationalizes the record `V`, p. 171:
every chosen position is strictly closer to `b` than the rejected one. -/
def EuclideanRationalizesRecord (b : E) (V : Set (E × E)) : Prop :=
  ∀ v ∈ V, ‖v.1 - b‖ < ‖v.2 - b‖

/-- The linear preference with utility `⟪p, ·⟫` strongly rationalizes the record `V`, p. 172. -/
def LinearRationalizesRecord (p : E) (V : Set (E × E)) : Prop :=
  ∀ v ∈ V, inner ℝ p v.2 < inner ℝ p v.1

omit [InnerProductSpace ℝ E] in
/-- In terms of the Euclidean preference relation: chosen positions are strictly preferred. -/
theorem euclideanRationalizesRecord_iff_strict (b : E) (V : Set (E × E)) :
    EuclideanRationalizesRecord b V ↔
      ∀ v ∈ V, StrictPart (MWG.SocialChoice.euclidPref b) v.1 v.2 :=
  forall₂_congr fun _ _ => ⟨fun h => ⟨h.le, not_le.2 h⟩, fun h => not_le.1 h.2⟩

/-- The calculation of pp. 171-172: for `λ = x - z` and `c = (x·x - z·z) / 2` the Euclidean
preference with ideal point `y` ranks `x` above `z` iff `λ·y > c`, below iff `λ·y < c`, and is
indifferent iff `λ·y = c`. -/
theorem claim_11_2_election_halfspace (x z y : E) :
    (‖x - y‖ < ‖z - y‖ ↔ (inner ℝ x x - inner ℝ z z) / 2 < inner ℝ (x - z) y) ∧
      (‖z - y‖ < ‖x - y‖ ↔ inner ℝ (x - z) y < (inner ℝ x x - inner ℝ z z) / 2) ∧
      (‖x - y‖ = ‖z - y‖ ↔ inner ℝ (x - z) y = (inner ℝ x x - inner ℝ z z) / 2) := by
  have hx : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hz : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z y + ‖y‖ ^ 2 := norm_sub_sq_real z y
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hx, hz, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- The linear functional `⟪p, ·⟫`. -/
noncomputable def innerFunctional (p : E) : E →ₗ[ℝ] ℝ := (innerₛₗ ℝ) p

/-- Its values. -/
theorem innerFunctional_apply (p x : E) : innerFunctional p x = inner ℝ p x := rfl

/-- A combination of inner products vanishes identically iff the combination of vectors is zero. -/
theorem inner_combination_eq_zero {κ : Type*} [Fintype κ] (η : κ → ℝ) (w : κ → E) :
    (∀ x, ∑ k, η k * inner ℝ (w k) x = 0) ↔ ∑ k, η k • w k = 0 := by
  have h : ∀ x, ∑ k, η k * inner ℝ (w k) x = inner ℝ (∑ k, η k • w k) x := fun x => by
    simp [sum_inner, inner_smul_left]
  simp only [h]
  exact ⟨fun h => inner_self_eq_zero.1 (h _), fun h x => by rw [h, inner_zero_left]⟩

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- The homogeneous system on p. 172: an ideal point exists iff there are `b` and `α > 0` with
`b·(y_k - n_k) - α (y_k·y_k - n_k·n_k)/2 > 0` for all `k`. -/
theorem claim_11_2_homogeneous_system (y n : κ → E) :
    (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∃ (b : E) (α : ℝ), 0 < α ∧ ∀ k,
      0 < inner ℝ b (y k - n k) - α * ((inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, 1, one_pos, fun k => ?_⟩
    have := (claim_11_2_election_halfspace _ _ _).1.1 (hb k)
    rw [real_inner_comm b (y k - n k)] at this
    linarith
  · rintro ⟨b, α, hα, hb⟩
    refine ⟨α⁻¹ • b, fun k => (claim_11_2_election_halfspace _ _ _).1.2 ?_⟩
    rw [inner_smul_right, real_inner_comm b (y k - n k), inv_mul_eq_div, lt_div_iff₀ hα]
    linarith [hb k]

/-- **Theorem 11.11** for records indexed by any finite set, in any real inner product space. -/
theorem euclidean_record_iff (y n : κ → E) :
    (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∀ lam : κ → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
      ∑ k, lam k • y k = ∑ k, lam k • n k →
        ∑ k, lam k * inner ℝ (y k) (y k) < ∑ k, lam k * inner ℝ (n k) (n k) := by
  have hsub : ∀ lam : κ → ℝ, ∑ k, lam k • y k = ∑ k, lam k • n k ↔
      ∑ k, lam k • (y k - n k) = 0 := fun lam => by
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have hval : ∀ lam : κ → ℝ,
      ∑ k, lam k * ((inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) =
        (∑ k, lam k * inner ℝ (y k) (y k) - ∑ k, lam k * inner ℝ (n k) (n k)) / 2 := fun lam => by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have key := motzkin_functional_affine (K := ℝ) (V := E) (fun k => innerFunctional (y k - n k))
    (fun l : Empty => l.elim) (fun l : Empty => l.elim)
    (fun k => (inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2) (fun l => l.elim) fun l => l.elim
  simp only [innerFunctional_apply, IsEmpty.forall_iff, and_true, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, true_and, hval, inner_combination_eq_zero] at key
  have h1 : (∃ b, ∀ k, ‖y k - b‖ < ‖n k - b‖) ↔ ∃ b, ∀ k,
      (inner ℝ (y k) (y k) - inner ℝ (n k) (n k)) / 2 < inner ℝ (y k - n k) b :=
    exists_congr fun b => forall_congr' fun k => (claim_11_2_election_halfspace _ _ _).1
  rw [h1, key]
  constructor
  · intro h lam hlam hs he
    by_contra hlt
    refine h ⟨lam, fun l => l.elim, fun l => l.elim, hlam, (hsub lam).1 he, Or.inr ⟨?_, ?_⟩⟩
    · by_contra hz
      push Not at hz
      have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hz k
      linarith
    · linarith [not_lt.1 hlt]
  · rintro h ⟨η, -, -, hη, h0, hs⟩
    have hle : ∑ k, η k * inner ℝ (n k) (n k) ≤ ∑ k, η k * inner ℝ (y k) (y k) := by
      rcases hs with hs | ⟨-, hs⟩ <;> linarith
    have hpos : 0 < ∑ k, η k := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hη k) fun h00 => ?_
      have hz : ∀ k, η k = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hη k).1 h00.symm k (Finset.mem_univ k)
      rcases hs with hs | ⟨⟨k, hk⟩, -⟩
      · simp [hz] at hs
      · exact hk.ne' (hz k)
    have h2 := h (fun k => (∑ k, η k)⁻¹ * η k) (fun k => mul_nonneg (inv_pos.2 hpos).le (hη k))
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne'])
      (by simp only [mul_smul, ← Finset.smul_sum, (hsub η).2 h0])
    simp only [mul_assoc, ← Finset.mul_sum] at h2
    exact absurd ((mul_lt_mul_iff_right₀ (inv_pos.2 hpos)).1 h2) (not_lt.2 hle)

/-- **Theorem 11.11** (Chambers-Echenique, p. 171). The voting record `(y₁, n₁), …, (y_K, n_K)` in
`ℝᵈ` is strongly rationalized by a Euclidean preference iff for all weights `λ ≥ 0` with sum `1`,
`∑ λ_k y_k = ∑ λ_k n_k` implies `∑ λ_k (y_k · y_k) < ∑ λ_k (n_k · n_k)`. -/
theorem theorem_11_11 {d K : ℕ} (y n : Fin K → PolicySpace d) :
    (∃ b, EuclideanRationalizesRecord b (Set.range fun k => (y k, n k))) ↔
      ∀ lam : Fin K → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
        ∑ k, lam k • y k = ∑ k, lam k • n k →
          ∑ k, lam k * inner ℝ (y k) (y k) < ∑ k, lam k * inner ℝ (n k) (n k) := by
  rw [← euclidean_record_iff]
  simp only [EuclideanRationalizesRecord, Set.forall_mem_range]

/-- **Remark 11.12**, first sentence, for records indexed by any finite set in any real inner
product space. -/
theorem linear_record_iff (y n : κ → E) :
    (∃ p : E, ∀ k, inner ℝ p (n k) < inner ℝ p (y k)) ↔ ∀ lam : κ → ℝ, (∀ k, 0 ≤ lam k) →
      ∑ k, lam k = 1 → ∑ k, lam k • y k ≠ ∑ k, lam k • n k := by
  constructor
  · rintro ⟨p, hp⟩ lam hlam hs he
    have h1 : ∑ k, lam k * (inner ℝ p (y k) - inner ℝ p (n k)) = 0 := by
      have := congrArg (inner ℝ p) he
      simp only [inner_sum, inner_smul_right] at this
      simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hlam k) (sub_pos.2 (hp k)).le).1 h1
    have h3 : ∀ k, lam k = 0 := fun k =>
      (mul_eq_zero.1 (h2 k (Finset.mem_univ k))).resolve_right (sub_pos.2 (hp k)).ne'
    simp [h3] at hs
  · intro h
    have key := motzkin_functional (K := ℝ) (V := E) (fun k => innerFunctional (y k - n k))
      (fun l : Empty => l.elim) (fun l : Empty => l.elim)
    simp only [innerFunctional_apply, IsEmpty.forall_iff, and_true, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, true_and, inner_combination_eq_zero] at key
    obtain ⟨p, hp⟩ := key.2 (by
      rintro ⟨η, -, -, hη, ⟨k₀, hk₀⟩, h0⟩
      have hpos : 0 < ∑ k, η k := Finset.sum_pos' (fun k _ => hη k) ⟨k₀, Finset.mem_univ _, hk₀⟩
      refine h (fun k => (∑ k, η k)⁻¹ * η k) (fun k => mul_nonneg (inv_pos.2 hpos).le (hη k))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']) ?_
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
      simp only [mul_smul, ← Finset.smul_sum, h0])
    refine ⟨p, fun k => ?_⟩
    have := hp k
    rw [real_inner_comm, inner_sub_right] at this
    linarith

/-- **Remark 11.12** (Chambers-Echenique, p. 172). The voting record is strongly rationalized by a
linear preference iff `∑ λ_k y_k ≠ ∑ λ_k n_k` for all weights `λ ≥ 0` with sum `1`. -/
theorem remark_11_12 {d K : ℕ} (y n : Fin K → PolicySpace d) :
    (∃ p, LinearRationalizesRecord p (Set.range fun k => (y k, n k))) ↔
      ∀ lam : Fin K → ℝ, (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
        ∑ k, lam k • y k ≠ ∑ k, lam k • n k := by
  rw [← linear_record_iff]
  simp only [LinearRationalizesRecord, Set.forall_mem_range]

/-- **Remark 11.12**: a linear preference is like a Euclidean preference with an ideal point at
infinity. If `⟪p, ·⟫` strongly rationalizes a finite record, so do the Euclidean preferences with
ideal points `t p` for all large `t`. -/
theorem remark_11_12_ideal_point_at_infinity {V : Set (E × E)} (hV : V.Finite) {p : E}
    (hp : LinearRationalizesRecord p V) :
    ∀ᶠ t : ℝ in Filter.atTop, EuclideanRationalizesRecord (t • p) V := by
  refine (Filter.eventually_all_finite hV).2 fun v hv => ?_
  have h : 0 < inner ℝ (v.1 - v.2) p := by
    rw [inner_sub_left, real_inner_comm, real_inner_comm p v.2]
    exact sub_pos.2 (hp v hv)
  filter_upwards [Filter.eventually_gt_atTop
    ((inner ℝ v.1 v.1 - inner ℝ v.2 v.2) / 2 / inner ℝ (v.1 - v.2) p)] with t ht
  rw [(claim_11_2_election_halfspace _ _ _).1, inner_smul_right]
  exact (div_lt_iff₀ h).1 ht

/-- **Remark 11.12**: Euclidean rationalizability is weaker than linear rationalizability. -/
theorem remark_11_12_weaker {V : Set (E × E)} (hV : V.Finite)
    (h : ∃ p, LinearRationalizesRecord p V) : ∃ b, EuclideanRationalizesRecord b V :=
  let ⟨_, hp⟩ := h
  let ⟨t, ht⟩ := (remark_11_12_ideal_point_at_infinity hV hp).exists
  ⟨t • _, ht⟩

/-- **Remark 11.12**: it is strictly weaker. In every dimension `d ≥ 1` some voting record is
strongly rationalized by a Euclidean but by no linear preference: the ideal point `0` beats a point
and its negative. -/
theorem remark_11_12_strictly_weaker {d : ℕ} (hd : 1 ≤ d) :
    ∃ V : Set (PolicySpace d × PolicySpace d), IsVotingRecord V ∧
      (∃ b, EuclideanRationalizesRecord b V) ∧ ¬ ∃ p, LinearRationalizesRecord p V := by
  let e : PolicySpace d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  refine ⟨{(0, e), (0, -e)}, ⟨Set.toFinite _, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · rintro v (rfl | rfl)
    · exact he0.symm
    · exact fun h => he0 (neg_eq_zero.1 h.symm)
  · rintro v (rfl | rfl) <;> simp [he]
  · rintro ⟨p, hp⟩
    have h1 := hp (0, e) (by simp)
    have h2 := hp (0, -e) (by simp)
    simp only [inner_zero_right, inner_neg_right] at h1 h2
    linarith

/-- **Remark 11.12**, last sentence: with indifference in the data the comparison breaks down. In
the plane, "`(0,1)` is better than `(0,0)`, and `(0,0)`, `(1,0)`, `(2,0)` are indifferent" is
generated by a linear preference and by no Euclidean preference. -/
theorem remark_11_12_indifference : ∃ a b c e : PolicySpace 2,
    (∃ p : PolicySpace 2, inner ℝ p a < inner ℝ p e ∧ inner ℝ p a = inner ℝ p b ∧
      inner ℝ p b = inner ℝ p c) ∧
      ¬ ∃ y : PolicySpace 2, ‖e - y‖ < ‖a - y‖ ∧ ‖a - y‖ = ‖b - y‖ ∧ ‖b - y‖ = ‖c - y‖ := by
  refine ⟨!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[0, 1], ⟨!₂[0, 1], ?_⟩, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rintro ⟨y, -, h1, h2⟩
    rw [(claim_11_2_election_halfspace _ _ _).2.2] at h1 h2
    simp only [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
    simp at h1 h2
    linarith

end CE.SocialChoice
