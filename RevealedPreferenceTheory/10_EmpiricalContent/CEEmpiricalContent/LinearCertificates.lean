/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import CEFoundations.OrderPairs
import CEFoundations.Supergradients
import CEFoundations.UtilityRepresentation
import CEAbstractChoice.Satisficing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Revealed preference tests from the theorem of the alternative

Chambers and Echenique, *Revealed Preference Theory*, Section 12.1 (pp. 175-180): the restated
Integer-Real Farkas Lemma, the linear system from the first-order conditions of the consumer,
and the derivation of acyclicity, congruence and the weak axiom from integer certificates.

The proofs from certificates follow the book: a certificate is a circulation on the graph of the
revealed preference comparisons, and a circulation yields a cycle through each of its arcs
(`circulation_cycle`).
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation Matrix

/-- **Lemma 1.13 as restated in Section 12.1** (Chambers-Echenique, pp. 175-176): for rational
vectors `Aᵢ`, there is a real `y` with `Aᵢ · y > 0` for all `i` iff `∑ zᵢ Aᵢ ≠ 0` for all vectors
`z ≠ 0` of nonnegative integers. It is the case without weak inequalities of Lemma 1.13. -/
theorem lemma_1_13_restated {M K : ℕ} (A : Fin M → Fin K → ℚ) :
    (∃ y : Fin K → ℝ, ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y) ↔
      ∀ z : Fin M → ℤ, (∀ i, 0 ≤ z i) → z ≠ 0 → (fun k => ∑ i, (z i : ℚ) * A i k) ≠ 0 := by
  have h := lemma_1_13 0 A
  simp only [Nat.not_lt_zero, false_implies, implies_true, true_and, Nat.zero_le, true_implies,
    Finset.filter_true] at h
  have hpos : ∀ z : Fin M → ℤ, (∀ i, 0 ≤ z i) → (0 < ∑ i, z i ↔ z ≠ 0) := by
    intro z hz
    rw [(Finset.sum_nonneg fun i _ => hz i).lt_iff_ne, ne_comm, not_iff_not,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz i]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => congrFun h i⟩
  rw [xor_iff_iff_not] at h
  rw [h]
  constructor
  · exact fun hn z hz hne h0 => hn ⟨z, hz, congrFun h0, (hpos z hz).2 hne⟩
  · rintro hn ⟨z, hz, h0, h1⟩
    exact hn z hz ((hpos z hz).1 h1) (funext h0)

/-- A single vector `z` shows that the system has no solution (p. 176), and no solution of the
existential system can exist together with it. -/
theorem claim_12_1_single_certificate {M K : ℕ} (A : Fin M → Fin K → ℚ) (z : Fin M → ℤ)
    (hz : ∀ i, 0 ≤ z i) (hne : z ≠ 0) (h0 : (fun k => ∑ i, (z i : ℚ) * A i k) = 0) :
    ¬ ∃ y : Fin K → ℝ, ∀ i, 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y :=
  fun h => (lemma_1_13_restated A).1 h z hz hne h0

/-! ### First-order conditions (p. 177) -/

variable {κ : Type*} [Fintype κ]

/-- The first-order condition (12.1), p. 177: if `x`, with all coordinates positive, maximizes `u`
on the budget `{y ≥ 0 : p · y ≤ p · x}` with `p ≠ 0`, and `u` is differentiable at `x`, then the
gradient of `u` at `x` is `λ p` for some `λ ≥ 0`. -/
theorem claim_12_1_first_order_condition [DecidableEq κ] {u : (κ → ℝ) → ℝ} {x p : κ → ℝ}
    (hx : ∀ i, 0 < x i) (hp : p ≠ 0) (hd : DifferentiableAt ℝ u x)
    (hmax : ∀ y : κ → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (fun i => fderiv ℝ u x (Pi.single i 1)) = lam • p := by
  let B : Set (κ → ℝ) := {y | 0 ≤ y ∧ p ⬝ᵥ y ≤ p ⬝ᵥ x}
  have hB : Convex ℝ B := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ s t hs ht hst
    refine ⟨add_nonneg (smul_nonneg hs ha) (smul_nonneg ht hb), ?_⟩
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc s * (p ⬝ᵥ a) + t * (p ⬝ᵥ b) ≤ s * (p ⬝ᵥ x) + t * (p ⬝ᵥ x) :=
          add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)
      _ = p ⬝ᵥ x := by rw [← add_mul, hst, one_mul]
  have hxB : x ∈ B := ⟨fun i => (hx i).le, le_rfl⟩
  have hloc : IsLocalMaxOn u B x := Filter.eventually_inf_principal.2
    (Filter.Eventually.of_forall fun y hy => hmax y hy.1 hy.2)
  -- directions that do not raise expenditure do not raise utility
  have key : ∀ d : κ → ℝ, p ⬝ᵥ d ≤ 0 → fderiv ℝ u x d ≤ 0 := by
    intro d hpd
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 ≤ x i + ε * d i := by
      rw [Filter.eventually_all]
      intro i
      have hc : Filter.Tendsto (fun ε : ℝ => x i + ε * d i) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (x i + 0 * d i)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds (hx i))).mono fun _ h => h.le
    obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    have h2' : 0 < ε := h2
    have hy : x + ε • d ∈ B := by
      refine ⟨h1, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
    have h3 := hloc.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (hB.segment_subset hxB hy))
    rw [map_smul, smul_eq_mul] at h3
    exact nonpos_of_mul_nonpos_right h3 h2'
  have hpp : 0 < p ⬝ᵥ p := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hp ?_
    exact dotProduct_self_eq_zero.1 h.symm
  refine ⟨fderiv ℝ u x p / (p ⬝ᵥ p), div_nonneg ?_ hpp.le, ?_⟩
  · have := key (-p) (by rw [dotProduct_neg]; linarith)
    rw [map_neg] at this
    linarith
  · funext i
    let d : κ → ℝ := Pi.single i 1 - (p i / (p ⬝ᵥ p)) • p
    have hd0 : p ⬝ᵥ d = 0 := by
      simp only [d]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
        div_mul_cancel₀ _ hpp.ne', sub_self]
    have h1 := key d hd0.le
    have h2 := key (-d) (by rw [dotProduct_neg, hd0, neg_zero])
    rw [map_neg] at h2
    have h3 : fderiv ℝ u x d = 0 := by linarith
    simp only [d] at h3
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
    rw [h3, Pi.smul_apply, smul_eq_mul]
    ring

/-- The equality (12.1) needs a consumption bundle with positive coordinates: `u(x) = x₁` is
smooth and concave, `(1, 0)` maximizes it at prices `(1, 1)`, and the gradient `(1, 0)` is not a
multiple of the price vector. -/
theorem claim_12_1_first_order_corner : ∃ (u : (Fin 2 → ℝ) → ℝ) (x p : Fin 2 → ℝ),
    ConcaveOn ℝ Set.univ u ∧ Differentiable ℝ u ∧ (∀ i, 0 < p i) ∧ 0 ≤ x ∧
      (∀ y : Fin 2 → ℝ, 0 ≤ y → p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) ∧
        ¬ ∃ lam : ℝ, (fun i => fderiv ℝ u x (Pi.single i 1)) = lam • p := by
  have hf : ∀ x : Fin 2 → ℝ, HasFDerivAt (fun x : Fin 2 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    fun x => hasFDerivAt_apply 0 x
  refine ⟨fun x => x 0, ![1, 0], ![1, 1], ⟨convex_univ, fun a _ b _ s t _ _ _ => le_rfl⟩,
    fun x => (hf x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · intro y hy h
    have h1 : 0 ≤ y 1 := hy 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      mul_zero, add_zero, mul_one] at h
    change y 0 ≤ 1
    linarith
  · rintro ⟨lam, h⟩
    rw [(hf _).fderiv] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    linarith

/-- The linear system of Afriat's Theorem from (12.1) and (12.2), p. 177: if a concave and
differentiable `u` is maximized at each observed `xᵏ ≫ 0` on its budget, then `Uᵏ = u(xᵏ)` and the
multipliers `λᵏ ≥ 0` satisfy `Uˡ - Uᵏ ≤ λᵏ pᵏ · (xˡ - xᵏ)`. -/
theorem claim_12_1_afriat_system {ι : Type*} {u : (κ → ℝ) → ℝ} {x p : ι → κ → ℝ}
    (hu : ConcaveOn ℝ {y : κ → ℝ | 0 ≤ y} u) (hd : ∀ k, DifferentiableAt ℝ u (x k))
    (hx : ∀ k i, 0 < x k i) (hp : ∀ k, p k ≠ 0)
    (hmax : ∀ k, ∀ y : κ → ℝ, 0 ≤ y → p k ⬝ᵥ y ≤ p k ⬝ᵥ x k → u y ≤ u (x k)) :
    ∃ lam : ι → ℝ, (∀ k, 0 ≤ lam k) ∧
      ∀ k l, u (x l) - u (x k) ≤ lam k * (p k ⬝ᵥ (x l - x k)) := by
  classical
  choose lam h0 h1 using fun k => claim_12_1_first_order_condition (hx k) (hp k) (hd k) (hmax k)
  refine ⟨lam, h0, fun k l => ?_⟩
  have hint : x k ∈ interior {y : κ → ℝ | 0 ≤ y} := by
    rw [mem_interior_iff_mem_nhds]
    have : ∀ᶠ y in nhds (x k), ∀ i, 0 < y i := Filter.eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (x k)).eventually (lt_mem_nhds (hx k i))
    exact this.mono fun y hy i => (hy i).le
  have hmem : (fun i => fderiv ℝ u (x k) (Pi.single i 1)) ∈
      superdifferential {y : κ → ℝ | 0 ≤ y} u (x k) := by
    rw [claim_1_4_superdifferential_differentiable hu hint (hd k)]
    rfl
  rw [h1 k] at hmem
  have := hmem (x l) fun i => (hx l i).le
  rw [smul_dotProduct, smul_eq_mul] at this
  linarith

/-- The hypotheses of `claim_12_1_afriat_system` are satisfied by `u(x) = x₁ + x₂`, the prices
`(1, 1)` and the bundles `(1, 2)` and `(2, 1)`. -/
theorem claim_12_1_afriat_instance : ∃ (u : (Fin 2 → ℝ) → ℝ) (x p : Fin 2 → Fin 2 → ℝ),
    ConcaveOn ℝ {y : Fin 2 → ℝ | 0 ≤ y} u ∧ (∀ k, DifferentiableAt ℝ u (x k)) ∧
      (∀ k i, 0 < x k i) ∧ (∀ k, p k ≠ 0) ∧ x 0 ≠ x 1 ∧
        ∀ k, ∀ y : Fin 2 → ℝ, 0 ≤ y → p k ⬝ᵥ y ≤ p k ⬝ᵥ x k → u y ≤ u (x k) := by
  refine ⟨fun y => y 0 + y 1, ![![1, 2], ![2, 1]], fun _ _ => 1, ⟨convex_Ici 0, ?_⟩,
    fun k => by fun_prop, ?_, fun k h => one_ne_zero (congrFun h 0), ?_, ?_⟩
  · intro a _ b _ s t _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro k i
    fin_cases k <;> fin_cases i <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro k y _ h
    simpa [dotProduct, Fin.sum_univ_two] using h

/-! ### Circulations and cycles -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The row `1ₓ - 1_y` of the matrix `B` (p. 178). -/
def rankRow (x y : X) : X → ℚ := Pi.single x 1 - Pi.single y 1

theorem rankRow_dotProduct (x y : X) (u : X → ℚ) : u ⬝ᵥ rankRow x y = u x - u y := by
  unfold rankRow
  rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]

theorem rankRow_dotProduct_real (x y : X) (u : X → ℝ) :
    (fun k => (rankRow x y k : ℝ)) ⬝ᵥ u = u x - u y := by
  have : (fun k => (rankRow x y k : ℝ)) = Pi.single x 1 - Pi.single y 1 := by
    funext k
    simp only [rankRow, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [this, sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]

omit [Fintype X] in
/-- The argument of p. 179: nonnegative weights `w` on the arcs `src i → tgt i` with
`∑ wᵢ (1_{src i} - 1_{tgt i}) = 0` have, for every arc of positive weight, a path of arcs of
positive weight from its end back to its start. -/
theorem circulation_cycle [Finite X] {ι : Type*} [Fintype ι] (src tgt : ι → X) (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ a, ∑ i, w i * rankRow (src i) (tgt i) a = 0) (i₀ : ι)
    (h₀ : 0 < w i₀) :
    ReflTransGen (fun a b => ∃ i, 0 < w i ∧ src i = a ∧ tgt i = b) (tgt i₀) (src i₀) := by
  classical
  have := Fintype.ofFinite X
  let r : X → X → Prop := fun a b => ∃ i, 0 < w i ∧ src i = a ∧ tgt i = b
  let u : X → ℚ := fun a => if ReflTransGen r (tgt i₀) a then 1 else 0
  have h1 : ∑ i, w i * (u (tgt i) - u (src i)) = 0 := by
    have : ∑ a, u a * ∑ i, w i * rankRow (src i) (tgt i) a = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]
    simp_rw [Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := rankRow_dotProduct (src i) (tgt i) u
    unfold dotProduct at h2
    calc -(w i * (u (tgt i) - u (src i))) = w i * (u (src i) - u (tgt i)) := by ring
      _ = w i * ∑ a, u a * rankRow (src i) (tgt i) a := by rw [h2]
      _ = ∑ a, u a * (w i * rankRow (src i) (tgt i) a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ w i * (u (tgt i) - u (src i)) := by
    intro i _
    rcases (hw i).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]
    · refine mul_nonneg (hw i) (sub_nonneg.2 ?_)
      by_cases h3 : ReflTransGen r (tgt i₀) (src i)
      · have h4 : ReflTransGen r (tgt i₀) (tgt i) := h3.tail ⟨i, h2, rfl, rfl⟩
        simp [u, h3, h4]
      · simp only [u, h3, ↓reduceIte]
        split_ifs <;> simp
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h1 i₀ (Finset.mem_univ _)
  have h6 : u (tgt i₀) = 1 := by simp [u, ReflTransGen.refl]
  rcases mul_eq_zero.1 h5 with h7 | h7
  · exact absurd h7 h₀.ne'
  · by_contra h8
    have h9 : u (src i₀) = 0 := by
      have : ¬ ReflTransGen r (tgt i₀) (src i₀) := h8
      simp [u, this]
    rw [h6, h9] at h7
    norm_num at h7

open Classical in
/-- A certificate against a utility function (pp. 178-179): nonnegative integer weights on the
rows of the strict and of the weak comparisons, not all zero on the strict ones, whose weighted
sum of rows vanishes. -/
def RankCertificate (R P : X → X → Prop) : Prop :=
  ∃ (η : {e : X × X // P e.1 e.2} → ℕ) (μ : {e : X × X // R e.1 e.2} → ℕ), (∃ i, 0 < η i) ∧
    ∀ a, ∑ i, (η i : ℚ) * rankRow i.1.1 i.1.2 a + ∑ j, (μ j : ℚ) * rankRow j.1.1 j.1.2 a = 0

/-- The theorem of the alternative for utility functions (pp. 178-179): there is `u` with
`u(x) ≥ u(y)` for weak and `u(x) > u(y)` for strict comparisons iff there is no certificate. -/
theorem claim_12_1_utility_iff_no_certificate (R P : X → X → Prop) :
    (∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x) ↔
      ¬ RankCertificate R P := by
  classical
  have h := integer_alternative ℝ (fun i : {e : X × X // P e.1 e.2} => rankRow i.1.1 i.1.2)
    (fun j : {e : X × X // R e.1 e.2} => rankRow j.1.1 j.1.2) (fun l : Empty => l.elim)
  simp only [rankRow_dotProduct_real, sub_pos, sub_nonneg, IsEmpty.forall_iff, and_true,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  constructor
  · rintro ⟨u, hR, hP⟩ ⟨η, μ, h1, h2⟩
    refine h.1 ⟨u, fun i => hP _ _ i.2, fun j => hR _ _ j.2⟩ ⟨η, μ, fun l => l.elim, h1, ?_⟩
    intro a
    convert h2 a
  · intro hn
    obtain ⟨u, hP, hR⟩ := h.2 (by
      rintro ⟨η, μ, -, h1, h2⟩
      refine hn ⟨η, μ, h1, fun a => ?_⟩
      convert h2 a)
    exact ⟨u, fun x y hxy => hR ⟨(x, y), hxy⟩, fun x y hxy => hP ⟨(x, y), hxy⟩⟩

/-- A certificate is a cycle of revealed preference (p. 179): there is a certificate iff the order
pair is not acyclic. -/
theorem claim_12_1_certificate_iff_cycle {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    RankCertificate R P ↔ ¬ AcyclicPair R P := by
  classical
  constructor
  · rintro ⟨η, μ, ⟨i₀, hi₀⟩, h⟩ hac
    have h1 := circulation_cycle
      (Sum.elim (fun i : {e : X × X // P e.1 e.2} => i.1.1)
        fun j : {e : X × X // R e.1 e.2} => j.1.1)
      (Sum.elim (fun i => i.1.2) fun j => j.1.2)
      (Sum.elim (fun i => (η i : ℚ)) fun j => (μ j : ℚ)) (by
        rintro (i | j)
        · exact Nat.cast_nonneg _
        · exact Nat.cast_nonneg _) (fun a => by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        convert h a) (.inl i₀) (by
        simp only [Sum.elim_inl]
        exact_mod_cast hi₀)
    refine hac _ _ (ReflTransGen.mono ?_ _ _ h1) i₀.2
    rintro a b ⟨i | j, -, rfl, rfl⟩
    · exact hRP _ _ i.2
    · exact j.2
  · intro hac
    by_contra hn
    obtain ⟨u, hR, hP⟩ := (claim_12_1_utility_iff_no_certificate R P).2 hn
    have hmono : ∀ x y, ReflTransGen R x y → u y ≤ u x := by
      intro x y hxy
      induction hxy with
      | refl => exact le_rfl
      | tail _ h ih => exact (hR _ _ h).trans ih
    exact hac fun x y hxy hyx => absurd (hP y x hyx) (hmono x y hxy).not_gt

omit [Fintype X] [DecidableEq X] in
/-- The basic example (pp. 178-179): observed strict comparisons `≻` on a finite set have a
utility function iff `≻` has no cycles. -/
theorem claim_12_1_strict_utility [Finite X] (P : X → X → Prop) :
    (∃ u : X → ℝ, ∀ x y, P x y → u y < u x) ↔ AcyclicRel P := by
  classical
  have := Fintype.ofFinite X
  have h := (claim_12_1_utility_iff_no_certificate P P).trans
    (not_iff_not.2 (claim_12_1_certificate_iff_cycle (R := P) (P := P) fun _ _ h => h))
  rw [not_not] at h
  exact ⟨fun ⟨u, hu⟩ => h.1 ⟨u, fun x y hxy => (hu x y hxy).le, hu⟩,
    fun hP => (h.2 hP).imp fun u hu => hu.2⟩

omit [Fintype X] [DecidableEq X] in
/-- Weak and strict comparisons (p. 179): a utility function exists iff the pair is acyclic. -/
theorem claim_12_1_utility_iff_acyclic [Finite X] {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    (∃ u : X → ℝ, (∀ x y, R x y → u y ≤ u x) ∧ ∀ x y, P x y → u y < u x) ↔ AcyclicPair R P := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_utility_iff_no_certificate, claim_12_1_certificate_iff_cycle hRP, not_not]

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.6 from certificates** (p. 179), for a finite set of alternatives: a preference
relation strongly rationalizes `c` iff a utility function respects the revealed preference pair,
iff `c` is congruent. -/
theorem claim_12_1_theorem_2_6 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, IsPreference R ∧ c.StronglyRationalizes R) ↔ ∃ u : X → ℝ,
      (∀ x y, c.Revealed x y → u y ≤ u x) ∧ ∀ x y, c.StrictlyRevealed x y → u y < u x) ∧
      ((∃ u : X → ℝ, (∀ x y, c.Revealed x y → u y ≤ u x) ∧
        ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔ c.Congruent) := by
  classical
  have := Fintype.ofFinite X
  have h := claim_12_1_utility_iff_acyclic c.revealed_isOrderPair
  exact ⟨(theorem_2_6 c).trans h.symm, h⟩

omit [Fintype X] [DecidableEq X] in
/-- The universal form of the test (p. 180): a utility function exists iff for all `x₁, …, x_L` it
is not the case that `xᵢ ≽ᶜ xᵢ₊₁` for `i < L` and `x_L ≻ᶜ x₁`. -/
theorem claim_12_1_universal_form [Finite X] (c : ChoiceFunction X) :
    (∃ u : X → ℝ, (∀ x y, c.Revealed x y → u y ≤ u x) ∧
      ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔
      ∀ (L : ℕ) (x : ℕ → X), 1 ≤ L → ¬ ((∀ i, i + 1 < L → c.Revealed (x i) (x (i + 1))) ∧
        c.StrictlyRevealed (x (L - 1)) (x 0)) := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_utility_iff_acyclic c.revealed_isOrderPair, claim_1_3_acyclic_iff_no_cycle]
  exact ⟨fun h L x hL hx => h ⟨L, x, hL, hx⟩, fun h ⟨L, x, hL, hx⟩ => h L x hL hx⟩

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.16 from certificates** (p. 180): satisficing by a preference relation is the
existence of `u` with `u(x) > u(y)` whenever `x ≻ᶜ y`, that is, the acyclicity of `≻ᶜ`. -/
theorem claim_12_1_theorem_2_16 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, IsPreference R ∧ c.SatisficingRationalizes R) ↔
      ∃ u : X → ℝ, ∀ x y, c.StrictlyRevealed x y → u y < u x) ∧
      ((∃ u : X → ℝ, ∀ x y, c.StrictlyRevealed x y → u y < u x) ↔
        AcyclicRel c.StrictlyRevealed) := by
  classical
  have := Fintype.ofFinite X
  have h := claim_12_1_strict_utility c.StrictlyRevealed
  exact ⟨(theorem_2_16_preference_iff c).trans h.symm, h⟩

/-! ### Skew-symmetric functions on pairs -/

/-- The row `1_{(x, y)}` (p. 179). -/
def pairRow (x y : X) : X × X → ℚ := Pi.single (x, y) 1

theorem pairRow_dotProduct_real (x y : X) (φ : X × X → ℝ) :
    (fun k => (pairRow x y k : ℝ)) ⬝ᵥ φ = φ (x, y) := by
  have : (fun k => (pairRow x y k : ℝ)) = Pi.single (x, y) 1 := by
    funext k
    simp only [pairRow, Pi.single_apply]
    split_ifs <;> simp
  rw [this, single_dotProduct, one_mul]

open Classical in
/-- A certificate against a function `φ` with `φ(x, y) = -φ(y, x)` (p. 179): weights on the rows
`1_{(x,y)}` of the comparisons and on the rows `1_{(x,y)} + 1_{(y,x)}` of the equations. -/
def SkewCertificate (R P : X → X → Prop) : Prop :=
  ∃ (η : {e : X × X // P e.1 e.2} → ℕ) (μ : {e : X × X // R e.1 e.2} → ℕ) (ν : X × X → ℤ),
    (∃ i, 0 < η i) ∧ ∀ a, ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 a +
      ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a +
        ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) a = 0

/-- The theorem of the alternative for the system of p. 179. -/
theorem claim_12_1_skew_iff_no_certificate (R P : X → X → Prop) :
    (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ (∀ x y, R x y → 0 ≤ φ (x, y)) ∧
      ∀ x y, P x y → 0 < φ (x, y)) ↔ ¬ SkewCertificate R P := by
  classical
  have h := integer_alternative ℝ (fun i : {e : X × X // P e.1 e.2} => pairRow i.1.1 i.1.2)
    (fun j : {e : X × X // R e.1 e.2} => pairRow j.1.1 j.1.2)
    (fun l : X × X => pairRow l.1 l.2 + pairRow l.2 l.1)
  have h3 : ∀ (l : X × X) (φ : X × X → ℝ),
      (fun k => (((pairRow l.1 l.2 + pairRow l.2 l.1) k : ℚ) : ℝ)) ⬝ᵥ φ =
        φ (l.1, l.2) + φ (l.2, l.1) := by
    intro l φ
    have : (fun k => (((pairRow l.1 l.2 + pairRow l.2 l.1) k : ℚ) : ℝ)) =
        (fun k => (pairRow l.1 l.2 k : ℝ)) + fun k => (pairRow l.2 l.1 k : ℝ) := by
      funext k
      simp
    rw [this, add_dotProduct, pairRow_dotProduct_real, pairRow_dotProduct_real]
  simp only [pairRow_dotProduct_real, h3] at h
  constructor
  · rintro ⟨φ, hs, hR, hP⟩ ⟨η, μ, ν, h1, h2⟩
    refine h.1 ⟨φ, fun i => hP _ _ i.2, fun j => hR _ _ j.2, fun l => ?_⟩ ⟨η, μ, ν, h1, ?_⟩
    · rw [hs, neg_add_cancel]
    · intro a
      convert h2 a
  · intro hn
    obtain ⟨φ, hP, hR, hs⟩ := h.2 (by
      rintro ⟨η, μ, ν, h1, h2⟩
      refine hn ⟨η, μ, ν, h1, fun a => ?_⟩
      convert h2 a)
    exact ⟨φ, fun x y => eq_neg_of_add_eq_zero_left (hs (x, y)),
      fun x y hxy => hR ⟨(x, y), hxy⟩, fun x y hxy => hP ⟨(x, y), hxy⟩⟩

omit [Fintype X] in
/-- The weights of a family of comparisons add up, at a pair `a`, to a nonnegative number that is
positive only if `a` is one of the comparisons. -/
theorem pairWeight_facts {R : X → X → Prop} [Fintype {e : X × X // R e.1 e.2}]
    (μ : {e : X × X // R e.1 e.2} → ℕ) (a : X × X) :
    0 ≤ ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a ∧
      (0 < ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a → R a.1 a.2) ∧
        ∀ j, j.1 = a → 0 < μ j → 0 < ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 a := by
  have hnn : ∀ j ∈ Finset.univ, (0 : ℚ) ≤ (μ j : ℚ) * pairRow j.1.1 j.1.2 a := by
    intro j _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    unfold pairRow
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨Finset.sum_nonneg hnn, fun h => ?_, fun j hj hpos => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have h1 : pairRow j.1.1 j.1.2 a ≠ 0 := right_ne_zero_of_mul hj
    unfold pairRow at h1
    rw [Pi.single_apply] at h1
    have h2 : a = (j.1.1, j.1.2) := by
      by_contra hne
      simp [hne] at h1
    rw [h2]
    exact j.2
  · refine Finset.sum_pos' hnn ⟨j, Finset.mem_univ _, ?_⟩
    have : pairRow j.1.1 j.1.2 a = 1 := by
      unfold pairRow
      rw [← hj, Pi.single_eq_same]
    rw [this, mul_one]
    exact_mod_cast hpos

/-- A certificate is a violation of the weak axiom (p. 179): there is a certificate iff the order
pair is not asymmetric. -/
theorem claim_12_1_skew_certificate_iff {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    SkewCertificate R P ↔ ¬ AsymmetricPair R P := by
  classical
  constructor
  · rintro ⟨η, μ, ν, ⟨i₀, hi₀⟩, h⟩ has
    have hν : ∀ x y : X, ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (x, y) =
        ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (y, x) := by
      intro x y
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [Pi.add_apply, pairRow, Pi.single_apply, Prod.mk.injEq]
      rw [add_comm]
      simp only [and_comm]
    have h1 := h (i₀.1.1, i₀.1.2)
    have h2 := h (i₀.1.2, i₀.1.1)
    have p1 := (pairWeight_facts η (i₀.1.1, i₀.1.2)).2.2 i₀ rfl hi₀
    have p2 := (pairWeight_facts μ (i₀.1.1, i₀.1.2)).1
    have p3 := pairWeight_facts η (i₀.1.2, i₀.1.1)
    have p4 := pairWeight_facts μ (i₀.1.2, i₀.1.1)
    rw [hν] at h1
    refine has _ _ i₀.2 ?_
    by_contra hn
    have q3 := not_lt.1 fun h' => hn (hRP _ _ (p3.2.1 h'))
    have q4 := not_lt.1 fun h' => hn (p4.2.1 h')
    have h1' : ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 (i₀.1.1, i₀.1.2) +
        ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 (i₀.1.1, i₀.1.2) +
          ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (i₀.1.2, i₀.1.1) = 0 := by
      convert h1
    have h2' : ∑ i, (η i : ℚ) * pairRow i.1.1 i.1.2 (i₀.1.2, i₀.1.1) +
        ∑ j, (μ j : ℚ) * pairRow j.1.1 j.1.2 (i₀.1.2, i₀.1.1) +
          ∑ l, (ν l : ℚ) * (pairRow l.1 l.2 + pairRow l.2 l.1) (i₀.1.2, i₀.1.1) = 0 := by
      convert h2
    linarith
  · intro has
    by_contra hn
    obtain ⟨φ, hs, hR, hP⟩ := (claim_12_1_skew_iff_no_certificate R P).2 hn
    refine has fun x y hxy hyx => ?_
    have h1 := hP x y hxy
    have h2 := hR y x hyx
    rw [hs] at h1
    linarith

omit [Fintype X] [DecidableEq X] in
/-- The system of p. 179 is solvable iff the pair is asymmetric. -/
theorem claim_12_1_skew_iff_asymmetric [Finite X] {R P : X → X → Prop} (hRP : IsOrderPair R P) :
    (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ (∀ x y, R x y → 0 ≤ φ (x, y)) ∧
      ∀ x y, P x y → 0 < φ (x, y)) ↔ AsymmetricPair R P := by
  classical
  have := Fintype.ofFinite X
  rw [claim_12_1_skew_iff_no_certificate, claim_12_1_skew_certificate_iff hRP, not_not]

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.8 from certificates** (p. 179), for a finite set of alternatives: the system for
`φ` is solvable iff `c` satisfies the weak axiom, iff a complete relation that respects the
strict revealed comparisons strongly rationalizes `c`. -/
theorem claim_12_1_theorem_2_8 [Finite X] (c : ChoiceFunction X) :
    ((∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
      (∀ x y, c.Revealed x y → 0 ≤ φ (x, y)) ∧ ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔
        c.WeakAxiom) ∧
      (c.WeakAxiom ↔ ∃ R : X → X → Prop, CompleteRel R ∧ c.StronglyRationalizes R ∧
        ∀ x y, c.StrictlyRevealed x y → StrictPart R x y) := by
  classical
  have := Fintype.ofFinite X
  refine ⟨(claim_12_1_skew_iff_asymmetric c.revealed_isOrderPair).trans ?_, theorem_2_8 c⟩
  exact ⟨fun h x y hxy hyx => h y x hyx hxy, fun h x y hxy hyx => h y x hyx hxy⟩

omit [Fintype X] [DecidableEq X] in
/-- The interpretation of `φ` (p. 179): the complete binary relations are exactly the relations
`φ(x, y) ≥ 0` for functions with `φ(x, y) = -φ(y, x)`. -/
theorem claim_12_1_skew_represents (R : X → X → Prop) : CompleteRel R ↔
    ∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧ ∀ x y, R x y ↔ 0 ≤ φ (x, y) := by
  classical
  constructor
  · intro hR
    refine ⟨fun e => (if R e.1 e.2 then 1 else 0) - if R e.2 e.1 then 1 else 0,
      fun x y => by ring, fun x y => ?_⟩
    have := hR x y
    by_cases h1 : R x y
    · by_cases h2 : R y x <;> simp [h1, h2]
    · have h2 : R y x := this.resolve_left h1
      simp [h1, h2]
  · rintro ⟨φ, hs, hφ⟩ x y
    rw [hφ, hφ, hs y x]
    rcases le_total 0 (φ (x, y)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

omit [Fintype X] [DecidableEq X] in
/-- **Theorem 2.17 from certificates** (p. 180): satisficing by a complete relation is the
existence of `φ` with `φ(x, y) > 0` whenever `x ≻ᶜ y`, that is, the weakened weak axiom. -/
theorem claim_12_1_theorem_2_17 [Finite X] (c : ChoiceFunction X) :
    ((∃ R, CompleteRel R ∧ c.SatisficingRationalizes R) ↔
      ∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
        ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ∧
      ((∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
        ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔ c.WeakenedWeakAxiom) := by
  classical
  have := Fintype.ofFinite X
  have h : (∃ φ : X × X → ℝ, (∀ x y, φ (x, y) = -φ (y, x)) ∧
      ∀ x y, c.StrictlyRevealed x y → 0 < φ (x, y)) ↔ c.WeakenedWeakAxiom := by
    refine Iff.trans ?_ (claim_12_1_skew_iff_asymmetric (R := c.StrictlyRevealed)
      (P := c.StrictlyRevealed) fun _ _ h => h)
    exact exists_congr fun φ => and_congr_right fun _ =>
      ⟨fun h => ⟨fun x y hxy => (h x y hxy).le, h⟩, fun h => h.2⟩
  exact ⟨(theorem_2_17 c).trans h.symm, h⟩

end CE.EmpiricalContent
