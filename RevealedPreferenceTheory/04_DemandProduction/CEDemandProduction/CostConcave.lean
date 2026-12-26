/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.CostMinimization
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FinCases

/-!
# Cost minimization with a concave production function

Chambers and Echenique, *Revealed Preference Theory*, §6.1 (pp. 85-87): the one-input example,
Theorem 6.2 (concave production functions) and Theorem 6.3 (nonnegative concave ones).

In both theorems a sum over the observations `j ≠ k` is written as a sum over all observations with
weight `α k = 0`. The theorems also show that this restriction on `α k` is immaterial. The
multipliers `lam k` of different observations do not interact, so the Theorem of the Alternative is
applied to one observation at a time.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- One multiplier for finitely many inequalities `b t ≤ lam * a t`. -/
theorem cost_multiplier {τ : Type*} [Fintype τ] (a b : τ → ℝ)
    (h : ∀ α : τ → ℝ, (∀ t, 0 ≤ α t) → ∑ t, α t * a t ≤ 0 →
      ∑ t, α t * b t ≤ 0 ∧ (∑ t, α t * a t < 0 → ∑ t, α t * b t < 0)) :
    ∃ lam > 0, ∀ t, b t ≤ lam * a t := by
  have key := motzkin_strict_weak (K := ℝ) ![![1, 0], ![0, 1]] fun t => ![-b t, a t]
  obtain ⟨θ, h1, h2⟩ := key.2 (by
    rintro ⟨η, μ, hη, hμ, ⟨i, hi⟩, h0⟩
    have e0 := h0 0
    have e1 := h0 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at e0 e1
    obtain ⟨g1, g2⟩ := h μ hμ (by linarith [hη 1])
    have h3 : η 0 = 0 := le_antisymm (by linarith) (hη 0)
    have h4 : η 1 = 0 := by
      by_contra hne
      have := g2 (by linarith [lt_of_le_of_ne (hη 1) (Ne.symm hne)])
      linarith
    fin_cases i
    · exact hi.ne' h3
    · exact hi.ne' h4)
  have p0 := h1 0
  have p1 := h1 1
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    zero_mul, add_zero, zero_add] at p0 p1 h2
  refine ⟨θ 1 / θ 0, div_pos p1 p0, fun t => ?_⟩
  have := h2 t
  rw [div_mul_eq_mul_div, le_div_iff₀ p0]
  linarith

namespace InputOutputData

variable {κ ι : Type*} [Fintype ι] {D : InputOutputData κ ι}

/-- Condition (II) of Theorem 6.2, p. 85: a convex combination of the inputs of other observations
that is not dearer than `x k` at prices `p k` does not have a larger average output, and it has a
smaller one if it is cheaper. -/
def ConcaveCostAxiom [Fintype κ] (D : InputOutputData κ ι) : Prop :=
  ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → α k = 0 → ∑ j, α j = 1 →
    (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
      (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)

/-- Condition (II) of Theorem 6.3, p. 86: the same with weights of sum at most one. -/
def NonnegCostAxiom [Fintype κ] (D : InputOutputData κ ι) : Prop :=
  ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → α k = 0 → ∑ j, α j ≤ 1 →
    (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
      (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)

/-- The argument of p. 85: a concave production function that cost rationalizes the data produces
at most `y k` from inputs that are not dearer than `x k`, and less from cheaper ones. Continuity is
only used along a ray, where it follows from concavity. -/
theorem CostRationalizes.concave_bound {f : (ι → ℝ) → ℝ} (h : D.CostRationalizes f)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) {z : ι → ℝ} (hz : 0 ≤ z) (k : κ) :
    (D.p k ⬝ᵥ z ≤ D.p k ⬝ᵥ D.x k → f z ≤ D.y k) ∧
      (D.p k ⬝ᵥ z < D.p k ⬝ᵥ D.x k → f z < D.y k) := by
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · by_contra hn
    rw [not_le] at hn
    by_cases h0 : z = 0
    · have h1 := h.2 k z hz (by rw [h.1]; exact hn.le)
      by_cases hx : D.x k = 0
      · rw [h0, ← hx, h.1] at hn
        exact lt_irrefl _ hn
      · have := cost_dot_pos (D.price_pos k) (D.input_nonneg k) hx
        rw [h0, dotProduct_zero] at h1
        linarith
    · have hpos := cost_dot_pos (D.price_pos k) hz h0
      set d := f z - D.y k with hd
      set e := |f 0 - f z| with he
      have hd0 : 0 < d := sub_pos.2 hn
      have he0 : 0 ≤ e := abs_nonneg _
      have hs : 0 < d + e + 1 := by linarith
      set t := d / (d + e + 1) with ht
      have ht0 : 0 < t := div_pos hd0 hs
      have ht1 : t < 1 := (div_lt_one hs).2 (by linarith)
      have hte : t * (d + e + 1) = d := div_mul_cancel₀ _ hs.ne'
      have hc := hf.2 (Set.mem_Ici.2 hz) (Set.mem_Ici.2 (le_refl (0 : ι → ℝ)))
        (sub_nonneg.2 ht1.le) ht0.le (by ring)
      rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at hc
      have h2 : -(t * e) ≤ t * (f 0 - f z) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (f 0 - f z)) ht0.le
        rwa [mul_neg] at this
      have h3 : D.y k ≤ f ((1 - t) • z) := by nlinarith
      have h4 := h.2 k ((1 - t) • z) (smul_nonneg (sub_nonneg.2 ht1.le) hz) (by rwa [h.1])
      rw [dotProduct_smul, smul_eq_mul] at h4
      nlinarith
  · by_contra hn
    exact absurd (h.2 k z hz (by rw [h.1]; exact not_lt.1 hn)) (not_le.2 hlt)

omit [Fintype ι] in
theorem cost_sum_nonneg [Fintype κ] (D : InputOutputData κ ι) {α : κ → ℝ} (hα : ∀ j, 0 ≤ α j) :
    0 ≤ ∑ j, α j • D.x j :=
  Finset.sum_nonneg fun j _ => smul_nonneg (hα j) (D.input_nonneg j)

/-- The multipliers of Theorems 6.2 and 6.3. The number `c` is the weight of an artificial
observation with output and input zero; it is used in Theorem 6.3 only. -/
theorem cost_normalize [Fintype κ] (D : InputOutputData κ ι) {j : κ} {α : κ → ℝ} {c : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hj : α j = 0) (hc : 0 ≤ c)
    (hII : ∀ β : κ → ℝ, (∀ k, 0 ≤ β k) → β j = 0 → ∑ k, β k ≤ 1 → (c = 0 → ∑ k, β k = 1) →
      (D.p j ⬝ᵥ (∑ k, β k • D.x k) ≤ D.p j ⬝ᵥ D.x j → ∑ k, β k * D.y k ≤ D.y j) ∧
        (D.p j ⬝ᵥ (∑ k, β k • D.x k) < D.p j ⬝ᵥ D.x j → ∑ k, β k * D.y k < D.y j))
    (h : c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) ≤ 0) :
    c * -D.y j + ∑ k, α k * (D.y k - D.y j) ≤ 0 ∧
      (c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) < 0 →
        c * -D.y j + ∑ k, α k * (D.y k - D.y j) < 0) := by
  have hA : 0 ≤ ∑ k, α k := Finset.sum_nonneg fun k _ => hα k
  rcases (add_nonneg hc hA).eq_or_lt with h0 | hs
  · have hc0 : c = 0 := by linarith
    have hA0 : ∑ k, α k = 0 := by linarith
    have : ∀ k, α k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hα k).1 hA0 k (Finset.mem_univ k)
    simp [hc0, this]
  set s := c + ∑ k, α k with hsdef
  have e1 : ∑ k, α k / s = (s - c) / s := by rw [← Finset.sum_div, hsdef, add_sub_cancel_left]
  have h2 := hII (fun k => α k / s) (fun k => div_nonneg (hα k) hs.le) (by simp [hj])
    (by rw [e1, div_le_one hs]; linarith)
    (fun h0 => by rw [e1, h0, sub_zero, div_self hs.ne'])
  have e2 : s * (D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) = ∑ k, α k * (D.p j ⬝ᵥ D.x k) := by
    rw [dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  have e3 : s * ∑ k, α k / s * D.y k = ∑ k, α k * D.y k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']
  have e4 : c * -(D.p j ⬝ᵥ D.x j) + ∑ k, α k * (D.p j ⬝ᵥ (D.x k - D.x j)) =
      s * ((D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) - D.p j ⬝ᵥ D.x j) := by
    rw [mul_sub, e2]
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsdef]
    ring
  have e5 : c * -D.y j + ∑ k, α k * (D.y k - D.y j) =
      s * (∑ k, α k / s * D.y k - D.y j) := by
    rw [mul_sub, e3]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsdef]
    ring
  rw [e4] at h ⊢
  rw [e5]
  refine ⟨?_, fun hlt => ?_⟩
  · have := h2.1 (sub_nonpos.1 (nonpos_of_mul_nonpos_right h hs))
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 this)
  · have h3 : (D.p j ⬝ᵥ ∑ k, (α k / s) • D.x k) - D.p j ⬝ᵥ D.x j < 0 := by
      by_contra hn
      exact absurd (mul_nonneg hs.le (not_lt.1 hn)) (not_le.2 hlt)
    exact mul_neg_of_pos_of_neg hs (sub_neg.2 (h2.2 (sub_neg.1 h3)))

/-- Dropping the weight of an observation whose terms vanish. -/
theorem cost_sum_update [Fintype κ] [DecidableEq κ] (α g : κ → ℝ) {j : κ} (h : g j = 0) :
    ∑ k, Function.update α j 0 k * g k = ∑ k, α k * g k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    simp [h]
  · simp [hk]

/-- The system (6.1) of p. 86 under condition (II) of Theorem 6.2. -/
theorem ConcaveCostAxiom.exists_multipliers [Fintype κ] (h : D.ConcaveCostAxiom) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      ∀ j k, D.y j ≤ D.y k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)) := by
  classical
  have key : ∀ j, ∃ lam > 0, ∀ k, D.y k - D.y j ≤ lam * (D.p j ⬝ᵥ (D.x k - D.x j)) := fun j => by
    refine cost_multiplier _ _ fun α hα hle => ?_
    have g1 := cost_sum_update α (fun k => D.p j ⬝ᵥ (D.x k - D.x j)) (j := j) (by simp)
    have g2 := cost_sum_update α (fun k => D.y k - D.y j) (j := j) (by simp)
    have := cost_normalize D (j := j) (α := Function.update α j 0) (c := 0) (fun k => by
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk, hα]) (by simp) le_rfl
      (fun β h1 h2 _ h3 => h j β h1 h2 (h3 rfl)) (by rw [g1, zero_mul, zero_add]; exact hle)
    simpa only [zero_mul, zero_add, g1, g2] using this
  choose lam h1 h2 using key
  exact ⟨lam, h1, fun j k => by linarith [h2 k j]⟩

/-- The system of p. 87, with the additional inequalities `y k + lam k * p k · (- x k) ≥ 0`. -/
theorem NonnegCostAxiom.exists_multipliers [Fintype κ] (h : D.NonnegCostAxiom) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧
      (∀ j k, D.y j ≤ D.y k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k))) ∧
      ∀ k, 0 ≤ D.y k + lam k * (D.p k ⬝ᵥ (0 - D.x k)) := by
  classical
  have key : ∀ j, ∃ lam > 0, ∀ t : Option κ, (t.elim (-D.y j) fun k => D.y k - D.y j) ≤
      lam * t.elim (-(D.p j ⬝ᵥ D.x j)) fun k => D.p j ⬝ᵥ (D.x k - D.x j) := fun j => by
    refine cost_multiplier _ _ fun α hα hle => ?_
    have g1 := cost_sum_update (fun k => α (some k)) (fun k => D.p j ⬝ᵥ (D.x k - D.x j)) (j := j)
      (by simp)
    have g2 := cost_sum_update (fun k => α (some k)) (fun k => D.y k - D.y j) (j := j) (by simp)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hle ⊢
    have := cost_normalize D (j := j) (α := Function.update (fun k => α (some k)) j 0)
      (c := α none) (fun k => by
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk, hα]) (by simp) (hα none)
      (fun β h1 h2 h3 _ => h j β h1 h2 h3) (by rw [g1]; exact hle)
    simpa only [g1, g2] using this
  choose lam h1 h2 using key
  refine ⟨lam, h1, fun j k => ?_, fun k => ?_⟩
  · have := h2 k (some j)
    simp only [Option.elim_some] at this
    linarith
  · have := h2 k none
    simp only [Option.elim_none] at this
    rw [zero_sub, dotProduct_neg]
    linarith

/-- **Theorem 6.2** (Chambers-Echenique, p. 85). The following are equivalent: (I) a concave
production function cost rationalizes the data; (II) `ConcaveCostAxiom`; (III) a concave, strictly
increasing and continuous production function cost rationalizes the data. The fourth statement is
(II) with weights that may include the observation `k` itself. -/
theorem theorem_6_2 [Fintype κ] (D : InputOutputData κ ι) :
    [∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f,
      D.ConcaveCostAxiom,
      ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧ ContinuousOn f (Set.Ici 0) ∧
        D.CostRationalizes f,
      ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
        (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
          (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨f, hf, h⟩ k α hα h1
    have h2 := hf.le_map_sum (t := Finset.univ) (w := α) (p := D.x) (fun j _ => hα j) h1
      fun j _ => D.input_nonneg j
    simp only [h.1, smul_eq_mul] at h2
    obtain ⟨h3, h4⟩ := h.concave_bound hf (D.cost_sum_nonneg hα) k
    exact ⟨fun hle => h2.trans (h3 hle), fun hlt => h2.trans_lt (h4 hlt)⟩
  tfae_have 4 → 2 := fun h k α hα _ h1 => h k α hα h1
  tfae_have 2 → 3 := by
    intro h
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
        fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨lam, h1, h2⟩ := h.exists_multipliers
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost h1 h2
    exact ⟨_, c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
      c4, fun k x _ hx => c5 k x ((c4 k).symm.le.trans hx)⟩
  tfae_have 3 → 1 := fun ⟨f, h1, _, _, h2⟩ => ⟨f, h1, h2⟩
  tfae_finish

/-- **Theorem 6.3** (Chambers-Echenique, p. 86). The following are equivalent: (I) a nonnegative
concave production function cost rationalizes the data; (II) `NonnegCostAxiom`; (III) a nonnegative,
concave, strictly increasing and continuous production function cost rationalizes the data. The
fourth statement is (II) with weights that may include the observation `k` itself. Taking `α = 0`
in (II) shows that outputs are nonnegative, and positive where some input is used. -/
theorem theorem_6_3 [Fintype κ] (D : InputOutputData κ ι) :
    [∃ f, (∀ x, 0 ≤ x → 0 ≤ f x) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f,
      D.NonnegCostAxiom,
      ∃ f, (∀ x, 0 ≤ x → 0 ≤ f x) ∧ ConcaveOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧
        ContinuousOn f (Set.Ici 0) ∧ D.CostRationalizes f,
      ∀ k, ∀ α : κ → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j ≤ 1 →
        (D.p k ⬝ᵥ (∑ j, α j • D.x j) ≤ D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j ≤ D.y k) ∧
          (D.p k ⬝ᵥ (∑ j, α j • D.x j) < D.p k ⬝ᵥ D.x k → ∑ j, α j * D.y j < D.y k)].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨f, h0, hf, h⟩ k α hα h1
    have h2 := hf.le_map_sum (t := Finset.univ) (w := fun o : Option κ => o.elim (1 - ∑ j, α j) α)
      (p := fun o : Option κ => o.elim 0 D.x)
      (fun o _ => by
        rcases o with _ | j
        · exact sub_nonneg.2 h1
        · exact hα j)
      (by simp [Fintype.sum_option])
      (fun o _ => by
        rcases o with _ | j
        · exact Set.mem_Ici.2 le_rfl
        · exact D.input_nonneg j)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, h.1, smul_eq_mul,
      smul_zero, zero_add] at h2
    have h5 := mul_nonneg (sub_nonneg.2 h1) (h0 0 le_rfl)
    have h6 : ∑ j, α j * D.y j ≤ f (∑ j, α j • D.x j) := by linarith
    obtain ⟨h3, h4⟩ := h.concave_bound hf (D.cost_sum_nonneg hα) k
    exact ⟨fun hle => h6.trans (h3 hle), fun hlt => h6.trans_lt (h4 hlt)⟩
  tfae_have 4 → 2 := fun h k α hα _ h1 => h k α hα h1
  tfae_have 2 → 3 := by
    intro h
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, fun x hx => Finset.sum_nonneg fun i _ => hx i,
        c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
        fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨lam, h1, h2, h3⟩ := h.exists_multipliers
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost h1 h2
    have h0 : 0 ≤ afriatUtility D.toDataset D.y lam 0 := le_minUtility_iff.2 h3
    exact ⟨_, fun x hx => h0.trans (c3.monotone hx),
      c2.subset (Set.subset_univ _) (convex_Ici 0), c3.strictMonoOn _, c1.continuousOn,
      c4, fun k x _ hx => c5 k x ((c4 k).symm.le.trans hx)⟩
  tfae_have 3 → 1 := fun ⟨f, h1, h2, _, _, h3⟩ => ⟨f, h1, h2, h3⟩
  tfae_finish

/-- What (II) of Theorem 6.3 says with all weights zero: outputs are nonnegative, and strictly
positive if some input is used. -/
theorem NonnegCostAxiom.output [Fintype κ] (h : D.NonnegCostAxiom) (k : κ) :
    0 ≤ D.y k ∧ (D.x k ≠ 0 → 0 < D.y k) := by
  have := h k 0 (fun _ => le_rfl) rfl (by simp)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, dotProduct_zero, zero_mul] at this
  exact ⟨this.1 (dotProduct_nonneg_of_nonneg (fun i => (D.price_pos k i).le) (D.input_nonneg k)),
    fun hx => this.2 (cost_dot_pos (D.price_pos k) (D.input_nonneg k) hx)⟩

end InputOutputData

/-! ### The example on p. 85 -/

/-- The three observations of the example on p. 85, with one input: outputs `0, 1, 3` from inputs
`0, 1, 2`, all at price `1`. -/
def oneInputData : InputOutputData (Fin 3) (Fin 1) where
  y := ![0, 1, 3]
  x := ![fun _ => 0, fun _ => 1, fun _ => 2]
  p := fun _ _ => 1
  input_nonneg := fun k i => by fin_cases k <;> simp
  price_pos := fun _ _ => one_pos

/-- With one input, a strictly increasing function through the data cost rationalizes them. -/
theorem cost_one_input {κ : Type*} {D : InputOutputData κ (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hf : ∀ x z, x 0 < z 0 → f x < f z) (h : ∀ k, f (D.x k) = D.y k) : D.CostRationalizes f := by
  refine ⟨h, fun k x _ hx => ?_⟩
  simp only [dotProduct, Fin.sum_univ_one]
  refine mul_le_mul_of_nonneg_left ?_ (D.price_pos k 0).le
  by_contra hn
  exact absurd (hf _ _ (not_le.1 hn)) (not_lt.2 hx)

/-- **The example on p. 85.** The function `max {x, 2 x - 1}` is continuous and quasiconcave and
cost rationalizes the data; every production function that does has the values `0, 1, 3` at
`0, 1, 2`, so none is concave. -/
theorem claim_6_1_one_input_example :
    (ContinuousOn (fun x : Fin 1 → ℝ => max (x 0) (2 * x 0 - 1)) (Set.Ici 0) ∧
      QuasiconcaveOn ℝ (Set.Ici 0) (fun x : Fin 1 → ℝ => max (x 0) (2 * x 0 - 1)) ∧
      oneInputData.CostRationalizes fun x => max (x 0) (2 * x 0 - 1)) ∧
    (∀ f, oneInputData.CostRationalizes f →
      f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 ∧ f (fun _ => 2) = 3) ∧
    ¬ ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ oneInputData.CostRationalizes f := by
  have hval : ∀ f, oneInputData.CostRationalizes f →
      f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 ∧ f (fun _ => 2) = 3 := fun f h =>
    ⟨h.1 0, h.1 1, h.1 2⟩
  have hm : Monotone fun t : ℝ => max t (2 * t - 1) := fun s t hst =>
    max_le_max hst (by linarith)
  refine ⟨⟨by fun_prop, quasiconcaveOn_iff_min_le.2 ⟨convex_Ici 0, ?_⟩, cost_one_input ?_ ?_⟩,
    hval, ?_⟩
  · intro x _ z _ a b ha hb hab
    have h1 := hm.map_min (a := x 0) (b := z 0)
    rw [← h1]
    refine hm ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc min (x 0) (z 0) = a * min (x 0) (z 0) + b * min (x 0) (z 0) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · exact fun x z hxz => max_lt_max hxz (by linarith)
  · intro k
    fin_cases k <;> norm_num [oneInputData]
  · rintro ⟨f, hf, h⟩
    obtain ⟨h0, h1, h2⟩ := hval f h
    have m0 : (fun _ : Fin 1 => (0 : ℝ)) ∈ Set.Ici 0 := fun _ => le_rfl
    have m2 : (fun _ : Fin 1 => (2 : ℝ)) ∈ Set.Ici 0 := fun _ => zero_le_two
    have := hf.2 m0 m2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have he : ((1 / 2 : ℝ) • (fun _ : Fin 1 => (0 : ℝ)) + (1 / 2 : ℝ) • fun _ => (2 : ℝ)) =
        fun _ => 1 := by
      funext i
      norm_num
    rw [he, h0, h1, h2] at this
    norm_num at this

/-- The test of Theorem 6.2 is not a test of pairs, unlike (II) of Theorem 6.1: any two of the
three observations of the example, repetitions allowed, are cost rationalized by a concave
function. -/
theorem claim_6_1_concave_not_pairs (i : Fin 2 → Fin 3) :
    ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ InputOutputData.CostRationalizes f
      (⟨oneInputData.y ∘ i, oneInputData.x ∘ i, oneInputData.p ∘ i,
        fun _ => oneInputData.input_nonneg _, fun _ => oneInputData.price_pos _⟩ :
        InputOutputData (Fin 2) (Fin 1)) := by
  have key : ∀ a b : ℝ, 0 < b → (∀ k, a + b * oneInputData.x (i k) 0 = oneInputData.y (i k)) →
      ∃ f, ConcaveOn ℝ (Set.Ici 0) f ∧ InputOutputData.CostRationalizes f
        (⟨oneInputData.y ∘ i, oneInputData.x ∘ i, oneInputData.p ∘ i,
          fun _ => oneInputData.input_nonneg _, fun _ => oneInputData.price_pos _⟩ :
          InputOutputData (Fin 2) (Fin 1)) := fun a b hb h => by
    refine ⟨fun x => a + b * x 0, ⟨convex_Ici 0, fun x _ z _ s t _ _ hst => le_of_eq ?_⟩,
      cost_one_input (fun x z hxz => by
        have := mul_lt_mul_of_pos_left hxz hb
        linarith) h⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hst
  by_cases h0 : ∃ k, i k = 0
  · by_cases h2 : ∃ k, i k = 2
    · refine key 0 (3 / 2) (by norm_num) fun k => ?_
      have : i k ≠ 1 := by
        obtain ⟨a, ha⟩ := h0
        obtain ⟨b, hb⟩ := h2
        intro h1
        have : ∀ a b c : Fin 2, a = b ∨ b = c ∨ a = c := by decide
        rcases this a b k with h | h | h
        · rw [h, hb] at ha
          exact absurd ha (by decide)
        · rw [h, h1] at hb
          exact absurd hb (by decide)
        · rw [h, h1] at ha
          exact absurd ha (by decide)
      generalize i k = m at this ⊢
      fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]
    · refine key 0 1 one_pos fun k => ?_
      have : i k ≠ 2 := fun h => h2 ⟨k, h⟩
      generalize i k = m at this ⊢
      fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]
  · refine key (-1) 2 two_pos fun k => ?_
    have : i k ≠ 0 := fun h => h0 ⟨k, h⟩
    generalize i k = m at this ⊢
    fin_cases m <;> first | exact absurd rfl this | norm_num [oneInputData]

/-- An instance of Theorem 6.3 with three observations, outputs `1, 2, 3` from inputs `1, 3, 6`
at price `1`. -/
theorem theorem_6_3_instance : ∃ D : InputOutputData (Fin 3) (Fin 1),
    (∀ k, D.x k ≠ 0) ∧ Function.Injective D.y ∧ D.NonnegCostAxiom := by
  let D : InputOutputData (Fin 3) (Fin 1) :=
    { y := ![1, 2, 3], x := ![fun _ => 1, fun _ => 3, fun _ => 6], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> simp
      price_pos := fun _ _ => one_pos }
  refine ⟨D, fun k h => ?_, fun j k h => ?_, fun k α hα hk h1 => ?_⟩
  · have := congrFun h 0
    fin_cases k <;> norm_num [D] at this
  · fin_cases j <;> fin_cases k <;> first | rfl | exact absurd h (by norm_num [D])
  · have a0 := hα 0
    have a1 := hα 1
    have a2 := hα 2
    fin_cases k <;>
    · simp only [D, Fin.sum_univ_three, dotProduct, Fin.sum_univ_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk h1 ⊢
      exact ⟨fun h => by linarith, fun h => by linarith⟩

end CE.DemandProduction
