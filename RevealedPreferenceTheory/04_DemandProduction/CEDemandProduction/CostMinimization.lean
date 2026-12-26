/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Cost minimization

Chambers and Echenique, *Revealed Preference Theory*, §6.1 (pp. 83-85) and p. 93: input-output
datasets, cost rationalization and Theorem 6.1, with the Afriat numbers ordered like the outputs,
and the case of a production function that is only weakly increasing.

A production function is a function `f` on all of `ι → ℝ` of which only the values on the
nonnegative orthant `Set.Ici 0` matter: every property is required there only. "Monotonic" is
proved in the strong sense `StrictMonoOn`, as in the book's proof. The book's proof takes the Afriat
numbers from the recursion of §3.1.2; here they are given by a formula, `cost_numbers`.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand Relation

/-- An **input-output dataset** (Chambers-Echenique, p. 83): outputs `y k` of any sign, nonnegative
input vectors `x k` and strictly positive input prices `p k`. -/
structure InputOutputData (κ ι : Type*) where
  /-- the observed outputs -/
  y : κ → ℝ
  /-- the observed inputs -/
  x : κ → ι → ℝ
  /-- the observed input prices -/
  p : κ → ι → ℝ
  input_nonneg : ∀ k, 0 ≤ x k
  price_pos : ∀ k i, 0 < p k i

/-! ### Preliminaries -/

theorem cost_dot_lt {ι : Type*} [Fintype ι] {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x < y) :
    p ⬝ᵥ x < p ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hp i)⟩

theorem cost_dot_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} (hp : ∀ i, 0 < p i) (h : x ≤ y) :
    p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j).le

/-- A nonzero input vector has a strictly positive cost. -/
theorem cost_dot_pos {ι : Type*} [Fintype ι] {p x : ι → ℝ} (hp : ∀ i, 0 < p i) (hx : 0 ≤ x)
    (h : x ≠ 0) : 0 < p ⬝ᵥ x := by
  have := cost_dot_lt hp (lt_of_le_of_ne hx (Ne.symm h))
  rwa [dotProduct_zero] at this

/-- **Afriat numbers ordered like given outputs.** If `a k j ≥ 0` whenever `y k ≤ y j` and
`a k j > 0` whenever `y k < y j`, the Afriat inequalities of `a` have a strictly positive solution
in which `U` is ordered exactly like `y`; in particular equal outputs have equal numbers `U`. With
`r k` the number of observations of higher output, `U k = B - C ^ r k` and `lam k = L * C ^ r k` for
large constants. -/
theorem cost_numbers {κ : Type*} [Finite κ] {a : κ → κ → ℝ} {y : κ → ℝ}
    (h0 : ∀ k j, y k ≤ y j → 0 ≤ a k j) (h1 : ∀ k j, y k < y j → 0 < a k j) :
    ∃ U lam : κ → ℝ, AfriatNumbers a U lam ∧ (∀ j k, y j ≤ y k → U j ≤ U k) ∧
      ∀ j k, y j < y k → U j < U k := by
  classical
  cases nonempty_fintype κ
  let r : κ → ℕ := fun k => (Finset.univ.filter fun j => y k < y j).card
  have hr : ∀ j k, y j ≤ y k → r k ≤ r j := fun j k h => Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h.trans_lt hi
  have hr' : ∀ j k, y j < y k → r k < r j := fun j k h => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨k, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h.trans hi
    · simpa using h
    · simp
  let v : κ × κ → ℝ := fun e => if 0 < a e.1 e.2 then (a e.1 e.2)⁻¹ else 0
  have hv : ∀ e, 0 ≤ v e := fun e => by
    simp only [v]
    split_ifs with h
    · exact (inv_pos.2 h).le
    · exact le_rfl
  let S : ℝ := ∑ e, v e
  let M : ℝ := ∑ e : κ × κ, |a e.1 e.2|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => hv e
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
  have hS : ∀ k j, 0 < a k j → 1 ≤ S * a k j := fun k j h => by
    have h2 : v (k, j) ≤ S := Finset.single_le_sum (fun e _ => hv e) (Finset.mem_univ (k, j))
    simp only [v, h, ↓reduceIte] at h2
    calc 1 = (a k j)⁻¹ * a k j := (inv_mul_cancel₀ h.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h.le
  have hM : ∀ k j, |a k j| ≤ M := fun k j =>
    Finset.single_le_sum (f := fun e : κ × κ => |a e.1 e.2|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (k, j))
  let C : ℝ := 1 + (S + 1) * (M + 1)
  have hC : 1 < C := by
    have : 0 < (S + 1) * (M + 1) := by positivity
    simp only [C]
    linarith
  have hC0 : 0 < C := by linarith
  have hP : ∀ k, 0 < C ^ r k := fun k => pow_pos hC0 _
  refine ⟨fun k => 1 + ∑ i, C ^ r i - C ^ r k, fun k => (S + 1) * C ^ r k,
    ⟨fun k => ?_, fun k => ?_, fun k j => ?_⟩, fun j k h => ?_, fun j k h => ?_⟩
  · have := Finset.single_le_sum (f := fun i => C ^ r i) (fun i _ => (hP i).le)
      (Finset.mem_univ k)
    linarith
  · exact mul_pos (by linarith) (hP k)
  · rcases lt_trichotomy (y k) (y j) with h | h | h
    · have h2 := mul_le_mul_of_nonneg_right (hS k j (h1 k j h)) (hP k).le
      have h3 := mul_nonneg (h1 k j h).le (hP k).le
      nlinarith [hP j]
    · have h2 : r k = r j := le_antisymm (hr j k h.ge) (hr k j h.le)
      have h3 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ S + 1) (hP k).le) (h0 k j h.le)
      simp only [h2] at h3 ⊢
      linarith
    · have h2 : C ^ r k * C ≤ C ^ r j := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hC.le (hr' j k h)
      have h3 : (S + 1) * -a k j ≤ (S + 1) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (a k j), hM k j]) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (hP k).le
      have h5 : C ^ r k * C = C ^ r k + C ^ r k * ((S + 1) * (M + 1)) := by
        simp only [C]
        ring
      nlinarith
  · have := pow_le_pow_right₀ hC.le (hr j k h)
    simp only
    linarith
  · have := pow_lt_pow_right₀ hC (hr' j k h)
    simp only
    linarith

/-- A strictly increasing function on a finite set of reals has a continuous strictly increasing
extension: the transformation `φ` of p. 84. -/
theorem exists_strictMono_extension (s : Finset ℝ) (g : ℝ → ℝ) (h : StrictMonoOn g s) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ a ∈ s, φ a = g a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨id, continuous_id, strictMono_id, by simp⟩
  | insert a s hs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun x => x + (g a - a), by fun_prop, fun x y hxy => by simpa using hxy, by simp⟩
    obtain ⟨φ, hc, hm, hφ⟩ := ih (h.mono (by simp))
    have hmem := s.max'_mem hne
    set m := s.max' hne
    have hma : m < a := hs m hmem
    have hg : g m < g a := h (by simp [hmem]) (by simp) hma
    have hq : 0 < (g a - g m) / (a - m) := div_pos (sub_pos.2 hg) (sub_pos.2 hma)
    refine ⟨fun x => φ (min x m) + (g a - g m) / (a - m) * (max x m - m), by fun_prop,
      fun x y hxy => ?_, fun b hb => ?_⟩
    · simp only
      rcases le_total y m with hy | hy
      · rw [min_eq_left hy, min_eq_left (hxy.le.trans hy), max_eq_right hy,
          max_eq_right (hxy.le.trans hy)]
        exact add_lt_add_of_lt_of_le (hm hxy) le_rfl
      · rcases le_total x m with hx | hx
        · rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy, sub_self, mul_zero,
            add_zero]
          rcases hx.lt_or_eq with h1 | h1
          · exact (hm h1).trans_le (le_add_of_nonneg_right (mul_nonneg hq.le (sub_nonneg.2 hy)))
          · rw [h1] at hxy ⊢
            exact lt_add_of_pos_right _ (mul_pos hq (sub_pos.2 hxy))
        · rw [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy]
          have := mul_lt_mul_of_pos_left hxy hq
          linarith
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · simp only
        rw [min_eq_right hma.le, max_eq_left hma.le, hφ m hmem,
          div_mul_cancel₀ _ (sub_pos.2 hma).ne']
        ring
      · have := s.le_max' b hb
        simp only
        rw [min_eq_left this, max_eq_right this, hφ b hb]
        ring

/-- The sum of the inputs, a production function for the empty dataset. -/
theorem cost_sum_spec {ι : Type*} [Fintype ι] :
    (Continuous fun x : ι → ℝ => ∑ i, x i) ∧ ConcaveOn ℝ Set.univ (fun x : ι → ℝ => ∑ i, x i) ∧
      StrictMono fun x : ι → ℝ => ∑ i, x i := by
  refine ⟨by fun_prop, ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩, fun x y hxy => ?_⟩
  · simp [Finset.sum_add_distrib, Finset.mul_sum]
  · have := cost_dot_lt (p := fun _ => 1) (fun _ => one_pos) hxy
    simpa [dotProduct] using this

namespace InputOutputData

variable {κ ι : Type*} [Fintype ι]

/-- The production function `f` **cost rationalizes** the dataset (Chambers-Echenique, pp. 83-84):
it produces `y k` from `x k`, and no input vector that produces at least as much is cheaper. -/
def CostRationalizes (f : (ι → ℝ) → ℝ) (D : InputOutputData κ ι) : Prop :=
  (∀ k, f (D.x k) = D.y k) ∧
    ∀ k, ∀ x, 0 ≤ x → f (D.x k) ≤ f x → D.p k ⬝ᵥ D.x k ≤ D.p k ⬝ᵥ x

/-- Condition (II) of Theorem 6.1, p. 84. -/
def CostAxiom (D : InputOutputData κ ι) : Prop :=
  ∀ j k, (D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
    (D.y j < D.y k → D.p j ⬝ᵥ D.x j < D.p j ⬝ᵥ D.x k)

/-- The consumption dataset of Chapter 3 with the same bundles and prices. -/
def toDataset (D : InputOutputData κ ι) : Dataset κ (Set.Ici (0 : ι → ℝ)) where
  x := D.x
  p := D.p
  mem := D.input_nonneg
  price_pos := D.price_pos

variable {D : InputOutputData κ ι}

/-- (I) implies (II) in Theorem 6.1, for any number of observations. -/
theorem CostRationalizes.costAxiom {f : (ι → ℝ) → ℝ} (h : D.CostRationalizes f)
    (hf : ContinuousOn f (Set.Ici 0)) : D.CostAxiom := by
  intro j k
  have hle : D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k := fun hy =>
    h.2 j _ (D.input_nonneg k) (by rwa [h.1, h.1])
  refine ⟨hle, fun hy => lt_of_le_of_ne (hle hy.le) fun he => ?_⟩
  by_cases h0 : D.x k = 0
  · have hj : D.x j = 0 := by
      by_contra hj
      have := cost_dot_pos (D.price_pos j) (D.input_nonneg j) hj
      rw [he, h0, dotProduct_zero] at this
      exact lt_irrefl _ this
    rw [← h.1 j, ← h.1 k, h0, hj] at hy
    exact lt_irrefl _ hy
  · have hpos := cost_dot_pos (D.price_pos j) (D.input_nonneg k) h0
    have hc : ContinuousWithinAt (fun t : ℝ => f (t • D.x k)) (Set.Ici 0) 1 := by
      refine ContinuousWithinAt.comp (t := Set.Ici 0) ?_ (by fun_prop) fun t ht =>
        smul_nonneg ht (D.input_nonneg k)
      rw [one_smul]
      exact hf _ (D.input_nonneg k)
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ici 0), D.y j < f (t • D.x k) :=
      hc.eventually_const_lt (by simpa only [one_smul, h.1] using hy)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
    let t : ℝ := max 0 (1 - ε / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt one_pos (by linarith)
    have hlt : D.y j < f (t • D.x k) := hb ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [le_max_right (0 : ℝ) (1 - ε / 2)], ht0⟩
    have := h.2 j (t • D.x k) (smul_nonneg ht0 (D.input_nonneg k)) (by rw [h.1]; exact hlt.le)
    rw [dotProduct_smul, smul_eq_mul, he] at this
    nlinarith

/-- (II) implies (III) in Theorem 6.1: the numbers `U` can be chosen strictly positive and ordered
exactly like the outputs. -/
theorem CostAxiom.exists_numbers [Finite κ] (h : D.CostAxiom) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ (∀ j k, D.y j ≤ D.y k → U j ≤ U k) ∧
      (∀ j k, D.y j < D.y k → U j < U k) ∧
      ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)) := by
  obtain ⟨U, lam, hU, h1, h2⟩ := cost_numbers (a := fun k j => D.p k ⬝ᵥ (D.x j - D.x k)) (y := D.y)
    (fun k j hy => by rw [dotProduct_sub]; exact sub_nonneg.2 ((h k j).1 hy))
    (fun k j hy => by rw [dotProduct_sub]; exact sub_pos.2 ((h k j).2 hy))
  exact ⟨U, lam, hU.value_pos, hU.mult_pos, h1, h2, fun j k => hU.ineq k j⟩

/-- Afriat's function for numbers `U`, `lam` that solve the Afriat inequalities is continuous,
concave and strictly increasing, takes the value `U k` at `x k`, and an input vector with at least
this value costs at least as much as `x k`. -/
theorem afriatUtility_cost [Fintype κ] [Nonempty κ] {U lam : κ → ℝ} (hlam : ∀ k, 0 < lam k)
    (h : ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k))) :
    Continuous (afriatUtility D.toDataset U lam) ∧
      ConcaveOn ℝ Set.univ (afriatUtility D.toDataset U lam) ∧
      StrictMono (afriatUtility D.toDataset U lam) ∧
      (∀ k, afriatUtility D.toDataset U lam (D.x k) = U k) ∧
      ∀ k x, U k ≤ afriatUtility D.toDataset U lam x → D.p k ⬝ᵥ D.x k ≤ D.p k ⬝ᵥ x := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := afriatUtility_spec D.toDataset hlam h
  refine ⟨h1, h2, h3, h4, fun k x hx => ?_⟩
  have h5 : afriatUtility D.toDataset U lam x ≤ U k + lam k * (D.p k ⬝ᵥ (x - D.x k)) :=
    minUtility_le _ x k
  have h6 : 0 ≤ lam k * (D.p k ⬝ᵥ (x - D.x k)) := by linarith
  have h7 := nonneg_of_mul_nonneg_right h6 (hlam k)
  rw [dotProduct_sub] at h7
  exact sub_nonneg.1 h7

/-- **Theorem 6.1** (Chambers-Echenique, p. 84). For finitely many observations the following are
equivalent: (I) a continuous production function cost rationalizes the data; (II) `y j ≤ y k`
implies `p j · x j ≤ p j · x k`, strictly if `y j < y k`; (III) the Afriat inequalities have a
strictly positive solution in which `U` is ordered like the outputs; (IV) a continuous, strictly
increasing and quasiconcave production function cost rationalizes the data. -/
theorem theorem_6_1 [Finite κ] (D : InputOutputData κ ι) :
    [∃ f, ContinuousOn f (Set.Ici 0) ∧ D.CostRationalizes f,
      ∀ j k, (D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
        (D.y j < D.y k → D.p j ⬝ᵥ D.x j < D.p j ⬝ᵥ D.x k),
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ (∀ j k, D.y j ≤ D.y k → U j ≤ U k) ∧
        (∀ j k, D.y j < D.y k → U j < U k) ∧
        ∀ j k, U j ≤ U k + lam k * (D.p k ⬝ᵥ (D.x j - D.x k)),
      ∃ f, ContinuousOn f (Set.Ici 0) ∧ StrictMonoOn f (Set.Ici 0) ∧
        QuasiconcaveOn ℝ (Set.Ici 0) f ∧ D.CostRationalizes f].TFAE := by
  classical
  tfae_have 1 → 2 := fun ⟨_, hf, h⟩ => h.costAxiom hf
  tfae_have 2 → 3 := fun h => CostAxiom.exists_numbers h
  tfae_have 3 → 4 := by
    rintro ⟨U, lam, -, hlam, h1, h2, h3⟩
    cases nonempty_fintype κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · obtain ⟨c1, c2, c3⟩ := cost_sum_spec (ι := ι)
      exact ⟨_, c1.continuousOn, c3.strictMonoOn _, (c2.subset (Set.subset_univ _)
        (convex_Ici 0)).quasiconcaveOn, fun k => hκ.elim k, fun k => hκ.elim k⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := afriatUtility_cost hlam h3
    let g : ℝ → ℝ := fun t => if h : ∃ k, U k = t then D.y h.choose else 0
    have hg : ∀ k, g (U k) = D.y k := fun k => by
      have hk : ∃ j, U j = U k := ⟨k, rfl⟩
      simp only [g, hk, ↓reduceDIte]
      have hU := hk.choose_spec
      rcases lt_trichotomy (D.y hk.choose) (D.y k) with h | h | h
      · exact absurd hU (h2 _ _ h).ne
      · exact h
      · exact absurd hU (h2 _ _ h).ne'
    obtain ⟨φ, p1, p2, p3⟩ := exists_strictMono_extension (Finset.univ.image U) g (by
      intro a ha b hb hab
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨j, rfl⟩ := ha
      obtain ⟨k, rfl⟩ := hb
      rw [hg, hg]
      by_contra hn
      exact absurd (h1 _ _ (not_lt.1 hn)) (not_le.2 hab))
    have hφ : ∀ k, φ (U k) = D.y k := fun k => by
      rw [p3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), hg]
    refine ⟨fun x => φ (afriatUtility D.toDataset U lam x), (p1.comp c1).continuousOn,
      (p2.comp c3).strictMonoOn _, quasiconcaveOn_iff_min_le.2 ⟨convex_Ici 0, ?_⟩, fun k => ?_,
      fun k x _ hx => c5 k x ?_⟩
    · intro x _ y _ a b ha hb hab
      have := (quasiconcaveOn_iff_min_le.1 c2.quasiconcaveOn).2 (Set.mem_univ x) (Set.mem_univ y)
        ha hb hab
      rw [← p2.monotone.map_min]
      exact p2.monotone this
    · simp only [c4, hφ]
    · simp only [c4] at hx
      exact p2.le_iff_le.1 hx
  tfae_have 4 → 1 := fun ⟨f, h1, _, _, h2⟩ => ⟨f, h1, h2⟩
  tfae_finish

/-- **(II) plays the role of GARP** (p. 84): it makes the revealed preference pair of Chapter 3
acyclic, for any number of observations. -/
theorem claim_6_1_garp (h : D.CostAxiom) : D.toDataset.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  intro j k hjk hP
  have h1 : ∀ j k, D.p j ⬝ᵥ (D.x k - D.x j) ≤ 0 → D.y k ≤ D.y j := fun j k hle => by
    by_contra hn
    rw [dotProduct_sub, sub_nonpos] at hle
    exact absurd ((h j k).2 (not_le.1 hn)) (not_lt.2 hle)
  have h2 : D.y k ≤ D.y j := by
    clear hP
    induction hjk with
    | refl => exact le_rfl
    | tail _ hbc ih => exact (h1 _ _ hbc).trans ih
  have hP' : D.p k ⬝ᵥ (D.x j - D.x k) < 0 := hP
  rw [dotProduct_sub, sub_neg] at hP'
  exact absurd ((h k j).1 h2) (not_le.2 hP')

/-- **(III) says more than Afriat's theorem** (p. 84), because output is observed: these two
observations satisfy GARP, but the larger input vector produces less. -/
theorem claim_6_1_garp_not_sufficient :
    ∃ D : InputOutputData (Fin 2) (Fin 1), D.toDataset.GARP ∧ ¬ D.CostAxiom := by
  let D : InputOutputData (Fin 2) (Fin 1) :=
    { y := ![1, 0], x := ![fun _ => 1, fun _ => 2], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> simp
      price_pos := fun _ _ => one_pos }
  refine ⟨D, ?_, fun h => ?_⟩
  · let E : InputOutputData (Fin 2) (Fin 1) := { D with y := ![0, 1] }
    exact claim_6_1_garp (D := E) fun j k => by
      fin_cases j <;> fin_cases k <;> simp [E, D, dotProduct]
  · have := (h 1 0).1 (by simp [D])
    norm_num [D, dotProduct] at this

/-! ### Weakly monotonic production functions, p. 93 -/

/-- **Production functions that are only weakly increasing** (p. 93, on Hanoch and Rothschild).
Without continuity cost rationalization is characterised by the weak half of (II) and by equal
outputs of equal inputs, and then the production function can be chosen weakly increasing. -/
theorem claim_6_3_weakly_monotonic [Finite κ] (D : InputOutputData κ ι) :
    [∃ f, D.CostRationalizes f,
      (∀ j k, D.y j ≤ D.y k → D.p j ⬝ᵥ D.x j ≤ D.p j ⬝ᵥ D.x k) ∧
        ∀ j k, D.x j = D.x k → D.y j = D.y k,
      ∃ f, MonotoneOn f (Set.Ici 0) ∧ D.CostRationalizes f].TFAE := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨f, h1, h2⟩
    exact ⟨fun j k h => h2 j _ (D.input_nonneg k) (by rwa [h1, h1]),
      fun j k h => by rw [← h1, ← h1, h]⟩
  tfae_have 2 → 3 := by
    rintro ⟨h1, h2⟩
    cases nonempty_fintype κ
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ => 0, fun _ _ _ _ _ => le_rfl, fun k => hκ.elim k, fun k => hκ.elim k⟩
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty D.y - 1
    have hm : ∀ k, m < D.y k := fun k => by
      have := Finset.inf'_le D.y (Finset.mem_univ k)
      simp only [m]
      linarith
    let f : (ι → ℝ) → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty fun k => if D.x k ≤ x then D.y k else m
    have key : ∀ k x, D.y k ≤ f x → ∃ j, D.y k ≤ D.y j ∧ D.x j ≤ x := fun k x h => by
      obtain ⟨j, -, hj⟩ := (Finset.le_sup'_iff _).1 h
      split_ifs at hj with hx
      · exact ⟨j, hj, hx⟩
      · exact absurd (hm k) (not_lt.2 hj)
    have hval : ∀ k, f (D.x k) = D.y k := fun k => by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
      · split_ifs with hx
        · by_contra hn
          have h3 := h1 k j (not_le.1 hn).le
          have h4 : D.x j = D.x k := by
            by_contra hne
            exact absurd (cost_dot_lt (D.price_pos k) (lt_of_le_of_ne hx hne)) (not_lt.2 h3)
          exact hn (h2 _ _ h4).le
        · exact (hm k).le
      · have := Finset.le_sup' (fun j => if D.x j ≤ D.x k then D.y j else m) (Finset.mem_univ k)
        simpa using this
    refine ⟨f, fun x _ z _ hxz => Finset.sup'_mono_fun fun k _ => ?_, hval, fun k x _ hx => ?_⟩
    · split_ifs with ha hb hb
      · exact le_rfl
      · exact absurd (ha.trans hxz) hb
      · exact (hm k).le
      · exact le_rfl
    · rw [hval] at hx
      obtain ⟨j, hj, hjx⟩ := key k x hx
      exact (h1 k j hj).trans (cost_dot_le (D.price_pos k) hjx)
  tfae_have 3 → 1 := fun ⟨f, _, h⟩ => ⟨f, h⟩
  tfae_finish

/-- This is a weaker test than (II) of Theorem 6.1: two input vectors of equal cost and different
outputs. -/
theorem claim_6_3_weakly_monotonic_weaker :
    ∃ D : InputOutputData (Fin 2) (Fin 2),
      (∃ f, MonotoneOn f (Set.Ici 0) ∧ D.CostRationalizes f) ∧ ¬ D.CostAxiom := by
  let D : InputOutputData (Fin 2) (Fin 2) :=
    { y := ![0, 1], x := ![![1, 0], ![0, 1]], p := fun _ _ => 1
      input_nonneg := fun k i => by fin_cases k <;> fin_cases i <;> simp
      price_pos := fun _ _ => one_pos }
  have h23 := (claim_6_3_weakly_monotonic D).out 2 3
  refine ⟨D, h23.1 ⟨fun j k _ => ?_, fun j k h => ?_⟩, fun h => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp [D, dotProduct, Fin.sum_univ_two]
  · have := congrFun h 0
    fin_cases j <;> fin_cases k <;> simp [D] at this ⊢
  · have := (h 0 1).2 (by simp [D])
    simp [D, dotProduct, Fin.sum_univ_two] at this

end InputOutputData

end CE.DemandProduction
