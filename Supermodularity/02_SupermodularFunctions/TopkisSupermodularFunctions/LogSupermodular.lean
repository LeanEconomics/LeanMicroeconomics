/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TopkisSupermodularFunctions.DerivativeCriteria
import TopkisSupermodularFunctions.OrdinalGeneralizations
import TopkisSupermodularFunctions.SupermodularExamples

/-!
# Log-supermodularity

Topkis, *Supermodularity and Complementarity*, Section 2.6.4 (pp. 64-66): log-supermodular and
log-submodular functions, condition (2.6.3), multiplicative separability, Lemma 2.6.6 and
Example 2.6.11.

* The functions are defined on the whole type, and positivity and the inequality are asserted on a
  set `S`; where values at `x ⊔ y` and `x ⊓ y` have to be positive, `S` is a sublattice.
* Multiplicative separability needs at least one factor, as Theorem 2.6.4 does.
* In Example 2.6.11 the prices form a convex set of positive numbers with an interior point.
-/

namespace Topkis.SupermodularFunctions

/-! ### Definitions and condition (2.6.3) -/

/-- **Log-supermodular** (Topkis, p. 64): positive on `S`, with a supermodular logarithm. -/
def LogSupermodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, 0 < f x) ∧ SupermodularOn (fun x => Real.log (f x)) S

/-- **Log-submodular** (Topkis, p. 64): positive on `S`, with a submodular logarithm. -/
def LogSubmodularOn {α : Type*} [Lattice α] (f : α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, 0 < f x) ∧ SubmodularOn (fun x => Real.log (f x)) S

/-- **Condition (2.6.3)** (Topkis, p. 64): a positive function is log-supermodular if and only if
`f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)`. -/
theorem claim_2_6_logSupermodular_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) : LogSupermodularOn f S ↔ (∀ x ∈ S, 0 < f x) ∧
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f x * f y ≤ f (x ⊔ y) * f (x ⊓ y) := by
  refine and_congr_right fun hpos => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hpos x hx
  have h2 := hpos y hy
  have h3 := hpos _ (hS.supClosed hx hy)
  have h4 := hpos _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]

/-- Condition (2.6.3) with the inequality reversed, for log-submodular functions. -/
theorem claim_2_6_logSubmodular_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) : LogSubmodularOn f S ↔ (∀ x ∈ S, 0 < f x) ∧
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x ⊔ y) * f (x ⊓ y) ≤ f x * f y := by
  unfold LogSubmodularOn
  rw [submodularOn_iff]
  refine and_congr_right fun hpos => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hpos x hx
  have h2 := hpos y hy
  have h3 := hpos _ (hS.supClosed hx hy)
  have h4 := hpos _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h3 h4) (mul_pos h1 h2)]

/-- A function is log-submodular if and only if its reciprocal is log-supermodular. -/
theorem logSupermodularOn_inv_iff {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} :
    LogSupermodularOn (fun x => (f x)⁻¹) S ↔ LogSubmodularOn f S := by
  simp only [LogSupermodularOn, LogSubmodularOn, SubmodularOn, inv_pos, Real.log_inv]

/-! ### Text claims, pp. 64-65 -/

/-- A log-supermodular function is quasisupermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_quasisupermodular {α : Type*} [Lattice α] {f : α → ℝ}
    {S : Set α} (hS : IsSublattice S) (h : LogSupermodularOn f S) : QuasisupermodularOn f S := by
  have h1 := claim_2_6_strictMono_comp_supermodular hS h.2 (Real.exp_strictMono.strictMonoOn _)
  intro x hx y hy
  have h2 := h1 hx hy
  simpa only [Real.exp_log (h.1 x hx), Real.exp_log (h.1 y hy),
    Real.exp_log (h.1 _ (hS.supClosed hx hy)), Real.exp_log (h.1 _ (hS.infClosed hx hy))] using h2

/-- A positive function on a chain is log-supermodular and log-submodular (Topkis, p. 64). -/
theorem claim_2_6_log_chain {α : Type*} [LinearOrder α] {f : α → ℝ} {S : Set α}
    (hf : ∀ x ∈ S, 0 < f x) : LogSupermodularOn f S ∧ LogSubmodularOn f S :=
  ⟨⟨hf, (example_2_6_2_a _ S).1⟩, ⟨hf, (example_2_6_2_a _ S).2⟩⟩

/-- The product of log-supermodular functions is log-supermodular (Topkis, p. 64). -/
theorem LogSupermodularOn.mul {α : Type*} [Lattice α] {f g : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : LogSupermodularOn f S) (hg : LogSupermodularOn g S) :
    LogSupermodularOn (fun x => f x * g x) S := by
  refine ⟨fun x hx => mul_pos (hf.1 x hx) (hg.1 x hx),
    (lemma_2_6_1_b hf.2 hg.2).congr hS fun x hx => ?_⟩
  exact (Real.log_mul (hf.1 x hx).ne' (hg.1 x hx).ne').symm

/-- The product of finitely many log-supermodular functions is log-supermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_prod {α κ : Type*} [Lattice α] {f : κ → α → ℝ} {S : Set α}
    (hS : IsSublattice S) (s : Finset κ) (hf : ∀ k ∈ s, LogSupermodularOn (f k) S) :
    LogSupermodularOn (fun x => ∏ k ∈ s, f k x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ _ => one_pos, supermodularOn_const _ S⟩
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).mul hS
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))

/-- A positive scalar times a log-supermodular function is log-supermodular (Topkis, p. 64). -/
theorem claim_2_6_logSupermodular_const_mul {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : LogSupermodularOn f S) {c : ℝ} (hc : 0 < c) :
    LogSupermodularOn (fun x => c * f x) S :=
  LogSupermodularOn.mul hS ⟨fun _ _ => hc, supermodularOn_const _ S⟩ hf

/-- A positive pointwise limit of log-supermodular functions is log-supermodular
(Topkis, pp. 64-65). -/
theorem claim_2_6_logSupermodular_limit {α κ : Type*} [Lattice α] {l : Filter κ} [l.NeBot]
    {F : κ → α → ℝ} {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hF : ∀ k, LogSupermodularOn (F k) S)
    (hlim : ∀ x ∈ S, Filter.Tendsto (fun k => F k x) l (nhds (f x))) (hf : ∀ x ∈ S, 0 < f x) :
    LogSupermodularOn f S :=
  ⟨hf, supermodularOn_of_tendsto hS (fun k => (hF k).2) fun x hx =>
    (hlim x hx).log (hf x hx).ne'⟩

/-- By Example 2.6.5 the sum of two increasing log-supermodular functions need not be
log-supermodular, and a strictly increasing separable function need not be log-supermodular
(Topkis, p. 65). Here the functions are `x₁`, `x₂` and `x₁ + x₂` for `x₁ ≥ 1`, `x₂ ≥ 1`. -/
theorem claim_2_6_logSupermodular_sum_false :
    LogSupermodularOn (fun x : ℝ × ℝ => x.1) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    LogSupermodularOn (fun x : ℝ × ℝ => x.2) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    Monotone (fun x : ℝ × ℝ => x.1) ∧ Monotone (fun x : ℝ × ℝ => x.2) ∧
    StrictMono (fun x : ℝ × ℝ => x.1 + x.2) ∧
    ¬ LogSupermodularOn (fun x : ℝ × ℝ => x.1 + x.2) (Set.Ici 1 ×ˢ Set.Ici 1) := by
  refine ⟨⟨fun x hx => lt_of_lt_of_le one_pos hx.1, fun x _ y _ => ?_⟩,
    ⟨fun x hx => lt_of_lt_of_le one_pos hx.2, fun x _ y _ => ?_⟩, fun _ _ h => h.1,
    fun _ _ h => h.2, example_2_6_5.1, fun h => example_2_6_5.2.2.2.2 h.2⟩
  · exact (example_2_6_2_a_real Real.log Set.univ).1 (Set.mem_univ x.1) (Set.mem_univ y.1)
  · exact (example_2_6_2_a_real Real.log Set.univ).1 (Set.mem_univ x.2) (Set.mem_univ y.2)

/-! ### Multiplicative separability -/

/-- **Multiplicatively separable** (Topkis, p. 65): `f x = ∏ i, g i (x i)` on `S`. -/
def MultiplicativelySeparableOn {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ)
    (S : Set (∀ i, X i)) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x ∈ S, f x = ∏ i, g i (x i)

/-- The Cobb-Douglas function is multiplicatively separable (Topkis, p. 65). -/
theorem claim_2_6_cobbDouglas_multiplicativelySeparable {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (S : Set (ι → ℝ)) : MultiplicativelySeparableOn (fun x : ι → ℝ => ∏ i, x i ^ α i) S :=
  ⟨fun i a => a ^ α i, fun _ _ => rfl⟩

/-- A positive function is multiplicatively separable if and only if its logarithm is
separable. -/
theorem multiplicativelySeparableOn_iff_log {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hf : ∀ x ∈ S, 0 < f x) :
    MultiplicativelySeparableOn f S ↔ SeparableOn (fun x => Real.log (f x)) S := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun i a => Real.log (g i a), fun x hx => ?_⟩
    have h1 : ∏ i, g i (x i) ≠ 0 := by rw [← hg x hx]; exact (hf x hx).ne'
    simp only [hg x hx]
    exact Real.log_prod fun i _ => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
  · rintro ⟨g, hg⟩
    refine ⟨fun i a => Real.exp (g i a), fun x hx => ?_⟩
    rw [← Real.exp_sum, ← hg x hx, Real.exp_log (hf x hx)]

/-- Consequence of Theorem 2.6.4 (Topkis, p. 65): a positive function on a product of finitely many
chains is log-supermodular and log-submodular if and only if it is multiplicatively separable. -/
theorem claim_2_6_multiplicativelySeparable_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hf : ∀ x ∈ Set.univ.pi S, 0 < f x) :
    (LogSupermodularOn f (Set.univ.pi S) ∧ LogSubmodularOn f (Set.univ.pi S)) ↔
      MultiplicativelySeparableOn f (Set.univ.pi S) := by
  rw [multiplicativelySeparableOn_iff_log hf, theorem_2_6_4_box]
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hf, h.1⟩, ⟨hf, h.2⟩⟩⟩

/-- The Cobb-Douglas function is log-supermodular and log-submodular for `x > 0`, for all real
exponents (Topkis, p. 65). -/
theorem claim_2_6_cobbDouglas_log {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) :
    LogSupermodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) (Set.univ.pi fun _ => Set.Ioi 0) ∧
      LogSubmodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) (Set.univ.pi fun _ => Set.Ioi 0) :=
  (claim_2_6_multiplicativelySeparable_iff fun _ hx =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i trivial) _).2
    (claim_2_6_cobbDouglas_multiplicativelySeparable α _)

/-! ### Lemma 2.6.6 -/

/-- For a monotone function the increments over the meet have the same sign. -/
theorem mul_increment_nonneg {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hm : MonotoneOn f S ∨ AntitoneOn f S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ (f x - f (x ⊓ y)) * (f y - f (x ⊓ y)) := by
  have hi := hS.infClosed hx hy
  rcases hm with hm | hm
  · exact mul_nonneg (sub_nonneg.2 (hm hi hx inf_le_left)) (sub_nonneg.2 (hm hi hy inf_le_right))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm hi hx inf_le_left))
      (sub_nonpos.2 (hm hi hy inf_le_right))

/-- **Lemma 2.6.6(a)** (Topkis, p. 65): a log-supermodular function that is increasing, or
decreasing, is supermodular. -/
theorem lemma_2_6_6_a {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hm : MonotoneOn f S ∨ AntitoneOn f S) (h : LogSupermodularOn f S) : SupermodularOn f S := by
  intro x hx y hy
  have h1 := ((claim_2_6_logSupermodular_iff hS).1 h).2 hx hy
  have h2 := mul_increment_nonneg hS hm hx hy
  refine le_of_mul_le_mul_right ?_ (h.1 _ (hS.infClosed hx hy))
  nlinarith

/-- **Lemma 2.6.6(b)** (Topkis, p. 65): a positive submodular function that is increasing, or
decreasing, is log-submodular. -/
theorem lemma_2_6_6_b {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α} (hS : IsSublattice S)
    (hf : ∀ x ∈ S, 0 < f x) (hm : MonotoneOn f S ∨ AntitoneOn f S) (h : SubmodularOn f S) :
    LogSubmodularOn f S := by
  refine (claim_2_6_logSubmodular_iff hS).2 ⟨hf, fun x hx y hy => ?_⟩
  have h1 := submodularOn_iff.1 h hx hy
  have h2 := mul_increment_nonneg hS hm hx hy
  have h3 := mul_le_mul_of_nonneg_right h1 (hf _ (hS.infClosed hx hy)).le
  nlinarith

/-! ### Example 2.6.11 -/

/-- The **price elasticity of demand** `-(∂f/∂p) / (f / p)` (Topkis, p. 66). -/
noncomputable def priceElasticity {τ : Type*} (f : ℝ → τ → ℝ) (p : ℝ) (t : τ) : ℝ :=
  -deriv (fun q => f q t) p / (f p t / p)

/-- **Example 2.6.11** (Topkis, p. 66), the formula: the price elasticity of demand is
`-p ∂ log f / ∂p`. -/
theorem example_2_6_11_formula {τ : Type*} {f : ℝ → τ → ℝ} {p : ℝ} {t : τ}
    (hf : 0 < f p t) (hd : DifferentiableAt ℝ (fun q => f q t) p) :
    priceElasticity f p t = -p * deriv (fun q => Real.log (f q t)) p := by
  rw [deriv.log hd hf.ne', priceElasticity, div_div_eq_mul_div]
  ring

/-- **Example 2.6.11** (Topkis, pp. 65-66): for a positive demand function that is differentiable in
the price, the price elasticity is decreasing in `t` if and only if `log f` has increasing
differences in `(p, t)`. The prices form a convex set `P` of positive numbers with an interior
point, and `t` is in a subset `T` of a partially ordered set. -/
theorem example_2_6_11 {τ : Type*} [Preorder τ] {f : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hf : ∀ p ∈ P, ∀ t ∈ T, 0 < f p t)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p) :
    (∀ p ∈ P, AntitoneOn (priceElasticity f p) T) ↔
      IncreasingDiffOn (fun p t => Real.log (f p t)) (P ×ˢ T) := by
  rw [increasingDiffOn_iff_deriv_param hP hne fun p hp t ht =>
    (hd p hp t ht).log (hf p hp t ht).ne']
  refine forall₂_congr fun p hp => ?_
  have h0 := hpos p hp
  constructor
  · intro h s hs t ht hst
    have := h hs ht hst
    rw [example_2_6_11_formula (hf p hp s hs) (hd p hp s hs),
      example_2_6_11_formula (hf p hp t ht) (hd p hp t ht)] at this
    exact le_of_mul_le_mul_left (by linarith) h0
  · intro h s hs t ht hst
    have := mul_le_mul_of_nonneg_left (h hs ht hst) h0.le
    rw [example_2_6_11_formula (hf p hp s hs) (hd p hp s hs),
      example_2_6_11_formula (hf p hp t ht) (hd p hp t ht)]
    linarith

/-- **Example 2.6.11**, second claim (Topkis, p. 66): if the demand function is log-supermodular in
`(p, t)`, then the price elasticity of demand is decreasing in `t`. -/
theorem example_2_6_11_of_logSupermodular {τ : Type*} [Lattice τ] {f : ℝ → τ → ℝ} {P : Set ℝ}
    {T : Set τ} (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p)
    (h : LogSupermodularOn (fun x : ℝ × τ => f x.1 x.2) (P ×ˢ T)) :
    ∀ p ∈ P, AntitoneOn (priceElasticity f p) T :=
  (example_2_6_11 hP hne hpos (fun p hp t ht => h.1 (p, t) ⟨hp, ht⟩) hd).2
    (theorem_2_6_1_prod (f := fun p t => Real.log (f p t)) h.2)

/-- **Example 2.6.11**, third claim (Topkis, p. 66): if `t` is in a chain, then the demand function
is log-supermodular in `(p, t)` if and only if the price elasticity is decreasing in `t`. -/
theorem example_2_6_11_chain {τ : Type*} [LinearOrder τ] {f : ℝ → τ → ℝ} {P : Set ℝ} {T : Set τ}
    (hP : Convex ℝ P) (hne : (interior P).Nonempty) (hpos : ∀ p ∈ P, 0 < p)
    (hf : ∀ p ∈ P, ∀ t ∈ T, 0 < f p t)
    (hd : ∀ p ∈ P, ∀ t ∈ T, DifferentiableAt ℝ (fun q => f q t) p) :
    LogSupermodularOn (fun x : ℝ × τ => f x.1 x.2) (P ×ˢ T) ↔
      ∀ p ∈ P, AntitoneOn (priceElasticity f p) T :=
  ⟨example_2_6_11_of_logSupermodular hP hne hpos hd, fun h =>
    ⟨fun x hx => hf x.1 hx.1 x.2 hx.2, (corollary_2_6_1_prod
      (f := fun p t => Real.log (f p t))).2 ((example_2_6_11 hP hne hpos hf hd).1 h)⟩⟩

/-- An instance of Example 2.6.11: the demand `f p t = p ^ (-exp (-t))` for `p > 0` has price
elasticity `exp (-t)`, which is decreasing in `t`; so the demand is log-supermodular. -/
theorem example_2_6_11_instance :
    LogSupermodularOn (fun x : ℝ × ℝ => x.1 ^ (-Real.exp (-x.2))) (Set.Ioi 0 ×ˢ Set.univ) := by
  refine (example_2_6_11_chain (f := fun p t : ℝ => p ^ (-Real.exp (-t))) (convex_Ioi 0)
    (by simp) (fun p hp => hp) (fun p hp t _ => Real.rpow_pos_of_pos hp _)
    fun p hp t _ =>
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hp))).differentiableAt).2 ?_
  intro p hp s _ t _ hst
  have hp0 : (0 : ℝ) < p := hp
  have key : ∀ r : ℝ, priceElasticity (fun p t : ℝ => p ^ (-Real.exp (-t))) p r =
      Real.exp (-r) := by
    intro r
    have h1 : 0 < p ^ (-Real.exp (-r)) := Real.rpow_pos_of_pos hp0 _
    rw [priceElasticity, (Real.hasDerivAt_rpow_const (Or.inl hp0.ne')).deriv,
      Real.rpow_sub_one hp0.ne']
    field_simp
  rw [key, key]
  exact Real.exp_le_exp.2 (neg_le_neg hst)

end Topkis.SupermodularFunctions
