/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Deriv
import TopkisSupermodularFunctions.DerivativeCriteria
import TopkisSupermodularFunctions.GeneralizedComposition

/-!
# Cost functions: cost complementarity, economies of scope, supportability

Topkis, *Supermodularity and Complementarity*, pp. 53-55. The production vectors are the
nonnegative vectors `x : ι → ℝ` for a finite set `ι` of products, and `c` is a cost function.

* Weak cost complementarity is submodularity for `x ≥ 0`
  (`claim_2_6_weakCostComplementarity_iff_submodular`); cost complementarity is submodularity of
  `c (x + y)` in `(x, y)` (`claim_2_6_costComplementarity_iff`).
* With continuity, cost complementarity is submodularity together with concavity in each component
  (`claim_2_6_costComplementarity_iff_concave`).
* Lemma 2.6.3: with continuity and `c 0 ≥ 0`, cost complementarity implies supportability. The
  proof adds one product at a time, as the book's price vector does. Without continuity the
  conclusion fails (`lemma_2_6_3_continuity_needed`).
* The claims for twice differentiable `c` use the partial derivatives of `DerivativeCriteria`,
  taken at all `x ≥ 0`, or only at `x > 0` for a `c` that is continuous for `x ≥ 0`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Definitions -/

/-- **Weak cost complementarity** (Topkis, p. 53): inequality (2.6.1) for nonnegative vectors such
that `y i > 0` implies `z i = 0`. -/
def WeakCostComplementarity {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y z : ι → ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (∀ i, 0 < y i → z i = 0) →
    c (x + y + z) - c (x + z) ≤ c (x + y) - c x

/-- **Cost complementarity** (Topkis, p. 53): inequality (2.6.1) for all nonnegative vectors. -/
def CostComplementarity {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y z : ι → ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → c (x + y + z) - c (x + z) ≤ c (x + y) - c x

/-- **Economies of scope** (Topkis, p. 54). -/
def EconomiesOfScope {ι : Type*} (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → c (x + y) ≤ c x + c y

/-- A cost function is **supportable** (Topkis, p. 54): for each production vector `x ≠ 0` there are
prices at which the profit is zero at `x` and not positive at any smaller production vector. -/
def Supportable {ι : Type*} [Fintype ι] (c : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ x → x ≠ 0 → ∃ p : ι → ℝ, ∑ i, p i * x i = c x ∧
    ∀ y : ι → ℝ, 0 ≤ y → y ≤ x → ∑ i, p i * y i ≤ c y

/-- The nonnegative orthant as a box. -/
theorem orthant_eq_box {ι : Type*} :
    {x : ι → ℝ | 0 ≤ x} = Set.univ.pi fun _ => Set.Ici (0 : ℝ) := by
  ext x
  simp [Pi.le_def]

/-! ### Weak cost complementarity -/

/-- The remark after (2.6.1) (Topkis, p. 53): if `y i > 0` implies `z i = 0`, then
`y ⊔ z = y + z` and `y ⊓ z = 0`. -/
theorem claim_2_6_disjoint_support {ι : Type*} {y z : ι → ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ i, 0 < y i → z i = 0) : y ⊔ z = y + z ∧ y ⊓ z = 0 := by
  constructor <;> funext i <;> rcases (Pi.le_def.1 hy i).eq_or_lt with h0 | h0
  · have h1 : y i = 0 := h0.symm
    simpa [h1] using hz i
  · simpa [h i h0] using hy i
  · have h1 : y i = 0 := h0.symm
    simpa [h1] using hz i
  · simpa [h i h0] using hy i

/-- Cost complementarity implies weak cost complementarity (Topkis, p. 54). -/
theorem CostComplementarity.weak {ι : Type*} {c : (ι → ℝ) → ℝ} (h : CostComplementarity c) :
    WeakCostComplementarity c := fun x y z hx hy hz _ => h x y z hx hy hz

/-- Weak cost complementarity is submodularity of the cost function for `x ≥ 0` (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_submodular {ι : Type*} {c : (ι → ℝ) → ℝ} :
    WeakCostComplementarity c ↔ SubmodularOn c {x | 0 ≤ x} := by
  rw [submodularOn_iff]
  constructor
  · intro h u hu v hv
    have hu' : (0 : ι → ℝ) ≤ u := hu
    have hv' : (0 : ι → ℝ) ≤ v := hv
    have := h (u ⊓ v) (u - u ⊓ v) (v - u ⊓ v) (le_inf hu' hv') (sub_nonneg.2 inf_le_left)
      (sub_nonneg.2 inf_le_right) (fun i hi => by
        simp only [Pi.sub_apply, Pi.inf_apply] at hi ⊢
        rcases le_total (u i) (v i) with h1 | h1
        · rw [inf_eq_left.2 h1] at hi; linarith
        · rw [inf_eq_right.2 h1, sub_self])
    have e : u ⊓ v + (u - u ⊓ v) + (v - u ⊓ v) = u ⊔ v := by
      have := inf_add_sup u v
      rw [← sub_eq_zero] at this ⊢
      rw [← neg_eq_zero, ← this]
      abel
    rw [e, add_sub_cancel, add_sub_cancel] at this
    linarith
  · intro h x y z hx hy hz hyz
    obtain ⟨e1, e2⟩ := claim_2_6_disjoint_support hy hz hyz
    have := h (x := x + y) (add_nonneg hx hy) (y := x + z) (add_nonneg hx hz)
    rw [← add_sup, ← add_inf, e1, e2, add_zero, ← add_assoc] at this
    linarith

/-- Weak cost complementarity is the property of decreasing differences for `x ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_decreasingDiff {ι : Type*} [Finite ι]
    [DecidableEq ι] {c : (ι → ℝ) → ℝ} :
    WeakCostComplementarity c ↔ DecreasingDiffPiOn c {x | 0 ≤ x} := by
  rw [claim_2_6_weakCostComplementarity_iff_submodular, orthant_eq_box]
  exact corollary_2_6_1_box_submodular

/-- It is enough to add units of a single other product in the definition of weak cost
complementarity (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_iff_unit {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} : WeakCostComplementarity c ↔ ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → ∀ i, y i = 0 →
      ∀ ε > (0 : ℝ), c (x + y + Pi.single i ε) - c (x + Pi.single i ε) ≤ c (x + y) - c x := by
  constructor
  · intro h x y hx hy i hi ε hε
    refine h x y (Pi.single i ε) hx hy (Pi.single_nonneg.2 hε.le) fun k hk => ?_
    have : k ≠ i := fun e => by rw [e, hi] at hk; exact lt_irrefl _ hk
    simp [this]
  · intro h
    rw [claim_2_6_weakCostComplementarity_iff_decreasingDiff, orthant_eq_box, DecreasingDiffPiOn,
      increasingDiffPiOn_box_iff]
    intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    rcases hbb.eq_or_lt with rfl | hbb
    · simp
    have hmem : Function.update (Function.update z i a) j b ∈
        Set.univ.pi fun _ => Set.Ici (0 : ℝ) :=
      update_mem_box (update_mem_box hz ha) hb
    have := h (Function.update (Function.update z i a) j b) (Pi.single i (a' - a))
      (fun k => hmem k trivial) (Pi.single_nonneg.2 (sub_nonneg.2 haa)) j (by simp [hij.symm])
      (b' - b) (sub_pos.2 hbb)
    have e : ∀ p q : ℝ, Function.update (Function.update z i a) j b + Pi.single i (p - a) +
        Pi.single j (q - b) = Function.update (Function.update z i p) j q := by
      intro p q
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    have e1 := e a' b'
    have e2 := e a b'
    have e3 := e a' b
    simp only [sub_self, Pi.single_zero, add_zero] at e2 e3
    rw [e1, e2, e3] at this
    linarith

/-- For a cost function with second partial derivatives at all `x ≥ 0`, weak cost complementarity
means that the mixed ones are nonpositive (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_deriv {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ}
    (hd : ∀ i, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    WeakCostComplementarity c ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : ι → ℝ, 0 ≤ x →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hb : ∀ x : ι → ℝ, x ∈ Set.univ.pi (fun _ : ι => Set.Ici (0 : ℝ)) ↔ 0 ≤ x := fun x => by
    rw [← orthant_eq_box]; rfl
  rw [claim_2_6_weakCostComplementarity_iff_submodular, orthant_eq_box,
    claim_2_6_submodular_deriv2 (fun _ => convex_Ici 0) (by simp)
      (fun i x hx => hd i x ((hb x).1 hx)) fun i j hij x hx => hd2 hij x ((hb x).1 hx)]
  simp only [hb]

/-- The same criterion with the derivatives at `x > 0` only, for a cost function that is continuous
for `x ≥ 0` (Topkis, p. 53). -/
theorem claim_2_6_weakCostComplementarity_deriv_interior {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hc : ContinuousOn c {x | 0 ≤ x})
    (hd : ∀ i, ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    WeakCostComplementarity c ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ x : ι → ℝ, (∀ k, 0 < x k) →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hb : ∀ x : ι → ℝ, x ∈ Set.univ.pi (fun _ : ι => interior (Set.Ici (0 : ℝ))) ↔
      ∀ k, 0 < x k := fun x => by simp
  rw [orthant_eq_box] at hc
  rw [claim_2_6_weakCostComplementarity_iff_decreasingDiff, orthant_eq_box, DecreasingDiffPiOn,
    claim_2_6_deriv2_interior (f := fun x => -c x) (fun _ => convex_Ici 0) (by simp) hc.neg
      (fun i x hx => (hd i x ((hb x).1 hx)).neg) fun i j hij x hx => by
        rw [partialDeriv_neg]
        exact (hd2 hij x ((hb x).1 hx)).neg]
  simp only [hb, partialDeriv_neg, Left.nonneg_neg_iff]

/-! ### Cost complementarity -/

/-- Cost complementarity is submodularity of `c (x + y)` in `(x, y)` for `x ≥ 0` and `y ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_iff {ι : Type*} {c : (ι → ℝ) → ℝ} :
    CostComplementarity c ↔ SubmodularOn (fun p : (ι → ℝ) × (ι → ℝ) => c (p.1 + p.2))
      ({x | 0 ≤ x} ×ˢ {y | 0 ≤ y}) := by
  rw [submodularOn_iff]
  constructor
  · rintro h ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩
    replace hu : (0 : ι → ℝ) ≤ u := hu
    replace hv : (0 : ι → ℝ) ≤ v := hv
    replace hu' : (0 : ι → ℝ) ≤ u' := hu'
    replace hv' : (0 : ι → ℝ) ≤ v' := hv'
    have := h (u ⊓ u' + v ⊓ v') (u - u ⊓ u' + (v - v ⊓ v')) (u' - u ⊓ u' + (v' - v ⊓ v'))
      (add_nonneg (le_inf hu hu') (le_inf hv hv'))
      (add_nonneg (sub_nonneg.2 inf_le_left) (sub_nonneg.2 inf_le_left))
      (add_nonneg (sub_nonneg.2 inf_le_right) (sub_nonneg.2 inf_le_right))
    have s1 : u ⊔ u' = u + u' - u ⊓ u' := by rw [← inf_add_sup u u', add_sub_cancel_left]
    have s2 : v ⊔ v' = v + v' - v ⊓ v' := by rw [← inf_add_sup v v', add_sub_cancel_left]
    have e1 : u ⊓ u' + v ⊓ v' + (u - u ⊓ u' + (v - v ⊓ v')) = u + v := by abel
    have e2 : u ⊓ u' + v ⊓ v' + (u' - u ⊓ u' + (v' - v ⊓ v')) = u' + v' := by abel
    have e3 : u + v + (u' - u ⊓ u' + (v' - v ⊓ v')) = u ⊔ u' + v ⊔ v' := by
      rw [s1, s2]; abel
    rw [e1, e2, e3] at this
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    linarith
  · intro h x y z hx hy hz
    have := h (x := (x + y, 0)) ⟨add_nonneg hx hy, le_refl (0 : ι → ℝ)⟩ (y := (x, z)) ⟨hx, hz⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (le_add_of_nonneg_right hy),
      inf_eq_right.2 (le_add_of_nonneg_right hy), sup_eq_right.2 hz, inf_eq_left.2 hz,
      add_zero] at this
    linarith

/-- Cost complementarity implies that the cost function is submodular for `x ≥ 0`
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_submodular {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) : SubmodularOn c {x | 0 ≤ x} :=
  claim_2_6_weakCostComplementarity_iff_submodular.1 h.weak

/-- Cost complementarity gives concavity in a component in which the cost function is
continuous. -/
theorem CostComplementarity.concaveOn_update {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) {x : ι → ℝ} (hx : 0 ≤ x) {i : ι}
    (hc : ContinuousOn (fun a => c (Function.update x i a)) (Set.Ici 0)) :
    ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) := by
  refine neg_convexOn_iff.1 (convexOn_of_midpoint (convex_Ici 0)
    (hc.neg.mono interior_subset) fun y hy z _ hyz => ?_)
  have hx' : 0 ≤ Function.update x i y := fun k => by
    by_cases hk : k = i
    · subst hk; simpa using hy
    · simpa [hk] using hx k
  have hs : (0 : ι → ℝ) ≤ Pi.single i ((z - y) / 2) := Pi.single_nonneg.2 (by linarith)
  have := h _ _ _ hx' hs hs
  have e1 : Function.update x i y + Pi.single i ((z - y) / 2) =
      Function.update x i ((y + z) / 2) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  have e2 : Function.update x i ((y + z) / 2) + Pi.single i ((z - y) / 2) =
      Function.update x i z := by
    funext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  rw [e1, e2] at this
  simp only [Pi.neg_apply]
  linarith

/-- Restriction of a continuous cost function to one component. -/
theorem continuousOn_update_orthant {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (hc : ContinuousOn c {x | 0 ≤ x}) {x : ι → ℝ} (hx : 0 ≤ x) (i : ι) :
    ContinuousOn (fun a => c (Function.update x i a)) (Set.Ici 0) := by
  refine hc.comp (f := fun a : ℝ => Function.update x i a) (by fun_prop) fun a ha k => ?_
  by_cases hk : k = i
  · subst hk; simpa using ha
  · simpa [hk] using hx k

/-- Cost complementarity and continuity imply that the cost function is concave in each component
(Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_concave {ι : Type*} [DecidableEq ι] {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) (hc : ContinuousOn c {x | 0 ≤ x}) {x : ι → ℝ} (hx : 0 ≤ x)
    (i : ι) : ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) :=
  h.concaveOn_update hx (continuousOn_update_orthant hc hx i)

/-- Conversely, a cost function that is submodular and concave in each component exhibits cost
complementarity (Topkis, p. 53). No continuity is needed. -/
theorem claim_2_6_costComplementarity_of_concave {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hs : SubmodularOn c {x | 0 ≤ x})
    (hcv : ∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a)) : CostComplementarity c := by
  intro x y z hx hy hz
  rw [orthant_eq_box] at hs
  have hb : ∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.univ.pi (fun _ : ι => Set.Ici (0 : ℝ)) :=
    fun x hx k _ => hx k
  have := increment_le_of_increasingDiff_convex (G := fun x => -c x) (theorem_2_6_1 hs)
    (fun i w hw => (hcv w (fun k => hw k trivial) i).neg) (u := x) (v := x + z) (δ := y)
    (hb _ hx) (hb _ (add_nonneg hx hz)) (hb _ (add_nonneg hx hy))
    (hb _ (add_nonneg (add_nonneg hx hz) hy)) (le_add_of_nonneg_right hz) hy
  rw [add_right_comm x z y] at this
  linarith

/-- For a continuous cost function, cost complementarity is submodularity together with concavity
in each component (Topkis, p. 53). -/
theorem claim_2_6_costComplementarity_iff_concave {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hc : ContinuousOn c {x | 0 ≤ x}) :
    CostComplementarity c ↔ SubmodularOn c {x | 0 ≤ x} ∧ ∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a) :=
  ⟨fun h => ⟨claim_2_6_costComplementarity_submodular h,
    fun _ hx i => claim_2_6_costComplementarity_concave h hc hx i⟩,
    fun h => claim_2_6_costComplementarity_of_concave h.1 h.2⟩

/-- For a cost function with second partial derivatives at all `x ≥ 0`, cost complementarity means
that all of them, not only the mixed ones, are nonpositive (Topkis, pp. 53-54). -/
theorem claim_2_6_costComplementarity_deriv {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ}
    (hd : ∀ i, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun a => c (Function.update x i a)) (x i))
    (hd2 : ∀ i j, ∀ x : ι → ℝ, 0 ≤ x →
      DifferentiableAt ℝ (fun b => partialDeriv c i (Function.update x j b)) (x j)) :
    CostComplementarity c ↔ ∀ i j : ι, ∀ x : ι → ℝ, 0 ≤ x →
      partialDeriv (partialDeriv c i) j x ≤ 0 := by
  have hup : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ Function.update x i a := by
    intro x hx i a ha k
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hx k
  -- the component function and its derivative
  have d1 : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun a => -c (Function.update x i a)) a := by
    intro x hx i a ha
    have := hd i _ (hup x hx i a ha)
    simp only [Function.update_idem, Function.update_self] at this
    exact this.neg
  have e1 : ∀ x : ι → ℝ, ∀ i, deriv (fun a => -c (Function.update x i a)) =
      fun a => -partialDeriv c i (Function.update x i a) := by
    intro x i
    funext a
    rw [partialDeriv_update]
    exact deriv.fun_neg
  have d2 : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun a => -partialDeriv c i (Function.update x i a)) a := by
    intro x hx i a ha
    have := hd2 i i _ (hup x hx i a ha)
    simp only [Function.update_idem, Function.update_self] at this
    exact this.neg
  have e2 : ∀ x : ι → ℝ, ∀ i a, deriv (fun a => -partialDeriv c i (Function.update x i a)) a =
      -partialDeriv (partialDeriv c i) i (Function.update x i a) := by
    intro x i a
    rw [partialDeriv_update (partialDeriv c i) i x a]
    exact deriv.fun_neg
  have hne : (interior (Set.Ici (0 : ℝ))).Nonempty := by simp
  have hconc : (∀ x : ι → ℝ, 0 ≤ x → ∀ i,
      ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a)) ↔
      ∀ i, ∀ x : ι → ℝ, 0 ≤ x → partialDeriv (partialDeriv c i) i x ≤ 0 := by
    constructor
    · intro h i x hx
      have h1 : MonotoneOn (deriv fun a => -c (Function.update x i a)) (Set.Ici 0) :=
        ConvexOn.monotoneOn_deriv (h x hx i).neg (d1 x hx i)
      rw [e1] at h1
      have h2 := (monotoneOn_iff_deriv_nonneg (convex_Ici 0) hne (d2 x hx i)).1 h1 (x i) (hx i)
      rw [e2, Function.update_eq_self] at h2
      linarith
    · intro h x hx i
      refine neg_convexOn_iff.1 (MonotoneOn.convexOn_of_deriv (convex_Ici 0)
        (fun a ha => (d1 x hx i a ha).continuousAt.continuousWithinAt)
        (fun a ha => (d1 x hx i a (interior_subset ha)).differentiableWithinAt) ?_)
      refine MonotoneOn.mono (s := Set.Ici 0) ?_ interior_subset
      change MonotoneOn (deriv fun a => -c (Function.update x i a)) (Set.Ici 0)
      rw [e1]
      refine (monotoneOn_iff_deriv_nonneg (convex_Ici 0) hne (d2 x hx i)).2 fun a ha => ?_
      rw [e2]
      linarith [h i _ (hup x hx i a ha)]
  have hw := claim_2_6_weakCostComplementarity_deriv hd fun i j _ => hd2 i j
  constructor
  · intro h i j x hx
    by_cases hij : i = j
    · subst hij
      exact hconc.1 (fun x hx i => h.concaveOn_update hx fun a ha => by
        have h1 := (d1 x hx i a ha).neg.continuousAt.continuousWithinAt (s := Set.Ici 0)
        refine h1.congr (fun b _ => ?_) ?_ <;> simp) i x hx
    · exact hw.1 h.weak hij x hx
  · intro h
    exact claim_2_6_costComplementarity_of_concave
      (claim_2_6_weakCostComplementarity_iff_submodular.1 (hw.2 fun i j _ => h i j))
      (hconc.2 fun i => h i i)

/-! ### Subadditivity, economies of scope and natural monopoly -/

/-- A subadditive cost function exhibits economies of scope (Topkis, p. 54). -/
theorem claim_2_6_subadditive_economiesOfScope {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : SubadditiveOn c {x | 0 ≤ x}) : EconomiesOfScope c :=
  fun _ _ hx hy _ => subadditiveOn_iff.1 h hx hy

/-- If `c 0 = 0`, cost complementarity implies subadditivity (Topkis, p. 54); `c 0 ≥ 0` is
enough. -/
theorem claim_2_6_costComplementarity_subadditive {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : CostComplementarity c) (h0 : 0 ≤ c 0) : SubadditiveOn c {x | 0 ≤ x} :=
  subadditiveOn_iff.2 fun x hx y hy => by
    have := h 0 x y le_rfl hx hy
    rw [zero_add, zero_add] at this
    linarith

/-- If `c 0 = 0`, weak cost complementarity implies economies of scope (Topkis, p. 54); `c 0 ≥ 0` is
enough. -/
theorem claim_2_6_weakCostComplementarity_economiesOfScope {ι : Type*} {c : (ι → ℝ) → ℝ}
    (h : WeakCostComplementarity c) (h0 : 0 ≤ c 0) : EconomiesOfScope c := by
  intro x y hx hy hxy
  have := h 0 x y le_rfl hx hy fun i hi => by
    have h1 : x i ⊓ y i = 0 := congrFun hxy i
    rcases le_total (x i) (y i) with h2 | h2
    · rw [inf_eq_left.2 h2] at h1; linarith
    · rwa [inf_eq_right.2 h2] at h1
  rw [zero_add, zero_add] at this
  linarith

/-- **Natural monopoly** (Topkis, p. 54): if the common cost function of the firms is subadditive,
then one firm produces any total output at no greater cost than several firms together. -/
theorem claim_2_6_natural_monopoly {ι κ : Type*} {c : (ι → ℝ) → ℝ}
    (h : SubadditiveOn c {x | 0 ≤ x}) {s : Finset κ} (hs : s.Nonempty) (x : κ → ι → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) : c (∑ k ∈ s, x k) ≤ ∑ k ∈ s, c (x k) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons k s hk hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := ih fun l hl => hx l (Finset.mem_cons_of_mem hl)
    have h2 := subadditiveOn_iff.1 h (hx k (Finset.mem_cons_self k s))
      (Finset.sum_nonneg fun l hl => hx l (Finset.mem_cons_of_mem hl))
    linarith

/-! ### Lemma 2.6.3 -/

/-- The construction behind Lemma 2.6.3: a submodular cost function that is concave in each
component, with `c 0 ≥ 0`, is supportable. The prices are built by adding one product at a time;
the price of a new product is the additional cost per unit. -/
theorem supportable_of_submodular_concave {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → ℝ) → ℝ} (hs : SubmodularOn c {x | 0 ≤ x})
    (hcv : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ConcaveOn ℝ (Set.Ici 0) fun a => c (Function.update x i a))
    (h0 : 0 ≤ c 0) : Supportable c := by
  rw [orthant_eq_box] at hs
  have hid : IncreasingDiffPiOn (fun x => -c x) (Set.univ.pi fun _ : ι => Set.Ici (0 : ℝ)) :=
    theorem_2_6_1 hs
  have hup : ∀ x : ι → ℝ, 0 ≤ x → ∀ i, ∀ a : ℝ, 0 ≤ a → 0 ≤ Function.update x i a := by
    intro x hx i a ha k
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hx k
  have hsum : ∀ (p y : ι → ℝ) (i : ι) (q : ℝ), ∑ k, Function.update p i q k * y k =
      ∑ k, p k * Function.update y i 0 k + q * y i := by
    intro p y i q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ) (fun k => p k * Function.update y i 0 k)
        (Finset.mem_univ i)]
    have : ∑ k ∈ Finset.univ.erase i, Function.update p i q k * y k =
        ∑ k ∈ Finset.univ.erase i, p k * Function.update y i 0 k :=
      Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [this]
    simp
    ring
  -- the bound on the additional cost of the units `y i` of product `i`
  have hstep : ∀ x y : ι → ℝ, 0 ≤ y → y ≤ x → ∀ i, 0 < x i →
      (c x - c (Function.update x i 0)) / x i * y i ≤ c y - c (Function.update y i 0) := by
    intro x y hy hyx i hi
    have hx : 0 ≤ x := hy.trans hyx
    have h1 := hid.step_le (i := i) (p := 0) (q := x i) (Set.mem_Ici.2 le_rfl) (hx i) (hx i)
      (u := y) (v := x) (fun k _ => hy k) (fun k _ => hx k) fun k _ => hyx k
    rw [Function.update_eq_self] at h1
    have h2 := (hcv y hy i).2 (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (le_refl (0 : ℝ)))
      (show 0 ≤ y i / x i from div_nonneg (hy i) hi.le)
      (show 0 ≤ 1 - y i / x i from sub_nonneg.2 ((div_le_one hi).2 (hyx i))) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hi.ne',
      Function.update_eq_self] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (show c x - c (Function.update x i 0) ≤
        c (Function.update y i (x i)) - c (Function.update y i 0) by linarith)
      (show 0 ≤ y i / x i from div_nonneg (hy i) hi.le)
    have e : (c x - c (Function.update x i 0)) / x i * y i =
        y i / x i * (c x - c (Function.update x i 0)) := by ring
    rw [e]
    linarith
  have key : ∀ s : Finset ι, ∀ x : ι → ℝ, 0 ≤ x → (∀ i, i ∉ s → x i = 0) → x ≠ 0 →
      ∃ p : ι → ℝ, ∑ i, p i * x i = c x ∧
        ∀ y : ι → ℝ, 0 ≤ y → y ≤ x → ∑ i, p i * y i ≤ c y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ hx0 hne => absurd (funext fun i => hx0 i (by simp)) hne
    | insert i s _ ih =>
      intro x hx hx0 hne
      by_cases hxi : x i = 0
      · refine ih x hx (fun k hk => ?_) hne
        by_cases hki : k = i
        · rw [hki, hxi]
        · exact hx0 k (by simp [hki, hk])
      have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
      have hw := hup x hx i 0 le_rfl
      by_cases hw0 : Function.update x i 0 = 0
      · refine ⟨Function.update 0 i (c x / x i), ?_, fun y hy hyx => ?_⟩
        · rw [hsum]
          simp [div_mul_cancel₀ _ hxi]
        · rw [hsum]
          have hy0 : Function.update y i 0 = 0 := by
            refine le_antisymm ?_ (hup y hy i 0 le_rfl)
            rw [← hw0]
            intro k
            by_cases hk : k = i
            · subst hk; simp
            · simpa [hk] using hyx k
          have h1 := hstep x y hy hyx i hpos
          rw [hw0, hy0] at h1
          have h2 : c 0 / x i * y i ≤ c 0 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
            exact mul_le_mul_of_nonneg_left (hyx i) h0
          have h3 : (c x - c 0) / x i * y i = c x / x i * y i - c 0 / x i * y i := by ring
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          linarith
      · obtain ⟨p, hp1, hp2⟩ := ih _ hw (fun k hk => by
          by_cases hki : k = i
          · subst hki; simp
          · simpa [hki] using hx0 k (by simp [hki, hk])) hw0
        refine ⟨Function.update p i ((c x - c (Function.update x i 0)) / x i), ?_,
          fun y hy hyx => ?_⟩
        · rw [hsum, hp1, div_mul_cancel₀ _ hxi]
          ring
        · rw [hsum]
          have h1 := hp2 _ (hup y hy i 0 le_rfl) (fun k => by
            by_cases hk : k = i
            · subst hk; simp
            · simpa [hk] using hyx k)
          have h2 := hstep x y hy hyx i hpos
          linarith
  exact fun x hx hne => key Finset.univ x hx (fun i hi => absurd (Finset.mem_univ i) hi) hne

/-- **Lemma 2.6.3** (Topkis, p. 54, from Sharkey and Telser): if the cost function exhibits cost
complementarity, is continuous for `x ≥ 0`, and `c 0 ≥ 0`, then it is supportable. -/
theorem lemma_2_6_3 {ι : Type*} [Fintype ι] {c : (ι → ℝ) → ℝ} (h : CostComplementarity c)
    (hc : ContinuousOn c {x | 0 ≤ x}) (h0 : 0 ≤ c 0) : Supportable c := by
  classical
  exact supportable_of_submodular_concave (claim_2_6_costComplementarity_submodular h)
    (fun _ hx i => claim_2_6_costComplementarity_concave h hc hx i) h0

/-- An additive function that is continuous at no point cannot have `g t / t` decreasing on
`(0, 1]`. -/
theorem additive_ratio_not_antitone {g : ℝ →+ ℝ} (hg : ∀ x, ¬ ContinuousAt g x) :
    ¬ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * g 1 ≤ g t := by
  intro h
  -- the inequality at `t` and at `1 - t` gives equality on `[0, 1]`
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g t = t * g 1 := by
    intro t h0 h1
    have a1 := h t h0 h1
    have a2 := h (1 - t) (by linarith) (by linarith)
    rw [map_sub] at a2
    linarith
  refine hg (1 / 2) ?_
  have h2 : ContinuousAt (fun t : ℝ => t * g 1) (1 / 2) := by fun_prop
  refine h2.congr ?_
  filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 1 by norm_num)] with t ht
  exact (h1 t ht.1.le ht.2.le).symm

/-- Without continuity, cost complementarity implies neither concavity in each component (Topkis,
p. 53) nor supportability, even for one product and `c 0 = 0`. So continuity cannot be dropped in
Lemma 2.6.3. -/
theorem lemma_2_6_3_continuity_needed : ∃ c : (Fin 1 → ℝ) → ℝ, CostComplementarity c ∧ c 0 = 0 ∧
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun a => c (Function.update 0 0 a)) ∧ ¬ Supportable c := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  refine ⟨fun x => g (x 0), fun x y z _ _ _ => ?_, by simp, ?_, fun h => ?_⟩
  · simp only [Pi.add_apply, map_add]
    linarith
  · simpa using not_concaveOn_of_nowhere_continuous hg (Y := Set.Ici 0) (by simp)
  · obtain ⟨p, h1, h2⟩ := h 1 zero_le_one one_ne_zero
    refine additive_ratio_not_antitone hg fun t ht0 ht1 => ?_
    have h3 := h2 (fun _ => t) (fun _ => ht0) fun _ => ht1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.one_apply,
      mul_one] at h1 h3
    rw [← h1]
    linarith

/-- A concrete instance: with two products and the cost `c x = min (x₀ + x₁) 1`, all the hypotheses
of Lemma 2.6.3 hold, so this cost function is supportable. -/
theorem lemma_2_6_3_instance : CostComplementarity (fun x : Fin 2 → ℝ => min (x 0 + x 1) 1) ∧
    Supportable fun x : Fin 2 → ℝ => min (x 0 + x 1) 1 := by
  have h : CostComplementarity fun x : Fin 2 → ℝ => min (x 0 + x 1) 1 := by
    intro x y z _ hy hz
    have h1 : 0 ≤ y 0 + y 1 := add_nonneg (hy 0) (hy 1)
    have h2 : 0 ≤ z 0 + z 1 := add_nonneg (hz 0) (hz 1)
    simp only [Pi.add_apply]
    rcases min_cases (x 0 + y 0 + z 0 + (x 1 + y 1 + z 1)) 1 with h3 | h3 <;>
      rcases min_cases (x 0 + z 0 + (x 1 + z 1)) 1 with h4 | h4 <;>
      rcases min_cases (x 0 + y 0 + (x 1 + y 1)) 1 with h5 | h5 <;>
      rcases min_cases (x 0 + x 1) 1 with h6 | h6 <;> linarith
  exact ⟨h, lemma_2_6_3 h (by fun_prop) (by simp)⟩

end Topkis.SupermodularFunctions
