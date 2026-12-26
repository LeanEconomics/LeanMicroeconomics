/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.ConvexComposition

/-!
# Generalized compositions and products

Topkis, *Supermodularity and Complementarity*, pp. 55-58: Lemma 2.6.4 (the function
`g (f₁ x, ..., fₖ x, x)`), its special case for an increasing convex function of an increasing
supermodular function, and Corollary 2.6.3 (products of nonnegative supermodular functions).

The domain `X` is a sublattice of any lattice. The inequality (2.6.2) of the book is isolated as
`increment_le_of_increasingDiff_convex`: a function on a box that has increasing differences and is
convex in each variable has increments `G (u + δ) - G u` that increase in `u`. It is used again
for cost complementarity.
-/

namespace Topkis.SupermodularFunctions

/-! ### Increments of a function that is supermodular and convex in each variable -/

/-- If `G` has increasing differences on a box and is convex in each variable, then the increment
`G (u + δ) - G u`, with `δ ≥ 0`, is increasing in `u`. -/
theorem increment_le_of_increasingDiff_convex {ι : Type*} [Finite ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} {Z : ι → Set ℝ} (h : IncreasingDiffPiOn G (Set.univ.pi Z))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi Z, ConvexOn ℝ (Z i) fun a => G (Function.update z i a))
    {u v δ : ι → ℝ} (hu : u ∈ Set.univ.pi Z) (hv : v ∈ Set.univ.pi Z)
    (hud : u + δ ∈ Set.univ.pi Z) (hvd : v + δ ∈ Set.univ.pi Z) (huv : u ≤ v) (hδ : 0 ≤ δ) :
    G (u + δ) - G u ≤ G (v + δ) - G v := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, G (s.piecewise (u + δ) u) - G u ≤
      G (s.piecewise (v + δ) v) - G v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hu' := piecewise_mem_box hud hu s
      have hv' := piecewise_mem_box hvd hv s
      have h1 := h.step_le (hu i trivial) (hud i trivial)
        (le_add_of_nonneg_right (hδ i)) hu' hv' (fun k _ => by
          by_cases hk : k ∈ s <;> simp [hk, huv k])
      have h2 := convexOn_increment (hc i _ hv') (hu i trivial) (hvd i trivial) (huv i) (hδ i)
      have e : ∀ w : ι → ℝ, Function.update (s.piecewise (w + δ) w) i (w i) =
          s.piecewise (w + δ) w := by
        intro w
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise (w + δ) w)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [Finset.piecewise_insert, Finset.piecewise_insert]
      simp only [e, Pi.add_apply] at h1 h2 ⊢
      linarith
  simpa using key Finset.univ

/-! ### Lemma 2.6.4 -/

/-- **Lemma 2.6.4** (Topkis, p. 56): let `X` be a sublattice of a lattice, let the finitely many
functions `fᵢ` be increasing and supermodular on `X` with values in the convex sets `Zᵢ`, and let
`g (z, x)` be supermodular in `(z, x)` on `(∏ Zᵢ) × X`, and increasing and convex in each `zᵢ`.
Then `g (f₁ x, ..., fₖ x, x)` is supermodular on `X`. -/
theorem lemma_2_6_4 {α κ : Type*} [Lattice α] [Finite κ] [DecidableEq κ] {X : Set α}
    (hX : IsSublattice X) {f : κ → α → ℝ} {Z : κ → Set ℝ} {g : (κ → ℝ) → α → ℝ}
    (hfm : ∀ i, MonotoneOn (f i) X) (hfs : ∀ i, SupermodularOn (f i) X)
    (hZ : ∀ i, Convex ℝ (Z i)) (hfZ : ∀ i, ∀ x ∈ X, f i x ∈ Z i)
    (hg : SupermodularOn (fun p : (κ → ℝ) × α => g p.1 p.2) (Set.univ.pi Z ×ˢ X))
    (hgm : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      MonotoneOn (fun a => g (Function.update z i a) x) (Z i))
    (hgc : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      ConvexOn ℝ (Z i) fun a => g (Function.update z i a) x) :
    SupermodularOn (fun x => g (fun i => f i x) x) X := by
  cases nonempty_fintype κ
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hm := hX.infClosed hx hy
  set F : α → κ → ℝ := fun x i => f i x with hF
  have hFmem : ∀ x ∈ X, F x ∈ Set.univ.pi Z := fun x hx i _ => hfZ i x hx
  have hBP : F (x ⊓ y) ≤ F x := fun i => hfm i hm hx inf_le_left
  have hBQ : F (x ⊓ y) ≤ F y := fun i => hfm i hm hy inf_le_right
  have hPA : F x ≤ F (x ⊔ y) := fun i => hfm i hx hj le_sup_left
  have hQA : F y ≤ F (x ⊔ y) := fun i => hfm i hy hj le_sup_right
  -- `w = f (x ⊔ y) + f (x ⊓ y) - f y`
  set w : κ → ℝ := F (x ⊔ y) + F (x ⊓ y) - F y with hw
  have hPw : F x ≤ w := fun i => by
    have := hfs i hx hy
    simp only [hw, hF, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwA : w ≤ F (x ⊔ y) := fun i => by
    have := hBQ i
    simp only [hw, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwmem : w ∈ Set.univ.pi Z := fun i _ =>
    (hZ i).ordConnected.out (hFmem x hx i trivial) (hFmem _ hj i trivial) ⟨hPw i, hwA i⟩
  -- monotonicity in all the `zᵢ` together
  have hmono : ∀ s : Finset κ, g (F x) (x ⊔ y) ≤ g (s.piecewise w (F x)) (x ⊔ y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      have hmem := piecewise_mem_box hwmem (hFmem x hx) s
      have := hgm i _ hmem _ hj (hFmem x hx i trivial) (hwmem i trivial) (hPw i)
      simp only at this
      have e : Function.update (s.piecewise w (F x)) i (F x i) = s.piecewise w (F x) := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise w (F x))]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rwa [e, ← Finset.piecewise_insert] at this
  have s1 : g (F x) (x ⊔ y) ≤ g w (x ⊔ y) := by simpa using hmono Finset.univ
  -- the book's inequality (2.6.2)
  have s2 : g (F y) (x ⊔ y) - g (F (x ⊓ y)) (x ⊔ y) ≤
      g (F (x ⊔ y)) (x ⊔ y) - g w (x ⊔ y) := by
    have hid : IncreasingDiffPiOn (fun z => g z (x ⊔ y)) (Set.univ.pi Z) := by
      refine theorem_2_6_1 fun z hz z' hz' => ?_
      have := hg (x := (z, x ⊔ y)) ⟨hz, hj⟩ (y := (z', x ⊔ y)) ⟨hz', hj⟩
      simpa using this
    have e1 : F (x ⊓ y) + (F y - F (x ⊓ y)) = F y := by abel
    have e2 : w + (F y - F (x ⊓ y)) = F (x ⊔ y) := by rw [hw]; abel
    have := increment_le_of_increasingDiff_convex hid (fun i z hz => hgc i z hz _ hj)
      (hFmem _ hm) hwmem (by rw [e1]; exact hFmem y hy) (by rw [e2]; exact hFmem _ hj)
      (hBP.trans hPw) (sub_nonneg.2 hBQ)
    rwa [e1, e2] at this
  have s3 := hg (x := (F x, x)) ⟨hFmem x hx, hx⟩ (y := (F (x ⊓ y), x ⊔ y)) ⟨hFmem _ hm, hj⟩
  have s4 := hg (x := (F y, y)) ⟨hFmem y hy, hy⟩ (y := (F (x ⊓ y), x)) ⟨hFmem _ hm, hx⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hBP, inf_eq_right.2 hBP,
    sup_eq_left.2 hBQ, inf_eq_right.2 hBQ, sup_eq_right.2 (le_sup_left : x ≤ x ⊔ y),
    inf_eq_left.2 (le_sup_left : x ≤ x ⊔ y)] at s3 s4
  rw [sup_comm y x, inf_comm y x] at s4
  change g (F x) x + g (F y) y ≤ g (F (x ⊔ y)) (x ⊔ y) + g (F (x ⊓ y)) (x ⊓ y)
  linarith

/-- **Lemma 2.6.4**, the version in parentheses (Topkis, p. 56): the `fᵢ` are increasing and
submodular, and `g` is decreasing and convex in each `zᵢ`. -/
theorem lemma_2_6_4_submodular {α κ : Type*} [Lattice α] [Finite κ] [DecidableEq κ] {X : Set α}
    (hX : IsSublattice X) {f : κ → α → ℝ} {Z : κ → Set ℝ} {g : (κ → ℝ) → α → ℝ}
    (hfm : ∀ i, MonotoneOn (f i) X) (hfs : ∀ i, SubmodularOn (f i) X)
    (hZ : ∀ i, Convex ℝ (Z i)) (hfZ : ∀ i, ∀ x ∈ X, f i x ∈ Z i)
    (hg : SupermodularOn (fun p : (κ → ℝ) × α => g p.1 p.2) (Set.univ.pi Z ×ˢ X))
    (hgm : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      AntitoneOn (fun a => g (Function.update z i a) x) (Z i))
    (hgc : ∀ i, ∀ z ∈ Set.univ.pi Z, ∀ x ∈ X,
      ConvexOn ℝ (Z i) fun a => g (Function.update z i a) x) :
    SupermodularOn (fun x => g (fun i => f i x) x) X := by
  cases nonempty_fintype κ
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hm := hX.infClosed hx hy
  set F : α → κ → ℝ := fun x i => f i x with hF
  have hFmem : ∀ x ∈ X, F x ∈ Set.univ.pi Z := fun x hx i _ => hfZ i x hx
  have hBP : F (x ⊓ y) ≤ F x := fun i => hfm i hm hx inf_le_left
  have hBQ : F (x ⊓ y) ≤ F y := fun i => hfm i hm hy inf_le_right
  have hQA : F y ≤ F (x ⊔ y) := fun i => hfm i hy hj le_sup_right
  set w : κ → ℝ := F (x ⊔ y) + F (x ⊓ y) - F y with hw
  have hwP : w ≤ F x := fun i => by
    have := submodularOn_iff.1 (hfs i) hx hy
    simp only [hw, hF, Pi.sub_apply, Pi.add_apply]
    linarith
  have hBw : F (x ⊓ y) ≤ w := fun i => by
    have := hQA i
    simp only [hw, Pi.sub_apply, Pi.add_apply]
    linarith
  have hwmem : w ∈ Set.univ.pi Z := fun i _ =>
    (hZ i).ordConnected.out (hFmem _ hm i trivial) (hFmem x hx i trivial) ⟨hBw i, hwP i⟩
  have hmono : ∀ s : Finset κ, g (F x) (x ⊔ y) ≤ g (s.piecewise w (F x)) (x ⊔ y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      have hmem := piecewise_mem_box hwmem (hFmem x hx) s
      have := hgm i _ hmem _ hj (hwmem i trivial) (hFmem x hx i trivial) (hwP i)
      simp only at this
      have e : Function.update (s.piecewise w (F x)) i (F x i) = s.piecewise w (F x) := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise w (F x))]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rwa [e, ← Finset.piecewise_insert] at this
  have s1 : g (F x) (x ⊔ y) ≤ g w (x ⊔ y) := by simpa using hmono Finset.univ
  have s2 : g (F y) (x ⊔ y) - g (F (x ⊓ y)) (x ⊔ y) ≤
      g (F (x ⊔ y)) (x ⊔ y) - g w (x ⊔ y) := by
    have hid : IncreasingDiffPiOn (fun z => g z (x ⊔ y)) (Set.univ.pi Z) := by
      refine theorem_2_6_1 fun z hz z' hz' => ?_
      have := hg (x := (z, x ⊔ y)) ⟨hz, hj⟩ (y := (z', x ⊔ y)) ⟨hz', hj⟩
      simpa using this
    have e1 : F (x ⊓ y) + (F y - F (x ⊓ y)) = F y := by abel
    have e2 : w + (F y - F (x ⊓ y)) = F (x ⊔ y) := by rw [hw]; abel
    have := increment_le_of_increasingDiff_convex hid (fun i z hz => hgc i z hz _ hj)
      (hFmem _ hm) hwmem (by rw [e1]; exact hFmem y hy) (by rw [e2]; exact hFmem _ hj)
      hBw (sub_nonneg.2 hBQ)
    rwa [e1, e2] at this
  have s3 := hg (x := (F x, x)) ⟨hFmem x hx, hx⟩ (y := (F (x ⊓ y), x ⊔ y)) ⟨hFmem _ hm, hj⟩
  have s4 := hg (x := (F y, y)) ⟨hFmem y hy, hy⟩ (y := (F (x ⊓ y), x)) ⟨hFmem _ hm, hx⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hBP, inf_eq_right.2 hBP,
    sup_eq_left.2 hBQ, inf_eq_right.2 hBQ, sup_eq_right.2 (le_sup_left : x ≤ x ⊔ y),
    inf_eq_left.2 (le_sup_left : x ≤ x ⊔ y)] at s3 s4
  rw [sup_comm y x, inf_comm y x] at s4
  change g (F x) x + g (F y) y ≤ g (F (x ⊔ y)) (x ⊔ y) + g (F (x ⊓ y)) (x ⊓ y)
  linarith

/-- **Lemma 2.6.4** for one inner function, `k = 1` (Topkis, p. 55): `g (f x, x)` is supermodular
when `f` is increasing and supermodular and `g (z, x)` is supermodular, and increasing and convex
in `z`. -/
theorem lemma_2_6_4_one {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X) {f : α → ℝ}
    {Z : Set ℝ} {g : ℝ → α → ℝ} (hfm : MonotoneOn f X) (hfs : SupermodularOn f X)
    (hZ : Convex ℝ Z) (hfZ : ∀ x ∈ X, f x ∈ Z)
    (hg : SupermodularOn (fun p : ℝ × α => g p.1 p.2) (Z ×ˢ X))
    (hgm : ∀ x ∈ X, MonotoneOn (fun a => g a x) Z)
    (hgc : ∀ x ∈ X, ConvexOn ℝ Z fun a => g a x) : SupermodularOn (fun x => g (f x) x) X := by
  refine lemma_2_6_4 (κ := Unit) (f := fun _ => f) (Z := fun _ => Z) (g := fun z x => g (z ()) x)
    hX (fun _ => hfm) (fun _ => hfs) (fun _ => hZ) (fun _ => hfZ) ?_ ?_ ?_
  · rintro ⟨z, x⟩ ⟨hz, hx⟩ ⟨z', x'⟩ ⟨hz', hx'⟩
    exact hg (x := (z (), x)) ⟨hz () trivial, hx⟩ (y := (z' (), x')) ⟨hz' () trivial, hx'⟩
  · intro _ z _ x hx
    simpa using hgm x hx
  · intro _ z _ x hx
    simpa using hgc x hx

/-! ### Convex transformations of supermodular functions -/

/-- The four-point inequality for an increasing convex function: `b ≤ q ≤ a` and
`p + q ≤ a + b` give `φ p + φ q ≤ φ a + φ b`. -/
theorem convex_four_point {φ : ℝ → ℝ} {Z : Set ℝ} (hφ : ConvexOn ℝ Z φ) (hm : MonotoneOn φ Z)
    {a b p q : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) (hp : p ∈ Z) (hbq : b ≤ q)
    (hqa : q ≤ a) (h : p + q ≤ a + b) : φ p + φ q ≤ φ a + φ b := by
  have hw : a + b - q ∈ Z := hφ.1.ordConnected.out hb ha ⟨by linarith, by linarith⟩
  have h1 := hm hp hw (by linarith)
  have h2 := convexOn_increment hφ (p := b) (q := a + b - q) (d := q - b) hb
    (by rwa [show a + b - q + (q - b) = a by ring]) (by linarith) (by linarith)
  rw [show b + (q - b) = q by ring, show a + b - q + (q - b) = a by ring] at h2
  linarith

/-- An increasing convex function of an increasing (decreasing) supermodular function is
supermodular (Topkis, pp. 55-56 and 58). -/
theorem claim_2_6_convex_comp {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ} (hfm : MonotoneOn f X ∨ AntitoneOn f X)
    (hfs : SupermodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z) (hφ : ConvexOn ℝ Z φ)
    (hm : MonotoneOn φ Z) : SupermodularOn (fun x => φ (f x)) X := by
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hi := hX.infClosed hx hy
  have h := hfs hx hy
  rcases hfm with hf | hf
  · exact convex_four_point hφ hm (hfZ _ hj) (hfZ _ hi) (hfZ x hx)
      (hf hi hy inf_le_right) (hf hy hj le_sup_right) h
  · have := convex_four_point hφ hm (hfZ _ hi) (hfZ _ hj) (hfZ x hx)
      (hf hy hj le_sup_right) (hf hi hy inf_le_right) (by linarith)
    simp only
    linarith

/-- A decreasing convex function of an increasing (decreasing) submodular function is supermodular
(Topkis, p. 56). -/
theorem claim_2_6_convex_comp_submodular {α : Type*} [Lattice α] {X : Set α}
    (hX : IsSublattice X) {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ}
    (hfm : MonotoneOn f X ∨ AntitoneOn f X) (hfs : SubmodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z)
    (hφ : ConvexOn ℝ Z φ) (hm : AntitoneOn φ Z) : SupermodularOn (fun x => φ (f x)) X := by
  have hφ' : ConvexOn ℝ (-Z) fun z => φ (-z) := by
    refine ⟨hφ.1.neg, fun x hx y hy a b ha hb hab => ?_⟩
    have := hφ.2 hx hy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  have := claim_2_6_convex_comp (f := fun x => -f x) (Z := -Z) (φ := fun z => φ (-z)) hX
    (hfm.symm.imp (fun h => h.neg) fun h => h.neg) hfs (fun x hx => by simpa using hfZ x hx) hφ'
    fun x hx y hy hxy => hm hy hx (by linarith)
  simpa using this

/-- An increasing concave function of an increasing (decreasing) submodular function is
submodular. -/
theorem claim_2_6_concave_comp {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : α → ℝ} {Z : Set ℝ} {φ : ℝ → ℝ} (hfm : MonotoneOn f X ∨ AntitoneOn f X)
    (hfs : SubmodularOn f X) (hfZ : ∀ x ∈ X, f x ∈ Z) (hφ : ConcaveOn ℝ Z φ)
    (hm : MonotoneOn φ Z) : SubmodularOn (fun x => φ (f x)) X :=
  claim_2_6_convex_comp_submodular (φ := fun z => -φ z) hX hfm hfs hfZ hφ.neg hm.neg

/-- The analogue for convex functions (Topkis, p. 56, from Rockafellar): an increasing convex
function of a convex function is convex. -/
theorem claim_2_6_convex_comp_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {f : E → ℝ} {φ : ℝ → ℝ} {Z : Set ℝ} (hf : ConvexOn ℝ S f) (hfZ : ∀ x ∈ S, f x ∈ Z)
    (hφ : ConvexOn ℝ Z φ) (hm : MonotoneOn φ Z) : ConvexOn ℝ S fun x => φ (f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  exact (hm (hfZ _ (hf.1 hx hy ha hb hab)) (hφ.1 (hfZ x hx) (hfZ y hy) ha hb hab)
    (hf.2 hx hy ha hb hab)).trans (hφ.2 (hfZ x hx) (hfZ y hy) ha hb hab)

/-! ### Corollary 2.6.3 -/

/-- The four-point inequality for products of nonnegative numbers. -/
theorem mul_four_point {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hp₁ : b₁ ≤ p₁) (hq₁ : b₁ ≤ q₁) (hp₂ : b₂ ≤ p₂) (hq₂ : b₂ ≤ q₂) (h₁ : p₁ + q₁ ≤ a₁ + b₁)
    (h₂ : p₂ + q₂ ≤ a₂ + b₂) : p₁ * p₂ + q₁ * q₂ ≤ a₁ * a₂ + b₁ * b₂ := by
  have h3 : (p₁ + q₁ - b₁) * (p₂ + q₂ - b₂) ≤ a₁ * a₂ :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hp₁) (sub_nonneg.2 hq₂),
    mul_nonneg (sub_nonneg.2 hq₁) (sub_nonneg.2 hp₂)]

/-- The product of two nonnegative supermodular functions that are both increasing, or both
decreasing, is supermodular. -/
theorem SupermodularOn.mul {α : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f g : α → ℝ} (hf0 : ∀ x ∈ X, 0 ≤ f x) (hg0 : ∀ x ∈ X, 0 ≤ g x)
    (hm : (MonotoneOn f X ∧ MonotoneOn g X) ∨ (AntitoneOn f X ∧ AntitoneOn g X))
    (hf : SupermodularOn f X) (hg : SupermodularOn g X) :
    SupermodularOn (fun x => f x * g x) X := by
  intro x hx y hy
  have hj := hX.supClosed hx hy
  have hi := hX.infClosed hx hy
  have h1 := hf hx hy
  have h2 := hg hx hy
  rcases hm with ⟨mf, mg⟩ | ⟨mf, mg⟩
  · exact mul_four_point (hf0 _ hi) (hg0 _ hi) (mf hi hx inf_le_left) (mf hi hy inf_le_right)
      (mg hi hx inf_le_left) (mg hi hy inf_le_right) h1 h2
  · have := mul_four_point (a₁ := f (x ⊓ y)) (a₂ := g (x ⊓ y)) (hf0 _ hj) (hg0 _ hj)
      (mf hx hj le_sup_left) (mf hy hj le_sup_right) (mg hx hj le_sup_left) (mg hy hj le_sup_right)
      (by linarith) (by linarith)
    simp only
    linarith

/-- **Corollary 2.6.3** (Topkis, p. 58): the product of finitely many nonnegative, increasing and
supermodular functions is nonnegative, increasing and supermodular. -/
theorem corollary_2_6_3 {α κ : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : κ → α → ℝ} (s : Finset κ) (h0 : ∀ i ∈ s, ∀ x ∈ X, 0 ≤ f i x)
    (hm : ∀ i ∈ s, MonotoneOn (f i) X) (hf : ∀ i ∈ s, SupermodularOn (f i) X) :
    (∀ x ∈ X, 0 ≤ ∏ i ∈ s, f i x) ∧ MonotoneOn (fun x => ∏ i ∈ s, f i x) X ∧
      SupermodularOn (fun x => ∏ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [monotoneOn_const], by simpa using supermodularOn_const 1 X⟩
  | insert i s hi ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have b1 := h0 i (Finset.mem_insert_self i s)
    have b2 := hm i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi]
    exact ⟨fun x hx => mul_nonneg (b1 x hx) (a1 x hx),
      fun x hx y hy hxy => mul_le_mul (b2 hx hy hxy) (a2 hx hy hxy) (a1 x hx) (b1 y hy),
      SupermodularOn.mul hX b1 a1 (Or.inl ⟨b2, a2⟩) (hf i (Finset.mem_insert_self i s)) a3⟩

/-- **Corollary 2.6.3**, the version in parentheses (Topkis, p. 58): the product of finitely many
nonnegative, decreasing and supermodular functions is nonnegative, decreasing and supermodular. -/
theorem corollary_2_6_3_decreasing {α κ : Type*} [Lattice α] {X : Set α} (hX : IsSublattice X)
    {f : κ → α → ℝ} (s : Finset κ) (h0 : ∀ i ∈ s, ∀ x ∈ X, 0 ≤ f i x)
    (hm : ∀ i ∈ s, AntitoneOn (f i) X) (hf : ∀ i ∈ s, SupermodularOn (f i) X) :
    (∀ x ∈ X, 0 ≤ ∏ i ∈ s, f i x) ∧ AntitoneOn (fun x => ∏ i ∈ s, f i x) X ∧
      SupermodularOn (fun x => ∏ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [antitoneOn_const], by simpa using supermodularOn_const 1 X⟩
  | insert i s hi ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have b1 := h0 i (Finset.mem_insert_self i s)
    have b2 := hm i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi]
    exact ⟨fun x hx => mul_nonneg (b1 x hx) (a1 x hx),
      fun x hx y hy hxy => mul_le_mul (b2 hx hy hxy) (a2 hx hy hxy) (a1 y hy) (b1 x hx),
      SupermodularOn.mul hX b1 a1 (Or.inr ⟨b2, a2⟩) (hf i (Finset.mem_insert_self i s)) a3⟩

end Topkis.SupermodularFunctions
