/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.ConvexComposition
import TopkisDynamicStochastic.StochasticOrderBasics

/-!
# Generating stochastically supermodular families (Topkis, Subsection 3.9.1, pp. 162-163)

* `lemma_3_9_2`: a stochastically decreasing and stochastically convex family, composed with an
  increasing submodular function, is stochastically supermodular.
* `lemma_3_9_3`: two families side by side, the first constant and the second stochastically
  increasing.

Both lemmas are stated for families on an arbitrary ordered measurable space, and Lemma 3.9.3 for
arbitrary chains in place of subsets of the real line.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions

/-- A decreasing convex function of an increasing submodular function is supermodular: the case of
Lemma 2.6.4 (Topkis, p. 56) that Lemma 3.9.2 uses. -/
theorem stoch_comp_convex_antitone {ζ : Type*} [Lattice ζ] {Z : Set ζ} (hZ : IsSublattice Z)
    {T : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ T φ) (hanti : AntitoneOn φ T) {t : ζ → ℝ}
    (ht : Set.MapsTo t Z T) (hmono : MonotoneOn t Z) (hsub : SubmodularOn t Z) :
    SupermodularOn (fun z => φ (t z)) Z := by
  intro x hx y hy
  have hj := hZ.supClosed hx hy
  have hm := hZ.infClosed hx hy
  have h1 := submodularOn_iff.1 hsub hx hy
  have h2 : t (x ⊓ y) ≤ t x := hmono hm hx inf_le_left
  have h3 : t x ≤ t (x ⊔ y) := hmono hx hj le_sup_left
  have h4 : t (x ⊓ y) ≤ t y := hmono hm hy inf_le_right
  -- the point `t y - (t x - t (x ⊓ y))` is replaced by a comparison of increments
  have h5 : t (x ⊓ y) + (t (x ⊔ y) - t x) ∈ T := by
    refine hφ.1.ordConnected.out (ht hm) (ht hy) ⟨by linarith, by linarith⟩
  have h6 := convexOn_increment hφ (p := t (x ⊓ y)) (q := t x) (d := t (x ⊔ y) - t x) (ht hm)
    (by simpa using ht hj) h2 (by linarith)
  rw [add_sub_cancel] at h6
  have h7 : φ (t y) ≤ φ (t (x ⊓ y) + (t (x ⊔ y) - t x)) := hanti h5 (ht hy) (by linarith)
  dsimp only
  linarith

/-- **Lemma 3.9.2** (Topkis, p. 162): if the family `F_t` is stochastically decreasing and
stochastically convex in `t` on a convex set `T` of real numbers, and `t(z)` is an increasing
submodular function from a sublattice `Z` into `T`, then `F_{t(z)}` is stochastically supermodular
in `z` on `Z`. -/
theorem lemma_3_9_2 {ζ E : Type*} [Lattice ζ] [Preorder E] [MeasurableSpace E]
    {μ : ℝ → Measure E} {T : Set ℝ} (hdec : StochDecreasingOn μ T) (hconv : StochConvexOn μ T)
    {Z : Set ζ} (hZ : IsSublattice Z) {t : ζ → ℝ} (ht : Set.MapsTo t Z T) (hmono : MonotoneOn t Z)
    (hsub : SubmodularOn t Z) : StochSupermodularOn (fun z => μ (t z)) Z := fun _ hS hSm =>
  stoch_comp_convex_antitone hZ (hconv hS hSm) (hdec hS hSm) ht hmono hsub

/-- The union `Z₁ × {1} ∪ Z₂ × {2}` of Lemma 3.9.3 is a sublattice. -/
theorem lemma_3_9_3_sublattice {ζ ι : Type*} [LinearOrder ζ] [LinearOrder ι] {Z₁ Z₂ : Set ζ}
    (hZ : InducedLE Z₁ Z₂) {a b : ι} (hab : a < b) :
    IsSublattice (Z₁ ×ˢ {a} ∪ Z₂ ×ˢ {b}) := by
  have hself : ∀ Z : Set ζ, ∀ x ∈ Z, ∀ y ∈ Z, x ⊔ y ∈ Z ∧ x ⊓ y ∈ Z := fun Z x hx y hy => by
    rcases le_total x y with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      exact ⟨hy, hx⟩
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      exact ⟨hx, hy⟩
  constructor
  · rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) <;>
      obtain rfl : j = _ := hj
    · exact .inl ⟨(hself _ x hx y hy).1, sup_idem _⟩
    · exact .inr ⟨(hZ hx hy).2, sup_eq_right.2 hab.le⟩
    · refine .inr ⟨?_, sup_eq_left.2 hab.le⟩
      have := (hZ hy hx).2
      rwa [sup_comm] at this
    · exact .inr ⟨(hself _ x hx y hy).1, sup_idem _⟩
  · rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) <;>
      obtain rfl : j = _ := hj
    · exact .inl ⟨(hself _ x hx y hy).2, inf_idem _⟩
    · exact .inl ⟨(hZ hx hy).1, inf_eq_left.2 hab.le⟩
    · refine .inl ⟨?_, inf_eq_right.2 hab.le⟩
      have := (hZ hy hx).1
      rwa [inf_comm] at this
    · exact .inr ⟨(hself _ x hx y hy).2, inf_idem _⟩

/-- **Lemma 3.9.3** (Topkis, p. 163): let `Z₁ ⊑ Z₂` be subsets of a chain (of the real line in the
book), let the distribution `F_{z,a}` not depend on `z ∈ Z₁`, and let `F_{z,b}` be stochastically
increasing in `z` on `Z₂`, where `a < b` (`a = 1`, `b = 2` in the book). Then `F_{z,i}` is
stochastically supermodular in `(z, i)` on `Z₁ × {a} ∪ Z₂ × {b}`. -/
theorem lemma_3_9_3 {ζ ι E : Type*} [LinearOrder ζ] [LinearOrder ι] [Preorder E]
    [MeasurableSpace E] {μ : ζ × ι → Measure E} {Z₁ Z₂ : Set ζ} (hZ : InducedLE Z₁ Z₂) {a b : ι}
    (hab : a < b) (h1 : ∀ x ∈ Z₁, ∀ y ∈ Z₁, μ (x, a) = μ (y, a))
    (h2 : StochIncreasingOn (fun z => μ (z, b)) Z₂) :
    StochSupermodularOn μ (Z₁ ×ˢ {a} ∪ Z₂ ×ˢ {b}) := by
  intro S hS hSm
  have key : ∀ x ∈ Z₁, ∀ y ∈ Z₂, (μ (x, a)).real S + (μ (y, b)).real S ≤
      (μ (x ⊔ y, b)).real S + (μ (x ⊓ y, a)).real S := by
    intro x hx y hy
    obtain ⟨hm, hj⟩ := hZ hx hy
    rw [h1 x hx _ hm, add_comm]
    exact add_le_add (h2 hS hSm hy hj le_sup_right) le_rfl
  refine supermodularOn_of_unordered ?_
  rintro ⟨x, i⟩ (⟨hx, rfl⟩ | ⟨hx, rfl⟩) ⟨y, j⟩ (⟨hy, hj⟩ | ⟨hy, hj⟩) hn1 hn2 <;>
    obtain rfl : j = _ := hj
  · exact ((le_total x y).elim (fun h => hn1 ⟨h, le_rfl⟩) fun h => hn2 ⟨h, le_rfl⟩).elim
  · simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hab.le, inf_eq_left.2 hab.le]
      using key x hx y hy
  · have := key y hy x hx
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hab.le, inf_eq_right.2 hab.le]
    rw [sup_comm x y, inf_comm x y]
    linarith
  · exact ((le_total x y).elim (fun h => hn1 ⟨h, le_rfl⟩) fun h => hn2 ⟨h, le_rfl⟩).elim

end Topkis.DynamicStochastic
