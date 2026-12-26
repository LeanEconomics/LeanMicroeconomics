/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.AfriatTheorem

/-!
# Separable preferences and utilities

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (pp. 63-64): preferences and utilities
that are separable in one of two groups of goods.

The goods are the elements of `ι₁ ⊕ ι₂`, and the consumption space is the product `X₁ × X₂`, written
`productSpace X₁ X₂`; the book only says `X ⊆ X₁ × X₂`, but its definitions compare all bundles with
components in `X₁` and `X₂`.

* `claim_4_2_separable_iff`: a preference with a utility is separable in `X₁` iff the utility is.
* `claim_4_2_subproblem`: the choice of `x₁` solves a problem that depends on the other goods only
  through the budget left over.
* `separableSecond_subutility`: a concave separable utility has a concave subutility.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

variable {κ ι₁ ι₂ : Type*}

/-- The bundle of the goods in the first group. -/
def firstGoods (z : ι₁ ⊕ ι₂ → ℝ) : ι₁ → ℝ := fun i => z (Sum.inl i)

/-- The bundle of the goods in the second group. -/
def secondGoods (z : ι₁ ⊕ ι₂ → ℝ) : ι₂ → ℝ := fun i => z (Sum.inr i)

/-- The consumption space `X₁ × X₂`, p. 64. -/
def productSpace (X₁ : Set (ι₁ → ℝ)) (X₂ : Set (ι₂ → ℝ)) : Set (ι₁ ⊕ ι₂ → ℝ) :=
  {z | firstGoods z ∈ X₁ ∧ secondGoods z ∈ X₂}

variable {X₁ : Set (ι₁ → ℝ)} {X₂ : Set (ι₂ → ℝ)}

/-- The bundle `(x₁, x₂)` as an element of `X₁ × X₂`. -/
def pairBundle (x₁ : X₁) (x₂ : X₂) : productSpace X₁ X₂ :=
  ⟨Sum.elim (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ), x₁.2, x₂.2⟩

/-- A preference on `X₁ × X₂` is **separable in `X₁`** (p. 64): the comparison of `x₁` and `x₁'`
does not depend on the common bundle of the other goods. -/
def SeparableInFirst (R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop) : Prop :=
  ∀ (x₁ x₁' : X₁) (x₂ y₂ : X₂),
    R (pairBundle x₁ x₂) (pairBundle x₁' x₂) ↔ R (pairBundle x₁ y₂) (pairBundle x₁' y₂)

/-- A utility on `X₁ × X₂` is **separable in `X₁`** (p. 64): `u (x₁, x₂) = g (f x₁) x₂` with `g`
strictly increasing in its first argument on `f(X₁)`. -/
def UtilitySeparableInFirst (X₁ : Set (ι₁ → ℝ)) (X₂ : Set (ι₂ → ℝ)) (u : (ι₁ ⊕ ι₂ → ℝ) → ℝ) :
    Prop :=
  ∃ (f : (ι₁ → ℝ) → ℝ) (g : ℝ → (ι₂ → ℝ) → ℝ),
    (∀ x₂ ∈ X₂, StrictMonoOn (fun y => g y x₂) (f '' X₁)) ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, u (Sum.elim x₁ x₂) = g (f x₁) x₂

/-- **The two definitions of separability agree** (Chambers-Echenique, p. 64): a preference with
utility `u` is separable in `X₁` iff `u` is. For the converse one can take `f = u (·, x₂)` for any
fixed `x₂`. -/
theorem claim_4_2_separable_iff (h₂ : X₂.Nonempty)
    {R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop} {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ}
    (hu : Represents (fun x : productSpace X₁ X₂ => u x) R) :
    SeparableInFirst R ↔ UtilitySeparableInFirst X₁ X₂ u := by
  constructor
  · intro h
    obtain ⟨o, ho⟩ := h₂
    have key : ∀ x ∈ X₁, ∀ y ∈ X₁, ∀ x₂ ∈ X₂,
        (u (Sum.elim y o) ≤ u (Sum.elim x o) ↔ u (Sum.elim y x₂) ≤ u (Sum.elim x x₂)) :=
      fun x hx y hy x₂ hx₂ => (hu _ _).symm.trans
        ((h ⟨x, hx⟩ ⟨y, hy⟩ ⟨o, ho⟩ ⟨x₂, hx₂⟩).trans (hu _ _))
    classical
    let f : (ι₁ → ℝ) → ℝ := fun x₁ => u (Sum.elim x₁ o)
    have hinv : ∀ x ∈ X₁, Function.invFunOn f X₁ (f x) ∈ X₁ ∧
        f (Function.invFunOn f X₁ (f x)) = f x := fun x hx =>
      ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    have heq : ∀ x ∈ X₁, ∀ x₂ ∈ X₂,
        u (Sum.elim (Function.invFunOn f X₁ (f x)) x₂) = u (Sum.elim x x₂) := by
      intro x hx x₂ hx₂
      obtain ⟨h1, h2⟩ := hinv x hx
      exact le_antisymm ((key x hx _ h1 x₂ hx₂).1 h2.le) ((key _ h1 x hx x₂ hx₂).1 h2.ge)
    refine ⟨f, fun y x₂ => u (Sum.elim (Function.invFunOn f X₁ y) x₂), ?_,
      fun x hx x₂ hx₂ => (heq x hx x₂ hx₂).symm⟩
    rintro x₂ hx₂ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [heq x hx x₂ hx₂, heq y hy x₂ hx₂]
    exact lt_of_not_ge fun hle => hxy.not_ge ((key x hx y hy x₂ hx₂).2 hle)
  · rintro ⟨f, g, hg, hug⟩ x y x₂ y₂
    have : ∀ z : X₂, R (pairBundle x z) (pairBundle y z) ↔ f y ≤ f x := fun z => by
      rw [hu]
      change u (Sum.elim (y : ι₁ → ℝ) z) ≤ u (Sum.elim (x : ι₁ → ℝ) z) ↔ _
      rw [hug _ y.2 _ z.2, hug _ x.2 _ z.2]
      exact (hg _ z.2).le_iff_le ⟨_, y.2, rfl⟩ ⟨_, x.2, rfl⟩
    rw [this, this]

theorem dotProduct_groups [Fintype ι₁] [Fintype ι₂] (p z : ι₁ ⊕ ι₂ → ℝ) :
    p ⬝ᵥ z = firstGoods p ⬝ᵥ firstGoods z + secondGoods p ⬝ᵥ secondGoods z := by
  simp only [dotProduct, Fintype.sum_sum_type, firstGoods, secondGoods]

/-- **The subproblem** (Chambers-Echenique, p. 64). Let `(x₁, x₂)` be optimal in the budget set of
prices `p` and income `m` for a preference that is separable in `X₁`. Then `x₁` is optimal for the
conditional preference on `X₁`, which is the same for every bundle `y₂` of the other goods, among
the bundles that cost at most `m - p₂ · x₂`. -/
theorem claim_4_2_subproblem [Fintype ι₁] [Fintype ι₂]
    {R : productSpace X₁ X₂ → productSpace X₁ X₂ → Prop} (hP : IsPreference R)
    (hR : SeparableInFirst R)
    {p : ι₁ ⊕ ι₂ → ℝ} {m : ℝ} {x₁ : X₁} {x₂ : X₂}
    (h : pairBundle x₁ x₂ ∈ demand R p m) (y₂ : X₂) (y₁ : X₁)
    (hy : firstGoods p ⬝ᵥ (y₁ : ι₁ → ℝ) ≤ m - secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ)) :
    firstGoods p ⬝ᵥ (x₁ : ι₁ → ℝ) ≤ m - secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ) ∧
      R (pairBundle x₁ y₂) (pairBundle y₁ y₂) := by
  have hc : ∀ z : X₁, p ⬝ᵥ (pairBundle z x₂ : ι₁ ⊕ ι₂ → ℝ) =
      firstGoods p ⬝ᵥ (z : ι₁ → ℝ) + secondGoods p ⬝ᵥ (x₂ : ι₂ → ℝ) := fun z =>
    dotProduct_groups _ _
  have h1 := h.1
  have h2 := h.2 (pairBundle y₁ x₂)
  rw [hc] at h1 h2
  refine ⟨by linarith, (hR x₁ y₁ x₂ y₂).1 (by_contra fun hn => ?_)⟩
  linarith [h2 ⟨(hP.complete _ _).resolve_left hn, hn⟩]

/-- If `u` is concave on `X₁ × X₂` and separable in `X₂`, that is `u (x₁, x₂) = g x₁ (f x₂)` with
`g x₁` strictly increasing, then for every `a ∈ X₁` the function `u (a, ·)` is a concave subutility:
it ranks the bundles in `X₂` as `f` and as every `u (x₁, ·)`. -/
theorem separableSecond_subutility {u : (ι₁ ⊕ ι₂ → ℝ) → ℝ} {f : (ι₂ → ℝ) → ℝ}
    {g : (ι₁ → ℝ) → ℝ → ℝ} (hu : ConcaveOn ℝ (productSpace X₁ X₂) u)
    (hg : ∀ x₁ ∈ X₁, StrictMonoOn (g x₁) (f '' X₂))
    (h : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, u (Sum.elim x₁ x₂) = g x₁ (f x₂)) {a : ι₁ → ℝ} (ha : a ∈ X₁)
    (h₂ : Convex ℝ X₂) :
    ConcaveOn ℝ X₂ (fun x₂ => u (Sum.elim a x₂)) ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ y₂ ∈ X₂, (u (Sum.elim x₁ x₂) ≤ u (Sum.elim x₁ y₂) ↔
        u (Sum.elim a x₂) ≤ u (Sum.elim a y₂)) := by
  refine ⟨⟨h₂, fun x hx y hy s t hs ht hst => ?_⟩, fun x₁ hx₁ x₂ hx₂ y₂ hy₂ => ?_⟩
  · have h1 := hu.2 (x := Sum.elim a x) ⟨ha, hx⟩ (y := Sum.elim a y) ⟨ha, hy⟩ hs ht hst
    have e : s • (Sum.elim a x : ι₁ ⊕ ι₂ → ℝ) + t • (Sum.elim a y : ι₁ ⊕ ι₂ → ℝ) =
        Sum.elim a (s • x + t • y) := by
      ext (i | i)
      · simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
        rw [← add_mul, hst, one_mul]
      · rfl
    rwa [e] at h1
  · have key : ∀ b ∈ X₁, (u (Sum.elim b x₂) ≤ u (Sum.elim b y₂) ↔ f x₂ ≤ f y₂) := fun b hb => by
      rw [h b hb _ hx₂, h b hb _ hy₂]
      exact (hg b hb).le_iff_le ⟨_, hx₂, rfl⟩ ⟨_, hy₂, rfl⟩
    rw [key x₁ hx₁, key a ha]

/-- An instance: `(x₁, x₂) ↦ x₁ (1 + x₂)` on `ℝ₊ × ℝ₊` with `x₁ ≥ 1` is separable in the first good
without being additively separable. -/
theorem utilitySeparableInFirst_instance :
    UtilitySeparableInFirst {x : Fin 1 → ℝ | 1 ≤ x} {x : Fin 1 → ℝ | 0 ≤ x}
      fun z => z (Sum.inl 0) * (1 + z (Sum.inr 0)) := by
  refine ⟨fun x => x 0, fun y x₂ => y * (1 + x₂ 0), fun x₂ hx₂ y _ y' _ h => ?_,
    fun _ _ _ _ => rfl⟩
  have : (0 : ℝ) ≤ x₂ 0 := hx₂ 0
  exact mul_lt_mul_of_pos_right h (by linarith)

end CE.DemandProduction
