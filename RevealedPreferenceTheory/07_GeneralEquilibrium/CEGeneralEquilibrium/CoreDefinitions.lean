/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# The core of a two-agent exchange economy

Chambers and Echenique, *Revealed Preference Theory*, §9.4, p. 140: the Edgeworth box, the core as a
correspondence of the endowment, weak and strong Pareto optimality, and the conditions that appear
in the theorem of Bossert and Sprumont.

The aggregate endowment is `w`, the box is `{x : 0 ≤ x ≤ w}`, and a point of the box is the
consumption or the endowment of agent 1; agent 2 has `w - x`. Preferences are relations on the box,
which is the set of all consumptions that can occur. A correspondence is a function
`c : EdgeworthBox w → Set (EdgeworthBox w)`.

The conditions with path connected sets are stated for sets `S` inside a set `A`. The book takes for
`A` the whole box; the theorem needs `A = ⋃ e, c e`. The two inclusions in the definition of strict
path monotonicity are printed the wrong way round (`PrintedPathMonotone`).
-/

namespace CE.GeneralEquilibrium

open CE.Foundations

variable {ι : Type*} {w : ι → ℝ}

/-- The set `E = {x ∈ ℝⁿ₊ : x ≤ w}` of endowments and consumptions of agent 1, p. 140. -/
abbrev EdgeworthBox (w : ι → ℝ) : Set (ι → ℝ) := Set.Icc 0 w

/-- What is left for the other agent: `w - x`. -/
def boxOther (x : EdgeworthBox w) : EdgeworthBox w :=
  ⟨w - x, sub_nonneg.2 x.2.2, sub_le_self _ x.2.1⟩

@[simp]
theorem coe_boxOther (x : EdgeworthBox w) : (boxOther x : ι → ℝ) = w - x := rfl

@[simp]
theorem boxOther_boxOther (x : EdgeworthBox w) : boxOther (boxOther x) = x :=
  Subtype.ext (sub_sub_cancel _ _)

theorem boxOther_injective : Function.Injective (boxOther (w := w)) :=
  Function.LeftInverse.injective boxOther_boxOther

theorem continuous_boxOther : Continuous (boxOther (w := w)) :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

theorem boxOther_lt {x y : EdgeworthBox w} (h : (x : ι → ℝ) < y) :
    (boxOther y : ι → ℝ) < boxOther x := by
  simpa using h

/-- Mixtures stay in the box. -/
theorem exists_boxMix (x y : EdgeworthBox w) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ m : EdgeworthBox w, (m : ι → ℝ) = t • (x : ι → ℝ) + (1 - t) • (y : ι → ℝ) :=
  ⟨⟨_, convex_Icc 0 w x.2 y.2 h0 (sub_nonneg.2 h1) (by ring)⟩, rfl⟩

theorem boxOther_mix {x y m : EdgeworthBox w} {t : ℝ}
    (h : (m : ι → ℝ) = t • (x : ι → ℝ) + (1 - t) • (y : ι → ℝ)) :
    (boxOther m : ι → ℝ) = t • (boxOther x : ι → ℝ) + (1 - t) • (boxOther y : ι → ℝ) := by
  simp only [coe_boxOther, h]
  module

/-! ### Pareto optimality and the core -/

/-- Weakly Pareto optimal allocations: no feasible allocation is strictly better for both. This is
the second set in the definition of the core, p. 140. -/
def weakPareto (R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop) : Set (EdgeworthBox w) :=
  {x | ¬ ∃ y, StrictPart R₁ y x ∧ StrictPart R₂ (boxOther y) (boxOther x)}

/-- Pareto optimal allocations in the strong sense: no feasible allocation is at least as good for
both and strictly better for one. -/
def strongPareto (R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop) : Set (EdgeworthBox w) :=
  {x | ¬ ∃ y, R₁ y x ∧ R₂ (boxOther y) (boxOther x) ∧
    (StrictPart R₁ y x ∨ StrictPart R₂ (boxOther y) (boxOther x))}

/-- The **core** `C(R₁, R₂, e)` for the endowment `e` of agent 1, p. 140: individually rational and
weakly Pareto optimal consumptions of agent 1. -/
def boxCore (R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop) (e : EdgeworthBox w) :
    Set (EdgeworthBox w) :=
  {x | R₁ x e ∧ R₂ (boxOther x) (boxOther e)} ∩ weakPareto R₁ R₂

/-- The properties of preferences in Theorem 9.9: rational, continuous, strictly monotonic and
strictly convex. -/
structure IsBoxPreference (R : EdgeworthBox w → EdgeworthBox w → Prop) : Prop where
  pref : IsPreference R
  cont : ContinuousPref R
  mono : StrictlyMonotonicPref R
  convex : StrictlyConvexPref R

variable {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop}

theorem strongPareto_subset_weakPareto : strongPareto R₁ R₂ ⊆ weakPareto R₁ R₂ :=
  fun _ hx ⟨y, h1, h2⟩ => hx ⟨y, h1.1, h2.1, Or.inl h1⟩

/-- With strictly convex preferences, the average of two different allocations, one at least as good
as the other for both agents, is strictly better for both. -/
theorem exists_strictly_better (h₁ : IsPreference R₁) (h₂ : IsPreference R₂)
    (c₁ : StrictlyConvexPref R₁) (c₂ : StrictlyConvexPref R₂) {x y : EdgeworthBox w} (hne : y ≠ x)
    (hy₁ : R₁ y x) (hy₂ : R₂ (boxOther y) (boxOther x)) :
    ∃ m, StrictPart R₁ m x ∧ StrictPart R₂ (boxOther m) (boxOther x) := by
  obtain ⟨m, hm⟩ := exists_boxMix y x (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨m, c₁ x y x m _ (by norm_num) (by norm_num) hy₁ (h₁.refl x) hne hm,
    c₂ _ _ _ _ _ (by norm_num) (by norm_num) hy₂ (h₂.refl _) (boxOther_injective.ne hne)
      (boxOther_mix hm)⟩

/-- **"For strictly convex preferences, the notions coincide"**, p. 140: weak and strong Pareto
optimality. -/
theorem claim_9_4_pareto (h₁ : IsPreference R₁) (h₂ : IsPreference R₂)
    (c₁ : StrictlyConvexPref R₁) (c₂ : StrictlyConvexPref R₂) :
    weakPareto R₁ R₂ = strongPareto R₁ R₂ := by
  refine Set.Subset.antisymm (fun x hx => ?_) strongPareto_subset_weakPareto
  rintro ⟨y, hy₁, hy₂, hs⟩
  refine hx (exists_strictly_better h₁ h₂ c₁ c₂ ?_ hy₁ hy₂)
  rintro rfl
  exact hs.elim (fun h => h.2 h.1) fun h => h.2 h.1

/-- A weakly Pareto optimal endowment is its own core. -/
theorem boxCore_eq_singleton (h₁ : IsPreference R₁) (h₂ : IsPreference R₂)
    (c₁ : StrictlyConvexPref R₁) (c₂ : StrictlyConvexPref R₂) {e : EdgeworthBox w}
    (he : e ∈ weakPareto R₁ R₂) : boxCore R₁ R₂ e = {e} := by
  ext x
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, -⟩
    by_contra hne
    exact he (exists_strictly_better h₁ h₂ c₁ c₂ hne hx₁ hx₂)
  · rintro rfl
    exact ⟨⟨h₁.refl _, h₂.refl _⟩, he⟩

/-! ### The conditions on a correspondence -/

/-- `c` is **regular**, p. 140: continuous (upper and lower hemicontinuous), with connected values.
Connected sets are nonempty. -/
structure IsRegularCorr (c : EdgeworthBox w → Set (EdgeworthBox w)) : Prop where
  upper : UpperHemicontinuous c
  lower : LowerHemicontinuous c
  connected : ∀ e, IsConnected (c e)

/-- `c` satisfies **persistence**, p. 140. -/
def Persistence (c : EdgeworthBox w → Set (EdgeworthBox w)) : Prop :=
  ∀ e e', e ∈ c e' → c e = {e}

/-- `⋃ e, c e`, the set of all selected bundles. -/
def selectedSet (c : EdgeworthBox w → Set (EdgeworthBox w)) : Set (EdgeworthBox w) := ⋃ e, c e

/-- The intersection of all path connected sets `S` with `T ⊆ S ⊆ A`. -/
def pathHull {X : Type*} [TopologicalSpace X] (A T : Set X) : Set X :=
  ⋂₀ {S | S ⊆ A ∧ T ⊆ S ∧ IsPathConnected S}

/-- The bottom corner of the box, as a set. -/
def boxBottom (w : ι → ℝ) : Set (EdgeworthBox w) := {z | (z : ι → ℝ) = 0}

/-- The top corner of the box, as a set. -/
def boxTop (w : ι → ℝ) : Set (EdgeworthBox w) := {z | (z : ι → ℝ) = w}

/-- **Strict path monotonicity** (p. 141) with path connected sets inside `A` and with the
inclusions in the correct direction: a larger endowment has a larger set `⋂ S₀` and a smaller set
`⋂ S_w`. -/
def StrictPathMonotone (A : Set (EdgeworthBox w)) (c : EdgeworthBox w → Set (EdgeworthBox w)) :
    Prop :=
  ∀ e e' : EdgeworthBox w, (e' : ι → ℝ) ≤ e → e ≠ e' →
    pathHull A (c e' ∪ boxBottom w) ⊂ pathHull A (c e ∪ boxBottom w) ∧
      pathHull A (c e ∪ boxTop w) ⊂ pathHull A (c e' ∪ boxTop w)

/-- Strict path monotonicity with the two inclusions as printed on p. 141. -/
def PrintedPathMonotone (A : Set (EdgeworthBox w)) (c : EdgeworthBox w → Set (EdgeworthBox w)) :
    Prop :=
  ∀ e e' : EdgeworthBox w, (e' : ι → ℝ) ≤ e → e ≠ e' →
    pathHull A (c e ∪ boxBottom w) ⊂ pathHull A (c e' ∪ boxBottom w) ∧
      pathHull A (c e' ∪ boxTop w) ⊂ pathHull A (c e ∪ boxTop w)

/-- The interior of `T` relative to `P`. -/
def relInterior {X : Type*} [TopologicalSpace X] (P T : Set X) : Set X :=
  {x | x ∈ P ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ P ⊆ T}

/-- **Strict averaging reduction** (p. 141) with path connected sets inside `A`. -/
def StrictAveraging (A : Set (EdgeworthBox w)) (c : EdgeworthBox w → Set (EdgeworthBox w)) :
    Prop :=
  ∀ e e' m : EdgeworthBox w, ∀ t : ℝ, e ≠ e' → 0 < t → t < 1 →
    (m : ι → ℝ) = t • (e : ι → ℝ) + (1 - t) • (e' : ι → ℝ) →
    c m ⊆ relInterior (selectedSet c) (pathHull A (c e ∪ c e'))

theorem subset_pathHull {X : Type*} [TopologicalSpace X] (A T : Set X) : T ⊆ pathHull A T :=
  fun _ hx _ hS => hS.2.1 hx

theorem mem_selectedSet {c : EdgeworthBox w → Set (EdgeworthBox w)} {x e : EdgeworthBox w}
    (h : x ∈ c e) : x ∈ selectedSet c := Set.mem_iUnion.2 ⟨e, h⟩

/-- Under persistence the selected bundles are the fixed points of `c`. -/
theorem Persistence.mem_selectedSet_iff {c : EdgeworthBox w → Set (EdgeworthBox w)}
    (h : Persistence c) {x : EdgeworthBox w} : x ∈ selectedSet c ↔ c x = {x} := by
  constructor
  · intro hx
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
    exact h x e he
  · intro hx
    exact mem_selectedSet (e := x) (hx ▸ rfl)

/-- **Persistence is necessary**, p. 140: with strictly convex preferences the core satisfies
persistence. Neither continuity nor monotonicity is used. -/
theorem claim_9_4_persistence (h₁ : IsPreference R₁) (h₂ : IsPreference R₂)
    (c₁ : StrictlyConvexPref R₁) (c₂ : StrictlyConvexPref R₂) : Persistence (boxCore R₁ R₂) :=
  fun _ _ he => boxCore_eq_singleton h₁ h₂ c₁ c₂ he.2

/-- The selected bundles of the core are the weakly Pareto optimal ones. -/
theorem selectedSet_boxCore (h₁ : IsPreference R₁) (h₂ : IsPreference R₂) :
    selectedSet (boxCore R₁ R₂) = weakPareto R₁ R₂ := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx =>
    mem_selectedSet (e := x) ⟨⟨h₁.refl _, h₂.refl _⟩, hx⟩
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
  exact he.2

end CE.GeneralEquilibrium
