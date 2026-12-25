/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Convex rationalizable profiles: Theorem 11.7

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, p. 168: when `d > 1`, `|X| = 2` or
`|N| = 1`, every profile of preference relations on `X` can be represented by convex preferences on
`ℝᵈ`. The book omits the proof and gives the idea; this is a complete proof along that idea.

If no alternative lies in the convex hull of other alternatives, the sets
`U(x) = conv {ρ y : y ≽ᵢ x}` are nested and `a ≽* b` iff every `U(c)` that contains `b` contains `a`
is a convex preference whose upper contour set at `ρ x` is `U(x)`
(`convexRationalizable_of_extreme`); this needs no finiteness. For `d ≥ 2` the alternatives are
placed on the vertices of a regular polygon.

**Departure.** The last two cases need `d ≥ 1`, which the book leaves implicit: in dimension `0`
only complete indifference is representable (`claim_11_2_convex_dimension_zero`). One dimension is
not enough in general (`claim_11_2_convex_line_refutation`).
-/

namespace CE.SocialChoice

open CE.Foundations

variable {N X : Type*} {ι : Type*}

/-- A profile is convex rationalizable in dimension `d`, p. 168: `R i` is the restriction, along a
placement `ρ`, of a convex preference relation on `ℝᵈ`. Convexity is `ConvexPref` of Chapter 1 on
the whole space. -/
def ConvexRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ (ρ : X → Fin d → ℝ) (P : N → (Fin d → ℝ) → (Fin d → ℝ) → Prop),
    (∀ i, IsPreference (P i) ∧
      ConvexPref (S := (Set.univ : Set (Fin d → ℝ))) fun a b => P i a b) ∧
      ∀ i x z, R i x z ↔ P i (ρ x) (ρ z)

/-- On the whole space a relation is convex iff its upper contour sets are convex. -/
theorem convexPref_univ_iff (P : (ι → ℝ) → (ι → ℝ) → Prop) :
    ConvexPref (S := (Set.univ : Set (ι → ℝ))) (fun a b => P a b) ↔
      ∀ b, Convex ℝ (UpperContour P b) := by
  rw [claim_1_2_convex_iff_upperContour convex_univ]
  have h : ∀ b : (Set.univ : Set (ι → ℝ)), Subtype.val '' UpperContour
      (fun a b : (Set.univ : Set (ι → ℝ)) => P a b) b = UpperContour P (b : ι → ℝ) := fun b => by
    ext a
    simp [UpperContour]
  simp only [h]
  exact ⟨fun h b => h ⟨b, Set.mem_univ b⟩, fun h b => h b⟩

/-! ### The preference built from nested hulls -/

/-- The set `U(x) = conv {ρ y : y ≽ x}` of p. 168. -/
def upperHull (ρ : X → ι → ℝ) (R : X → X → Prop) (x : X) : Set (ι → ℝ) :=
  convexHull ℝ (ρ '' UpperContour R x)

/-- The preference `≽*` on `ℝᵈ`: `a ≽* b` iff every set `U(c)` containing `b` contains `a`. -/
def hullPref (ρ : X → ι → ℝ) (R : X → X → Prop) (a b : ι → ℝ) : Prop :=
  ∀ c, b ∈ upperHull ρ R c → a ∈ upperHull ρ R c

/-- The sets `U(x)` are nested, p. 168. -/
theorem claim_11_2_upperHull_nested (ρ : X → ι → ℝ) {R : X → X → Prop} (hR : IsPreference R)
    {x z : X} (h : R x z) : upperHull ρ R x ⊆ upperHull ρ R z :=
  convexHull_mono (Set.image_mono fun _ hy => hR.trans _ _ _ hy h)

/-- `≽*` is a preference relation. -/
theorem hullPref_isPreference (ρ : X → ι → ℝ) {R : X → X → Prop} (hR : IsPreference R) :
    IsPreference (hullPref ρ R) := by
  refine ⟨fun a b => ?_, fun a b c hab hbc d hd => hab d (hbc d hd)⟩
  by_contra hn
  simp only [hullPref] at hn
  push Not at hn
  obtain ⟨⟨c, hb, ha⟩, c', ha', hb'⟩ := hn
  rcases hR.complete c c' with h | h
  · exact hb' (claim_11_2_upperHull_nested ρ hR h hb)
  · exact ha (claim_11_2_upperHull_nested ρ hR h ha')

/-- `≽*` is convex. -/
theorem hullPref_convex (ρ : X → ι → ℝ) (R : X → X → Prop) :
    ConvexPref (S := (Set.univ : Set (ι → ℝ))) fun a b => hullPref ρ R a b := by
  refine (convexPref_univ_iff _).2 fun b a₁ h₁ a₂ h₂ s t hs ht hst c hc => ?_
  exact convex_convexHull ℝ _ (h₁ c hc) (h₂ c hc) hs ht hst

/-- `ρ` puts the alternatives in extreme position: none is in the convex hull of others. -/
def ExtremePlacement (ρ : X → ι → ℝ) : Prop :=
  ∀ (A : Set X) (x : X), ρ x ∈ convexHull ℝ (ρ '' A) → x ∈ A

/-- For a placement in extreme position, `≽*` restricts to the given preference and its upper
contour set at `ρ x` is `U(x)`, p. 168. -/
theorem claim_11_2_hullPref_spec {ρ : X → ι → ℝ} (hρ : ExtremePlacement ρ) {R : X → X → Prop}
    (hR : IsPreference R) : (∀ x z, R x z ↔ hullPref ρ R (ρ x) (ρ z)) ∧
      ∀ x, UpperContour (hullPref ρ R) (ρ x) = upperHull ρ R x := by
  have hr : ∀ x, R x x := fun x => (hR.complete x x).elim id id
  have hm : ∀ x c, ρ x ∈ upperHull ρ R c ↔ R x c := fun x c =>
    ⟨fun h => hρ (UpperContour R c) x h, fun h => subset_convexHull ℝ _ ⟨x, h, rfl⟩⟩
  refine ⟨fun x z => ⟨fun h c hc => ?_, fun h => (hm x z).1 (h z ((hm z z).2 (hr z)))⟩,
    fun x => ?_⟩
  · exact (hm x c).2 (hR.trans _ _ _ h ((hm z c).1 hc))
  · ext a
    refine ⟨fun h => h x ((hm x x).2 (hr x)), fun h c hc => ?_⟩
    exact claim_11_2_upperHull_nested ρ hR ((hm x c).1 hc) h

/-- A placement in extreme position rationalizes every profile by convex preferences, for arbitrary
sets of agents and alternatives. -/
theorem convexRationalizable_of_extreme {d : ℕ} {ρ : X → Fin d → ℝ} (hρ : ExtremePlacement ρ)
    (R : N → X → X → Prop) (hR : ∀ i, IsPreference (R i)) : ConvexRationalizable d R :=
  ⟨ρ, fun i => hullPref ρ (R i), fun i => ⟨hullPref_isPreference ρ (hR i), hullPref_convex ρ (R i)⟩,
    fun i => (claim_11_2_hullPref_spec hρ (hR i)).1⟩

/-- The book's hint, p. 168: any one-to-one map to vertices (extreme points) of a convex set is a
placement in extreme position. The polytope does not have to be regular. -/
theorem claim_11_2_vertices_extreme {ρ : X → ι → ℝ} (hi : Function.Injective ρ)
    {P : Set (ι → ℝ)} (hP : Convex ℝ P) (hv : ∀ x, ρ x ∈ P.extremePoints ℝ) :
    ExtremePlacement ρ := by
  intro A x hx
  have hsub : convexHull ℝ (ρ '' A) ⊆ P := convexHull_min
    (Set.image_subset_iff.2 fun y _ => (hv y).1) hP
  have := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hx, hv x⟩)
  obtain ⟨y, hy, he⟩ := this
  exact hi he ▸ hy

/-- A placement where each alternative is the unique maximiser of some linear function is in extreme
position. -/
theorem extremePlacement_of_exposed {ρ : X → ι → ℝ}
    (h : ∀ x, ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ z, z ≠ x → f (ρ z) < f (ρ x)) : ExtremePlacement ρ := by
  intro A x hx
  by_contra hn
  obtain ⟨f, hf⟩ := h x
  have hsub : convexHull ℝ (ρ '' A) ⊆ {a | f a < f (ρ x)} := convexHull_min
    (Set.image_subset_iff.2 fun z hz => hf z fun he => hn (he ▸ hz))
    (convex_halfSpace_lt f.isLinear _)
  exact lt_irrefl (f (ρ x)) (hsub hx)

/-! ### Placements -/

/-- The vertices of a regular polygon with `n` corners in the first two coordinates of `ℝᵈ`. -/
noncomputable def polygonPlacement (d n : ℕ) (k : Fin n) (j : Fin d) : ℝ :=
  if (j : ℕ) = 0 then Real.cos (2 * Real.pi * k / n)
  else if (j : ℕ) = 1 then Real.sin (2 * Real.pi * k / n) else 0

/-- The vertices of a regular polygon are in extreme position. -/
theorem polygonPlacement_extreme {d : ℕ} (hd : 1 < d) (n : ℕ) :
    ExtremePlacement (polygonPlacement d n) := by
  refine extremePlacement_of_exposed fun k => ?_
  let j₀ : Fin d := ⟨0, by lia⟩
  let j₁ : Fin d := ⟨1, hd⟩
  let θ : Fin n → ℝ := fun k => 2 * Real.pi * k / n
  refine ⟨Real.cos (θ k) • LinearMap.proj j₀ + Real.sin (θ k) • LinearMap.proj j₁,
    fun l hl => ?_⟩
  have key : ∀ l, (Real.cos (θ k) • LinearMap.proj j₀ + Real.sin (θ k) • LinearMap.proj j₁ :
      (Fin d → ℝ) →ₗ[ℝ] ℝ) (polygonPlacement d n l) = Real.cos (θ k - θ l) := fun l => by
    rw [Real.cos_sub]
    simp [polygonPlacement, j₀, j₁, θ]
  rw [key, key, sub_self, Real.cos_zero]
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hpi := Real.pi_pos
  have h0 : ∀ m : Fin n, 0 ≤ θ m ∧ θ m < 2 * Real.pi := fun m => by
    refine ⟨by positivity, ?_⟩
    have : (m : ℝ) < n := Nat.cast_lt.2 m.2
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left this (by positivity)
  have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h0 k, h0 l])
    (by linarith [h0 k, h0 l])).1 h1
  have h3 : 2 * Real.pi * (k : ℝ) / n = 2 * Real.pi * (l : ℝ) / n := sub_eq_zero.1 h2
  rw [div_left_inj' hn.ne', mul_right_inj' (by positivity), Nat.cast_inj] at h3
  exact hl (Fin.ext h3.symm)

/-- Two alternatives on a line are in extreme position. -/
theorem twoPlacement_extreme {d : ℕ} (hd : 1 ≤ d) :
    ExtremePlacement fun (k : Fin 2) (_ : Fin d) => (k : ℝ) := by
  refine extremePlacement_of_exposed fun k => ?_
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ⟨0, hd⟩
  fin_cases k
  · refine ⟨-f, fun z hz => ?_⟩
    obtain rfl : z = 1 := by lia
    simp [f]
  · refine ⟨f, fun z hz => ?_⟩
    obtain rfl : z = 0 := by lia
    simp [f]

/-- Extreme position is inherited by one-to-one reparametrizations. -/
theorem ExtremePlacement.comp {X' : Type*} {ρ : X → ι → ℝ} (hρ : ExtremePlacement ρ) {e : X' → X}
    (he : Function.Injective e) : ExtremePlacement fun x => ρ (e x) := by
  intro A x hx
  have h : (fun x => ρ (e x)) '' A = ρ '' (e '' A) := (Set.image_image ρ e A).symm
  rw [h] at hx
  obtain ⟨y, hy, hxy⟩ := hρ _ _ hx
  exact he hxy ▸ hy

/-! ### Theorem 11.7 -/

/-- **Theorem 11.7** (Chambers-Echenique, p. 168; Bogomolnaia and Laslier). If `d > 1`, or `|X| = 2`
or `|N| = 1` (and `d ≥ 1`), then every profile of preference relations on a finite set is convex
rationalizable in dimension `d`. -/
theorem theorem_11_7 [Fintype X] [Fintype N] {d : ℕ} (hd : 1 ≤ d)
    (h : 1 < d ∨ Fintype.card X = 2 ∨ Fintype.card N = 1) (R : N → X → X → Prop)
    (hR : ∀ i, IsPreference (R i)) : ConvexRationalizable d R := by
  rcases h with h | h | h
  · exact convexRationalizable_of_extreme
      ((polygonPlacement_extreme h _).comp (Fintype.equivFin X).injective) R hR
  · exact convexRationalizable_of_extreme
      ((twoPlacement_extreme hd).comp (Fintype.equivFinOfCardEq h).injective) R hR
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h
    obtain ⟨u, hu⟩ := theorem_1_1_countable (hR i₀)
    refine ⟨fun x _ => u x, fun _ a b => b ⟨0, hd⟩ ≤ a ⟨0, hd⟩, fun i => ⟨?_, ?_⟩, fun i x z => ?_⟩
    · exact ⟨fun a b => le_total _ _, fun a b c hab hbc => le_trans hbc hab⟩
    · refine (convexPref_univ_iff fun a b : Fin d → ℝ => b ⟨0, hd⟩ ≤ a ⟨0, hd⟩).2 fun b => ?_
      exact convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
        (⟨0, hd⟩ : Fin d)).isLinear _
    · rw [hi₀ i]
      exact hu x z

/-- One placement serves all profiles when `d > 1`, and the set of agents may be infinite. -/
theorem theorem_11_7_common_placement [Finite X] {d : ℕ} (hd : 1 < d) :
    ∃ ρ : X → Fin d → ℝ, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ P : N → (Fin d → ℝ) → (Fin d → ℝ) → Prop, (∀ i, IsPreference (P i) ∧
        ConvexPref (S := (Set.univ : Set (Fin d → ℝ))) fun a b => P i a b) ∧
        ∀ i x z, R i x z ↔ P i (ρ x) (ρ z) := by
  have := Fintype.ofFinite X
  have hρ := (polygonPlacement_extreme hd _).comp (Fintype.equivFin X).injective
  exact ⟨_, fun R hR => ⟨fun i => hullPref _ (R i),
    fun i => ⟨hullPref_isPreference _ (hR i), hullPref_convex _ (R i)⟩,
    fun i => (claim_11_2_hullPref_spec hρ (hR i)).1⟩⟩

/-- In dimension `0` the last two cases of Theorem 11.7 fail: one agent with a strict preference
between two alternatives. -/
theorem claim_11_2_convex_dimension_zero : ∃ R : Fin 1 → Fin 2 → Fin 2 → Prop,
    (∀ i, IsPreference (R i)) ∧ ¬ ConvexRationalizable 0 R := by
  refine ⟨fun _ x z => x ≤ z, fun _ => ⟨le_total, fun _ _ _ => le_trans⟩, ?_⟩
  rintro ⟨ρ, P, hP, h⟩
  have h1 := (h 0 0 1).1 (by decide)
  rw [Subsingleton.elim (ρ 0) (ρ 1)] at h1
  have h2 := (h 0 1 0).2 (by rwa [Subsingleton.elim (ρ 0) (ρ 1)])
  exact absurd h2 (by decide)

/-- One dimension is not enough: with three alternatives and three agents, each of whom likes a
different alternative least and the other two equally, no placement on a line admits convex
preferences, because one alternative lies between the two others. -/
theorem claim_11_2_convex_line_refutation : ∃ R : Fin 3 → Fin 3 → Fin 3 → Prop,
    (∀ i, IsPreference (R i)) ∧ ¬ ConvexRationalizable 1 R := by
  refine ⟨fun i x z => x = i → z = i, fun i => ⟨fun x z => ?_, fun x y z hxy hyz hx =>
    hyz (hxy hx)⟩, ?_⟩
  · by_cases hx : x = i
    · exact Or.inr fun _ => hx
    · exact Or.inl fun h => (hx h).elim
  rintro ⟨ρ, P, hP, h⟩
  have mid : ∀ a m b : Fin 3, a ≠ m → b ≠ m → ρ a 0 ≤ ρ m 0 → ρ m 0 ≤ ρ b 0 → False := by
    intro a m b ham hbm h1 h2
    have hconv := (convexPref_univ_iff _).1 (hP m).2 (ρ a)
    have ha : ρ a ∈ UpperContour (P m) (ρ a) := (h m a a).1 fun h => h
    have hb : ρ b ∈ UpperContour (P m) (ρ a) := (h m b a).1 fun h => (hbm h).elim
    have hseg : ρ m 0 ∈ segment ℝ (ρ a 0) (ρ b 0) := by
      rw [segment_eq_Icc (h1.trans h2)]
      exact ⟨h1, h2⟩
    obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
    have hm : s • ρ a + t • ρ b = ρ m := by
      funext j
      rw [Subsingleton.elim j 0]
      exact he
    have hma : P m (ρ m) (ρ a) := hm ▸ hconv ha hb hs ht hst
    exact ham ((h m m a).2 hma rfl)
  rcases le_total (ρ 0 0) (ρ 1 0) with h1 | h1 <;> rcases le_total (ρ 1 0) (ρ 2 0) with h2 | h2 <;>
    rcases le_total (ρ 0 0) (ρ 2 0) with h3 | h3
  · exact mid 0 1 2 (by decide) (by decide) h1 h2
  · exact mid 0 1 2 (by decide) (by decide) h1 h2
  · exact mid 0 2 1 (by decide) (by decide) h3 h2
  · exact mid 2 0 1 (by decide) (by decide) h3 h1
  · exact mid 1 0 2 (by decide) (by decide) h1 h3
  · exact mid 1 2 0 (by decide) (by decide) h2 h3
  · exact mid 2 1 0 (by decide) (by decide) h2 h1
  · exact mid 2 1 0 (by decide) (by decide) h2 h1

end CE.SocialChoice
