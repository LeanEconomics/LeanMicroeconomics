/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.CoreDefinitions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Properties of the core correspondence

Chambers and Echenique, *Revealed Preference Theory*, §9.4, pp. 140-141: the "only if" part of the
theorem of Bossert and Sprumont. For rational, continuous, strictly monotonic and strictly convex
preferences of two agents, the core correspondence is regular and satisfies persistence, strict path
monotonicity and strict averaging reduction, with path connected sets inside the set of selected
bundles.

The proof represents the preferences by continuous utilities (`exists_boxUtility`: the point of the
diagonal that is indifferent to a bundle) and shows that the Pareto set is a curve `G`, continuous
in the utility of agent 1 (`CoreUtilities.exists_curve`). Every core is an interval of this curve.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations

variable {ι : Type*} {w : ι → ℝ}

/-- A preference relation with the properties of Theorem 9.9 has a continuous utility on the box. -/
theorem exists_boxUtility [Nonempty ι] (hw : ∀ i, 0 < w i)
    {R : EdgeworthBox w → EdgeworthBox w → Prop} (hR : IsBoxPreference R) :
    ∃ u : EdgeworthBox w → ℝ, Represents u R ∧ Continuous u := by
  have hw0 : (0 : ι → ℝ) ≤ w := fun i => (hw i).le
  let d : unitInterval → EdgeworthBox w := fun t => ⟨(t : ℝ) • w, smul_nonneg t.2.1 hw0,
    fun i => mul_le_of_le_one_left (hw i).le t.2.2⟩
  have hd : Continuous d :=
    Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _
  have hdlt : ∀ s t : unitInterval, s < t → StrictPart R (d t) (d s) := by
    intro s t hst
    refine hR.mono _ _ (lt_of_strongLT fun i => ?_)
    exact mul_lt_mul_of_pos_right (show (s : ℝ) < t from hst) (hw i)
  have hdle : ∀ s t : unitInterval, R (d t) (d s) ↔ s ≤ t := by
    intro s t
    constructor
    · exact fun h => not_lt.1 fun hlt => (hdlt t s hlt).2 h
    · intro h
      rcases h.eq_or_lt with rfl | h
      · exact hR.pref.refl _
      · exact (hdlt s t h).1
  have hmonoR : ∀ x y : EdgeworthBox w, (y : ι → ℝ) ≤ x → R x y := by
    intro x y h
    rcases h.eq_or_lt with h | h
    · rw [Subtype.ext h]
      exact hR.pref.refl _
    · exact (hR.mono x y h).1
  have hex : ∀ x, ∃ t, R (d t) x ∧ R x (d t) := by
    intro x
    obtain ⟨t, -, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := unitInterval))
      _ _ ((hR.cont x).1.preimage hd) ((hR.cont x).2.preimage hd)
      (fun t _ => hR.pref.complete _ _)
      ⟨1, trivial, hmonoR _ _ (by simpa [d] using x.2.2)⟩
      ⟨0, trivial, hmonoR _ _ (by simpa [d] using x.2.1)⟩
    exact ⟨t, h1, h2⟩
  choose v hv1 hv2 using hex
  have hrep : ∀ x y, R x y ↔ v y ≤ v x := by
    intro x y
    rw [← hdle]
    exact ⟨fun h => hR.pref.trans _ _ _ (hv1 x) (hR.pref.trans _ _ _ h (hv2 y)),
      fun h => hR.pref.trans _ _ _ (hv2 x) (hR.pref.trans _ _ _ h (hv1 y))⟩
  have hge : ∀ x t, R x (d t) ↔ t ≤ v x := fun x t => by
    rw [← hdle]
    exact ⟨hR.pref.trans _ _ _ (hv1 x), hR.pref.trans _ _ _ (hv2 x)⟩
  have hle : ∀ x t, R (d t) x ↔ v x ≤ t := fun x t => by
    rw [← hdle]
    exact ⟨fun h => hR.pref.trans _ _ _ h (hv2 x), fun h => hR.pref.trans _ _ _ h (hv1 x)⟩
  have hc : Continuous v := by
    rw [continuous_iff_lower_upperSemicontinuous, lowerSemicontinuous_iff_isClosed_preimage,
      upperSemicontinuous_iff_isClosed_preimage]
    constructor
    · intro t
      have : v ⁻¹' Set.Iic t = LowerContour R (d t) := Set.ext fun x => (hle x t).symm
      exact this ▸ (hR.cont _).2
    · intro t
      have : v ⁻¹' Set.Ici t = UpperContour R (d t) := Set.ext fun x => (hge x t).symm
      exact this ▸ (hR.cont _).1
  exact ⟨fun x => v x, hrep, continuous_subtype_val.comp hc⟩

/-- The utilities `u` of agent 1 and `v` of agent 2 as functions of the consumption of agent 1. -/
structure CoreUtilities (u v : EdgeworthBox w → ℝ) : Prop where
  cont_left : Continuous u
  cont_right : Continuous v
  mono_left : ∀ x y : EdgeworthBox w, (x : ι → ℝ) < y → u x < u y
  anti_right : ∀ x y : EdgeworthBox w, (x : ι → ℝ) < y → v y < v x
  mix_left : ∀ x y m : EdgeworthBox w, ∀ t : ℝ, 0 < t → t < 1 → x ≠ y →
    (m : ι → ℝ) = t • (x : ι → ℝ) + (1 - t) • (y : ι → ℝ) → min (u x) (u y) < u m
  mix_right : ∀ x y m : EdgeworthBox w, ∀ t : ℝ, 0 < t → t < 1 → x ≠ y →
    (m : ι → ℝ) = t • (x : ι → ℝ) + (1 - t) • (y : ι → ℝ) → min (v x) (v y) < v m

/-- The Pareto set in terms of utilities. -/
def utilityPareto (u v : EdgeworthBox w → ℝ) : Set (EdgeworthBox w) :=
  {x | ¬ ∃ y, u x < u y ∧ v x < v y}

theorem exists_coreUtilities [Nonempty ι] (hw : ∀ i, 0 < w i)
    {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop} (h₁ : IsBoxPreference R₁)
    (h₂ : IsBoxPreference R₂) : ∃ u v : EdgeworthBox w → ℝ, CoreUtilities u v ∧
      (∀ x y, R₁ x y ↔ u y ≤ u x) ∧ ∀ x y, R₂ (boxOther x) (boxOther y) ↔ v y ≤ v x := by
  obtain ⟨u, hu, cu⟩ := exists_boxUtility hw h₁
  obtain ⟨v, hv, cv⟩ := exists_boxUtility hw h₂
  have hmix : ∀ {R : EdgeworthBox w → EdgeworthBox w → Prop} {f : EdgeworthBox w → ℝ},
      IsBoxPreference R → Represents f R → ∀ x y m : EdgeworthBox w, ∀ t : ℝ, 0 < t → t < 1 →
      x ≠ y → (m : ι → ℝ) = t • (x : ι → ℝ) + (1 - t) • (y : ι → ℝ) → min (f x) (f y) < f m := by
    intro R f hR hf x y m t h0 h1 hne hm
    rcases le_total (f x) (f y) with h | h
    · rw [min_eq_left h]
      exact hf.strict_iff.1 (hR.convex x x y m t h0 h1 (hR.pref.refl x) ((hf _ _).2 h) hne hm)
    · rw [min_eq_right h]
      exact hf.strict_iff.1 (hR.convex y x y m t h0 h1 ((hf _ _).2 h) (hR.pref.refl y) hne hm)
  exact ⟨u, fun x => v (boxOther x), ⟨cu, cv.comp continuous_boxOther,
    fun x y h => hu.strict_iff.1 (h₁.mono y x h),
    fun x y h => hv.strict_iff.1 (h₂.mono _ _ (boxOther_lt h)), hmix h₁ hu,
    fun x y m t h0 h1 hne hm => hmix h₂ hv _ _ _ t h0 h1 (boxOther_injective.ne hne)
      (boxOther_mix hm)⟩, hu, fun x y => hv _ _⟩

namespace CoreUtilities

variable {u v : EdgeworthBox w → ℝ} (h : CoreUtilities u v)

include h

theorem eq_of_le {x y : EdgeworthBox w} (hx : x ∈ utilityPareto u v) (h1 : u x ≤ u y)
    (h2 : v x ≤ v y) : y = x := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_boxMix x y (t := 1 / 2) (by norm_num) (by norm_num)
  have m1 := h.mix_left x y m _ (by norm_num) (by norm_num) (Ne.symm hne) hm
  have m2 := h.mix_right x y m _ (by norm_num) (by norm_num) (Ne.symm hne) hm
  rw [min_eq_left h1] at m1
  rw [min_eq_left h2] at m2
  exact hx ⟨m, m1, m2⟩

theorem eq_of_left_eq {x y : EdgeworthBox w} (hx : x ∈ utilityPareto u v)
    (hy : y ∈ utilityPareto u v) (h1 : u x = u y) : x = y := by
  rcases le_total (v x) (v y) with h2 | h2
  · exact (h.eq_of_le hx h1.le h2).symm
  · exact h.eq_of_le hy h1.ge h2

theorem le_iff {x y : EdgeworthBox w} (hx : x ∈ utilityPareto u v) (hy : y ∈ utilityPareto u v) :
    u x ≤ u y ↔ v y ≤ v x := by
  constructor
  · intro h1
    rcases le_total (v x) (v y) with h2 | h2
    · rw [h.eq_of_le hx h1 h2]
    · exact h2
  · intro h2
    rcases le_total (u y) (u x) with h1 | h1
    · rw [h.eq_of_le hy h1 h2]
    · exact h1

theorem isClosed_pareto : IsClosed (utilityPareto u v) := by
  have : utilityPareto u v = (⋃ y, {x | u x < u y} ∩ {x | v x < v y})ᶜ := by
    ext x
    simp [utilityPareto]
  rw [this, isClosed_compl_iff]
  exact isOpen_iUnion fun y => (isOpen_lt h.cont_left continuous_const).inter
    (isOpen_lt h.cont_right continuous_const)

theorem left_bounds (hw : (0 : ι → ℝ) ≤ w) (x : EdgeworthBox w) :
    u ⟨0, le_rfl, hw⟩ ≤ u x ∧ u x ≤ u ⟨w, hw, le_rfl⟩ := by
  constructor
  · rcases x.2.1.eq_or_lt with h1 | h1
    · exact (congrArg u (Subtype.ext h1)).le
    · exact (h.mono_left _ _ h1).le
  · rcases x.2.2.eq_or_lt with h1 | h1
    · exact (congrArg u (Subtype.ext h1)).le
    · exact (h.mono_left _ _ h1).le

theorem right_bounds (hw : (0 : ι → ℝ) ≤ w) (x : EdgeworthBox w) :
    v ⟨w, hw, le_rfl⟩ ≤ v x ∧ v x ≤ v ⟨0, le_rfl, hw⟩ := by
  constructor
  · rcases x.2.2.eq_or_lt with h1 | h1
    · exact (congrArg v (Subtype.ext h1)).ge
    · exact (h.anti_right _ _ h1).le
  · rcases x.2.1.eq_or_lt with h1 | h1
    · exact (congrArg v (Subtype.ext h1)).ge
    · exact (h.anti_right _ _ h1).le

theorem bottom_mem (hw : (0 : ι → ℝ) ≤ w) :
    (⟨0, le_rfl, hw⟩ : EdgeworthBox w) ∈ utilityPareto u v :=
  fun ⟨y, _, hy⟩ => hy.not_ge (h.right_bounds hw y).2

theorem top_mem (hw : (0 : ι → ℝ) ≤ w) :
    (⟨w, hw, le_rfl⟩ : EdgeworthBox w) ∈ utilityPareto u v :=
  fun ⟨y, hy, _⟩ => hy.not_ge (h.left_bounds hw y).2

/-- Every utility level of agent 1 is reached at a Pareto optimal allocation. -/
theorem exists_pareto (hw : (0 : ι → ℝ) ≤ w) {t : ℝ} (h0 : u ⟨0, le_rfl, hw⟩ ≤ t)
    (h1 : t ≤ u ⟨w, hw, le_rfl⟩) : ∃ x ∈ utilityPareto u v, u x = t := by
  obtain ⟨x, hx, hmax⟩ := (isClosed_le continuous_const h.cont_left).isCompact.exists_isMaxOn
    (s := {x | t ≤ u x}) ⟨_, h1⟩ h.cont_right.continuousOn
  refine ⟨x, fun ⟨y, h2, h3⟩ => h3.not_ge (hmax (le_trans hx h2.le)), ?_⟩
  by_contra hne
  let g : ℝ → EdgeworthBox w := fun s => ⟨(Set.projIcc 0 1 zero_le_one s : ℝ) • (x : ι → ℝ),
    smul_nonneg (Set.projIcc 0 1 zero_le_one s).2.1 x.2.1,
    (smul_le_of_le_one_left x.2.1 (Set.projIcc 0 1 zero_le_one s).2.2).trans x.2.2⟩
  have hg : Continuous g := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const) _
  have g0 : g 0 = ⟨0, le_rfl, hw⟩ := Subtype.ext (by simp [g])
  have g1 : g 1 = x := Subtype.ext (by simp [g])
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one (h.cont_left.comp hg).continuousOn
    (show t ∈ Set.Icc ((u ∘ g) 0) ((u ∘ g) 1) by
      simp only [Function.comp, g0, g1]
      exact ⟨h0, hx⟩)
  have hle : (g s : ι → ℝ) ≤ x :=
    smul_le_of_le_one_left x.2.1 (Set.projIcc 0 1 zero_le_one s).2.2
  have hlt : (g s : ι → ℝ) < x := lt_of_le_of_ne hle fun he =>
    hne ((congrArg u (Subtype.ext he)).symm.trans hst)
  exact (h.anti_right _ _ hlt).not_ge (hmax (show t ≤ u (g s) from hst.ge))

/-- **The Pareto set is a curve**: a continuous function `G` of the utility of agent 1. -/
theorem exists_curve (hw : (0 : ι → ℝ) ≤ w) : ∃ G : ℝ → EdgeworthBox w, Continuous G ∧
    (∀ t, G t ∈ utilityPareto u v) ∧ (∀ x ∈ utilityPareto u v, G (u x) = x) ∧
    ∀ t, u ⟨0, le_rfl, hw⟩ ≤ t → t ≤ u ⟨w, hw, le_rfl⟩ → u (G t) = t := by
  have hle := (h.left_bounds hw ⟨w, hw, le_rfl⟩).1
  choose! f hf1 hf2 using fun t : Set.Icc (u ⟨0, le_rfl, hw⟩) (u ⟨w, hw, le_rfl⟩) =>
    h.exists_pareto hw t.2.1 t.2.2
  have hP : CompactSpace (utilityPareto u v) :=
    isCompact_iff_compactSpace.1 h.isClosed_pareto.isCompact
  have hemb : Topology.IsClosedEmbedding fun x : utilityPareto u v => u x :=
    (h.cont_left.comp continuous_subtype_val).isClosedEmbedding fun x y hxy =>
      Subtype.ext (h.eq_of_left_eq x.2 y.2 hxy)
  have hfc : Continuous fun t => (⟨f t, hf1 t⟩ : utilityPareto u v) := by
    rw [hemb.isInducing.continuous_iff]
    exact continuous_subtype_val.congr fun t => (hf2 t).symm
  refine ⟨fun t => f (Set.projIcc _ _ hle t),
    continuous_subtype_val.comp (hfc.comp continuous_projIcc), fun t => hf1 _, fun x hx => ?_,
    fun t h0 h1 => ?_⟩
  · refine h.eq_of_left_eq (hf1 _) hx ?_
    rw [hf2, Set.projIcc_of_mem hle (h.left_bounds hw x)]
  · rw [hf2, Set.projIcc_of_mem hle ⟨h0, h1⟩]

/-- The best core allocation for agent 1: Pareto optimal and as good as the endowment for agent 2.
It depends continuously on the endowment. -/
theorem exists_right_point (hw : (0 : ι → ℝ) ≤ w) : ∃ q : EdgeworthBox w → EdgeworthBox w,
    Continuous q ∧ (∀ e, q e ∈ utilityPareto u v) ∧ ∀ e, v (q e) = v e := by
  obtain ⟨G, hG, hGP, hGu, -⟩ := h.exists_curve hw
  have hex : ∀ e, ∃ x ∈ utilityPareto u v, v x = v e := by
    intro e
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (h.left_bounds hw ⟨w, hw, le_rfl⟩).1
      (h.cont_right.comp hG).continuousOn (show v e ∈ _ by
        simp only [Function.comp]
        rw [hGu _ (h.bottom_mem hw), hGu _ (h.top_mem hw)]
        exact h.right_bounds hw e)
    exact ⟨G s, hGP s, hs⟩
  choose q hq1 hq2 using hex
  have hP : CompactSpace (utilityPareto u v) :=
    isCompact_iff_compactSpace.1 h.isClosed_pareto.isCompact
  have hemb : Topology.IsClosedEmbedding fun x : utilityPareto u v => v x :=
    (h.cont_right.comp continuous_subtype_val).isClosedEmbedding fun x y hxy =>
      Subtype.ext (h.eq_of_left_eq x.2 y.2 (le_antisymm ((h.le_iff x.2 y.2).2 hxy.ge)
        ((h.le_iff y.2 x.2).2 hxy.le)))
  have hqc : Continuous fun t => (⟨q t, hq1 t⟩ : utilityPareto u v) := by
    rw [hemb.isInducing.continuous_iff]
    exact h.cont_right.congr fun t => (hq2 t).symm
  exact ⟨q, continuous_subtype_val.comp hqc, hq1, hq2⟩

/-- The utility interval of a core is nonempty. -/
theorem le_right_point {e q : EdgeworthBox w} (hw : (0 : ι → ℝ) ≤ w)
    (hq : q ∈ utilityPareto u v) (hv : v q = v e) : u e ≤ u q := by
  obtain ⟨x, hx, hxe⟩ := h.exists_pareto hw (h.left_bounds hw e).1 (h.left_bounds hw e).2
  rw [← hxe, h.le_iff hx hq, hv]
  by_contra hlt
  have := h.eq_of_le hx hxe.le (not_le.1 hlt).le
  exact hlt (this ▸ le_rfl)

/-- The hull of a set `T` of Pareto optimal allocations with extreme utilities `s ≤ t` that are
attained in `T` is the piece of the curve between `s` and `t`. -/
theorem pathHull_eq {G : ℝ → EdgeworthBox w} (hG : Continuous G)
    (hGP : ∀ t, G t ∈ utilityPareto u v) (hGu : ∀ x ∈ utilityPareto u v, G (u x) = x)
    {T : Set (EdgeworthBox w)} (hT : T ⊆ utilityPareto u v) {x y : EdgeworthBox w} (hx : x ∈ T)
    (hy : y ∈ T) (hb : ∀ z ∈ T, u x ≤ u z ∧ u z ≤ u y)
    (hGt : ∀ t, u x ≤ t → t ≤ u y → u (G t) = t) :
    pathHull (utilityPareto u v) T = {z | z ∈ utilityPareto u v ∧ u x ≤ u z ∧ u z ≤ u y} := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := hz (G '' Set.Icc (u x) (u y)) ⟨by
      rintro _ ⟨s, -, rfl⟩
      exact hGP s, fun z hz => ⟨u z, hb z hz, hGu z (hT hz)⟩,
      ((convex_Icc _ _).isPathConnected ⟨u x, le_rfl, (hb x hx).2⟩).image hG⟩
    refine ⟨hGP s, ?_⟩
    rw [hGt s hs.1 hs.2]
    exact hs
  · rintro z ⟨hzP, hz⟩ S ⟨hS, hTS, hp⟩
    obtain ⟨z', hz', he⟩ := hp.isConnected.isPreconnected.intermediate_value (hTS hx) (hTS hy)
      h.cont_left.continuousOn hz
    exact h.eq_of_left_eq (hS hz') hzP he ▸ hz'

end CoreUtilities

/-- The core in terms of utilities. -/
theorem mem_boxCore_iff {u v : EdgeworthBox w → ℝ}
    {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop} (h1 : ∀ x y, R₁ x y ↔ u y ≤ u x)
    (h2 : ∀ x y, R₂ (boxOther x) (boxOther y) ↔ v y ≤ v x) (e x : EdgeworthBox w) :
    x ∈ boxCore R₁ R₂ e ↔ x ∈ utilityPareto u v ∧ u e ≤ u x ∧ v e ≤ v x := by
  have hs1 : ∀ x y, StrictPart R₁ x y ↔ u y < u x := fun x y => by
    rw [StrictPart, h1, h1, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  have hs2 : ∀ x y, StrictPart R₂ (boxOther x) (boxOther y) ↔ v y < v x := fun x y => by
    rw [StrictPart, h2, h2, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  have hP : x ∈ weakPareto R₁ R₂ ↔ x ∈ utilityPareto u v := by
    refine not_congr (exists_congr fun y => ?_)
    rw [hs1, hs2]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨hP.1 c, (h1 _ _).1 a, (h2 _ _).1 b⟩
  · rintro ⟨c, a, b⟩
    exact ⟨⟨(h1 _ _).2 a, (h2 _ _).2 b⟩, hP.2 c⟩

/-- **Theorem 9.9, necessity** (Chambers-Echenique, p. 141; Bossert and Sprumont), corrected. With
at least one good and `w ≫ 0`, the core correspondence of two rational, continuous, strictly
monotonic and strictly convex preferences is regular and satisfies persistence, strict path
monotonicity and strict averaging reduction, where the path connected sets are taken inside
`⋃ e, c e` and the two inclusions of path monotonicity are reversed. -/
theorem theorem_9_9_necessity [Nonempty ι] (hw : ∀ i, 0 < w i)
    {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop} (h₁ : IsBoxPreference R₁)
    (h₂ : IsBoxPreference R₂) :
    IsRegularCorr (boxCore R₁ R₂) ∧ Persistence (boxCore R₁ R₂) ∧
      StrictPathMonotone (selectedSet (boxCore R₁ R₂)) (boxCore R₁ R₂) ∧
      StrictAveraging (selectedSet (boxCore R₁ R₂)) (boxCore R₁ R₂) := by
  have hw0 : (0 : ι → ℝ) ≤ w := fun i => (hw i).le
  obtain ⟨u, v, h, hu, hv⟩ := exists_coreUtilities hw h₁ h₂
  obtain ⟨G, hG, hGP, hGu, hGt⟩ := h.exists_curve hw0
  obtain ⟨q, hq, hqP, hqv⟩ := h.exists_right_point hw0
  have hmem : ∀ e x, x ∈ boxCore R₁ R₂ e ↔ x ∈ utilityPareto u v ∧ u e ≤ u x ∧ u x ≤ u (q e) := by
    intro e x
    rw [mem_boxCore_iff hu hv]
    refine and_congr_right fun hx => and_congr_right fun _ => ?_
    rw [h.le_iff hx (hqP e), hqv]
  have hsel : selectedSet (boxCore R₁ R₂) = utilityPareto u v := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx =>
      mem_selectedSet (e := x) ((mem_boxCore_iff hu hv x x).2 ⟨hx, le_rfl, le_rfl⟩)
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
    exact ((hmem e x).1 he).1
  have huG : ∀ t (x y : EdgeworthBox w), u x ≤ t → t ≤ u y → u (G t) = t := fun t x y h1 h2 =>
    hGt t ((h.left_bounds hw0 x).1.trans h1) (h2.trans (h.left_bounds hw0 y).2)
  have huq : ∀ e, u e ≤ u (q e) := fun e => h.le_right_point hw0 (hqP e) (hqv e)
  have himg : ∀ e, boxCore R₁ R₂ e = G '' Set.Icc (u e) (u (q e)) := by
    intro e
    ext x
    rw [hmem]
    constructor
    · rintro ⟨hx, h1⟩
      exact ⟨u x, h1, hGu x hx⟩
    · rintro ⟨s, hs, rfl⟩
      rw [huG s e (q e) hs.1 hs.2]
      exact ⟨hGP s, hs⟩
  have hqm : ∀ e, q e ∈ boxCore R₁ R₂ e := fun e => (hmem e _).2 ⟨hqP e, huq e, le_rfl⟩
  have hpm : ∀ e, G (u e) ∈ boxCore R₁ R₂ e ∧ u (G (u e)) = u e := fun e =>
    ⟨himg e ▸ ⟨u e, ⟨le_rfl, huq e⟩, rfl⟩, huG _ e e le_rfl le_rfl⟩
  have hsub : ∀ e, boxCore R₁ R₂ e ⊆ utilityPareto u v := fun e x hx => ((hmem e x).1 hx).1
  have hbot : ∀ z ∈ boxBottom w, z = ⟨0, le_rfl, hw0⟩ := fun z hz => Subtype.ext hz
  have htop : ∀ z ∈ boxTop w, z = ⟨w, hw0, le_rfl⟩ := fun z hz => Subtype.ext hz
  have hull0 : ∀ e, pathHull (utilityPareto u v) (boxCore R₁ R₂ e ∪ boxBottom w) =
      {z | z ∈ utilityPareto u v ∧ u ⟨0, le_rfl, hw0⟩ ≤ u z ∧ u z ≤ u (q e)} := by
    intro e
    refine h.pathHull_eq hG hGP hGu ?_ (Or.inr rfl) (Or.inl (hqm e)) ?_ fun t h1 h2 =>
      huG t _ _ h1 h2
    · rintro z (hz | hz)
      · exact hsub e hz
      · exact hbot z hz ▸ h.bottom_mem hw0
    · rintro z (hz | hz)
      · exact ⟨(h.left_bounds hw0 z).1, ((hmem e z).1 hz).2.2⟩
      · rw [hbot z hz]
        exact ⟨le_rfl, (h.left_bounds hw0 _).1⟩
  have hullw : ∀ e, pathHull (utilityPareto u v) (boxCore R₁ R₂ e ∪ boxTop w) =
      {z | z ∈ utilityPareto u v ∧ u e ≤ u z ∧ u z ≤ u ⟨w, hw0, le_rfl⟩} := by
    intro e
    rw [← (hpm e).2]
    refine h.pathHull_eq hG hGP hGu ?_ (Or.inl (hpm e).1) (Or.inr rfl) ?_ fun t h1 h2 =>
      huG t _ _ h1 h2
    · rintro z (hz | hz)
      · exact hsub e hz
      · exact htop z hz ▸ h.top_mem hw0
    · rintro z (hz | hz)
      · exact ⟨(hpm e).2.le.trans ((hmem e z).1 hz).2.1, (h.left_bounds hw0 z).2⟩
      · rw [htop z hz]
        exact ⟨(h.left_bounds hw0 _).2, le_rfl⟩
  refine ⟨⟨?_, ?_, fun e => ?_⟩,
    claim_9_4_persistence h₁.pref h₂.pref h₁.convex h₂.convex, ?_, ?_⟩
  · rw [upperHemicontinuous_iff_forall_isOpen]
    intro e U hU hsubU
    have hcl : IsClosed (Prod.fst '' {z : EdgeworthBox w × EdgeworthBox w |
        (z.2 ∈ utilityPareto u v ∧ u z.1 ≤ u z.2 ∧ v z.1 ≤ v z.2) ∧ z.2 ∈ Uᶜ}) := by
      refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter (IsClosed.inter ?_
        (IsClosed.inter ?_ ?_)) ?_)
      · exact h.isClosed_pareto.preimage continuous_snd
      · exact isClosed_le (h.cont_left.comp continuous_fst) (h.cont_left.comp continuous_snd)
      · exact isClosed_le (h.cont_right.comp continuous_fst) (h.cont_right.comp continuous_snd)
      · exact hU.isClosed_compl.preimage continuous_snd
    filter_upwards [hcl.isOpen_compl.mem_nhds (x := e) (by
      rintro ⟨⟨e', x⟩, ⟨hx, hxU⟩, rfl⟩
      exact hxU (hsubU ((mem_boxCore_iff hu hv _ _).2 hx)))] with e' he' x hx
    by_contra hxU
    exact he' ⟨(e', x), ⟨(mem_boxCore_iff hu hv _ _).1 hx, hxU⟩, rfl⟩
  · rw [lowerHemicontinuous_iff]
    intro e
    rw [lowerHemicontinuousAt_iff]
    rintro U hU ⟨x, hx, hxU⟩
    let f : EdgeworthBox w → EdgeworthBox w := fun e' => G (max (u e') (min (u x) (u (q e'))))
    have hf : Continuous f := hG.comp (h.cont_left.max
      (continuous_const.min (h.cont_left.comp hq)))
    have hfe : f e = x := by
      obtain ⟨h1, h2, h3⟩ := (hmem e x).1 hx
      simp only [f, min_eq_left h3, max_eq_right h2]
      exact hGu x h1
    filter_upwards [(hU.preimage hf).mem_nhds (show e ∈ f ⁻¹' U by
      rw [Set.mem_preimage, hfe]
      exact hxU)] with e' he'
    refine ⟨f e', ?_, he'⟩
    rw [himg]
    exact ⟨_, ⟨le_max_left _ _, max_le (huq e') (min_le_right _ _)⟩, rfl⟩
  · rw [himg]
    exact ((isConnected_Icc (huq e)).image G hG.continuousOn)
  · intro e e' hle hne
    have hlt : (e' : ι → ℝ) < e := lt_of_le_of_ne hle fun he => hne (Subtype.ext he.symm)
    have hq' : u (q e') < u (q e) := by
      rw [← not_le, h.le_iff (hqP e) (hqP e'), hqv, hqv, not_le]
      exact h.anti_right _ _ hlt
    have hu' := h.mono_left _ _ hlt
    rw [hsel, hull0, hull0, hullw, hullw]
    constructor
    · refine Set.ssubset_iff_exists.2 ⟨fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hq'.le⟩,
        q e, ⟨hqP e, (h.left_bounds hw0 _).1, le_rfl⟩, fun hz => hz.2.2.not_gt hq'⟩
    · refine Set.ssubset_iff_exists.2 ⟨fun z hz => ⟨hz.1, hu'.le.trans hz.2.1, hz.2.2⟩,
        G (u e'), ⟨hGP _, (hpm e').2.ge, (h.left_bounds hw0 _).2⟩, fun hz => ?_⟩
      exact hz.2.1.not_gt ((hpm e').2.trans_lt hu')
  · intro e e' m t hne h0 h1 hm x hx
    have hum := h.mix_left e e' m t h0 h1 hne hm
    have hvm := h.mix_right e e' m t h0 h1 hne hm
    obtain ⟨hxP, hx1, hx2⟩ := (hmem m x).1 hx
    have hx3 : u x < max (u (q e)) (u (q e')) := by
      refine hx2.trans_lt ?_
      rw [lt_max_iff, ← not_le, ← not_le, h.le_iff (hqP e) (hqP m), h.le_iff (hqP e') (hqP m), hqv,
        hqv, hqv, not_le, not_le]
      exact min_lt_iff.1 hvm
    rw [hsel]
    refine ⟨hxP, {z | min (u e) (u e') < u z ∧ u z < max (u (q e)) (u (q e'))},
      (isOpen_lt continuous_const h.cont_left).inter (isOpen_lt h.cont_left continuous_const),
      ⟨hum.trans_le hx1, hx3⟩, ?_⟩
    rintro z ⟨⟨hz1, hz2⟩, hzP⟩ S ⟨hS, hTS, hp⟩
    have key : ∀ a b : EdgeworthBox w, a ∈ S → b ∈ S → u a ≤ u z → u z ≤ u b → z ∈ S := by
      intro a b ha hb hab hbz
      obtain ⟨z', hz', he⟩ := hp.isConnected.isPreconnected.intermediate_value ha hb
        h.cont_left.continuousOn ⟨hab, hbz⟩
      exact h.eq_of_left_eq (hS hz') hzP he ▸ hz'
    have p1 := hTS (Or.inl (hpm e).1)
    have p2 := hTS (Or.inr (hpm e').1)
    have q1 := hTS (Or.inl (hqm e))
    have q2 := hTS (Or.inr (hqm e'))
    rcases min_lt_iff.1 hz1 with a | a <;> rcases lt_max_iff.1 hz2 with b | b
    · exact key _ _ p1 q1 ((hpm e).2.trans_le a.le) b.le
    · exact key _ _ p1 q2 ((hpm e).2.trans_le a.le) b.le
    · exact key _ _ p2 q1 ((hpm e').2.trans_le a.le) b.le
    · exact key _ _ p2 q2 ((hpm e').2.trans_le a.le) b.le

end CE.GeneralEquilibrium
