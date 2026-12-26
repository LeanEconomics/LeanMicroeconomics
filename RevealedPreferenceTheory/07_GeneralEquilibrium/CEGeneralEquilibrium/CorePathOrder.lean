/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.CoreDefinitions
import Mathlib.Topology.Order.Compact

/-!
# The order of an arc given by its path connected subsets

Tools for the theorem of Bossert and Sprumont (Chambers-Echenique, §9.4, pp. 140-141). Let `P` be a
path connected set with two points `a`, `b` such that no smaller path connected set contains both
(`ArcLike P a b`). Then "every path connected subset of `P` with `a` and `y` contains `x`" is a
linear order of `P` with first element `a` and last element `b`, with closed and path connected
intervals. The argument uses first and last visits of paths and no structure theory of arcs. The
situation is symmetric in `a` and `b`, and exchanging them reverses the order.
-/

namespace CE.GeneralEquilibrium

variable {X : Type*} [TopologicalSpace X]

/-- `P` is path connected and no smaller path connected set contains both `a` and `b`. -/
structure ArcLike (P : Set X) (a b : X) : Prop where
  path : IsPathConnected P
  left : a ∈ P
  right : b ∈ P
  cut : ∀ S ⊆ P, IsPathConnected S → a ∈ S → b ∈ S → P ⊆ S

/-- `x` comes before `y`, seen from `a`: every path connected subset of `P` that contains `a` and
`y` contains `x`. -/
def arcLe (P : Set X) (a x y : X) : Prop :=
  ∀ S ⊆ P, IsPathConnected S → a ∈ S → y ∈ S → x ∈ S

variable {P : Set X} {a b x y z : X}

theorem ArcLike.symm (h : ArcLike P a b) : ArcLike P b a :=
  ⟨h.path, h.right, h.left, fun S hS hp hb ha => h.cut S hS hp ha hb⟩

theorem arcLe_refl (P : Set X) (a x : X) : arcLe P a x x := fun _ _ _ _ h => h

theorem arcLe.trans (h1 : arcLe P a x y) (h2 : arcLe P a y z) : arcLe P a x z :=
  fun S hS hp ha hz => h1 S hS hp ha (h2 S hS hp ha hz)

theorem arcLe_left (P : Set X) (a x : X) : arcLe P a a x := fun _ _ _ h _ => h

theorem ArcLike.arcLe_right (h : ArcLike P a b) (hx : x ∈ P) : arcLe P a x b :=
  fun S hS hp ha hb => h.cut S hS hp ha hb hx

theorem arcLe.mem (h : arcLe P a x y) (hP : IsPathConnected P) (ha : a ∈ P) (hy : y ∈ P) :
    x ∈ P := h P subset_rfl hP ha hy

/-- A path in `P` up to its first visit of the end point. -/
theorem exists_first_visit [T1Space X] (hP : IsPathConnected P) (hx : x ∈ P) (hy : y ∈ P) :
    ∃ (g : ℝ → X) (t : ℝ), Continuous g ∧ 0 ≤ t ∧ g 0 = x ∧ g t = y ∧ (∀ s, g s ∈ P) ∧
      ∀ s, 0 ≤ s → s < t → g s ≠ y := by
  obtain ⟨γ, hγ⟩ := hP.joinedIn x hx y hy
  have hc : Continuous γ.extend := γ.continuous_extend
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' {y}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t, ht, hmin⟩ := hK.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  refine ⟨γ.extend, t, hc, ht.1.1, by simp, ht.2, fun s => ?_, fun s h0 hs he => ?_⟩
  · obtain ⟨r, hr⟩ : γ.extend s ∈ Set.range γ := by
      rw [← γ.extend_range]
      exact ⟨s, rfl⟩
    exact hr ▸ hγ r
  · exact hs.not_ge (hmin ⟨⟨h0, hs.le.trans ht.1.2⟩, he⟩)

theorem isPathConnected_image_Icc {g : ℝ → X} (hg : Continuous g) {s t : ℝ} (h : s ≤ t) :
    IsPathConnected (g '' Set.Icc s t) :=
  ((convex_Icc s t).isPathConnected ⟨s, le_rfl, h⟩).image hg

variable [T2Space X]

/-- The order is antisymmetric. -/
theorem ArcLike.antisymm (h : ArcLike P a b) (hx : x ∈ P) (h1 : arcLe P a x y)
    (h2 : arcLe P a y x) : x = y := by
  obtain ⟨g, t, hg, h0, ga, gt, hP, hf⟩ := exists_first_visit h.path h.left hx
  have key : ∀ s, 0 ≤ s → g '' Set.Icc 0 s ⊆ P ∧ IsPathConnected (g '' Set.Icc 0 s) ∧
      a ∈ g '' Set.Icc 0 s ∧ g s ∈ g '' Set.Icc 0 s := fun s hs =>
    ⟨by rintro _ ⟨r, -, rfl⟩; exact hP r, isPathConnected_image_Icc hg hs,
      ⟨0, ⟨le_rfl, hs⟩, ga⟩, ⟨s, ⟨hs, le_rfl⟩, rfl⟩⟩
  obtain ⟨k1, k2, k3, k4⟩ := key t h0
  obtain ⟨s, hs, rfl⟩ := h2 _ k1 k2 k3 (gt ▸ k4)
  obtain ⟨l1, l2, l3, l4⟩ := key s hs.1
  obtain ⟨r, hr, hrx⟩ := h1 _ l1 l2 l3 l4
  have hrt : ¬ r < t := fun hlt => hf r hr.1 hlt hrx
  have : s = t := le_antisymm hs.2 ((not_lt.1 hrt).trans hr.2)
  rw [this, gt]

/-- Seen from the other end the order is reversed: one half. -/
theorem ArcLike.arcLe_of_symm (h : ArcLike P a b) (hx : x ∈ P) (hy : y ∈ P)
    (hb : arcLe P b y x) : arcLe P a x y := by
  intro S hS hp ha hyS
  by_contra hxS
  obtain ⟨g, t, hg, h0, gb, gt, hP, hf⟩ := exists_first_visit h.path h.right hy
  have hsub : ∀ s, g '' Set.Icc 0 s ⊆ P := by
    rintro s _ ⟨r, -, rfl⟩
    exact hP r
  have hU : IsPathConnected (g '' Set.Icc 0 t ∪ S) :=
    (isPathConnected_image_Icc hg h0).union hp ⟨y, ⟨t, ⟨h0, le_rfl⟩, gt⟩, hyS⟩
  have hxU := h.cut _ (Set.union_subset (hsub t) hS) hU (Or.inr ha)
    (Or.inl ⟨0, ⟨le_rfl, h0⟩, gb⟩) hx
  obtain ⟨s, hs, rfl⟩ := hxU.resolve_right hxS
  obtain ⟨r, hr, hry⟩ := hb _ (hsub s) (isPathConnected_image_Icc hg hs.1)
    ⟨0, ⟨le_rfl, hs.1⟩, gb⟩ ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
  have hrt : ¬ r < t := fun hlt => hf r hr.1 hlt hry
  have : s = t := le_antisymm hs.2 ((not_lt.1 hrt).trans hr.2)
  rw [this, gt] at hxS
  exact hxS hyS

/-- Seen from the other end the order is reversed. -/
theorem ArcLike.arcLe_symm_iff (h : ArcLike P a b) (hx : x ∈ P) (hy : y ∈ P) :
    arcLe P b y x ↔ arcLe P a x y :=
  ⟨h.arcLe_of_symm hx hy, h.symm.arcLe_of_symm hy hx⟩

/-- The order is total. -/
theorem ArcLike.total (h : ArcLike P a b) (hx : x ∈ P) (hy : y ∈ P) :
    arcLe P a x y ∨ arcLe P a y x := by
  by_contra hc
  rw [not_or] at hc
  have key : ∀ u v, v ∈ P → ¬ arcLe P a v u → arcLe P b v u := by
    intro u v hv huv S hS hp hb hu
    by_contra hvS
    refine huv fun T hT hTp ha huT => ?_
    exact (h.cut _ (Set.union_subset hT hS) (hTp.union hp ⟨u, huT, hu⟩) (Or.inl ha) (Or.inr hb)
      hv).resolve_right hvS
  have := h.symm.antisymm hx (key y x hx hc.1) (key x y hy hc.2)
  exact hc.1 (this ▸ arcLe_refl P a x)

/-- Initial segments are images of an interval, hence compact and path connected. -/
theorem ArcLike.initial (h : ArcLike P a b) (hx : x ∈ P) :
    IsPathConnected {z | arcLe P a z x} ∧ IsCompact {z | arcLe P a z x} ∧
      {z | arcLe P a z x} ⊆ P := by
  obtain ⟨g, t, hg, h0, ga, gt, hP, hf⟩ := exists_first_visit h.path h.left hx
  have hsub : ∀ s, g '' Set.Icc 0 s ⊆ P := by
    rintro s _ ⟨r, -, rfl⟩
    exact hP r
  have he : {z | arcLe P a z x} = g '' Set.Icc 0 t := by
    refine Set.Subset.antisymm (fun z hz => hz _ (hsub t) (isPathConnected_image_Icc hg h0)
      ⟨0, ⟨le_rfl, h0⟩, ga⟩ ⟨t, ⟨h0, le_rfl⟩, gt⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases h.total (hP s) hx with hc | hc
    · exact hc
    · obtain ⟨r, hr, hrx⟩ := hc _ (hsub s) (isPathConnected_image_Icc hg hs.1)
        ⟨0, ⟨le_rfl, hs.1⟩, ga⟩ ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
      have hrt : ¬ r < t := fun hlt => hf r hr.1 hlt hrx
      have hst : s = t := le_antisymm hs.2 ((not_lt.1 hrt).trans hr.2)
      rw [hst, gt]
      exact arcLe_refl P a x
  rw [he]
  exact ⟨isPathConnected_image_Icc hg h0, isCompact_Icc.image hg, hsub t⟩

/-- The final segments are compact and path connected. -/
theorem ArcLike.final_eq (h : ArcLike P a b) (hx : x ∈ P) :
    {z | z ∈ P ∧ arcLe P a x z} = {z | arcLe P b z x} := by
  ext z
  exact ⟨fun hz => (h.arcLe_symm_iff hx hz.1).2 hz.2, fun hz =>
    have hzP := hz.mem h.path h.right hx
    ⟨hzP, (h.arcLe_symm_iff hx hzP).1 hz⟩⟩

theorem ArcLike.isCompact (h : ArcLike P a b) : IsCompact P := by
  have : P = {z | arcLe P a z b} :=
    Set.Subset.antisymm (fun z hz => h.arcLe_right hz) (h.initial h.right).2.2
  rw [this]
  exact (h.initial h.right).2.1

/-- An initial segment is again an arc. -/
theorem ArcLike.initial_arcLike (h : ArcLike P a b) (hy : y ∈ P) :
    ArcLike {z | arcLe P a z y} a y :=
  ⟨(h.initial hy).1, arcLe_left P a y, arcLe_refl P a y, fun S hS hp ha hyS _ hz =>
    hz S (hS.trans (h.initial hy).2.2) hp ha hyS⟩

/-- Closed intervals of the order are path connected. -/
theorem ArcLike.interval (h : ArcLike P a b) (hy : y ∈ P) (hxy : arcLe P a x y) :
    IsPathConnected {z | arcLe P a x z ∧ arcLe P a z y} := by
  have hD := h.initial_arcLike hy
  have hsub := (h.initial hy).2.2
  have hiff : ∀ z, arcLe P a z y → (arcLe {z | arcLe P a z y} a x z ↔ arcLe P a x z) := by
    intro z hz
    refine ⟨fun h1 => ?_, fun h1 S hS => h1 S (hS.trans hsub)⟩
    have hzP := hsub hz
    exact h1 {u | arcLe P a u z} (fun u hu => arcLe.trans hu hz) (h.initial hzP).1
      (arcLe_left P a z) (arcLe_refl P a z)
  have he : {z | arcLe P a x z ∧ arcLe P a z y} = {z | arcLe {z | arcLe P a z y} y z x} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact (hD.arcLe_symm_iff hxy h2).2 ((hiff z h2).2 h1)
    · intro hz
      have h2 : arcLe P a z y := hz.mem hD.path hD.right hxy
      exact ⟨(hiff z h2).1 ((hD.arcLe_symm_iff hxy h2).1 hz), h2⟩
  rw [he]
  exact (hD.symm.initial hxy).1

/-- A path connected subset of `P` contains the interval between any two of its points. -/
theorem ArcLike.interval_subset (h : ArcLike P a b) {S : Set X} (hS : S ⊆ P)
    (hp : IsPathConnected S) (hx : x ∈ S) (hy : y ∈ S) :
    {z | arcLe P a x z ∧ arcLe P a z y} ⊆ S := by
  rintro z ⟨h1, h2⟩
  have hI := h.initial (hS hx)
  rcases h2 _ (Set.union_subset hI.2.2 hS) (hI.1.union hp ⟨x, arcLe_refl P a x, hx⟩)
    (Or.inl (arcLe_left P a x)) (Or.inr hy) with h3 | h3
  · exact h.antisymm (hS hx) h1 h3 ▸ hx
  · exact h3

/-- The same for connected sets. -/
theorem ArcLike.interval_subset_of_connected (h : ArcLike P a b) {S : Set X} (hS : S ⊆ P)
    (hp : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) :
    {z | arcLe P a x z ∧ arcLe P a z y} ⊆ S := by
  rintro z ⟨h1, h2⟩
  by_contra hz
  have hzP : z ∈ P := h2.mem h.path h.left (hS hy)
  have c1 := (h.initial hzP).2.1.isClosed
  have c2 := (h.symm.initial hzP).2.1.isClosed
  rw [← h.final_eq hzP] at c2
  obtain ⟨u, hu, u1, u2⟩ := isPreconnected_closed_iff.1 hp _ _ c1 c2
    (fun u hu => (h.total (hS hu) hzP).imp id fun hc => ⟨hS hu, hc⟩) ⟨x, hx, h1⟩ ⟨y, hy, hS hy, h2⟩
  exact hz (h.antisymm (hS hu) u1 u2.2 ▸ hu)

/-- Between two different points there is a third one. -/
theorem ArcLike.exists_between (h : ArcLike P a b) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (hxy : arcLe P a x y) : ∃ z ∈ P, ¬ arcLe P a z x ∧ ¬ arcLe P a y z := by
  by_contra hc
  have hc' : ∀ z ∈ P, arcLe P a z x ∨ arcLe P a y z := by
    intro z hz
    by_contra h'
    rw [not_or] at h'
    exact hc ⟨z, hz, h'.1, h'.2⟩
  have c1 := (h.initial hx).2.1.isClosed
  have c2 := (h.symm.initial hy).2.1.isClosed
  rw [← h.final_eq hy] at c2
  obtain ⟨u, hu, u1, u2⟩ := isPreconnected_closed_iff.1 h.path.isConnected.isPreconnected _ _ c1 c2
    (fun u hu => (hc' u hu).imp id fun h' => ⟨hu, h'⟩) ⟨x, hx, arcLe_refl P a x⟩
    ⟨y, hy, hy, arcLe_refl P a y⟩
  exact hne (h.antisymm hx hxy (arcLe.trans u2.2 u1))

/-- A point other than `a` is not in the relative interior of the final segment it starts. -/
theorem ArcLike.not_mem_relInterior (h : ArcLike P a b) (hx : x ∈ P) (hne : x ≠ a) :
    x ∉ relInterior P {z | z ∈ P ∧ arcLe P a x z} := by
  rintro ⟨-, U, hU, hxU, hsub⟩
  have c1 := (h.initial hx).2.1.isClosed
  have c2 := (h.symm.initial hx).2.1.isClosed
  rw [← h.final_eq hx] at c2
  have ha : a ∉ {z | z ∈ P ∧ arcLe P a x z} := fun h1 =>
    hne (h.antisymm hx h1.2 (arcLe_left P a x))
  obtain ⟨u, hu, u1, u2⟩ := h.path.isConnected.isPreconnected (U ∪ {z | arcLe P a z x}ᶜ)
    {z | z ∈ P ∧ arcLe P a x z}ᶜ (hU.union c1.isOpen_compl) c2.isOpen_compl
    (fun u hu => by
      rcases h.total hu hx with h1 | h1
      · by_cases h2 : arcLe P a x u
        · exact Or.inl (Or.inl (h.antisymm hx h2 h1 ▸ hxU))
        · exact Or.inr fun h3 => h2 h3.2
      · by_cases h2 : arcLe P a u x
        · exact Or.inl (Or.inl (h.antisymm hx h1 h2 ▸ hxU))
        · exact Or.inl (Or.inr h2))
    ⟨x, hx, Or.inl hxU⟩ ⟨a, h.left, ha⟩
  rcases u1 with u1 | u1
  · exact u2 (hsub ⟨u1, hu⟩)
  · exact u2 ⟨hu, (h.total hu hx).resolve_left u1⟩

/-- A nonempty compact subset of `P` has a first element. -/
theorem ArcLike.exists_first (h : ArcLike P a b) {K : Set X} (hK : IsCompact K) (hs : K ⊆ P)
    (hne : K.Nonempty) : ∃ m ∈ K, ∀ x ∈ K, arcLe P a m x := by
  have hfin : ∀ t : Finset K, ∃ m ∈ K, ∀ x ∈ t, arcLe P a m x := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
    | insert y t _ ih =>
      obtain ⟨m, hm, hmt⟩ := ih
      rcases h.total (hs hm) (hs y.2) with h1 | h1
      · exact ⟨m, hm, fun x hx => (Finset.mem_insert.1 hx).elim (fun he => he ▸ h1) (hmt x)⟩
      · exact ⟨y, y.2, fun x hx => (Finset.mem_insert.1 hx).elim (fun he => he ▸ arcLe_refl P a _)
          fun hx => arcLe.trans h1 (hmt x hx)⟩
  obtain ⟨m, hm, hmx⟩ := hK.inter_iInter_nonempty (fun x : K => {z | arcLe P a z x})
    (fun x => (h.initial (hs x.2)).2.1.isClosed) fun t => by
      obtain ⟨m, hm, hmt⟩ := hfin t
      exact ⟨m, hm, Set.mem_iInter₂.2 hmt⟩
  exact ⟨m, hm, fun x hx => Set.mem_iInter.1 hmx ⟨x, hx⟩⟩

/-- A connected value of a continuous correspondence with values in `P` has a first element if there
are arbitrarily close values with elements before all of it. No closedness of values is assumed. -/
theorem ArcLike.exists_first_of_hemicontinuous (h : ArcLike P a b) {Y : Type*} [TopologicalSpace Y]
    {c : Y → Set X} {e : Y} (hup : UpperHemicontinuousAt c e) (hlo : LowerHemicontinuousAt c e)
    (hP : ∀ e, c e ⊆ P) (hc : ∀ e, IsConnected (c e))
    (hf : ∃ᶠ e' in nhds e, ∃ z ∈ c e', ∀ x ∈ c e, arcLe P a z x) :
    ∃ m ∈ c e, ∀ x ∈ c e, arcLe P a m x := by
  have hcl : closure (c e) ⊆ P := h.isCompact.isClosed.closure_subset_iff.2 (hP e)
  obtain ⟨m, hm, hmin⟩ := h.exists_first (h.isCompact.of_isClosed_subset isClosed_closure hcl) hcl
    (hc e).nonempty.closure
  by_cases hme : m ∈ c e
  · exact ⟨m, hme, fun x hx => hmin x (subset_closure hx)⟩
  exfalso
  have h1 := upperHemicontinuousAt_iff_forall_isOpen.1 hup {m}ᶜ isOpen_compl_singleton
    fun x hx hxm => hme (hxm ▸ hx)
  have h2 := lowerHemicontinuousAt_iff.1 hlo {z | arcLe P a z m}ᶜ
    (h.initial (hcl hm)).2.1.isClosed.isOpen_compl (by
      obtain ⟨x, hx⟩ := (hc e).nonempty
      exact ⟨x, hx, fun h' => hme (h.antisymm (hcl hm) (hmin x (subset_closure hx)) h' ▸ hx)⟩)
  obtain ⟨e', ⟨z, hz, hzx⟩, h3, y, hy, hym⟩ := (hf.and_eventually (h1.and h2)).exists
  have hzP := hP e' hz
  have hzm : arcLe P a z m := by
    have hcz := (h.symm.initial hzP).2.1.isClosed
    rw [← h.final_eq hzP] at hcz
    exact (hcz.closure_subset_iff.2 (fun x hx => ⟨hP e hx, hzx x hx⟩) hm).2
  exact h3 (h.interval_subset_of_connected (hP e') (hc e').isPreconnected hz hy
    ⟨hzm, (h.total (hcl hm) (hP e' hy)).resolve_right hym⟩) rfl

end CE.GeneralEquilibrium
