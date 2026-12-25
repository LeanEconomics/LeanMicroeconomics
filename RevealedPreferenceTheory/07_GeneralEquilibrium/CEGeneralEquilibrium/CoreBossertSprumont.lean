/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.CorePathOrder
import CEGeneralEquilibrium.CoreNecessity

/-!
# The theorem of Bossert and Sprumont

Chambers and Echenique, *Revealed Preference Theory*, §9.4, Theorem 9.9, p. 141, corrected: a
correspondence on the Edgeworth box is the core correspondence of two rational, continuous, strictly
monotonic and strictly convex preferences iff it is regular and satisfies persistence, strict path
monotonicity and strict averaging reduction. The path connected sets are taken inside `⋃ e, c e` and
the inclusions of path monotonicity are reversed. The book gives no proof.

Sufficiency: path monotonicity makes the set `P` of selected bundles an arc from `0` to `w` in the
sense of `ArcLike`, hence linearly ordered. Every value `c e` is an interval of `P` with a first and
a last element (`exists_firstPref`; that the values are closed is proved, not assumed). Agent 1
ranks endowments by the first element of `c e` and agent 2 by the last one.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations

variable {ι : Type*} {w : ι → ℝ} {c : EdgeworthBox w → Set (EdgeworthBox w)}

/-- An intersection over an empty family is everything, so a proper hull has a member. -/
theorem exists_mem_of_pathHull_ssubset {X : Type*} [TopologicalSpace X] {A T B : Set X}
    (h : pathHull A T ⊂ B) : ∃ S ⊆ A, T ⊆ S ∧ IsPathConnected S := by
  by_contra hc
  have he : {S | S ⊆ A ∧ T ⊆ S ∧ IsPathConnected S} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun S hS => hc ⟨S, hS.1, hS.2⟩
  rw [pathHull, he, Set.sInter_empty] at h
  exact h.2 (Set.subset_univ B)

theorem boxBottom_eq (hw : (0 : ι → ℝ) ≤ w) :
    boxBottom w = {(⟨0, le_rfl, hw⟩ : EdgeworthBox w)} :=
  Set.ext fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem boxTop_eq (hw : (0 : ι → ℝ) ≤ w) :
    boxTop w = {(⟨w, hw, le_rfl⟩ : EdgeworthBox w)} :=
  Set.ext fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Persistence and strict path monotonicity make the selected bundles an arc from `0` to `w`. -/
theorem arcLike_selectedSet [Nonempty ι] (hw : ∀ i, 0 < w i) (hw0 : (0 : ι → ℝ) ≤ w)
    (hne : ∀ e, (c e).Nonempty) (hper : Persistence c)
    (hmono : StrictPathMonotone (selectedSet c) c) :
    ArcLike (selectedSet c) (⟨0, le_rfl, hw0⟩ : EdgeworthBox w) ⟨w, hw0, le_rfl⟩ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨m, hm⟩ := exists_boxMix (⟨w, hw0, le_rfl⟩ : EdgeworthBox w) ⟨0, le_rfl, hw0⟩
    (t := 1 / 2) (by norm_num) (by norm_num)
  have hmi : (m : ι → ℝ) i = w i / 2 := by
    rw [hm]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have h0m : m ≠ ⟨0, le_rfl, hw0⟩ := fun he => by
    have := congrFun (congrArg Subtype.val he) i
    simp only [hmi, Pi.zero_apply] at this
    linarith [hw i]
  have hmw : (⟨w, hw0, le_rfl⟩ : EdgeworthBox w) ≠ m := fun he => by
    have := congrFun (congrArg Subtype.val he) i
    simp only [hmi] at this
    linarith [hw i]
  have k1 := (hmono _ m m.2.2 hmw).1
  have k2 := (hmono m _ m.2.1 h0m).2
  rw [boxBottom_eq hw0] at k1
  rw [boxTop_eq hw0] at k2
  obtain ⟨S, hS, hcS, hSp⟩ := exists_mem_of_pathHull_ssubset k1
  obtain ⟨T, hT, hcT, hTp⟩ := exists_mem_of_pathHull_ssubset k2
  obtain ⟨y, hy⟩ := hne m
  have hST := hSp.union hTp ⟨y, hcS (Or.inl hy), hcT (Or.inl hy)⟩
  have h0S := hcS (Or.inr rfl)
  have hwT := hcT (Or.inr rfl)
  have hcut : ∀ U ⊆ selectedSet c, IsPathConnected U → (⟨0, le_rfl, hw0⟩ : EdgeworthBox w) ∈ U →
      (⟨w, hw0, le_rfl⟩ : EdgeworthBox w) ∈ U → selectedSet c ⊆ U := by
    intro U hU hUp h0 h1 x hx
    by_cases hxw : (⟨w, hw0, le_rfl⟩ : EdgeworthBox w) = x
    · exact hxw ▸ h1
    have hxx : x ∈ c x := by
      rw [hper.mem_selectedSet_iff.1 hx]
      rfl
    refine (hmono _ x x.2.2 hxw).1.1 (subset_pathHull _ _ (Or.inl hxx)) U ⟨hU, ?_, hUp⟩
    rw [hper.mem_selectedSet_iff.1 (hT hwT), boxBottom_eq hw0]
    rintro z (hz | hz)
    · exact hz ▸ h1
    · exact hz ▸ h0
  have hUn := Set.union_subset hS hT
  have he : selectedSet c = S ∪ T :=
    Set.Subset.antisymm (hcut _ hUn hST (Or.inl h0S) (Or.inr hwT)) hUn
  exact ⟨he ▸ hST, hS h0S, hT hwT, hcut⟩

/-- The hull of a connected value `c e` with first element `f` and the end point `q`. -/
theorem pathHull_eq_final {P : Set (EdgeworthBox w)} {p q f : EdgeworthBox w}
    (h : ArcLike P p q) {T : Set (EdgeworthBox w)} (hT : T ⊆ P) (hf : f ∈ T)
    (hmin : ∀ x ∈ T, arcLe P p f x) :
    pathHull P (T ∪ {q}) = {z | z ∈ P ∧ arcLe P p f z} := by
  refine Set.Subset.antisymm (fun z hz => hz _ ⟨fun u hu => hu.1, ?_, ?_⟩) ?_
  · rintro x (hx | hx)
    · exact ⟨hT hx, hmin x hx⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨h.right, h.arcLe_right (hT hf)⟩
  · rw [h.final_eq (hT hf)]
    exact (h.symm.initial (hT hf)).1
  · rintro z ⟨hz, hfz⟩ S ⟨hS, hTS, hSp⟩
    exact h.interval_subset hS hSp (hTS (Or.inl hf)) (hTS (Or.inr rfl)) ⟨hfz, h.arcLe_right hz⟩

/-- **The preference of one agent.** Let the selected bundles be an arc from `p` to `q`. Then every
value has a first element, seen from `p`, and comparing first elements is a rational, continuous and
strictly convex preference. It is strictly increasing whenever the hulls with `q` shrink. -/
theorem exists_firstPref {p q : EdgeworthBox w} (h : ArcLike (selectedSet c) p q)
    (hreg : IsRegularCorr c) (hper : Persistence c) (havg : StrictAveraging (selectedSet c) c)
    (hfreq : ∀ e, e ≠ p → ∃ᶠ e' in nhds e,
      pathHull (selectedSet c) (c e ∪ {q}) ⊂ pathHull (selectedSet c) (c e' ∪ {q}))
    (hext : ∀ e e' m : EdgeworthBox w, ∀ t : ℝ, e ≠ e' → 0 < t → t < 1 →
      (m : ι → ℝ) = t • (e : ι → ℝ) + (1 - t) • (e' : ι → ℝ) → m ≠ p) :
    ∃ f : EdgeworthBox w → EdgeworthBox w,
      (∀ e, f e ∈ c e ∧ ∀ x ∈ c e, arcLe (selectedSet c) p (f e) x) ∧
      IsPreference (fun x y => arcLe (selectedSet c) p (f y) (f x)) ∧
      ContinuousPref (fun x y => arcLe (selectedSet c) p (f y) (f x)) ∧
      StrictlyConvexPref (fun x y => arcLe (selectedSet c) p (f y) (f x)) ∧
      ∀ e e', pathHull (selectedSet c) (c e ∪ {q}) ⊂ pathHull (selectedSet c) (c e' ∪ {q}) →
        StrictPart (fun x y => arcLe (selectedSet c) p (f y) (f x)) e e' := by
  have hsub : ∀ e, c e ⊆ selectedSet c := fun e x hx => mem_selectedSet hx
  have hex : ∀ e, ∃ m ∈ c e, ∀ x ∈ c e, arcLe (selectedSet c) p m x := by
    intro e
    by_cases hep : e = p
    · subst hep
      rw [hper.mem_selectedSet_iff.1 h.left]
      exact ⟨e, rfl, fun x _ => arcLe_left _ _ _⟩
    refine h.exists_first_of_hemicontinuous (hreg.upper e) (hreg.lower e) hsub hreg.connected
      ((hfreq e hep).mono fun e' hlt => ?_)
    by_contra hc
    refine hlt.2 fun z hz S hS => hz S ⟨hS.1, ?_, hS.2.2⟩
    rintro y (hy | hy)
    · have hy' : ∃ x ∈ c e, arcLe (selectedSet c) p x y := by
        by_contra hc'
        exact hc ⟨y, hy, fun x hx => (h.total (hsub e hx) (hsub e' hy)).resolve_left
          fun h' => hc' ⟨x, hx, h'⟩⟩
      obtain ⟨x, hx, hxy⟩ := hy'
      exact h.interval_subset hS.1 hS.2.2 (hS.2.1 (Or.inl hx)) (hS.2.1 (Or.inr rfl))
        ⟨hxy, h.arcLe_right (hsub e' hy)⟩
    · exact hS.2.1 (Or.inr hy)
  choose f hf hmin using hex
  have hfP : ∀ e, f e ∈ selectedSet c := fun e => hsub e (hf e)
  have hhull : ∀ e, pathHull (selectedSet c) (c e ∪ {q}) =
      {z | z ∈ selectedSet c ∧ arcLe (selectedSet c) p (f e) z} := fun e =>
    pathHull_eq_final h (hsub e) (hf e) (hmin e)
  have hstrict : ∀ e e', pathHull (selectedSet c) (c e ∪ {q}) ⊂
      pathHull (selectedSet c) (c e' ∪ {q}) →
      arcLe (selectedSet c) p (f e') (f e) ∧ ¬ arcLe (selectedSet c) p (f e) (f e') := by
    intro e e' hlt
    rw [hhull, hhull] at hlt
    exact ⟨(hlt.1 ⟨hfP e, arcLe_refl _ _ _⟩).2, fun hc => hlt.2 fun z hz => ⟨hz.1, hc.trans hz.2⟩⟩
  have hfin : ∀ x ∈ selectedSet c, IsClosed {z | z ∈ selectedSet c ∧ arcLe (selectedSet c) p x z} ∧
      IsPathConnected {z | z ∈ selectedSet c ∧ arcLe (selectedSet c) p x z} := by
    intro x hx
    rw [h.final_eq hx]
    exact ⟨(h.symm.initial hx).2.1.isClosed, (h.symm.initial hx).1⟩
  refine ⟨f, fun e => ⟨hf e, hmin e⟩, ⟨fun x y => h.total (hfP y) (hfP x),
    fun x y z hxy hyz => arcLe.trans hyz hxy⟩, fun x => ⟨?_, ?_⟩, ?_, hstrict⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro e he
    filter_upwards [lowerHemicontinuousAt_iff.1 (hreg.lower e) _
      (hfin (f x) (hfP x)).1.isOpen_compl ⟨f e, hf e, fun h' => he h'.2⟩] with e' ⟨z, hz, hz'⟩ hc
    exact hz' ⟨hsub e' hz, arcLe.trans hc (hmin e' z hz)⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro e he
    filter_upwards [upperHemicontinuousAt_iff_forall_isOpen.1 (hreg.upper e) _
      (h.initial (hfP x)).2.1.isClosed.isOpen_compl
      fun z hz h' => he ((hmin e z hz).trans h')] with e' he' hc
    exact he' (hf e') hc
  · intro x y z m t h0 h1 hy hz hne hm
    have hFsub : pathHull (selectedSet c) (c y ∪ c z) ⊆
        {u | u ∈ selectedSet c ∧ arcLe (selectedSet c) p (f x) u} := by
      refine fun u hu => hu _ ⟨fun v hv => hv.1, ?_, (hfin (f x) (hfP x)).2⟩
      rintro v (hv | hv)
      · exact ⟨hsub y hv, arcLe.trans hy (hmin y v hv)⟩
      · exact ⟨hsub z hv, arcLe.trans hz (hmin z v hv)⟩
    obtain ⟨hmP, U, hU, hmU, hUs⟩ := havg y z m t hne h0 h1 hm (hf m)
    have hxm := (hFsub (hUs ⟨hmU, hmP⟩)).2
    refine ⟨hxm, fun hmx => ?_⟩
    have he := h.antisymm (hfP x) hxm hmx
    by_cases hxp : f x = p
    · have hmp := hext y z m t hne h0 h1 hm
      obtain ⟨e', he'⟩ := (hfreq m hmp).exists
      refine (hstrict _ _ he').2 ?_
      rw [← he, hxp]
      exact arcLe_left _ _ _
    · exact h.not_mem_relInterior (hfP x) hxp ⟨hfP x, U, hU, he ▸ hmU, hUs.trans hFsub⟩

/-- Every endowment except `0` is a limit of strictly smaller ones. -/
theorem frequently_box_lt {e : EdgeworthBox w} (he : (e : ι → ℝ) ≠ 0) :
    ∃ᶠ e' : EdgeworthBox w in nhds e, (e' : ι → ℝ) ≤ e ∧ e ≠ e' := by
  let g : ℝ → EdgeworthBox w := fun s => ⟨(Set.projIcc 0 1 zero_le_one s : ℝ) • (e : ι → ℝ),
    smul_nonneg (Set.projIcc 0 1 zero_le_one s).2.1 e.2.1,
    (smul_le_of_le_one_left e.2.1 (Set.projIcc 0 1 zero_le_one s).2.2).trans e.2.2⟩
  have hg : Continuous g := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const) _
  have g1 : g 1 = e := Subtype.ext (by simp [g])
  have ht : Filter.Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds e) := by
    have := (hg.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [g1] at this
  refine ht.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  refine ⟨smul_le_of_le_one_left e.2.1 (Set.projIcc 0 1 zero_le_one s).2.2, fun heq => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  have h1 := congrFun (congrArg Subtype.val heq) i
  simp only [g, Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩, Pi.smul_apply,
    smul_eq_mul] at h1
  have h2 : (1 - s) * (e : ι → ℝ) i = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.2 hs.2.ne') hi) h2

/-- A proper mixture of two different points is not the corner `0`. -/
theorem boxMix_ne_bottom {e e' m : EdgeworthBox w} {t : ℝ} (hne : e ≠ e') (h0 : 0 < t)
    (h1 : t < 1) (hm : (m : ι → ℝ) = t • (e : ι → ℝ) + (1 - t) • (e' : ι → ℝ)) :
    (m : ι → ℝ) ≠ 0 := by
  intro hz
  refine hne (Subtype.ext (funext fun i => ?_))
  have h2 := congrFun (hm.symm.trans hz) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
  have a1 : 0 ≤ (e : ι → ℝ) i := e.2.1 i
  have a2 : 0 ≤ (e' : ι → ℝ) i := e'.2.1 i
  have b1 := mul_nonneg h0.le a1
  have b2 := mul_nonneg (sub_pos.2 h1).le a2
  have c1 := (mul_eq_zero.1 (le_antisymm (by linarith) b1)).resolve_left h0.ne'
  have c2 := (mul_eq_zero.1 (le_antisymm (by linarith) b2)).resolve_left (sub_pos.2 h1).ne'
  rw [c1, c2]

/-- **Theorem 9.9, sufficiency** (Chambers-Echenique, p. 141; Bossert and Sprumont), corrected. -/
theorem theorem_9_9_sufficiency [Nonempty ι] (hw : ∀ i, 0 < w i) (hreg : IsRegularCorr c)
    (hper : Persistence c) (hmono : StrictPathMonotone (selectedSet c) c)
    (havg : StrictAveraging (selectedSet c) c) :
    ∃ R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop, IsBoxPreference R₁ ∧ IsBoxPreference R₂ ∧
      ∀ e, c e = boxCore R₁ R₂ e := by
  have hw0 : (0 : ι → ℝ) ≤ w := fun i => (hw i).le
  have h := arcLike_selectedSet hw hw0 (fun e => (hreg.connected e).nonempty) hper hmono
  have hsub : ∀ e, c e ⊆ selectedSet c := fun e x hx => mem_selectedSet hx
  simp only [StrictPathMonotone, boxBottom_eq hw0, boxTop_eq hw0] at hmono
  obtain ⟨a, ha, a1, a2, a3, a4⟩ := exists_firstPref h hreg hper havg
    (fun e he => (frequently_box_lt fun h' => he (Subtype.ext h')).mono fun e' he' =>
      (hmono e e' he'.1 he'.2).2)
    (fun e e' m t hne h0 h1 hm h' => boxMix_ne_bottom hne h0 h1 hm (congrArg Subtype.val h'))
  obtain ⟨b, hb, b1, b2, b3, b4⟩ := exists_firstPref h.symm hreg hper havg
    (fun e he => by
      have h1 : (boxOther e : ι → ℝ) ≠ 0 := fun h' => he (Subtype.ext (sub_eq_zero.1 h').symm)
      have h2 := (frequently_box_lt h1)
      have h3 : Filter.Tendsto (boxOther (w := w)) (nhds (boxOther e)) (nhds e) := by
        simpa using (continuous_boxOther (w := w)).tendsto (boxOther e)
      refine h3.frequently (h2.mono fun e' he' => (hmono _ _ ?_ fun h' => he'.2 ?_).1)
      · have := he'.1
        rw [coe_boxOther, le_sub_comm] at this
        exact this
      · rw [← h', boxOther_boxOther])
    (fun e e' m t hne h0 h1 hm h' => boxMix_ne_bottom (boxOther_injective.ne hne) h0 h1
      (boxOther_mix hm) (by rw [coe_boxOther, h', sub_self]))
  have haP : ∀ e, a e ∈ selectedSet c := fun e => hsub e (ha e).1
  have hbP : ∀ e, b e ∈ selectedSet c := fun e => hsub e (hb e).1
  have hrev : ∀ x ∈ selectedSet c, ∀ y ∈ selectedSet c,
      (arcLe (selectedSet c) ⟨w, hw0, le_rfl⟩ y x ↔ arcLe (selectedSet c) ⟨0, le_rfl, hw0⟩ x y) :=
    fun x hx y hy => h.arcLe_symm_iff hx hy
  have hfix : ∀ x ∈ selectedSet c, a x = x ∧ b x = x := by
    intro x hx
    have he := hper.mem_selectedSet_iff.1 hx
    have h1 := (ha x).1
    have h2 := (hb x).1
    rw [he] at h1 h2
    exact ⟨h1, h2⟩
  have hab : ∀ e, arcLe (selectedSet c) ⟨0, le_rfl, hw0⟩ (a e) (b e) := fun e => (ha e).2 _ (hb e).1
  refine ⟨fun x y => arcLe (selectedSet c) ⟨0, le_rfl, hw0⟩ (a y) (a x),
    fun x y => arcLe (selectedSet c) ⟨w, hw0, le_rfl⟩ (b (boxOther y)) (b (boxOther x)),
    ⟨a1, a2, fun x y hxy => a4 x y (hmono x y hxy.le fun he => hxy.ne' (congrArg _ he)).2, a3⟩,
    ⟨⟨fun x y => b1.complete _ _, fun x y z => b1.trans _ _ _⟩,
      fun x => ⟨(b2 _).1.preimage continuous_boxOther, (b2 _).2.preimage continuous_boxOther⟩,
      fun x y hxy => ?_, fun x y z m t h0 h1 hy hz hne hm => b3 _ _ _ _ t h0 h1 hy hz
        (boxOther_injective.ne hne) (boxOther_mix hm)⟩, fun e => Set.ext fun x => ?_⟩
  · have hlt := boxOther_lt hxy
    exact b4 _ _ (hmono (boxOther y) (boxOther x) hlt.le fun he => hlt.ne' (congrArg _ he)).1
  simp only [boxCore, weakPareto, StrictPart, boxOther_boxOther]
  constructor
  · intro hx
    obtain ⟨hax, hbx⟩ := hfix x (hsub e hx)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hax]
      exact (ha e).2 x hx
    · rw [hbx]
      exact (hb e).2 x hx
    · rintro ⟨y, ⟨-, hy1⟩, -, hy2⟩
      rw [hax] at hy1
      rw [hbx, hrev x (hsub e hx) _ (hbP y)] at hy2
      have h1 := (h.total (hbP y) (hsub e hx)).resolve_right hy2
      exact hy1 ((hab y).trans h1)
  · rintro ⟨⟨hx1, hx2⟩, hx3⟩
    have hxP : x ∈ selectedSet c := by
      by_cases hz : a x = b x
      · have hzz := hfix _ (haP x)
        by_cases hxz : x = a x
        · exact hxz ▸ haP x
        exfalso
        obtain ⟨m, hm⟩ := exists_boxMix x (a x) (t := 1 / 2) (by norm_num) (by norm_num)
        have m1 := a3 x x (a x) m _ (by norm_num) (by norm_num) (arcLe_refl _ _ _)
          (show arcLe _ _ (a x) (a (a x)) from hzz.1.symm ▸ arcLe_refl _ _ _) hxz hm
        have m2 := b3 x x (a x) m _ (by norm_num) (by norm_num) (arcLe_refl _ _ _)
          (show arcLe _ _ (b x) (b (a x)) from (hzz.2.trans hz).symm ▸ arcLe_refl _ _ _) hxz hm
        have m3 := (hrev _ (hbP m) _ (hbP x)).1 m2.1
        rw [← hz] at m3
        exact m1.2 ((hab m).trans m3)
      · exfalso
        obtain ⟨z, hzP, hz1, hz2⟩ := h.exists_between (haP x) (hbP x) hz (hab x)
        obtain ⟨haz, hbz⟩ := hfix z hzP
        refine hx3 ⟨z, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [haz]
          exact (h.total hzP (haP x)).resolve_left hz1
        · rwa [haz]
        · rw [hbz, hrev _ hzP _ (hbP x)]
          exact (h.total hzP (hbP x)).resolve_right hz2
        · rwa [hbz, hrev _ (hbP x) _ hzP]
    obtain ⟨hax, hbx⟩ := hfix x hxP
    rw [hax] at hx1
    rw [hbx, hrev _ hxP _ (hbP e)] at hx2
    exact h.interval_subset_of_connected (hsub e) (hreg.connected e).isPreconnected (ha e).1
      (hb e).1 ⟨hx1, hx2⟩

/-- **Theorem 9.9** (Chambers-Echenique, p. 141; Bossert and Sprumont), corrected. For at least one
good and `w ≫ 0`, a correspondence `c` on the Edgeworth box is the core correspondence of some
rational, continuous, strictly monotonic and strictly convex preferences iff it is regular and
satisfies persistence, strict path monotonicity and strict averaging reduction, where the path
connected sets lie inside `⋃ e, c e` and path monotonicity has the inclusions of
`StrictPathMonotone`, opposite to the printed ones. -/
theorem theorem_9_9 [Nonempty ι] (hw : ∀ i, 0 < w i)
    (c : EdgeworthBox w → Set (EdgeworthBox w)) :
    (∃ R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop, IsBoxPreference R₁ ∧ IsBoxPreference R₂ ∧
      ∀ e, c e = boxCore R₁ R₂ e) ↔
      IsRegularCorr c ∧ Persistence c ∧ StrictPathMonotone (selectedSet c) c ∧
        StrictAveraging (selectedSet c) c := by
  constructor
  · rintro ⟨R₁, R₂, h₁, h₂, h⟩
    obtain rfl : c = boxCore R₁ R₂ := funext h
    exact theorem_9_9_necessity hw h₁ h₂
  · rintro ⟨h1, h2, h3, h4⟩
    exact theorem_9_9_sufficiency hw h1 h2 h3 h4

end CE.GeneralEquilibrium
