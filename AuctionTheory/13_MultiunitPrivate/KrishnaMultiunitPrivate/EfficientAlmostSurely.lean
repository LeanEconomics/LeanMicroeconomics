/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.EfficientStrategies

/-!
# Proposition 13.3 with probability one

Krishna, *Auction Theory*, Proposition 13.3 (p. 190).

The strategies of an equilibrium are determined by the distribution of values only up to sets of
probability zero, so the natural reading of "efficient" is: efficient with probability one. Then the
proposition is true without further assumptions. `proposition_13_3`: if the value vectors are
independent and their distributions have densities with full support on `X`, then for arbitrary
strategies with decreasing bids the allocation is efficient with probability one if and only if
there is one strictly increasing function `φ` with `β^i_k(x^i) = φ(x_k^i)` with probability one, for
all bidders `i` and units `k`. The bidders may have different distributions, and the strategies
need not be measurable.

The proof follows the text: a bid that depended on something else would lead to an inefficient
allocation with positive probability. The full support is used to find, with positive probability,
rivals whose values are all close to a given number.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-! ### Replacing one component of a random profile -/

/-- If component `i` of an independent profile is replaced by an independent draw from the same
distribution, the law of the profile does not change. -/
theorem measurePreserving_redraw {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i : ι) :
    MeasurePreserving (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : X i × (∀ j, X j) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h2, h3⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h3 j
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- What holds for almost all profiles holds for almost all profiles with almost any given component
`i`. -/
theorem ae_redraw {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i : ι) {Q : (∀ j, X j) → Prop}
    (h : ∀ᵐ w ∂(Measure.pi μ), Q w) :
    ∀ᵐ x ∂(μ i), ∀ᵐ w ∂(Measure.pi μ), Q (Function.update w i x) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_redraw μ hμ i).quasiMeasurePreserving.ae h)

/-! ### Vectors with components in an interval -/

variable {ω : ℝ} {μ : ι → Measure (Fin K → ℝ)}

/-- Almost surely all components of the value vector avoid a given countable set. -/
theorem IsValueLaw.ae_notMem {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {D : Set ℝ}
    (hD : D.Countable) : ∀ᵐ x ∂ν, ∀ k, x k ∉ D := by
  refine ae_all_iff.2 fun k => ?_
  have h1 : ∀ᵐ x ∂ν, ∀ d ∈ D, x k ≠ d := by
    refine (ae_ball_iff hD).2 fun d _ => ?_
    refine hν.ac.ae_le ?_
    have h2 : (volume : Measure (Fin K → ℝ)) {x | x k = d} = 0 := by
      rw [volume_pi]
      exact Measure.pi_hyperplane (fun _ : Fin K => (volume : Measure ℝ)) k d
    exact compl_mem_ae_iff.2 h2
  filter_upwards [h1] with x hx h
  exact hx _ h rfl

/-- Almost surely all components of the value vector are in `(0, ω)`. -/
theorem IsValueLaw.ae_mem_Ioo {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) :
    ∀ᵐ x ∂ν, x ∈ valueSet ω K ∧ ∀ k, x k ∈ Set.Ioo 0 ω := by
  filter_upwards [hν.mem, hν.ae_notMem (Set.toFinite {0, ω}).countable] with x hx h
  refine ⟨hx, fun k => ?_⟩
  have h1 := h k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
  exact ⟨lt_of_le_of_ne (hx.2 k).1 (Ne.symm h1.1), lt_of_le_of_ne (hx.2 k).2 h1.2⟩

theorem isOpen_between (s t : ℝ) : IsOpen {z : Fin K → ℝ | ∀ k, z k ∈ Set.Ioo s t} := by
  have : {z : Fin K → ℝ | ∀ k, z k ∈ Set.Ioo s t} = ⋂ k, (fun z => z k) ⁻¹' Set.Ioo s t := by
    ext z; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply k)

/-- With positive probability all components of the value vector are in `(s, t)`. -/
theorem IsValueLaw.pos_between {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ ω) : 0 < ν {z | ∀ k, z k ∈ Set.Ioo s t} := by
  refine hν.pos _ (isOpen_between s t) ⟨fun _ => (s + t) / 2, fun k => ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · exact const_mem_valueSet (by linarith) (by linarith)

/-- Among almost all value vectors there is one with components in `(s, t)`. -/
theorem IsValueLaw.exists_between {ν : Measure (Fin K → ℝ)} (hν : IsValueLaw ω K ν) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ ω) {P : (Fin K → ℝ) → Prop} (hP : ∀ᵐ z ∂ν, P z) :
    ∃ z, (∀ k, z k ∈ Set.Ioo s t) ∧ P z := by
  by_contra h
  push Not at h
  exact (hν.pos_between hs hst ht).ne' (measure_mono_null h hP)

/-! ### Good value vectors -/

variable [Nontrivial ι] {β : ι → (Fin K → ℝ) → Fin K → ℝ}

/-- The comparison of two bidders `i ≠ j` for almost all values, as in `efficient_step`: bidders
other than `i` and `j` have low values with positive probability. -/
theorem ae_step (hμ : ∀ i, IsValueLaw ω K (μ i)) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    {i j : ι} (hij : i ≠ j) {x y : Fin K → ℝ} (hx : x ∈ valueSet ω K) (hy : y ∈ valueSet ω K)
    (hy0 : ∀ k, 0 < y k)
    (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β (Function.update (Function.update w j y) i x))
    {k : Fin K} (hk : y (Fin.rev k) < x k) : β j y (Fin.rev k) < β i x k := by
  have hprob := fun i => (hμ i).prob
  have hmem : ∀ᵐ w ∂(Measure.pi μ), ∀ l, w l ∈ valueSet ω K := ae_all_iff.2 fun l =>
    (measurePreserving_eval μ l).quasiMeasurePreserving.ae (hμ l).mem
  -- rivals with low values
  have hpos : 0 < Measure.pi μ
      (Set.univ.pi fun _ : ι => {z | ∀ m, z m ∈ Set.Ioo 0 (y (Fin.rev k))}) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ =>
      ((hμ l).pos_between le_rfl (hy0 _) (hy.2 _).2).ne')
  obtain ⟨w, hw, hE, hwm⟩ : ∃ w : ι → Fin K → ℝ,
      (w ∈ Set.univ.pi fun _ : ι => {z | ∀ m, z m ∈ Set.Ioo 0 (y (Fin.rev k))}) ∧
        EfficientAt β (Function.update (Function.update w j y) i x) ∧
          ∀ l, w l ∈ valueSet ω K := by
    by_contra h'
    push Not at h'
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h, hmem] with w h1 h2 hw
    obtain ⟨l, hl⟩ := h' w hw h1
    exact hl (h2 l)
  set z := Function.update (Function.update w j y) i x with hz
  have hzi : z i = x := Function.update_self _ _ _
  have hzj : z j = y := by rw [hz, Function.update_of_ne hij.symm, Function.update_self]
  have hzl : ∀ l, l ≠ i → l ≠ j → z l = w l := fun l h1 h2 => by
    rw [hz, Function.update_of_ne h1, Function.update_of_ne h2]
  have hzm : ∀ l, z l ∈ valueSet ω K := fun l => by
    by_cases h1 : l = i
    · rw [h1, hzi]; exact hx
    · by_cases h2 : l = j
      · rw [h2, hzj]; exact hy
      · rw [hzl l h1 h2]; exact hwm l
  have h1 : competing z i (Fin.rev k) = y (Fin.rev k) := by
    rw [competing_eq_of_ne hij.symm (hzm j).1 fun l h1 h2 m => ?_, hzj]
    rw [hzl l h1 h2, hzj]
    exact (Set.mem_univ_pi.1 hw l m).2.le
  have h2 := hE.marginal (fun l => (hzm l).1) (fun l m => ((hzm l).2 m).1)
    (fun l => hβ l _ (hzm l)) (i := i) (k := k) (by rw [h1, hzi]; exact hk)
  rw [hzi] at h2
  refine lt_of_le_of_lt ?_ h2
  have h3 := le_competing_of_ne (b := fun l => β l (z l)) (i := i) hij.symm (hβ j _ (hzm j))
    (Fin.rev k)
  rwa [hzj] at h3

variable (ω μ β) in
/-- A value vector `x` of bidder `i` is **good** if its components are in `(0, ω)` and the
comparisons with almost all value vectors of every other bidder are as efficiency requires. -/
def IsGoodValue (i : ι) (x : Fin K → ℝ) : Prop :=
  (x ∈ valueSet ω K ∧ ∀ k, x k ∈ Set.Ioo 0 ω) ∧ ∀ j, j ≠ i →
    (∀ᵐ y ∂(μ j), ∀ k, y (Fin.rev k) < x k → β j y (Fin.rev k) < β i x k) ∧
      ∀ᵐ y ∂(μ j), ∀ k, x (Fin.rev k) < y k → β i x (Fin.rev k) < β j y k

/-- Almost all value vectors are good. -/
theorem ae_isGoodValue (hμ : ∀ i, IsValueLaw ω K (μ i))
    (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
    (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β w) (i : ι) : ∀ᵐ x ∂(μ i), IsGoodValue ω μ β i x := by
  have hprob := fun i => (hμ i).prob
  have h1 : ∀ᵐ x ∂(μ i), ∀ j, ∀ᵐ y ∂(μ j), ∀ᵐ w ∂(Measure.pi μ),
      EfficientAt β (Function.update (Function.update w j y) i x) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ae_redraw hprob i h] with x hx
    exact ae_redraw hprob j hx
  filter_upwards [h1, (hμ i).ae_mem_Ioo] with x hx hx'
  refine ⟨hx', fun j hj => ⟨?_, ?_⟩⟩
  · filter_upwards [hx j, (hμ j).ae_mem_Ioo] with y hy hy' k hk
    exact ae_step hμ hβ hj.symm hx'.1 hy'.1 (fun k => (hy'.2 k).1) hy hk
  · filter_upwards [hx j, (hμ j).ae_mem_Ioo] with y hy hy' k hk
    refine ae_step hμ hβ hj hy'.1 hx'.1 (fun k => (hx'.2 k).1) ?_ hk
    filter_upwards [hy] with w hw
    rwa [Function.update_comm hj] at hw

/-! ### Comparison of good value vectors -/

variable (hμ : ∀ i, IsValueLaw ω K (μ i)) (hβ : ∀ i, ∀ x ∈ valueSet ω K, Antitone (β i x))
  (h : ∀ᵐ w ∂(Measure.pi μ), EfficientAt β w)

include hμ hβ h

/-- A bid for a unit of value above `u` exceeds almost all bids of the same bidder for units of
value below `u`. -/
theorem good_lower_self {i : ι} {x : Fin K → ℝ} (hx : IsGoodValue ω μ β i x) {k first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < x k) :
    ∀ᵐ z ∂(μ i), z first < u → β i z first < β i x k := by
  obtain ⟨a, ha⟩ := exists_ne i
  obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between hu0 hu (hx.1.2 k).2.le
    ((ae_isGoodValue hμ hβ h a).and (hx.2 a ha).1)
  filter_upwards [(hg.2 i ha.symm).1] with z hz hzu
  have h1 := hz (Fin.rev first) (by rw [Fin.rev_rev]; exact hzu.trans (hz₁ _).1)
  rw [Fin.rev_rev] at h1
  have h2 : Fin.rev k ≤ Fin.rev first := Fin.rev_le_rev.2 (hfirst k)
  exact (h1.trans_le (hβ a _ hg.1.1 h2)).trans (hs k (hz₁ _).2)

/-- A bid for a unit of value above `u` exceeds almost all bids of every bidder for units of value
below `u`. -/
theorem good_lower {i : ι} {x : Fin K → ℝ} (hx : IsGoodValue ω μ β i x) {k first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < x k) (a : ι) :
    ∀ᵐ z ∂(μ a), z first < u → β a z first < β i x k := by
  by_cases ha : a = i
  · subst ha
    exact good_lower_self hμ hβ h hx hfirst hu0 hu
  · obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between hu0 hu (hx.1.2 k).2.le
      ((ae_isGoodValue hμ hβ h a).and (hx.2 a ha).1)
    filter_upwards [good_lower_self hμ hβ h hg hfirst hu0 (hz₁ (Fin.rev k)).1] with z hz hzu
    exact (hz hzu).trans (hs k (hz₁ _).2)

/-- A bid for a unit of value below `u` is less than almost all bids of the same bidder for units of
value above `u`. -/
theorem good_upper_self {j : ι} {y : Fin K → ℝ} (hy : IsGoodValue ω μ β j y) {l first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (huω : u ≤ ω) (hu : y l < u) :
    ∀ᵐ z ∂(μ j), u < z (Fin.rev first) → β j y l < β j z (Fin.rev first) := by
  obtain ⟨a, ha⟩ := exists_ne j
  obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between (hy.1.2 l).1.le hu huω
    ((ae_isGoodValue hμ hβ h a).and (hy.2 a ha).2)
  filter_upwards [(hg.2 j ha.symm).2] with z hz hzu
  have h1 := hz (Fin.rev first) (by rw [Fin.rev_rev]; exact (hz₁ _).2.trans hzu)
  rw [Fin.rev_rev] at h1
  have h2 := hs (Fin.rev l) (by rw [Fin.rev_rev]; exact (hz₁ _).1)
  rw [Fin.rev_rev] at h2
  exact (h2.trans_le (hβ a _ hg.1.1 (hfirst _))).trans h1

/-- A bid for a unit of value below `u` is less than almost all bids of every bidder for units of
value above `u`. -/
theorem good_upper {j : ι} {y : Fin K → ℝ} (hy : IsGoodValue ω μ β j y) {l first : Fin K}
    (hfirst : ∀ m, first ≤ m) {u : ℝ} (huω : u ≤ ω) (hu : y l < u) (a : ι) :
    ∀ᵐ z ∂(μ a), u < z (Fin.rev first) → β j y l < β a z (Fin.rev first) := by
  by_cases ha : a = j
  · subst ha
    exact good_upper_self hμ hβ h hy hfirst huω hu
  · obtain ⟨z₁, hz₁, hg, hs⟩ := (hμ a).exists_between (hy.1.2 l).1.le hu huω
      ((ae_isGoodValue hμ hβ h a).and (hy.2 a ha).2)
    filter_upwards [good_upper_self hμ hβ h hg hfirst huω (hz₁ (Fin.rev l)).2] with z hz hzu
    have h2 := hs (Fin.rev l) (by rw [Fin.rev_rev]; exact (hz₁ _).1)
    rw [Fin.rev_rev] at h2
    exact h2.trans (hz hzu)

/-- For good value vectors higher values lead to higher bids, for all bidders and units. -/
theorem good_lt {i j : ι} {x y : Fin K → ℝ} (hx : IsGoodValue ω μ β i x)
    (hy : IsGoodValue ω μ β j y) {k l : Fin K} (hkl : y l < x k) : β j y l < β i x k := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) k.2
  have hfirst : ∀ m : Fin K, (⟨0, hK⟩ : Fin K) ≤ m := fun m => Fin.le_def.2 (Nat.zero_le _)
  obtain ⟨u₂, h1, h2⟩ := _root_.exists_between hkl
  obtain ⟨u₁, h3, h4⟩ := _root_.exists_between h2
  have h0 : 0 ≤ u₂ := (hy.1.2 l).1.le.trans h1.le
  have hω : u₁ ≤ ω := h4.le.trans (hx.1.2 k).2.le
  obtain ⟨z, hz, ha, hb, hc⟩ := (hμ i).exists_between h0 h3 hω
    ((good_lower hμ hβ h hx hfirst (h0.trans h3.le) h4 i).and
      ((good_upper hμ hβ h hy hfirst (h3.le.trans hω) h1 i).and (hμ i).mem))
  exact ((hb (hz _).1).trans_le (hβ i z hc (hfirst _))).trans (ha (hz _).2)

omit h in
/-- **Proposition 13.3** (Krishna, p. 190): let the value vectors of the bidders be independent with
densities that have full support on `X`. Then the allocation in a standard auction is efficient with
probability one if and only if the bidding strategies are, with probability one, separable and
symmetric across bidders and objects: there is one strictly increasing function `φ` such that
`β^i_k(x^i) = φ(x_k^i)` for all `i` and `k`.

This is about arbitrary strategies with decreasing bids, in equilibrium or not. (Values are in
`(0, ω)` with probability one, so `φ` is needed only there.) -/
theorem proposition_13_3 :
    (∀ᵐ x ∂(Measure.pi μ), EfficientAt β x) ↔ ∃ φ : ℝ → ℝ, StrictMonoOn φ (Set.Ioo 0 ω) ∧
      ∀ i, ∀ᵐ x ∂(μ i), ∀ k, β i x k = φ (x k) := by
  have hprob := fun i => (hμ i).prob
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      exact ⟨id, strictMono_id.strictMonoOn _, fun _ => Filter.Eventually.of_forall
        fun _ k => k.elim0⟩
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance
    have hgood := ae_isGoodValue hμ hβ h
    have hlt := fun {i j : ι} {x y : Fin K → ℝ} (hx : IsGoodValue ω μ β i x)
      (hy : IsGoodValue ω μ β j y) {k l : Fin K} (hkl : y l < x k) => good_lt hμ hβ h hx hy hkl
    set first : Fin K := ⟨0, hK⟩ with hfirst
    -- `φ t` is the supremum of the good bids for units of value below `t`
    set B : ℝ → Set ℝ := fun t => {b | ∃ j z, IsGoodValue ω μ β j z ∧ ∃ m, z m < t ∧ b = β j z m}
      with hB
    set φ : ℝ → ℝ := fun t => sSup (B t) with hφ
    have hup : ∀ {t : ℝ} {i : ι} {x : Fin K → ℝ}, IsGoodValue ω μ β i x → ∀ {k}, t ≤ x k →
        ∀ b ∈ B t, b ≤ β i x k := by
      rintro t i x hx k hk _ ⟨j, z, hz, m, hm, rfl⟩
      exact (hlt hx hz (hm.trans_le hk)).le
    have hne : ∀ {t}, t ∈ Set.Ioo 0 ω → (B t).Nonempty := fun {t} ht => by
      obtain ⟨z, hz, hg⟩ := (hμ i₀).exists_between le_rfl ht.1 ht.2.le (hgood i₀)
      exact ⟨_, i₀, z, hg, first, (hz _).2, rfl⟩
    have hbdd : ∀ {t}, t ∈ Set.Ioo 0 ω → BddAbove (B t) := fun {t} ht => by
      obtain ⟨z, hz, hg⟩ := (hμ i₀).exists_between ht.1.le ht.2 le_rfl (hgood i₀)
      exact ⟨_, hup hg (hz first).1.le⟩
    have hmono : StrictMonoOn φ (Set.Ioo 0 ω) := by
      intro s hs t ht hst
      obtain ⟨m, hm1, hm2⟩ := _root_.exists_between hst
      obtain ⟨z₁, hz₁, hg₁⟩ := (hμ i₀).exists_between hs.1.le hm1 (hm2.trans ht.2).le (hgood i₀)
      obtain ⟨z₂, hz₂, hg₂⟩ := (hμ i₀).exists_between (hs.1.trans hm1).le hm2 ht.2.le (hgood i₀)
      calc φ s ≤ β i₀ z₁ first := csSup_le (hne hs) (hup hg₁ (hz₁ _).1.le)
        _ < β i₀ z₂ first := hlt hg₂ hg₁ ((hz₁ _).2.trans (hz₂ _).1)
        _ ≤ φ t := le_csSup (hbdd ht) ⟨i₀, z₂, hg₂, first, (hz₂ _).2, rfl⟩
    refine ⟨φ, hmono, fun i => ?_⟩
    have hD := hmono.monotoneOn.countable_not_continuousWithinAt
    filter_upwards [hgood i, (hμ i).ae_notMem hD] with x hx hxD k
    have hxk := hx.1.2 k
    have hcont : ContinuousWithinAt φ (Set.Ioo 0 ω) (x k) := by
      by_contra h'
      exact hxD k ⟨hxk, h'⟩
    refine le_antisymm ?_ (csSup_le (hne hxk) (hup hx le_rfl))
    have hsub : nhdsWithin (x k) (Set.Ioi (x k)) ≤ nhdsWithin (x k) (Set.Ioo 0 ω) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hxk.2]
      exact nhdsWithin_mono _ (Set.Ioo_subset_Ioo_left hxk.1.le)
    refine ge_of_tendsto (hcont.tendsto.mono_left hsub) ?_
    filter_upwards [Ioo_mem_nhdsGT hxk.2] with t ht
    exact le_csSup (hbdd ⟨hxk.1.trans ht.1, ht.2⟩) ⟨i, x, hx, k, ht.1, rfl⟩
  · rintro ⟨φ, hφ, h⟩
    have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ i, (x i ∈ valueSet ω K ∧ ∀ k, x i k ∈ Set.Ioo 0 ω) ∧
        ∀ k, β i (x i) k = φ (x i k) := ae_all_iff.2 fun i =>
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae ((hμ i).ae_mem_Ioo.and (h i))
    filter_upwards [h1] with x hx
    refine efficientAt_of_lt (fun i => (hx i).1.1) fun i j k l hkl => ?_
    rw [(hx i).2, (hx j).2]
    exact hφ ((hx j).1.2 l) ((hx i).1.2 k) hkl

end Krishna.MultiunitPrivate
