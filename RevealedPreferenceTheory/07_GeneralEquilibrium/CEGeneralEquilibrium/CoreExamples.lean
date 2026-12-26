/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.CoreBossertSprumont

/-!
# The printed form of Theorem 9.9, and examples

Chambers and Echenique, *Revealed Preference Theory*, §9.4, pp. 140-141.

* `isBoxPreference_sqrt`: the utility `∑ i, √(x i)` has all the properties of Theorem 9.9, so the
  theorem is not vacuous for any number of goods.
* `claim_9_4_printed_inclusions_false`: for every such economy with at least one good the core
  violates the printed inclusions of strict path monotonicity; hence `theorem_9_9_printed_false`.
* `claim_9_4_path_sets_false`: with two goods and path connected sets anywhere in the box the core
  also violates the reversed inclusions and strict averaging reduction, so the sets must lie in
  `⋃ e, c e`.
* `claim_9_4_persistence_prose_false`: the sentence before the definition of persistence exchanges
  `e` and `e'`.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations

variable {ι : Type*} {w : ι → ℝ}

/-! ### An example of admissible preferences -/

/-- The preference on the box with utility `∑ i, √(x i)`. -/
def sqrtPref [Fintype ι] (w : ι → ℝ) (x y : EdgeworthBox w) : Prop :=
  ∑ i, √((y : ι → ℝ) i) ≤ ∑ i, √((x : ι → ℝ) i)

/-- `∑ i, √(x i)` represents a rational, continuous, strictly monotonic and strictly convex
preference on the box. -/
theorem isBoxPreference_sqrt [Fintype ι] (w : ι → ℝ) : IsBoxPreference (sqrtPref w) := by
  let u : (ι → ℝ) → ℝ := fun x => ∑ i, √(x i)
  have hu : Represents (fun x : EdgeworthBox w => u x) (sqrtPref w) := fun _ _ => Iff.rfl
  refine ⟨hu.isPreference, claim_1_2_utility_continuous hu (by fun_prop), ?_, ?_⟩
  · refine (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => ?_
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 (show (x : ι → ℝ) < y from hxy)
    exact Finset.sum_lt_sum (fun j _ => Real.sqrt_le_sqrt (hle j))
      ⟨i, Finset.mem_univ i, Real.sqrt_lt_sqrt (x.2.1 i) hi⟩
  · refine strictlyConvexPref_of_strictConcaveOn hu
      ⟨convex_Icc 0 w, fun x hx y hy hxy a b ha hb hab => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    simp only [u, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum
      (fun j _ => Real.strictConcaveOn_sqrt.concaveOn.2 (hx.1 j) (hy.1 j) ha.le hb.le hab)
      ⟨i, Finset.mem_univ i, Real.strictConcaveOn_sqrt.2 (hx.1 i) (hy.1 i) hi ha hb hab⟩

/-- Correspondences with all the conditions of Theorem 9.9 exist for every number of goods. -/
theorem theorem_9_9_instance [Finite ι] [Nonempty ι] (hw : ∀ i, 0 < w i) :
    ∃ c : EdgeworthBox w → Set (EdgeworthBox w), IsRegularCorr c ∧ Persistence c ∧
      StrictPathMonotone (selectedSet c) c ∧ StrictAveraging (selectedSet c) c :=
  have := Fintype.ofFinite ι
  ⟨_, theorem_9_9_necessity hw (isBoxPreference_sqrt w) (isBoxPreference_sqrt w)⟩

/-- With one good every allocation is Pareto optimal and the core is the endowment. -/
theorem theorem_9_9_one_good [Unique ι] {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop}
    (h₁ : IsBoxPreference R₁) (h₂ : IsBoxPreference R₂) (e : EdgeworthBox w) :
    boxCore R₁ R₂ e = {e} := by
  refine boxCore_eq_singleton h₁.pref h₂.pref h₁.convex h₂.convex fun ⟨y, hy1, hy2⟩ => ?_
  have hmono : ∀ {R : EdgeworthBox w → EdgeworthBox w → Prop}, IsBoxPreference R →
      ∀ a b : EdgeworthBox w, (a : ι → ℝ) default ≤ (b : ι → ℝ) default → R b a := by
    intro R hR a b hab
    have hle : (a : ι → ℝ) ≤ b := fun i => by rwa [Unique.eq_default i]
    rcases hle.eq_or_lt with h | h
    · rw [Subtype.ext h]
      exact hR.pref.refl _
    · exact (hR.mono b a h).1
  rcases le_total ((y : ι → ℝ) default) ((e : ι → ℝ) default) with h | h
  · exact hy1.2 (hmono h₁ _ _ h)
  · exact hy2.2 (hmono h₂ _ _ (sub_le_sub_left h _))

/-! ### The printed inclusions -/

/-- **The printed inclusions of strict path monotonicity always fail**, p. 141: for every number of
goods `n ≥ 1` and all preferences of Theorem 9.9, whether the path connected sets lie in the box or
in `⋃ e, c e`. The endowments `w` and `0` violate the first inclusion. -/
theorem claim_9_4_printed_inclusions_false [Nonempty ι] (hw : ∀ i, 0 < w i)
    {R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop} (h₁ : IsBoxPreference R₁)
    (h₂ : IsBoxPreference R₂) {A : Set (EdgeworthBox w)}
    (hA : selectedSet (boxCore R₁ R₂) ⊆ A) : ¬ PrintedPathMonotone A (boxCore R₁ R₂) := by
  intro hp
  have hw0 : (0 : ι → ℝ) ≤ w := fun i => (hw i).le
  have hne : (⟨w, hw0, le_rfl⟩ : EdgeworthBox w) ≠ ⟨0, le_rfl, hw0⟩ := fun he => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hw i).ne' (congrFun (congrArg Subtype.val he) i)
  obtain ⟨hreg, hper, hmono, -⟩ := theorem_9_9_necessity hw h₁ h₂
  have harc := arcLike_selectedSet hw hw0 (fun e => (hreg.connected e).nonempty) hper hmono
  have h0 := hper.mem_selectedSet_iff.1 harc.left
  have h1 := hper.mem_selectedSet_iff.1 harc.right
  have hsub := (hp _ _ hw0 hne).1.1
  rw [h0, h1, boxBottom_eq hw0, Set.union_self] at hsub
  exact hne (hsub (subset_pathHull _ _ (Or.inl rfl)) {⟨0, le_rfl, hw0⟩}
    ⟨Set.singleton_subset_iff.2 (hA harc.left), subset_rfl, isPathConnected_singleton _⟩)

/-- **Theorem 9.9 as printed is false**, p. 141: the "only if" part fails, already for one good. -/
theorem theorem_9_9_printed_false : ¬ ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∀ c : EdgeworthBox w → Set (EdgeworthBox w),
      (∃ R₁ R₂ : EdgeworthBox w → EdgeworthBox w → Prop, IsBoxPreference R₁ ∧
        IsBoxPreference R₂ ∧ ∀ e, c e = boxCore R₁ R₂ e) ↔
      IsRegularCorr c ∧ Persistence c ∧ PrintedPathMonotone Set.univ c ∧
        StrictAveraging Set.univ c := by
  intro h
  have hs := isBoxPreference_sqrt (fun _ : Fin 1 => (1 : ℝ))
  exact claim_9_4_printed_inclusions_false (fun _ => one_pos) hs hs (Set.subset_univ _)
    ((h 1 _ (fun _ => one_pos) _).1 ⟨_, _, hs, hs, fun _ => rfl⟩).2.2.1

/-! ### Two goods and path connected sets anywhere in the box -/

/-- The bundle `(s, t)` in the box with `w = (1, 1)`. -/
def unitBundle (s t : Set.Icc (0 : ℝ) 1) : EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) :=
  ⟨![s, t], by simp [Pi.le_def, Fin.forall_fin_two, s.2.1, t.2.1],
    by simp [Pi.le_def, Fin.forall_fin_two, s.2.2, t.2.2]⟩

/-- With the utility `√x₁ + √x₂` for both agents the diagonal of the unit box is Pareto optimal. -/
theorem unit_diagonal_pareto (t : Set.Icc (0 : ℝ) 1) :
    unitBundle t t ∈ weakPareto (sqrtPref fun _ : Fin 2 => (1 : ℝ)) (sqrtPref fun _ => 1) := by
  rintro ⟨y, ⟨-, h1⟩, -, h2⟩
  have key : ∀ a b s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ s → √s + √s < √a + √b → s + s < a + b := by
    intro a b s ha hb hs h
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hs, Real.sqrt_nonneg a,
      Real.sqrt_nonneg b, Real.sqrt_nonneg s, sq_nonneg (√a - √b)]
  simp only [sqrtPref, Fin.sum_univ_two, unitBundle, coe_boxOther, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, not_le] at h1 h2
  have k1 := key _ _ _ (y.2.1 0) (y.2.1 1) t.2.1 h1
  have k2 := key _ _ _ (sub_nonneg.2 (y.2.2 0)) (sub_nonneg.2 (y.2.2 1)) (sub_nonneg.2 t.2.2) h2
  linarith

/-- The core of an endowment on the diagonal. -/
theorem unit_diagonal_core (t : Set.Icc (0 : ℝ) 1) :
    boxCore (sqrtPref fun _ : Fin 2 => (1 : ℝ)) (sqrtPref fun _ => 1) (unitBundle t t) =
      {unitBundle t t} :=
  have hs := isBoxPreference_sqrt fun _ : Fin 2 => (1 : ℝ)
  boxCore_eq_singleton hs.pref hs.pref hs.convex hs.convex (unit_diagonal_pareto t)

/-- A path from `(0, 0)` to `(2/3, 2/3)` through `(2/3, 0)` avoids `(1/3, 1/3)`. -/
theorem unit_detour : ∃ S : Set (EdgeworthBox (fun _ : Fin 2 => (1 : ℝ))), IsPathConnected S ∧
    unitBundle ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ∈ S ∧
    unitBundle ⟨2 / 3, by norm_num⟩ ⟨2 / 3, by norm_num⟩ ∈ S ∧
    unitBundle ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∉ S := by
  let f : ℝ → Set.Icc (0 : ℝ) 1 := fun s => ⟨max 0 (min s (2 / 3)), le_max_left _ _,
    max_le zero_le_one ((min_le_right _ _).trans (by norm_num))⟩
  let g : ℝ → EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) := fun s => unitBundle (f s) (f (s - 2 / 3))
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp only [f, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  refine ⟨g '' Set.Icc 0 (4 / 3), isPathConnected_image_Icc hg (by norm_num),
    ⟨0, by norm_num, ?_⟩, ⟨4 / 3, by norm_num, ?_⟩, ?_⟩
  · refine congrArg₂ unitBundle (Subtype.ext ?_) (Subtype.ext ?_) <;> norm_num [f]
  · refine congrArg₂ unitBundle (Subtype.ext ?_) (Subtype.ext ?_) <;> norm_num [f]
  · rintro ⟨s, -, hs⟩
    have h0 : max 0 (min s (2 / 3)) = 1 / 3 := congrFun (congrArg Subtype.val hs) 0
    have h1 : max 0 (min (s - 2 / 3) (2 / 3)) = 1 / 3 := congrFun (congrArg Subtype.val hs) 1
    rcases max_cases 0 (min s (2 / 3)) with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases min_cases s (2 / 3) with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rcases max_cases 0 (min (s - 2 / 3) (2 / 3)) with ⟨c, _⟩ | ⟨c, _⟩ <;>
      rcases min_cases (s - 2 / 3) (2 / 3) with ⟨d, _⟩ | ⟨d, _⟩ <;> linarith

/-- **The path connected sets must lie in `⋃ e, c e`**, p. 141. For two goods, `w = (1, 1)` and the
utility `√x₁ + √x₂` of both agents, the core correspondence with path connected sets anywhere in the
box violates strict path monotonicity, with the inclusions in either direction, and strict averaging
reduction. -/
theorem claim_9_4_path_sets_false :
    let R := sqrtPref fun _ : Fin 2 => (1 : ℝ)
    IsBoxPreference R ∧ ¬ StrictPathMonotone Set.univ (boxCore R R) ∧
      ¬ PrintedPathMonotone Set.univ (boxCore R R) ∧ ¬ StrictAveraging Set.univ (boxCore R R) := by
  intro R
  have hs : IsBoxPreference R := isBoxPreference_sqrt _
  let o : EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) := unitBundle ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  let e : EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) :=
    unitBundle ⟨2 / 3, by norm_num⟩ ⟨2 / 3, by norm_num⟩
  let e' : EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) :=
    unitBundle ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩
  have ho : boxCore R R o = {o} := unit_diagonal_core _
  have he : boxCore R R e = {e} := unit_diagonal_core _
  have he' : boxCore R R e' = {e'} := unit_diagonal_core _
  have hbot : boxBottom (fun _ : Fin 2 => (1 : ℝ)) = {o} := by
    refine Set.ext fun z => ⟨fun h => Subtype.ext ((show (z : Fin 2 → ℝ) = 0 from h).trans ?_),
      fun h => ?_⟩
    · ext i
      fin_cases i <;> rfl
    · rw [Set.mem_singleton_iff.1 h]
      ext i
      fin_cases i <;> rfl
  obtain ⟨S, hS, hoS, heS, heS'⟩ := unit_detour
  have hnot : e' ∉ pathHull Set.univ ({e} ∪ {o}) := fun h =>
    heS' (h S ⟨Set.subset_univ S, Set.union_subset (Set.singleton_subset_iff.2 heS)
      (Set.singleton_subset_iff.2 hoS), hS⟩)
  refine ⟨hs, fun h => ?_, claim_9_4_printed_inclusions_false (fun _ => one_pos) hs hs
    (Set.subset_univ _), fun h => ?_⟩
  · have hle : (e' : Fin 2 → ℝ) ≤ e := by
      simp only [e, e', unitBundle, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hne : e ≠ e' := fun h' => by
      have := congrFun (congrArg Subtype.val h') 0
      simp only [e, e', unitBundle, Matrix.cons_val_zero] at this
      norm_num at this
    have := (h e e' hle hne).1.1
    rw [he, he', hbot] at this
    exact hnot (this (subset_pathHull _ _ (Or.inl rfl)))
  · have hne : e ≠ o := fun h' => by
      have := congrFun (congrArg Subtype.val h') 0
      simp only [e, o, unitBundle, Matrix.cons_val_zero] at this
      norm_num at this
    have hm : (e' : Fin 2 → ℝ) = (1 / 2 : ℝ) • (e : Fin 2 → ℝ) +
        (1 - 1 / 2 : ℝ) • (o : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp [e, e', o, unitBundle] <;> norm_num
    have h1 := h e o e' (1 / 2) hne (by norm_num) (by norm_num) hm
    rw [he, ho, he'] at h1
    obtain ⟨h2, U, -, hU, hsub⟩ := h1 rfl
    exact hnot (hsub ⟨hU, h2⟩)

/-- **The sentence before the definition of persistence**, p. 140, says that if `e` is selected for
the endowment `e'`, then `e` is the only bundle selected for `e'`. This is false: for `w = (1, 1)`,
the utility `√x₁ + √x₂` of both agents and `e' = (1, 0)` the core contains `(1/4, 1/4)` and
`(3/4, 3/4)`. The definition itself says that `e` is the only bundle selected for `e`
(`claim_9_4_persistence`). -/
theorem claim_9_4_persistence_prose_false :
    let R := sqrtPref fun _ : Fin 2 => (1 : ℝ)
    IsBoxPreference R ∧ ¬ ∀ e e', e ∈ boxCore R R e' → boxCore R R e' = {e} := by
  intro R
  refine ⟨isBoxPreference_sqrt _, fun h => ?_⟩
  have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h34 : (1 / 2 : ℝ) ≤ √(3 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  let e' : EdgeworthBox (fun _ : Fin 2 => (1 : ℝ)) := unitBundle ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have h1 : unitBundle ⟨1 / 4, by norm_num⟩ ⟨1 / 4, by norm_num⟩ ∈ boxCore R R e' := by
    refine ⟨⟨?_, ?_⟩, unit_diagonal_pareto _⟩ <;>
      simp only [R, sqrtPref, e', unitBundle, coe_boxOther, Fin.sum_univ_two, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero, Real.sqrt_zero,
        Real.sqrt_one]
    · linarith
    · rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
      linarith
  have h2 : unitBundle ⟨3 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩ ∈ boxCore R R e' := by
    refine ⟨⟨?_, ?_⟩, unit_diagonal_pareto _⟩ <;>
      simp only [R, sqrtPref, e', unitBundle, coe_boxOther, Fin.sum_univ_two, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero, Real.sqrt_zero,
        Real.sqrt_one]
    · linarith
    · rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
      linarith
  rw [h _ _ h1] at h2
  have := congrFun (congrArg Subtype.val (Set.mem_singleton_iff.1 h2)) 0
  simp only [unitBundle, Matrix.cons_val_zero] at this
  norm_num at this

end CE.GeneralEquilibrium
