/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.ExpectedSufficiency
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From the simplex to Euclidean space

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (p. 110). With `n + 1` prizes the
simplex lies in an `n`-dimensional hyperplane, and a linear system of choice probabilities extends
in exactly one way to a linear system on all finite subsets of the hyperplane (the book omits the
details). The hyperplane is represented by the vectors with coordinate sum zero.

On a vector space linearity is equivalent to invariance under translations *and* under positive
scalar multiples. The book states only the translations, which is not enough, and later uses
`P_{λA}(0) = P_A(0)`.

The last result shows that extremeness is needed for the claim that `P_A(x)` depends only on
`N(A, x)`; the book mentions only monotonicity and linearity.
-/

namespace CE.StochasticChoice

/-! ### Linearity on a vector space -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Linearity for choice from finite subsets of a vector space (p. 110). -/
def LinearVec [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ A : Finset V, ∀ x ∈ A, ∀ y : V,
    Q.P (A.image fun a => t • a + (1 - t) • y) (t • x + (1 - t) • y) = Q.P A x

/-- Invariance under translations: `P_A(x) = P_{A + y}(x + y)` (p. 110). -/
def TranslationInvariant [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ A : Finset V, ∀ x ∈ A, ∀ y : V, Q.P (A.image fun a => a + y) (x + y) = Q.P A x

/-- Invariance under positive scalar multiples: `P_A(x) = P_{tA}(tx)`. -/
def ScaleInvariant [DecidableEq V] (Q : ChoiceProbabilities V) : Prop :=
  ∀ A : Finset V, ∀ x ∈ A, ∀ t : ℝ, 0 < t → Q.P (A.image fun a => t • a) (t • x) = Q.P A x

/-- **Linearity in Euclidean space** (p. 110), corrected: it is equivalent to invariance under
translations and under positive scalar multiples. -/
theorem claim_7_3_linear_iff [DecidableEq V] (Q : ChoiceProbabilities V) :
    LinearVec Q ↔ TranslationInvariant Q ∧ ScaleInvariant Q := by
  constructor
  · intro h
    have hT : TranslationInvariant Q := by
      intro A x hx y
      have h1 := h (1 / 2) (by norm_num) (by norm_num) (A.image fun a => a + y) (x + y)
        (Finset.mem_image_of_mem _ hx) (-y)
      have h2 := h (1 / 2) (by norm_num) (by norm_num) A x hx 0
      have e : ∀ a : V, (1 / 2 : ℝ) • (a + y) + (1 - 1 / 2 : ℝ) • (-y) =
          (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • (0 : V) := by
        intro a
        module
      rw [Finset.image_image] at h1
      simp only [Function.comp_def, e] at h1
      rw [← h1, h2]
    have hS1 : ∀ A : Finset V, ∀ x ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
        Q.P (A.image fun a => t • a) (t • x) = Q.P A x := by
      intro A x hx t h0 h1
      have := h t h0 h1 A x hx 0
      simpa only [smul_zero, add_zero] using this
    refine ⟨hT, fun A x hx t h0 => ?_⟩
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · exact hS1 A x hx t h0 h1
    · subst h1
      simp
    · have h2 := hS1 (A.image fun a => t • a) (t • x) (Finset.mem_image_of_mem _ hx) t⁻¹
        (inv_pos.2 h0) (inv_lt_one_of_one_lt₀ h1)
      rw [Finset.image_image] at h2
      simp only [Function.comp_def, smul_smul, inv_mul_cancel₀ h0.ne', one_smul,
        Finset.image_id'] at h2
      exact h2.symm
  · rintro ⟨hT, hS⟩ t h0 _ A x hx y
    have h1 := hT (A.image fun a => t • a) (t • x) (Finset.mem_image_of_mem _ hx) ((1 - t) • y)
    rw [Finset.image_image] at h1
    simp only [Function.comp_def] at h1
    rw [h1, hS A x hx t h0]

/-- The logit rule on the real line. -/
noncomputable def logitLine : ChoiceProbabilities ℝ where
  P A x := open Classical in if x ∈ A then Real.exp x / ∑ a ∈ A, Real.exp a else 0
  nonneg A x := by
    split_ifs
    · exact div_nonneg (Real.exp_pos x).le (Finset.sum_nonneg fun a _ => (Real.exp_pos a).le)
    · exact le_rfl
  eq_zero A x hx := by simp [hx]
  sum_eq_one A hA := by
    have h : 0 < ∑ a ∈ A, Real.exp a := Finset.sum_pos (fun a _ => Real.exp_pos a) hA
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.sum_div, div_self h.ne']

/-- **Invariance under translations is weaker than linearity** (p. 110): the logit rule on the real
line is monotone and invariant under translations but not linear. -/
theorem claim_7_3_linear_recast_printed_false : ∃ Q : ChoiceProbabilities ℝ,
    Q.Regular ∧ TranslationInvariant Q ∧ ¬ LinearVec Q := by
  classical
  refine ⟨logitLine, fun A B hAB x hx => ?_, fun A x hx y => ?_, fun h => ?_⟩
  · have hB := hAB hx
    simp only [logitLine, hx, hB, ↓reduceIte]
    refine div_le_div_of_nonneg_left (Real.exp_pos x).le
      (Finset.sum_pos (fun a _ => Real.exp_pos a) ⟨x, hx⟩) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun a _ _ => (Real.exp_pos a).le
  · have hy : x + y ∈ A.image fun a => a + y := Finset.mem_image_of_mem _ hx
    simp only [logitLine, hx, hy, ↓reduceIte]
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    simp only [Real.exp_add]
    rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos y).ne']
  · have h1 := h (1 / 2) (by norm_num) (by norm_num) {0, 1} 0 (by simp) 0
    have e : (({0, 1} : Finset ℝ).image fun a => (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • (0 : ℝ)) =
        {0, 1 / 2} := by
      rw [Finset.image_insert, Finset.image_singleton]
      norm_num
    rw [e] at h1
    have e0 : (1 / 2 : ℝ) • (0 : ℝ) + (1 - 1 / 2 : ℝ) • (0 : ℝ) = 0 := by simp
    rw [e0] at h1
    have m1 : (0 : ℝ) ∈ ({0, 1 / 2} : Finset ℝ) := by simp
    have m2 : (0 : ℝ) ∈ ({0, 1} : Finset ℝ) := by simp
    simp only [logitLine, m1, m2, ↓reduceIte] at h1
    rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num), Real.exp_zero] at h1
    have p1 : (0 : ℝ) < 1 + Real.exp (1 / 2) := by positivity
    have p2 : (0 : ℝ) < 1 + Real.exp 1 := by positivity
    rw [div_eq_div_iff p1.ne' p2.ne'] at h1
    have : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
    linarith

/-! ### The hyperplane of the simplex -/

variable {Y : Type*} [Fintype Y]

/-- The vectors with coordinate sum zero: the directions of the hyperplane of the simplex. -/
def zeroSum (Y : Type*) [Fintype Y] : Submodule ℝ (Y → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' := by
    intro u v hu hv
    change ∑ i, (u i + v i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, u i = 0 from hu, show ∑ i, v i = 0 from hv, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    change ∑ i, c * v i = 0
    rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero]

/-- With `n + 1` prizes the simplex lies in an `n`-dimensional hyperplane (p. 110). -/
theorem claim_7_3_hyperplane_dimension (Y : Type*) [Fintype Y] [Nonempty Y] :
    Module.finrank ℝ (zeroSum Y) + 1 = Fintype.card Y := by
  classical
  let L : (Y → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  have hker : LinearMap.ker L = zeroSum Y := by
    ext v
    rfl
  have hsurj : Function.Surjective L := by
    intro c
    obtain ⟨i⟩ := ‹Nonempty Y›
    refine ⟨Pi.single i c, ?_⟩
    change ∑ j, (Pi.single i c : Y → ℝ) j = c
    simp
  have h1 := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker,
    Module.finrank_pi] at h1
  omega

/-- The displacement of a lottery `x` from the lottery `z`. -/
def displacement (z x : Lottery Y) : zeroSum Y :=
  ⟨x.1 - z.1, by
    change ∑ i, (x.1 i - z.1 i) = 0
    rw [Finset.sum_sub_distrib, x.2.2, z.2.2, sub_self]⟩

open Classical in
/-- The lottery `z + d` (and `z` itself if this is not a lottery). -/
noncomputable def shiftBy (z : Lottery Y) (d : zeroSum Y) : Lottery Y :=
  if h : ∀ i, 0 ≤ z.1 i + d.1 i then
    ⟨fun i => z.1 i + d.1 i, h, by
      rw [Finset.sum_add_distrib, z.2.2, show ∑ i, d.1 i = 0 from d.2, add_zero]⟩
  else z

theorem shiftBy_apply {z : Lottery Y} {d : zeroSum Y} (h : ∀ i, 0 ≤ z.1 i + d.1 i) (i : Y) :
    (shiftBy z d).1 i = z.1 i + d.1 i := by
  simp only [shiftBy, h, implies_true, ↓reduceDIte]

theorem displacement_shiftBy {z : Lottery Y} {d : zeroSum Y} (h : ∀ i, 0 ≤ z.1 i + d.1 i) :
    displacement z (shiftBy z d) = d := by
  apply Subtype.ext
  funext i
  change (shiftBy z d).1 i - z.1 i = d.1 i
  rw [shiftBy_apply h]
  ring

theorem displacement_injective (z : Lottery Y) : Function.Injective (displacement z) := by
  intro x y h
  apply Subtype.ext
  funext i
  have h1 : x.1 i - z.1 i = y.1 i - z.1 i := congrFun (congrArg Subtype.val h) i
  linarith

/-- The scale `s` is small enough for the finite set `D`: `z + s d` is a lottery for `d ∈ D`. -/
def FitsAt (z : Lottery Y) (s : ℝ) (D : Finset (zeroSum Y)) : Prop :=
  0 < s ∧ ∀ d ∈ D, ∀ i, 0 ≤ z.1 i + (s • d).1 i

theorem exists_fitsAt {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) (D : Finset (zeroSum Y)) :
    ∃ s, FitsAt z s D := by
  have h : ∀ d ∈ D, ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, 0 ≤ z.1 i + (s • d).1 i := by
    intro d _
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun s : ℝ => z.1 i + s * d.1 i := by fun_prop
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, add_zero] at h2
    exact (h2.eventually_const_lt (hz i)).mono fun s h => h.le
  have hpos : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, h1, h2⟩ := (hpos.and ((Filter.eventually_all_finset D).2 h)).exists
  exact ⟨s, h1, h2⟩

theorem FitsAt.mono {z : Lottery Y} {s r : ℝ} {D : Finset (zeroSum Y)} (h : FitsAt z s D)
    (hr : 0 < r) (hrs : r ≤ s) : FitsAt z r D := by
  refine ⟨hr, fun d hd i => ?_⟩
  have h1 : 0 ≤ z.1 i + s * d.1 i := h.2 d hd i
  change 0 ≤ z.1 i + r * d.1 i
  have h2 := z.2.1 i
  rcases le_or_gt 0 (d.1 i) with h3 | h3
  · exact add_nonneg h2 (mul_nonneg hr.le h3)
  · have := mul_le_mul_of_nonpos_right hrs h3.le
    linarith

open Classical in
/-- The choice probabilities of the copy `z + s D` of `D` in the simplex. -/
noncomputable def copyProb (C : ChoiceProbabilities (Lottery Y)) (z : Lottery Y) (s : ℝ)
    (D : Finset (zeroSum Y)) (d : zeroSum Y) : ℝ :=
  C.P (D.image fun d => shiftBy z (s • d)) (shiftBy z (s • d))

/-- Mixing the copies `z + s D` with a lottery `z + s y`. -/
theorem copyProb_mix {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C) {z : Lottery Y}
    {s t : ℝ} (h0 : 0 < t) (h1 : t < 1) {D : Finset (zeroSum Y)} {y : zeroSum Y}
    (hD : FitsAt z s D) (hy : ∀ i, 0 ≤ z.1 i + (s • y).1 i) {E : Finset (zeroSum Y)}
    {r : ℝ} (g : zeroSum Y → zeroSum Y) (hg : ∀ d ∈ D, r • g d = (t * s) • d + ((1 - t) * s) • y)
    (hE : ∀ e, e ∈ E ↔ ∃ d ∈ D, g d = e) {d : zeroSum Y} (hd : d ∈ D) :
    copyProb C z r E (g d) = copyProb C z s D d := by
  classical
  let T : unitInterval := ⟨t, h0.le, h1.le⟩
  have key : ∀ d ∈ D, mix T (shiftBy z (s • d)) (shiftBy z (s • y)) = shiftBy z (r • g d) := by
    intro d hd
    have e : ∀ i, (r • g d).1 i = t * (s * d.1 i) + (1 - t) * (s * y.1 i) := by
      intro i
      rw [hg d hd]
      change t * s * d.1 i + (1 - t) * s * y.1 i = _
      ring
    have e1 : ∀ i, 0 ≤ z.1 i + s * d.1 i := hD.2 d hd
    have e2 : ∀ i, 0 ≤ z.1 i + s * y.1 i := hy
    have h3 : ∀ i, 0 ≤ z.1 i + (r • g d).1 i := by
      intro i
      rw [e]
      have := add_nonneg (mul_nonneg h0.le (e1 i)) (mul_nonneg (sub_pos.2 h1).le (e2 i))
      linarith
    apply Subtype.ext
    funext i
    rw [mix_apply, shiftBy_apply (hD.2 d hd), shiftBy_apply hy, shiftBy_apply h3, e]
    change t * (z.1 i + s * d.1 i) + (1 - t) * (z.1 i + s * y.1 i) = _
    ring
  have h2 := hC T h0 h1 (D.image fun d => shiftBy z (s • d)) _ (Finset.mem_image_of_mem _ hd)
    (shiftBy z (s • y))
  have h3 : mixSet T (D.image fun d => shiftBy z (s • d)) {shiftBy z (s • y)} =
      E.image fun e => shiftBy z (r • e) := by
    ext w
    rw [mem_mixSet]
    simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left, exists_exists_and_eq_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨g d, (hE _).2 ⟨d, hd, rfl⟩, (key d hd).symm⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hE e).1 he
      exact ⟨d, hd, key d hd⟩
  rw [h3, key d hd] at h2
  exact h2

/-- The probabilities of the copies of `D` do not depend on the scale. -/
theorem copyProb_eq {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C) {z : Lottery Y}
    {s r : ℝ} {D : Finset (zeroSum Y)} (hs : FitsAt z s D) (hr : FitsAt z r D) {d : zeroSum Y}
    (hd : d ∈ D) : copyProb C z s D d = copyProb C z r D d := by
  have key : ∀ s r : ℝ, FitsAt z s D → 0 < r → r < s →
      copyProb C z r D d = copyProb C z s D d := by
    intro s r hs hr hrs
    have h0 : ∀ i, 0 ≤ z.1 i + (s • (0 : zeroSum Y)).1 i := fun i => by
      rw [smul_zero]
      change 0 ≤ z.1 i + 0
      rw [add_zero]
      exact z.2.1 i
    refine copyProb_mix hC (t := r / s) (div_pos hr hs.1) ((div_lt_one hs.1).2 hrs) (y := 0) hs
      h0 id (fun d _ => ?_) (fun e => by simp) hd
    rw [smul_zero, add_zero, div_mul_cancel₀ _ hs.1.ne', id]
  rcases lt_trichotomy s r with h | h | h
  · exact key r s hr hs.1 h
  · rw [h]
  · exact (key s r hs hr.1 h).symm

open Classical in
/-- **Extension of `P` from the simplex to the hyperplane** (p. 110). Let `z` be a lottery that
gives every prize positive probability, for example the barycentre. A linear system of choice
probabilities on the simplex has exactly one extension to a linear system on the finite subsets of
the `n`-dimensional space of vectors with coordinate sum zero, where a lottery `x` is identified
with `x - z`. -/
theorem claim_7_3_extension {C : ChoiceProbabilities (Lottery Y)} (hC : LinearRule C)
    {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) :
    ∃! Q : ChoiceProbabilities (zeroSum Y), LinearVec Q ∧
      ∀ A : Finset (Lottery Y), ∀ x ∈ A,
        Q.P (A.image (displacement z)) (displacement z x) = C.P A x := by
  choose s hs using exists_fitsAt hz
  have hinj : ∀ (D : Finset (zeroSum Y)) (r : ℝ), FitsAt z r D →
      Set.InjOn (fun d => shiftBy z (r • d)) D := by
    intro D r hr d hd e he h
    have h1 := congrArg (displacement z) h
    rw [displacement_shiftBy (hr.2 d hd), displacement_shiftBy (hr.2 e he)] at h1
    exact smul_right_injective _ hr.1.ne' h1
  let Q : ChoiceProbabilities (zeroSum Y) :=
    { P := fun D d => if d ∈ D then copyProb C z (s D) D d else 0
      nonneg := fun D d => by
        split_ifs
        · exact C.nonneg _ _
        · exact le_rfl
      eq_zero := fun D d hd => by simp [hd]
      sum_eq_one := fun D hD => by
        have e : ∀ d ∈ D, (if d ∈ D then copyProb C z (s D) D d else 0) =
            C.P (D.image fun d => shiftBy z (s D • d)) (shiftBy z (s D • d)) :=
          fun d hd => ite_eq_left hd
        rw [Finset.sum_congr rfl e,
          ← Finset.sum_image (f := C.P (D.image fun d => shiftBy z (s D • d))) (hinj D _ (hs D))]
        exact C.sum_eq_one _ (hD.image _) }
  have hQ : ∀ (D : Finset (zeroSum Y)) (r : ℝ), FitsAt z r D → ∀ d ∈ D,
      Q.P D d = copyProb C z r D d := by
    intro D r hr d hd
    change (if d ∈ D then copyProb C z (s D) D d else 0) = _
    rw [ite_eq_left hd]
    exact copyProb_eq hC (hs D) hr hd
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro t h0 h1 A x hx y
    have hA' := hs (insert y A)
    set r := s (insert y A) with hr
    have hA : FitsAt z r A := ⟨hA'.1, fun d hd => hA'.2 d (Finset.mem_insert_of_mem hd)⟩
    have hy := hA'.2 y (Finset.mem_insert_self _ _)
    have hfit : FitsAt z r (A.image fun a => t • a + (1 - t) • y) := by
      refine ⟨hA'.1, fun e he i => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      have e1 : 0 ≤ z.1 i + r * a.1 i := hA.2 a ha i
      have e2 : 0 ≤ z.1 i + r * y.1 i := hy i
      change 0 ≤ z.1 i + r * (t * a.1 i + (1 - t) * y.1 i)
      have := add_nonneg (mul_nonneg h0.le e1) (mul_nonneg (sub_pos.2 h1).le e2)
      linarith
    rw [hQ _ r hfit _ (Finset.mem_image_of_mem _ hx), hQ A r hA x hx]
    refine copyProb_mix hC h0 h1 hA hy (fun a => t • a + (1 - t) • y) (fun d _ => ?_)
      (fun e => by simp) hx
    module
  · intro A x hx
    have hfit : FitsAt z 1 (A.image (displacement z)) := by
      refine ⟨one_pos, fun e he i => ?_⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
      rw [one_smul]
      change 0 ≤ z.1 i + (a.1 i - z.1 i)
      linarith [a.2.1 i]
    have e : ∀ a : Lottery Y, shiftBy z ((1 : ℝ) • displacement z a) = a := by
      intro a
      apply displacement_injective z
      rw [displacement_shiftBy, one_smul]
      intro i
      rw [one_smul]
      change 0 ≤ z.1 i + (a.1 i - z.1 i)
      linarith [a.2.1 i]
    rw [hQ _ 1 hfit _ (Finset.mem_image_of_mem _ hx), copyProb, Finset.image_image, e]
    simp only [Function.comp_def, e, Finset.image_id']
  · rintro Q' ⟨hL, hE⟩
    have hP : Q'.P = Q.P := by
      funext D d
      by_cases hd : d ∈ D
      · have hr := hs D
        rw [hQ D _ hr d hd, copyProb, ← hE _ _ (Finset.mem_image_of_mem _ hd), Finset.image_image,
          displacement_shiftBy (hr.2 d hd)]
        have e : D.image (displacement z ∘ fun d => shiftBy z (s D • d)) =
            D.image fun d => s D • d :=
          Finset.image_congr fun d hd => displacement_shiftBy (hr.2 d hd)
        rw [e]
        exact (((claim_7_3_linear_iff Q').1 hL).2 D d hd _ hr.1).symm
      · rw [Q'.eq_zero D d hd, Q.eq_zero D d hd]
    cases Q'
    cases hQe : Q
    rw [hQe] at hP
    simp only at hP
    subst hP
    rfl

/-! ### Extremeness is needed for `μ` to be well defined -/

/-- The uniform rule: every element of the choice set has the same probability. -/
noncomputable def uniformRule (X : Type*) : ChoiceProbabilities X where
  P A x := open Classical in if x ∈ A then 1 / (A.card : ℝ) else 0
  nonneg A x := by split_ifs <;> positivity
  eq_zero A x hx := by simp [hx]
  sum_eq_one A hA := by
    have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel h]

/-- **Monotonicity and linearity alone do not make `μ` well defined** (pp. 110-111). The book
derives `P_A(x) = P_B(y)` from `N(A, x) = N(B, y)`, citing only monotonicity and linearity. The
uniform rule on lotteries over two prizes has both properties, but the probability changes when the
midpoint of the choice set is added, which leaves the cone unchanged. With extremeness the claim is
true: `claim_7_3_wellDefined`. -/
theorem claim_7_3_wellDefined_needs_extreme : ∃ C : ChoiceProbabilities (Lottery (Fin 2)),
    C.Regular ∧ LinearRule C ∧ ∃ A B : Finset (Lottery (Fin 2)), ∃ x ∈ A, ∃ y ∈ B,
      optSet A x = optSet B y ∧ C.P A x ≠ C.P B y := by
  classical
  refine ⟨uniformRule _, fun A B hAB x hx => ?_, fun t h0 h1 A x hx y => ?_, ?_⟩
  · have hB := hAB hx
    simp only [uniformRule, hx, hB, ↓reduceIte]
    have : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
    exact one_div_le_one_div_of_le this (by exact_mod_cast Finset.card_le_card hAB)
  · have hm := mix_mem_mixSet t hx (Finset.mem_singleton_self y)
    have hcard : (mixSet t A {y}).card = A.card := by
      have e : mixSet t A {y} = A.image fun a => mix t a y := by
        ext w
        rw [mem_mixSet]
        simp
      rw [e]
      exact Finset.card_image_of_injective _ fun a b h => mix_right_cancel h0 h
    simp only [uniformRule, hx, hm, ↓reduceIte, hcard]
  · let a : Lottery (Fin 2) := ⟨![1, 0], by
      intro i
      fin_cases i <;> simp, by simp⟩
    let b : Lottery (Fin 2) := ⟨![0, 1], by
      intro i
      fin_cases i <;> simp, by simp⟩
    have hab : a ≠ b := fun h => by
      have : a.1 0 = b.1 0 := by rw [h]
      change (1 : ℝ) = 0 at this
      norm_num at this
    let c : Lottery (Fin 2) := mix half a b
    have hac : a ≠ c := fun h => by
      have h1 : mix half a a = mix half a b := by
        rw [← show c = mix half a b from rfl, ← h]
        apply Subtype.ext
        funext i
        rw [mix_apply]
        ring
      exact hab (mix_left_cancel half_lt_one' h1)
    have hbc : b ≠ c := fun h => by
      have h1 : mix half b b = mix half a b := by
        rw [← show c = mix half a b from rfl, ← h]
        apply Subtype.ext
        funext i
        rw [mix_apply]
        ring
      exact hab (mix_right_cancel half_pos' h1).symm
    refine ⟨{a, b}, {a, b, c}, a, by simp, a, by simp, ?_, ?_⟩
    · ext u
      simp only [optSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, le_refl, true_and]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      rw [mix_dot]
      have := mul_le_mul_of_nonneg_left h (sub_pos.2 half_lt_one').le
      linarith
    · have h1 : ({a, b} : Finset (Lottery (Fin 2))).card = 2 := Finset.card_pair hab
      have h2 : ({a, b, c} : Finset (Lottery (Fin 2))).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
      have m1 : a ∈ ({a, b} : Finset (Lottery (Fin 2))) := by simp
      have m2 : a ∈ ({a, b, c} : Finset (Lottery (Fin 2))) := by simp
      simp only [uniformRule, m1, m2, ↓reduceIte, h1, h2]
      norm_num

end CE.StochasticChoice
