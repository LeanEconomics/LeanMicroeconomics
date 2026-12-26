/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import CERationalDemand.StrongConcave
import Mathlib.Analysis.Convex.Combination

/-!
# A concave budget function for a general budget set

An auxiliary result for Theorem 3.14 of Chambers and Echenique, *Revealed Preference Theory*,
p. 51 (Matzkin), which the book states without proof.

Let `X` be a product of intervals, `B ⊆ X` a bounded budget whose complement `C` in `X` is convex,
relatively open and upward closed, and let `x ∈ B` be such that every larger bundle is in `C`. For
finitely many points of `C` there is a function that is a minimum of finitely many affine functions
with strictly positive slopes, vanishes at `x`, is nonpositive on `B` and is positive at the given
points (`strong_budget_function`). It takes the place of `p · (y - x)` in the proof of Theorem 3.12.

The affine functions are found by the theorem of the alternative and compactness: of the set of
directions near `x`, and of `B` away from `x`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Finitely many vectors either have a common strictly positive functional that is strictly
positive on all of them, or some nontrivial nonnegative combination of them is nonpositive. -/
theorem strong_positive_alternative {J : Type*} [Fintype J] (w : J → ι → ℝ) :
    (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ w j) ∨
      ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ 0 < ∑ j, a j ∧ ∀ i, ∑ j, a j * w j i ≤ 0 := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h := (motzkin_strict_weak (Sum.elim (fun i : ι => Pi.single i (1 : ℝ)) w)
    (fun (l : Empty) => l.elim)).2 (by
      rintro ⟨η, μ, hη, -, ⟨i₀, hi₀⟩, h0⟩
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] at h0
      have hs : ∀ k, ∑ i, η (Sum.inl i) * (Pi.single i (1 : ℝ) : ι → ℝ) k = η (Sum.inl k) := by
        intro k
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm])
          (fun hk => absurd (Finset.mem_univ k) hk)]
        simp
      simp only [hs] at h0
      refine h2 ⟨fun j => η (Sum.inr j), fun j => hη _, ?_, fun i => ?_⟩
      · refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hη _) fun hz => ?_
        have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hη (Sum.inr j)).1 hz.symm
        rcases i₀ with i | j
        · have := h0 i
          rw [Finset.sum_eq_zero fun j hj => by rw [hz' j hj, zero_mul], add_zero] at this
          exact hi₀.ne' this
        · exact hi₀.ne' (hz' j (Finset.mem_univ j))
      · linarith [h0 i, hη (Sum.inl i)])
  obtain ⟨p, hp, -⟩ := h
  refine h1 ⟨p, fun i => ?_, fun j => ?_⟩
  · simpa using hp (Sum.inl i)
  · rw [dotProduct_comm]
    exact hp (Sum.inr j)

omit [Fintype ι] in
/-- The segment from `x` to a point of `C` lies in `C` except for `x`. -/
theorem strong_segment {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {w : ι → ℝ} (hw : w ∈ C) {s : ℝ}
    (h0 : 0 < s) (h1 : s ≤ 1) : (1 - s) • x + s • w ∈ C := by
  classical
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hw
  obtain ⟨i, hi⟩ : ∃ i, x i < w i := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    exact hxC (hup w hw x hx hn)
  have hr : 0 < (1 - s) / s := div_pos (sub_pos.2 h1) h0
  have hc : Continuous fun d : ℝ => w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) := by fun_prop
  have hB : ∀ᶠ d in 𝓝 (0 : ℝ),
      w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) ∉ Set.univ.pi I \ C := by
    refine (hc.tendsto 0).eventually (hcl.isOpen_compl.mem_nhds ?_)
    simpa using fun _ => hw
  have hc2 : Continuous fun d : ℝ => w i - ((1 - s) / s) * d := by fun_prop
  have h2 : ∀ᶠ d in 𝓝 (0 : ℝ), x i < w i - ((1 - s) / s) * d :=
    (hc2.tendsto 0).eventually (lt_mem_nhds (by simpa using hi))
  obtain ⟨d, ⟨⟨hd1, hd2⟩, hd3⟩, hd0⟩ := (((hB.and h2).and (Iio_mem_nhds (sub_pos.2 hi))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
  have hd0 : 0 < d := hd0
  have hd3 : d < w i - x i := hd3
  have hxi := hx i trivial
  have hwi := hCX hw i trivial
  have hx' : x + d • Pi.single i (1 : ℝ) ∈ C := by
    refine hex _ (fun j _ => ?_) ?_
    · by_cases hj : j = i
      · subst hj
        simpa using (hI j).out hxi hwi ⟨by linarith, by linarith⟩
      · simpa [hj] using hx j trivial
    · refine lt_add_of_pos_right x (Pi.lt_def.2 ⟨fun j => ?_, i, by simpa using hd0⟩)
      by_cases hj : j = i
      · subst hj
        simpa using hd0.le
      · simp [hj]
  have hw' : w - (((1 - s) / s) * d) • Pi.single i (1 : ℝ) ∈ C := by
    by_contra hn
    refine hd1 ⟨fun j _ => ?_, hn⟩
    by_cases hj : j = i
    · subst hj
      have := mul_pos hr hd0
      simpa using (hI j).out hxi hwi ⟨hd2.le, by linarith⟩
    · simpa [hj] using hCX hw j trivial
  have h3 := hconv hx' hw' (sub_pos.2 h1).le h0.le (by ring)
  convert h3 using 1
  have h4 : s * ((1 - s) / s * d) = (1 - s) * d := by
    field_simp
  rw [smul_add, smul_sub, smul_smul, smul_smul, h4]
  abel

omit [Fintype ι] in
/-- A bundle that dominates a mixture of `x` and points of `C` is in `C`, unless it is `x`. -/
theorem strong_dominating {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Fintype J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) {a₀ : ℝ} {a : J → ℝ} (ha₀ : 0 ≤ a₀) (ha : ∀ j, 0 ≤ a j)
    (hs : 0 < a₀ + ∑ j, a j) {y : ι → ℝ} (hy : y ∈ Set.univ.pi I) (hne : y ≠ x ∨ a₀ = 0)
    (hle : ∀ i, a₀ * x i + ∑ j, a j * z j i ≤ (a₀ + ∑ j, a j) * y i) : y ∈ C := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ha j).eq_or_lt with hA | hA
  · rw [← hA, add_zero] at hs hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).1 hA.symm
    refine hex y hy (lt_of_le_of_ne (fun i => ?_) (hne.resolve_right hs.ne').symm)
    have := hle i
    rw [Finset.sum_eq_zero fun j hj => by rw [h0 j hj, zero_mul], add_zero] at this
    exact le_of_mul_le_mul_left this hs
  · set A := ∑ j, a j with hAd
    have hzb : ∑ j, (a j / A) • z j ∈ C := by
      refine hconv.sum_mem (fun j _ => div_nonneg (ha j) hA.le) ?_ fun j _ => hz j
      rw [← Finset.sum_div, div_self hA.ne']
    have hv := strong_segment hI hCX hconv hcl hup hx hxC hex hzb (s := A / (a₀ + A))
      (div_pos hA hs) ((div_le_one hs).2 (by linarith))
    refine hup _ hv y hy fun i => ?_
    have h1 : (∑ j, (a j / A) • z j) i = (∑ j, a j * z j i) / A := by
      rw [Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
    have h2 : (1 - A / (a₀ + A)) * x i + A / (a₀ + A) * ((∑ j, a j * z j i) / A) =
        (a₀ * x i + ∑ j, a j * z j i) / (a₀ + A) := by
      field_simp
      ring
    rw [h2, div_le_iff₀ hs]
    linarith [hle i]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem strong_pos_lower {A : Type*} {F : Set A} (hF : F.Finite) {f : A → ℝ}
    (hf : ∀ a ∈ F, 0 < f a) : ∃ m > (0 : ℝ), ∀ a ∈ F, m ≤ f a := by
  have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ a ∈ F, m < f a := (eventually_all_finite hF).2 fun a ha =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hf a ha))
  obtain ⟨m, hm, hm0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨m, hm0, fun a ha => (hm a ha).le⟩

/-- In a product of intervals the directions that can be followed from `x` at all can be followed
for a common distance. -/
theorem strong_step {ι : Type*} [Finite ι] {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    {x : ι → ℝ} (hx : x ∈ Set.univ.pi I) : ∃ r > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ r →
      ∀ d : ι → ℝ, (∀ i, |d i| ≤ 1) → ∀ t : ℝ, 0 < t →
        x + t • d ∈ Set.univ.pi I → x + τ • d ∈ Set.univ.pi I := by
  have h1 : ∀ i, ∃ r > (0 : ℝ), ∀ b ∈ I i, x i < b → x i + r ∈ I i := by
    intro i
    by_cases h : ∃ b ∈ I i, x i < b
    · obtain ⟨b, hb, hlt⟩ := h
      exact ⟨b - x i, sub_pos.2 hlt, fun _ _ _ => by simpa using hb⟩
    · exact ⟨1, one_pos, fun b hb hlt => absurd ⟨b, hb, hlt⟩ h⟩
  have h2 : ∀ i, ∃ r > (0 : ℝ), ∀ b ∈ I i, b < x i → x i - r ∈ I i := by
    intro i
    by_cases h : ∃ b ∈ I i, b < x i
    · obtain ⟨b, hb, hlt⟩ := h
      exact ⟨x i - b, sub_pos.2 hlt, fun _ _ _ => by simpa using hb⟩
    · exact ⟨1, one_pos, fun b hb hlt => absurd ⟨b, hb, hlt⟩ h⟩
  choose r₁ hr₁ h1 using h1
  choose r₂ hr₂ h2 using h2
  obtain ⟨r, hr, hle⟩ := strong_pos_lower (Set.finite_univ (α := ι))
    (f := fun i => min (r₁ i) (r₂ i)) fun i _ => lt_min (hr₁ i) (hr₂ i)
  refine ⟨r, hr, fun τ h0 hτ d hd t ht hxt i _ => ?_⟩
  have hi := hle i trivial
  have hr1 : r ≤ r₁ i := hi.trans (min_le_left _ _)
  have hr2 : r ≤ r₂ i := hi.trans (min_le_right _ _)
  have hb := hxt i trivial
  have hdi := abs_le.1 (hd i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
  rcases lt_trichotomy (d i) 0 with h | h | h
  · refine (hI i).out (h2 i _ hb (by nlinarith)) (hx i trivial) ⟨?_, ?_⟩ <;> nlinarith
  · simpa [h] using hx i trivial
  · refine (hI i).out (hx i trivial) (h1 i _ hb (by nlinarith)) ⟨?_, ?_⟩ <;> nlinarith

/-- Finitely many slopes suffice for all bundles of `B` near `x`. -/
theorem strong_local_slopes {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcl : IsClosed (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ F : Set (ι → ℝ), F.Finite ∧ (∀ p ∈ F, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x)) ∧
      ∃ r > (0 : ℝ), ∀ d ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ t : ℝ, 0 < t → t < r →
        x + t • d ∈ Set.univ.pi I \ C → ∃ p ∈ F, p ⬝ᵥ d < 0 := by
  cases nonempty_fintype J
  obtain ⟨r₀, hr₀, hstep⟩ := strong_step hI hx
  refine (isCompact_sphere (0 : ι → ℝ) 1).induction_on
    (p := fun S => ∃ F : Set (ι → ℝ), F.Finite ∧
      (∀ p ∈ F, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x)) ∧
      ∃ r > (0 : ℝ), ∀ d ∈ S, ∀ t : ℝ, 0 < t → t < r →
        x + t • d ∈ Set.univ.pi I \ C → ∃ p ∈ F, p ⬝ᵥ d < 0) ?_ ?_ ?_ ?_
  · exact ⟨∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p), 1, one_pos,
      fun d hd => absurd hd (Set.notMem_empty d)⟩
  · rintro S T hST ⟨F, h1, h2, r, h3, h4⟩
    exact ⟨F, h1, h2, r, h3, fun d hd => h4 d (hST hd)⟩
  · rintro S T ⟨F, h1, h2, r, h3, h4⟩ ⟨F', h1', h2', r', h3', h4'⟩
    refine ⟨F ∪ F', h1.union h1', fun p hp => hp.elim (h2 p) (h2' p), min r r', lt_min h3 h3',
      fun d hd t ht htr hxt => ?_⟩
    rcases hd with hd | hd
    · obtain ⟨p, hp, h⟩ := h4 d hd t ht (htr.trans_le (min_le_left _ _)) hxt
      exact ⟨p, Or.inl hp, h⟩
    · obtain ⟨p, hp, h⟩ := h4' d hd t ht (htr.trans_le (min_le_right _ _)) hxt
      exact ⟨p, Or.inr hp, h⟩
  · intro d hd
    rcases strong_positive_alternative
      (fun o : Option J => o.elim (-d) fun j => z j - x) with ⟨p, hp, hw⟩ | ⟨a, ha, hs, hle⟩
    · have hpd : p ⬝ᵥ d < 0 := by simpa using hw none
      have hc : Continuous fun e : ι → ℝ => p ⬝ᵥ e :=
        Continuous.dotProduct continuous_const continuous_id
      refine ⟨{e | p ⬝ᵥ e < 0}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt hc continuous_const).mem_nhds hpd), {p}, Set.finite_singleton p, ?_, 1,
        one_pos, fun e he _ _ _ _ => ⟨p, rfl, he⟩⟩
      rintro _ rfl
      exact ⟨hp, fun j => hw (some j)⟩
    · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Pi.neg_apply,
        Pi.sub_apply] at hs hle
      have hsum : ∀ i, ∑ j, a (some j) * (z j i - x i) =
          ∑ j, a (some j) * z j i - (∑ j, a (some j)) * x i := by
        intro i
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [hsum] at hle
      set A := ∑ j, a (some j) with hA
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => ha _
      rcases (ha none).eq_or_lt with h0 | h0
      · refine absurd ?_ hxC
        rw [← h0, zero_add] at hs
        refine strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 0)
          (a := fun j => a (some j)) le_rfl (fun j => ha _) (by simpa using hs) hx (Or.inr rfl)
          fun i => ?_
        have := hle i
        rw [← h0] at this
        rw [← hA]
        linarith
      set g := a none with hg
      set τ := min r₀ (g / (g + A)) with hτ
      have hgA : 0 < g + A := by linarith
      have hτ0 : 0 < τ := lt_min hr₀ (div_pos h0 hgA)
      have hτ1 : τ * A ≤ g := by
        have h1 : τ * (g + A) ≤ g := (le_div_iff₀ hgA).1 (min_le_right _ _)
        nlinarith [mul_pos hτ0 h0]
      have hd1 : ∀ e ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ i, |e i| ≤ 1 := by
        intro e he i
        have h1 := norm_le_pi_norm e i
        rw [mem_sphere_zero_iff_norm.1 he] at h1
        simpa using h1
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hd
      have hnot : x + τ • d ∉ Set.univ.pi I \ C := by
        rintro ⟨hX, hC⟩
        have hsc : ∑ j, τ / g * a (some j) = τ / g * A := by rw [hA, Finset.mul_sum]
        have h1 : 1 - τ / g * A + ∑ j, τ / g * a (some j) = 1 := by rw [hsc]; ring
        have h2 : τ / g * A ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one h0]
          exact hτ1
        refine hC (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 1 - τ / g * A)
          (a := fun j => τ / g * a (some j)) (by linarith)
          (fun j => mul_nonneg (div_pos hτ0 h0).le (ha _)) (by rw [h1]; exact one_pos) hX
          (Or.inl fun h => ?_) fun i => ?_)
        · exact smul_ne_zero hτ0.ne' hd0 (add_eq_left.1 h)
        · rw [h1, one_mul]
          have h3 : ∑ j, τ / g * a (some j) * z j i = τ / g * ∑ j, a (some j) * z j i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          have h4 := mul_le_mul_of_nonneg_left (hle i) (div_pos hτ0 h0).le
          have h5 : τ / g * (g * -d i) = -(τ * d i) := by field_simp
          rw [mul_zero, mul_add, h5] at h4
          rw [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
      have hc : Continuous fun e : ι → ℝ => x + τ • e := by fun_prop
      refine ⟨{e | x + τ • e ∉ Set.univ.pi I \ C} ∩ Metric.sphere 0 1,
        inter_mem (mem_nhdsWithin_of_mem_nhds
          ((hc.tendsto d).eventually (hcl.isOpen_compl.mem_nhds hnot))) self_mem_nhdsWithin,
        ∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p), τ, hτ0,
        fun e he t ht htτ hxt => ?_⟩
      have h1 := hstep τ hτ0.le (min_le_left _ _) e (hd1 e he.2) t ht hxt.1
      have h2 : x + τ • e ∈ C := by
        by_contra hn
        exact he.1 ⟨h1, hn⟩
      have h3 := strong_segment hI hCX hconv hcl hup hx hxC hex h2 (s := t / τ) (div_pos ht hτ0)
        ((div_le_one hτ0).2 htτ.le)
      refine absurd ?_ hxt.2
      convert h3 using 1
      have h4 : t / τ * τ = t := div_mul_cancel₀ _ hτ0.ne'
      rw [smul_add, smul_smul, h4]
      module

/-- The budget function when the budget `B = X \ C` is compact. -/
theorem strong_compact_budget {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C) (hcomp : IsCompact (Set.univ.pi I \ C))
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g x = 0 ∧
      (∀ y ∈ Set.univ.pi I \ C, g y ≤ 0) ∧ ∀ j, 0 < g (z j) := by
  cases nonempty_fintype J
  have hcl := hcomp.isClosed
  obtain ⟨p₀, hp₀, hpz⟩ : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - x) := by
    refine (strong_positive_alternative fun j => z j - x).resolve_right ?_
    rintro ⟨a, ha, hs, hle⟩
    refine hxC (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (a₀ := 0) le_rfl ha
      (by simpa using hs) hx (Or.inr rfl) fun i => ?_)
    have h1 : ∑ j, a j * (z j - x) i = ∑ j, a j * z j i - (∑ j, a j) * x i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring
    have := hle i
    rw [h1] at this
    linarith
  obtain ⟨F, hF, hFp, r, hr, hloc⟩ := strong_local_slopes hI hCX hconv hcl hup hx hxC hex hz
  obtain ⟨Q, hQ, hQv, hQB⟩ : ∃ Q : Set ((ι → ℝ) × ℝ), Q.Finite ∧
      (∀ q ∈ Q, (∀ i, 0 < q.1 i) ∧ q.2 ≤ q.1 ⬝ᵥ x ∧ ∀ j, q.2 < q.1 ⬝ᵥ z j) ∧
      ∀ y ∈ Set.univ.pi I \ C, ∃ q ∈ Q, q.1 ⬝ᵥ y ≤ q.2 := by
    refine hcomp.induction_on (p := fun S => ∃ Q : Set ((ι → ℝ) × ℝ), Q.Finite ∧
      (∀ q ∈ Q, (∀ i, 0 < q.1 i) ∧ q.2 ≤ q.1 ⬝ᵥ x ∧ ∀ j, q.2 < q.1 ⬝ᵥ z j) ∧
      ∀ y ∈ S, ∃ q ∈ Q, q.1 ⬝ᵥ y ≤ q.2) ?_ ?_ ?_ ?_
    · exact ⟨∅, Set.finite_empty, fun p hp => absurd hp (Set.notMem_empty p),
        fun d hd => absurd hd (Set.notMem_empty d)⟩
    · rintro S T hST ⟨Q, h1, h2, h3⟩
      exact ⟨Q, h1, h2, fun y hy => h3 y (hST hy)⟩
    · rintro S T ⟨Q, h1, h2, h3⟩ ⟨Q', h1', h2', h3'⟩
      refine ⟨Q ∪ Q', h1.union h1', fun q hq => hq.elim (h2 q) (h2' q), fun y hy => ?_⟩
      rcases hy with hy | hy
      · obtain ⟨q, hq, h⟩ := h3 y hy
        exact ⟨q, Or.inl hq, h⟩
      · obtain ⟨q, hq, h⟩ := h3' y hy
        exact ⟨q, Or.inr hq, h⟩
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨Metric.ball y r ∩ (Set.univ.pi I \ C),
          inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr)) self_mem_nhdsWithin,
          (fun p => (p, p ⬝ᵥ y)) '' insert p₀ F, (hF.insert p₀).image _, ?_, fun v hv => ?_⟩
        · rintro _ ⟨p, hp, rfl⟩
          have hp' : (∀ i, 0 < p i) ∧ ∀ j, 0 < p ⬝ᵥ (z j - y) := by
            rcases hp with rfl | hp
            · exact ⟨hp₀, hpz⟩
            · exact hFp p hp
          refine ⟨hp'.1, le_rfl, fun j => ?_⟩
          have := hp'.2 j
          rw [dotProduct_sub] at this
          simp only
          linarith
        · by_cases hvy : v = y
          · exact ⟨_, ⟨p₀, Or.inl rfl, rfl⟩, by rw [hvy]⟩
          · have hn : 0 < ‖v - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hvy)
            have hv1 : v = y + ‖v - y‖ • (‖v - y‖⁻¹ • (v - y)) := by
              rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]
            obtain ⟨p, hp, hlt⟩ := hloc (‖v - y‖⁻¹ • (v - y))
              (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ hn.ne'])
              ‖v - y‖ hn (by simpa [dist_eq_norm] using hv.1) (by rw [← hv1]; exact hv.2)
            refine ⟨_, ⟨p, Or.inr hp, rfl⟩, ?_⟩
            rw [dotProduct_smul, smul_eq_mul, dotProduct_sub] at hlt
            have := neg_of_mul_neg_right hlt (inv_nonneg.2 hn.le)
            simp only
            linarith
      · obtain ⟨p, hp, hw⟩ : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
            ∀ o : Option J, 0 < p ⬝ᵥ (o.elim (x - y) fun j => z j - y) := by
          refine (strong_positive_alternative _).resolve_right ?_
          rintro ⟨a, ha, hs, hle⟩
          simp only [Fintype.sum_option, Option.elim_none, Option.elim_some,
            Pi.sub_apply] at hs hle
          refine hy.2 (strong_dominating hI hCX hconv hcl hup hx hxC hex hz (ha none)
            (fun j => ha (some j)) hs hy.1 (Or.inl hyx) fun i => ?_)
          have h1 : ∑ j, a (some j) * (z j i - y i) =
              ∑ j, a (some j) * z j i - (∑ j, a (some j)) * y i := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have := hle i
          rw [h1] at this
          linarith
        obtain ⟨m, hm, hle⟩ := strong_pos_lower (Set.finite_univ (α := Option J))
          (f := fun o => p ⬝ᵥ (o.elim (x - y) fun j => z j - y)) fun o _ => hw o
        have hc : Continuous fun v : ι → ℝ => p ⬝ᵥ v :=
          Continuous.dotProduct continuous_const continuous_id
        refine ⟨{v | p ⬝ᵥ v < p ⬝ᵥ y + m / 2}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt hc continuous_const).mem_nhds (by simpa using hm)),
          {(p, p ⬝ᵥ y + m / 2)}, Set.finite_singleton _, ?_, fun v hv => ⟨_, rfl, le_of_lt hv⟩⟩
        rintro _ rfl
        refine ⟨hp, ?_, fun j => ?_⟩
        · have := hle none trivial
          simp only [Option.elim_none, dotProduct_sub] at this
          simp only
          linarith
        · have := hle (some j) trivial
          simp only [Option.elim_some, dotProduct_sub] at this
          simp only
          linarith
  obtain ⟨q₀, hq₀, hq₀x⟩ := hQB x ⟨hx, hxC⟩
  have hne : hQ.toFinset.Nonempty := ⟨q₀, hQ.mem_toFinset.2 hq₀⟩
  let g : (ι → ℝ) → ℝ := fun y => hQ.toFinset.inf' hne fun q => q.1 ⬝ᵥ y - q.2
  have hgle : ∀ q ∈ Q, ∀ y, g y ≤ q.1 ⬝ᵥ y - q.2 := fun q hq y =>
    Finset.inf'_le (fun q : (ι → ℝ) × ℝ => q.1 ⬝ᵥ y - q.2) (hQ.mem_toFinset.2 hq)
  have hgex : ∀ y, ∃ q ∈ Q, g y = q.1 ⬝ᵥ y - q.2 := fun y =>
    let ⟨q, hq, h⟩ := Finset.exists_mem_eq_inf' hne fun q : (ι → ℝ) × ℝ => q.1 ⬝ᵥ y - q.2
    ⟨q, hQ.mem_toFinset.1 hq, h⟩
  refine ⟨g, ⟨convex_univ, fun y _ v _ a b ha hb hab => ?_⟩, ?_, ?_, ?_, fun y hy => ?_,
    fun j => ?_⟩
  · obtain ⟨q, hq, h⟩ := hgex (a • y + b • v)
    rw [h, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hgle q hq y) ha
    have h2 := mul_le_mul_of_nonneg_left (hgle q hq v) hb
    obtain rfl : b = 1 - a := by linarith
    linarith
  · exact Continuous.finset_inf'_apply _ fun q _ =>
      (Continuous.dotProduct continuous_const continuous_id).sub continuous_const
  · obtain ⟨m, hm, hle⟩ := strong_pos_lower (hQ.prod (Set.finite_univ (α := ι)))
      (f := fun a : ((ι → ℝ) × ℝ) × ι => a.1.1 a.2) fun a ha => (hQv a.1 ha.1).1 a.2
    refine ⟨m, hm, fun y y' hyy => ?_⟩
    obtain ⟨q, hq, h⟩ := hgex y'
    have h1 : m * ∑ i, (y' i - y i) ≤ q.1 ⬝ᵥ (y' - y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hle (q, i) ⟨hq, trivial⟩) (sub_nonneg.2 (hyy i))
    rw [dotProduct_sub] at h1
    linarith [hgle q hq y]
  · refine le_antisymm ((hgle q₀ hq₀ x).trans (by linarith)) (Finset.le_inf' _ _ fun q hq => ?_)
    linarith [(hQv q (hQ.mem_toFinset.1 hq)).2.1]
  · obtain ⟨q, hq, h⟩ := hQB y hy
    linarith [hgle q hq y]
  · obtain ⟨q, hq, h⟩ := hgex (z j)
    rw [h]
    linarith [(hQv q hq).2.2 j]

/-- **The budget function.** `X` is a bounded product of intervals and `C` the complement of the
budget in `X`: it is convex, upward closed, relatively open, and contains every bundle larger than
`x`. The function is nonpositive on the budget, zero at `x` and positive at given points of `C`. -/
theorem strong_budget_function {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    (hbd : ∀ i, Bornology.IsBounded (I i)) {C : Set (ι → ℝ)}
    (hCX : C ⊆ Set.univ.pi I) (hconv : Convex ℝ C)
    (hcl : ∃ F : Set (ι → ℝ), IsClosed F ∧ Set.univ.pi I \ C = Set.univ.pi I ∩ F)
    (hup : ∀ z ∈ C, ∀ y ∈ Set.univ.pi I, z ≤ y → y ∈ C) {x : ι → ℝ} (hx : x ∈ Set.univ.pi I)
    (hxC : x ∉ C) (hex : ∀ y ∈ Set.univ.pi I, x < y → y ∈ C) {J : Type*} [Finite J]
    {z : J → ι → ℝ} (hz : ∀ j, z j ∈ C) :
    ∃ g : (ι → ℝ) → ℝ, ConcaveOn ℝ Set.univ g ∧ Continuous g ∧
      (∃ m > (0 : ℝ), ∀ y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ g y' - g y) ∧ g x = 0 ∧
      (∀ y ∈ Set.univ.pi I \ C, g y ≤ 0) ∧ ∀ j, 0 < g (z j) := by
  cases nonempty_fintype J
  obtain ⟨F, hF, hBF⟩ := hcl
  let I' : ι → Set ℝ := fun i => closure (I i)
  have hI' : ∀ i, (I' i).OrdConnected := fun i => (hI i).convex.closure.ordConnected
  have hsub : Set.univ.pi I ⊆ Set.univ.pi I' := fun y hy i _ => subset_closure (hy i trivial)
  let C' : Set (ι → ℝ) := {w | w ∈ Set.univ.pi I' ∧ ∃ c ∈ C, c ≤ w}
  have hin : ∀ c ∈ C, c ∈ C' := fun c hc => ⟨hsub (hCX hc), c, hc, le_rfl⟩
  have hout : ∀ y ∈ Set.univ.pi I, y ∈ C' → y ∈ C := fun y hy ⟨_, c, hc, hle⟩ => hup c hc y hy hle
  have hopen : ∀ c ∈ C, ∃ r > (0 : ℝ), ∀ w ∈ Set.univ.pi I', (∀ i, c i - r < w i) → w ∈ C' := by
    intro c hc
    have hcF : c ∉ F := fun h => (hBF.ge ⟨hCX hc, h⟩).2 hc
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl c hcF
    have h1 : ∀ i, ∃ r > (0 : ℝ), ∀ v ∈ I' i, c i - r < v → v < c i → v ∈ I i := by
      intro i
      by_cases h : ∃ a ∈ I i, a < c i
      · obtain ⟨a, ha, hlt⟩ := h
        exact ⟨c i - a, sub_pos.2 hlt, fun v _ h1 h2 =>
          (hI i).out ha (hCX hc i trivial) ⟨by linarith, h2.le⟩⟩
      · refine ⟨1, one_pos, fun v hv _ h2 => absurd h2 (not_lt.2 ?_)⟩
        exact closure_minimal (t := Set.Ici (c i))
          (fun a ha => not_lt.1 fun hlt => h ⟨a, ha, hlt⟩) isClosed_Ici hv
    choose ρ hρ h1 using h1
    obtain ⟨r, hr, hle⟩ := strong_pos_lower (Set.finite_univ (α := ι)) (f := ρ) fun i _ => hρ i
    refine ⟨min r e, lt_min hr he, fun w hw hlt => ⟨hw, c ⊓ w, ?_, inf_le_right⟩⟩
    have h2 : c ⊓ w ∈ Set.univ.pi I := by
      intro i _
      rcases le_or_gt (c i) (w i) with h | h
      · simpa [h] using hCX hc i trivial
      · have h3 : min r e ≤ ρ i := (min_le_left _ _).trans (hle i trivial)
        simpa [h.le] using h1 i (w i) (hw i trivial) (by linarith [hlt i]) h
    by_contra hn
    have h3 : c ⊓ w ∈ F := (hBF.le ⟨h2, hn⟩).2
    refine hball ((dist_pi_lt_iff he).2 fun i => ?_) h3
    have h4 := hlt i
    have h5 := min_le_right r e
    rw [Real.dist_eq, abs_lt, Pi.inf_apply]
    rcases le_total (c i) (w i) with h | h
    · rw [inf_eq_left.2 h]
      constructor <;> linarith
    · rw [inf_eq_right.2 h]
      constructor <;> linarith
  choose! ρ hρ hopen using hopen
  have hcompact : IsCompact (Set.univ.pi I' \ C') := by
    have h1 : Set.univ.pi I' \ C' =
        Set.univ.pi I' \ ⋃ c ∈ C, Set.univ.pi fun i => Set.Ioi (c i - ρ c) := by
      ext w
      refine and_congr_right fun hw => not_congr ?_
      simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_Ioi, exists_prop]
      constructor
      · rintro ⟨-, c, hc, hle⟩
        exact ⟨c, hc, fun i _ => by linarith [hle i, hρ c hc]⟩
      · rintro ⟨c, hc, h⟩
        exact hopen c hc w hw fun i => h i trivial
    rw [h1]
    refine (isCompact_univ_pi fun i => (hbd i).isCompact_closure).diff ?_
    exact isOpen_biUnion fun c _ => isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioi
  have hconv' : Convex ℝ C' := by
    rintro v ⟨hv, c, hc, hcv⟩ w ⟨hw, d, hd, hdw⟩ a b ha hb hab
    refine ⟨fun i _ => ?_, a • c + b • d, hconv hc hd ha hb hab,
      add_le_add (smul_le_smul_of_nonneg_left hcv ha) (smul_le_smul_of_nonneg_left hdw hb)⟩
    exact (hI i).convex.closure (hv i trivial) (hw i trivial) ha hb hab
  have hex' : ∀ y ∈ Set.univ.pi I', x < y → y ∈ C' := by
    intro y hy hxy
    obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.1 hxy
    refine ⟨hy, fun i => (x i + y i) / 2, hex _ (fun i _ => ?_) (Pi.lt_def.2 ⟨fun i => ?_, i₀, ?_⟩),
      fun i => ?_⟩
    · rcases (hle i).eq_or_lt with h | h
      · have : (x i + y i) / 2 = x i := by rw [← h]; ring
        rw [this]
        exact hx i trivial
      · obtain ⟨b, hb, hbI⟩ := mem_closure_iff_nhds.1 (hy i trivial) (Set.Ioi ((x i + y i) / 2))
          (Ioi_mem_nhds (by linarith))
        have hb : (x i + y i) / 2 < b := hb
        exact (hI i).out (hx i trivial) hbI ⟨by linarith, hb.le⟩
    · have := hle i
      linarith
    · linarith
    · have := hle i
      linarith
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := strong_compact_budget hI' (C := C') (fun w hw => hw.1)
    hconv' hcompact (fun w hw y hy hle => ⟨hy, hw.2.imp fun c hc => ⟨hc.1, hc.2.trans hle⟩⟩)
    (hsub hx) (fun h => hxC (hout x hx h)) hex' fun j => hin _ (hz j)
  exact ⟨g, h1, h2, h3, h4, fun y hy => h5 y ⟨hsub hy.1, fun h => hy.2 (hout y hy.1 h)⟩, h6⟩

end CE.RationalDemand
