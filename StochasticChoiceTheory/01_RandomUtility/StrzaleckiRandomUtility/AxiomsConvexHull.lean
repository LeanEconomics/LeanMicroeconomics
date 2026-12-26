/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import StrzaleckiRandomUtility.StochasticChoice

/-!
# The support function criterion for convex hulls

Strzalecki, *Stochastic Choice Theory*, p. 25: a point `r` is in the convex hull of `Q ⊆ ℝⁿ` iff
`⟨r, λ⟩ ≤ max_{p ∈ Q} ⟨p, λ⟩` for all `λ`. The book says this for any set `Q`. It is true for a
nonempty compact set, in particular for the finite set to which the book applies it, and false in
general, with a maximum and with a supremum. That vectors `λ` of natural numbers are enough is a
property of the vectors `p_≽` (`claim_2_3_natural_weights`) and not of all finite sets.
-/

namespace Strzalecki.RandomUtility

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The convex hull of a compact set in `ℝⁿ` is compact (by Carathéodory's theorem). -/
theorem isCompact_convexHull_pi [Finite ι] {Q : Set (ι → ℝ)} (hQ : IsCompact Q) :
    IsCompact (convexHull ℝ Q) := by
  have := Fintype.ofFinite ι
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  let N := Fintype.card ι + 1
  let F : (Fin N → ℝ) × (Fin N → ι → ℝ) → ι → ℝ := fun p => ∑ i, p.1 i • p.2 i
  have hF : Continuous F := by fun_prop
  let S : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hS : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1)) ?_ ?_
    · have h1 : S = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
        ext w
        simp [S]
      rw [h1]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      refine ⟨hw.1, fun i => ?_⟩
      change w i ≤ 1
      rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hK : IsCompact (S ×ˢ Set.univ.pi fun _ : Fin N => Q) :=
    hS.prod (isCompact_univ_pi fun _ => hQ)
  have h : convexHull ℝ Q = F '' (S ×ˢ Set.univ.pi fun _ : Fin N => Q) := by
    refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨κ, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card κ ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin]
        refine hind.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
        exact (Submodule.finrank_le _).trans (by simp)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have hout : ∀ i ∉ Set.range e, Function.extend e w 0 i = 0 := fun i hi =>
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => q), ⟨⟨fun i => ?_, ?_⟩,
        fun i _ => ?_⟩, ?_⟩
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          exact (hw a).le.trans_eq (e.injective.extend_apply w 0 a).symm
        · exact (hout i hi).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective w _ hout
          fun a => (e.injective.extend_apply w 0 a).symm).symm
      · by_cases hi : i ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hi
          change Function.extend e z (fun _ => q) (e a) ∈ Q
          rw [e.injective.extend_apply]
          exact hz ⟨a, rfl⟩
        · change Function.extend e z (fun _ => q) i ∈ Q
          rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]
          exact hq
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective (fun a => w a • z a) _ (fun i hi => ?_)
          fun a => ?_).symm
        · simp only [hout i hi, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ Q).sum_mem (fun i _ => h0 i) h1
        fun i _ => subset_convexHull ℝ Q (hz i trivial)
  rw [h]
  exact hK.image hF

/-- **The criterion for convex hulls** (Strzalecki, p. 25), for a nonempty compact set `Q ⊆ ℝⁿ`:
`r` is in the convex hull of `Q` iff `⟨r, λ⟩ ≤ max_{p ∈ Q} ⟨p, λ⟩` for all `λ ∈ ℝⁿ`. -/
theorem claim_2_3_hull_criterion {Q : Set (ι → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (r : ι → ℝ) : r ∈ convexHull ℝ Q ↔ ∀ l : ι → ℝ, ∃ m,
      IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m ∧ ∑ i, r i * l i ≤ m := by
  classical
  constructor
  · intro hr l
    obtain ⟨p, hp, hmax⟩ := hQ.exists_isMaxOn hne
      (f := fun p : ι → ℝ => ∑ i, p i * l i) (by fun_prop)
    refine ⟨_, ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩, ?_⟩
    have h : convexHull ℝ Q ⊆ {v | ∑ i, v i * l i ≤ ∑ i, p i * l i} := by
      refine convexHull_min (fun q hq => hmax hq) fun v hv w hw a b ha hb hab => ?_
      simp only [Set.mem_ofPred_eq] at hv hw ⊢
      have h3 : ∑ i, (a • v + b • w) i * l i = a * ∑ i, v i * l i + b * ∑ i, w i * l i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h3]
      calc _ ≤ a * ∑ i, p i * l i + b * ∑ i, p i * l i :=
            add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
    exact h hr
  · intro h
    by_contra hr
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ Q)
      (isCompact_convexHull_pi hQ).isClosed hr
    have hl : ∀ v : ι → ℝ, f v = ∑ i, v i * f (Pi.single i 1) := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (Pi.single i (v i) : ι → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul]
    obtain ⟨m, ⟨⟨p, hp, hpm⟩, -⟩, hle⟩ := h fun i => f (Pi.single i 1)
    have h1 := hf p (subset_convexHull ℝ Q hp)
    simp only at hpm
    rw [hl] at h1 hu
    linarith

/-- **The criterion for a finite set**, the case that the book uses (Strzalecki, p. 25). -/
theorem claim_2_3_hull_criterion_finite {Q : Set (ι → ℝ)} (hQ : Q.Finite) (hne : Q.Nonempty)
    (r : ι → ℝ) : r ∈ convexHull ℝ Q ↔ ∀ l : ι → ℝ, ∃ m,
      IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m ∧ ∑ i, r i * l i ≤ m :=
  claim_2_3_hull_criterion hQ.isCompact hne r

/-- **The criterion is false for "any set of points"** (Strzalecki, p. 25). For the open interval
`Q = (0, 1)` in `ℝ¹` the point `1/2` is in the convex hull, but the maximum does not exist for
`λ = 1`; and with the supremum in place of the maximum the point `1` satisfies all inequalities,
but it is not in the convex hull. -/
theorem claim_2_3_hull_criterion_printed_false : ∃ Q : Set (Fin 1 → ℝ), Q.Nonempty ∧
    (∃ r ∈ convexHull ℝ Q, ∃ l : Fin 1 → ℝ,
      ¬ ∃ m, IsGreatest ((fun p => ∑ i, p i * l i) '' Q) m) ∧
    ∃ r ∉ convexHull ℝ Q, ∀ l : Fin 1 → ℝ,
      BddAbove ((fun p => ∑ i, p i * l i) '' Q) ∧
        ∑ i, r i * l i ≤ sSup ((fun p => ∑ i, p i * l i) '' Q) := by
  let Q : Set (Fin 1 → ℝ) := {v | 0 < v 0 ∧ v 0 < 1}
  have hconv : Convex ℝ Q := by
    intro v hv w hw a b ha hb hab
    have h1 : (a • v + b • w) 0 = a * v 0 + b * w 0 := rfl
    change 0 < (a • v + b • w) 0 ∧ (a • v + b • w) 0 < 1
    rw [h1]
    obtain ⟨hv0, hv1⟩ := hv
    obtain ⟨hw0, hw1⟩ := hw
    have hb' : b = 1 - a := by linarith
    subst hb'
    rcases ha.eq_or_lt with rfl | ha'
    · constructor <;> linarith
    · constructor <;> nlinarith [mul_pos ha' hv0, mul_pos ha' (sub_pos.2 hv1),
        mul_nonneg hb hw0.le, mul_nonneg hb (sub_pos.2 hw1).le]
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → (fun _ => t : Fin 1 → ℝ) ∈ Q := fun t h0 h1 => ⟨h0, h1⟩
  refine ⟨Q, ⟨_, hmem (1 / 2) (by norm_num) (by norm_num)⟩, ⟨fun _ => 1 / 2, subset_convexHull ℝ Q
    (hmem _ (by norm_num) (by norm_num)), fun _ => 1, ?_⟩, fun _ => 1, ?_, fun l => ?_⟩
  · rintro ⟨m, ⟨p, hp, rfl⟩, hm⟩
    have h1 := hm ⟨_, hmem ((p 0 + 1) / 2) (by linarith [hp.1]) (by linarith [hp.2]), rfl⟩
    simp only [Fin.sum_univ_one, mul_one] at h1
    linarith [hp.2]
  · rw [hconv.convexHull_eq]
    exact fun h => lt_irrefl _ h.2
  · have hb : BddAbove ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) := by
      refine ⟨|l 0|, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      simp only [Fin.sum_univ_one]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hp.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hp.2.le
    refine ⟨hb, ?_⟩
    have h1 : ∀ t : ℝ, 0 < t → t < 1 →
        t * l 0 ≤ sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) := by
      intro t h0 h1
      have h2 := le_csSup hb ⟨_, hmem t h0 h1, rfl⟩
      simpa using h2
    suffices h : l 0 ≤ sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) by
      simpa using h
    generalize sSup ((fun p : Fin 1 → ℝ => ∑ i, p i * l i) '' Q) = S at h1 ⊢
    by_contra hlt
    rw [not_le] at hlt
    have h2 := h1 (1 / 2) (by norm_num) (by norm_num)
    have h3 : 0 < l 0 := by linarith
    have h4 : 0 < S := by linarith
    have h5 : S / l 0 < 1 := (div_lt_one h3).2 hlt
    have h6 := h1 ((S / l 0 + 1) / 2) (by positivity) (by linarith)
    have h7 : S / l 0 * l 0 = S := div_mul_cancel₀ S h3.ne'
    nlinarith

/-- **Natural numbers are not enough for a general finite set** `Q`: for `Q = {0}` in `ℝ¹` the point
`-1` satisfies the inequalities for all natural numbers `λ`. -/
theorem claim_2_3_natural_not_general : (fun _ => -1 : Fin 1 → ℝ) ∉ convexHull ℝ {0} ∧
    ∀ l : Fin 1 → ℕ, IsGreatest ((fun p : Fin 1 → ℝ => ∑ i, p i * (l i : ℝ)) '' {0}) 0 ∧
      ∑ i, (fun _ => -1 : Fin 1 → ℝ) i * (l i : ℝ) ≤ 0 := by
  refine ⟨?_, fun l => ⟨by simp, by simp⟩⟩
  rw [convexHull_singleton, Set.mem_singleton_iff]
  intro h
  have := congrFun h 0
  norm_num at this

end Strzalecki.RandomUtility
