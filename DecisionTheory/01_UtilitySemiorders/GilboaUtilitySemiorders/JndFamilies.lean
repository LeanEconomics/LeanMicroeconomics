/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaUtilitySemiorders.JndUniqueness
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Utility from a family of just noticeable differences

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1,
pp. 100-101. Varying the probability threshold gives a family of semi-orders, represented by one
utility with different just noticeable differences. If these become arbitrarily small, the
utility is determined.

The book says that two such utilities are identical. This holds, up to an additive constant, when
the two representations use the same just noticeable differences. When the differences are part of
the representation, `u` and `2 u` represent the same family with thresholds `δ` and `2 δ`, and the
utility is unique up to positive affine transformations. Full range is assumed, as on p. 99.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X ι : Type*} {u v : X → ℝ}

/-- A continuous function that commutes with each of a set of shifts generating a dense group of
the line is affine. -/
theorem affine_of_dense_shifts {φ : ℝ → ℝ} (hc : Continuous φ) {d d' : ι → ℝ}
    (h : ∀ i t, φ (t + d i) = φ t + d' i)
    (hd : Dense (AddSubgroup.closure (Set.range d) : Set ℝ)) (t : ℝ) :
    φ t = (φ 1 - φ 0) * t + φ 0 := by
  let H : AddSubgroup ℝ :=
    { carrier := {s | ∀ t, φ (t + s) = φ t + (φ s - φ 0)}
      zero_mem' := fun t => by simp
      add_mem' := fun {a b} ha hb t => by
        have h1 := hb (t + a)
        have h2 := ha t
        have h3 := hb a
        rw [← add_assoc, h1, h2, h3]
        ring
      neg_mem' := fun {a} ha t => by
        have h1 := ha (t + -a)
        have h2 := ha (-a)
        rw [neg_add_cancel_right] at h1
        rw [neg_add_cancel] at h2
        linarith }
  have hle : AddSubgroup.closure (Set.range d) ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩ t
    have h0 := h i 0
    rw [zero_add] at h0
    rw [h i t, h0]
    ring
  have hclosed : IsClosed (H : Set ℝ) := by
    have he : (H : Set ℝ) = ⋂ t, {s | φ (t + s) = φ t + (φ s - φ 0)} := by
      ext s
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [he]
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (by fun_prop)
  have hall : ∀ s, s ∈ H := fun s =>
    hclosed.closure_subset_iff.mpr (show (AddSubgroup.closure (Set.range d) : Set ℝ) ⊆ H from hle)
      (hd s)
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => φ s - φ 0) fun a b => by
    rw [hall b a]
    ring
  have hg : Continuous g := hc.sub continuous_const
  have hlin := map_real_smul g hg t 1
  have h1 : φ (t • 1) - φ 0 = t • (φ 1 - φ 0) := hlin
  rw [smul_eq_mul, smul_eq_mul, mul_one] at h1
  linarith

/-- **Cardinal uniqueness from many semi-orders**, general form. Let `u` and `v` have full range
and represent the relations `P i` with just noticeable differences `d i` and `d' i`. If the numbers
`d i` generate a dense group, for instance because they are arbitrarily small, then `v` is a
positive affine transformation of `u`, and the differences are rescaled by the same factor. -/
theorem family_unique_of_dense [Nonempty ι] {P : ι → X → X → Prop} {d d' : ι → ℝ}
    (hu : ∀ i, JndRepresents u (d i) (P i)) (hv : ∀ i, JndRepresents v (d' i) (P i))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hd : Dense (AddSubgroup.closure (Set.range d) : Set ℝ)) :
    ∃ a > 0, ∃ b, (∀ x, v x = a * u x + b) ∧ ∀ i, d' i = a * d i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨φ, hφ⟩ := jnd_exists_transform (hu i₀) (hv i₀) hsu hsv
  have hp := fun i => jnd_transform_props (hu i) (hv i) hsu hsv hφ
  have hmono := (hp i₀).1
  have hc := hmono.monotone.continuous_of_surjective (hp i₀).2.1
  have haff := affine_of_dense_shifts hc (fun i => (hp i).2.2) hd
  refine ⟨φ 1 - φ 0, sub_pos.mpr (hmono one_pos), φ 0, fun x => ?_, fun i => ?_⟩
  · rw [hφ x, haff (u x)]
  · have h := (hp i).2.2 0
    rw [zero_add, haff (d i)] at h
    linarith

/-- Positive numbers tending to zero as the probability falls to one half generate a dense
group. -/
theorem family_dense {δ : ℝ → ℝ} (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    Dense (AddSubgroup.closure
      (Set.range fun p : Set.Ioo (1 / 2 : ℝ) 1 => δ p) : Set ℝ) := by
  refine AddSubgroup.dense_of_not_isolated_zero _ fun ε hε => ?_
  have h1 := hlim.eventually_lt_const hε
  have h2 : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨p, hp1, hp2⟩ := (h1.and h2).exists
  exact ⟨δ p, AddSubgroup.subset_closure ⟨⟨p, hp2⟩, rfl⟩, hpos p hp2, hp1⟩

/-- **Uniqueness with a family of semi-orders, corrected** (Gilboa, p. 100). Two utilities with
full range represent the same semi-orders `P p`, for probabilities `p` between one half and one,
with positive just noticeable differences `δ p` and `δ' p`. If `δ p` tends to zero as `p` falls to
one half, then `v = a u + b` and `δ' p = a δ p` for some `a > 0` and `b`. The second family of
differences is not assumed to tend to zero or to be positive. -/
theorem claim_7_4_family_unique {P : ℝ → X → X → Prop} {δ δ' : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents u (δ p) (P p))
    (hv : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents v (δ' p) (P p))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    ∃ a > 0, ∃ b, (∀ x, v x = a * u x + b) ∧ ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, δ' p = a * δ p := by
  have : Nonempty (Set.Ioo (1 / 2 : ℝ) 1) := ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
  obtain ⟨a, ha, b, h1, h2⟩ := family_unique_of_dense
    (P := fun p : Set.Ioo (1 / 2 : ℝ) 1 => P p) (d := fun p => δ p) (d' := fun p => δ' p)
    (fun p => hu p p.2) (fun p => hv p p.2) hsu hsv (family_dense hpos hlim)
  exact ⟨a, ha, b, h1, fun p hp => h2 ⟨p, hp⟩⟩

/-- Conversely every positive affine transformation represents the same family with the rescaled
just noticeable differences, so the preceding statement is exact. -/
theorem claim_7_4_family_affine {P : ι → X → X → Prop} {d : ι → ℝ}
    (hu : ∀ i, JndRepresents u (d i) (P i)) {a : ℝ} (ha : 0 < a) (b : ℝ) (i : ι) :
    JndRepresents (fun x => a * u x + b) (a * d i) (P i) := by
  intro x y
  rw [hu i x y, add_sub_add_right_eq_sub, ← mul_sub, mul_lt_mul_iff_right₀ ha]

/-- **The statement on p. 100 with common thresholds.** When both utilities use the same just
noticeable differences, tending to zero, they differ by a constant; normalized at one common
alternative they are identical. -/
theorem claim_7_4_family_identical {P : ℝ → X → X → Prop} {δ : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents u (δ p) (P p))
    (hv : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents v (δ p) (P p))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    (∃ b, ∀ x, v x = u x + b) ∧ ∀ x₀, u x₀ = v x₀ → u = v := by
  have hp : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨a, _, b, h1, h2⟩ := claim_7_4_family_unique hu hv hsu hsv hpos hlim
  have ha : a = 1 := by
    have h3 := h2 _ hp
    have h4 := hpos _ hp
    exact (mul_right_cancel₀ h4.ne' (h3.symm.trans (one_mul _).symm))
  rw [ha] at h1
  simp only [one_mul] at h1
  refine ⟨⟨b, h1⟩, fun x₀ h0 => funext fun x => ?_⟩
  have h3 := h1 x₀
  rw [h1 x]
  linarith

/-- With common thresholds the freedom shrinks with the just noticeable differences: two
normalized utilities differ by less than every one of them (Gilboa, pp. 100-101). -/
theorem claim_7_4_family_bound {P : ι → X → X → Prop} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hu : ∀ i, JndRepresents u (d i) (P i)) (hv : ∀ i, JndRepresents v (d i) (P i))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀)
    (i : ι) (x : X) : |u x - v x| < d i :=
  (claim_7_4_sup_bound (hd i) (hu i) (hv i) hsu hsv h0).1 x

/-- **The statement on p. 100 is false as printed** when the just noticeable differences belong to
the representation. The same family of semi-orders on the line, with the same indirect
preference, is represented by `u x = x` with differences `p - 1 / 2` and by `v x = 2 x` with
differences `2 p - 1`. Both tend to zero, both utilities have full range and vanish at zero, and
they are not equal. -/
theorem claim_7_4_family_printed_false :
    ∃ (P : ℝ → ℝ → ℝ → Prop) (Q : ℝ → ℝ → Prop) (u v δ δ' : ℝ → ℝ),
      (∀ p > 1 / 2, IsSemiorder (P p) ∧ IndirectPref (P p) = Q ∧ 0 < δ p ∧ 0 < δ' p ∧
        JndRepresents u (δ p) (P p) ∧ JndRepresents v (δ' p) (P p)) ∧
      (∀ x y, Q x y ↔ 0 < u x - u y) ∧ (∀ x y, Q x y ↔ 0 < v x - v y) ∧
      Function.Surjective u ∧ Function.Surjective v ∧
      Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) ∧
      Filter.Tendsto δ' (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) ∧
      u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  have hs : Function.Surjective fun x : ℝ => x := fun s => ⟨s, rfl⟩
  refine ⟨fun p x y => p - 1 / 2 < x - y, fun x y => 0 < x - y, fun x => x, fun x => 2 * x,
    fun p => p - 1 / 2, fun p => 2 * (p - 1 / 2), fun p hp => ?_, fun _ _ => Iff.rfl, ?_, hs,
    fun s => ⟨s / 2, by ring⟩, ?_, ?_, rfl, by norm_num, fun h => ?_⟩
  · have hd : 0 < p - 1 / 2 := sub_pos.mpr hp
    have hu : JndRepresents (fun x : ℝ => x) (p - 1 / 2) fun x y => p - 1 / 2 < x - y :=
      fun _ _ => Iff.rfl
    refine ⟨semiorder_of_jnd hd.le hu, ?_, hd, by positivity, hu, fun x y => ?_⟩
    · funext x y
      have hL := (claim_7_4_jnd_normalized hd).mp hu
      have hsL : Function.Surjective fun x : ℝ => x / (p - 1 / 2) := fun s =>
        ⟨s * (p - 1 / 2), mul_div_cancel_right₀ s hd.ne'⟩
      refine propext ((claim_7_4_Q_of_full_range hL hsL x y).trans ?_)
      rw [← sub_div]
      exact div_pos_iff_of_pos_right hd
    · constructor <;> intro h <;> linarith
  · intro x y
    constructor <;> intro h <;> linarith
  · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h : Continuous fun p : ℝ => p - 1 / 2 := by fun_prop
    simpa using h.tendsto (1 / 2)
  · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h : Continuous fun p : ℝ => 2 * (p - 1 / 2) := by fun_prop
    simpa using h.tendsto (1 / 2)
  · have := congrFun h 1
    norm_num at this

/-- **Families of semi-orders from choice probabilities** (Gilboa, pp. 95 and 100): one set of
assumptions under which they are represented by one utility. Let `x` be identified as better than
`y` with probability `F (u x - u y)`, where `F` is strictly increasing, equal to one
half at zero, and has all probabilities strictly between zero and one as values. Then "identified
with probability more than `p`" is represented by `u` with a just noticeable difference `δ p > 0`
that tends to zero as `p` falls to one half. "With probability at least `p`" gives the weak
inequality in place of the strict one of formula (13). -/
theorem claim_7_4_fechner_family {F : ℝ → ℝ} (hF : StrictMono F)
    (h0 : F 0 = 1 / 2) (hr : Set.range F = Set.Ioo 0 1) (u : X → ℝ) :
    ∃ δ : ℝ → ℝ, (∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p ∧
        JndRepresents u (δ p) (fun x y => p < F (u x - u y)) ∧
        ∀ x y, p ≤ F (u x - u y) ↔ δ p ≤ u x - u y) ∧
      Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) := by
  have hex : ∀ p : ℝ, ∃ t, p ∈ Set.Ioo (1 / 2 : ℝ) 1 → F t = p := fun p => by
    by_cases hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1
    · have : p ∈ Set.range F := by
        rw [hr]
        exact ⟨by linarith [hp.1], hp.2⟩
      obtain ⟨t, ht⟩ := this
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose δ hδ using hex
  have hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p := fun p hp => by
    rw [← hF.lt_iff_lt, hδ p hp, h0]
    exact hp.1
  refine ⟨δ, fun p hp => ⟨hpos p hp, fun x y => ?_, fun x y => ?_⟩, ?_⟩
  · rw [← hF.lt_iff_lt (a := δ p), hδ p hp]
  · rw [← hF.le_iff_le (a := δ p), hδ p hp]
  · have hIoo : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt : (1 / 2 : ℝ) < F ε := h0 ▸ hF hε
    have h2 : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p < F ε :=
      nhdsWithin_le_nhds (gt_mem_nhds hlt)
    filter_upwards [hIoo, h2] with p hp hpF
    rw [Real.dist_0_eq_abs, abs_of_pos (hpos p hp), ← hF.lt_iff_lt, hδ p hp]
    exact hpF

/-- The assumptions of the preceding theorem hold for the logistic function. -/
theorem claim_7_4_fechner_logistic :
    StrictMono Real.sigmoid ∧ Real.sigmoid 0 = 1 / 2 ∧ Set.range Real.sigmoid = Set.Ioo 0 1 :=
  ⟨Real.sigmoid_strictMono, by rw [Real.sigmoid_zero]; norm_num, Real.range_sigmoid⟩

end Gilboa.UtilitySemiorders
