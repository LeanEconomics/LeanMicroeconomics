/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.ExPostIncentives
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Utility functions for which only constant rules are ex post incentive-compatible

Section 9.4 of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 162), quotes the
result of Jehiel, Meyer-ter-Vehn, Moldovanu and Zame that for generic utility functions with
multidimensional signals only constant decision rules are ex post incentive-compatible. The book
gives no precise statement. This file proves the conclusion for an explicit class of utility
functions, with two agents, two alternatives and two-dimensional signals `x` and `y` in the open
square. The utility of agent 1 from `a` minus that from `b` is `n y ⬝ x`, and that of agent 2 is
`r x ⬝ y`, where `n y = n₀ + B y` and `r x = r₀ + C x`.

* `claim_9_4_only_constant`: if the numbers `(B Y) ⬝ X` and `(C X) ⬝ Y` have opposite signs at all
  signals, where `X` and `Y` are the directions in which agent 1 and agent 2 are indifferent, then
  the decision rule of every ex post incentive-compatible mechanism, with arbitrary transfers, is
  constant on the open square.
* `claim_9_4_only_constant_instance`: the condition holds for the relative utilities
  `x₁ + x₂ y₁` and `y₁ + y₂ (1 + x₂)`.

The condition is violated in the linear model of Section 9.3, in which `B = 0` and `C = 0`.
-/

namespace Borgers.VotingInterdependence

open Function Filter Topology

/-- The inner product of the plane. -/
def expostDot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Rotation by a right angle. -/
def expostRot (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

/-- The open square of signals of an agent. -/
def expostOpenSquare : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- The vector of the marginal utilities of an agent, an affine function of the signal of the other
agent. -/
def expostNormal (n₀ : ℝ × ℝ) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (y : ℝ × ℝ) : ℝ × ℝ := n₀ + B y

/-- Monotonicity of a rule `q` with two alternatives in the signal of the first argument: if `a` is
chosen for `u` but not for `u'`, then `a` is at least as good for `u` as for `u'`. -/
def IsExPostMonotone (n : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ → ℝ × ℝ → Prop) : Prop :=
  ∀ y ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
    q u y → ¬ q u' y → expostDot (n y) u' ≤ expostDot (n y) u

/-- The signal `x` is critical for the rule `q` at the signal `y` of the other agent: the decision
is `a` on one side of the indifference line through `x` and `b` on the other side. -/
def IsExPostCritical (n : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ → ℝ × ℝ → Prop) (x y : ℝ × ℝ) : Prop :=
  ∀ z ∈ expostOpenSquare, (0 < expostDot (n y) (z - x) → q z y) ∧
    (expostDot (n y) (z - x) < 0 → ¬ q z y)

theorem expostDot_line (n x d : ℝ × ℝ) (e : ℝ) :
    expostDot n (x + e • d) = expostDot n x + e * expostDot n d := by
  simp only [expostDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostDot_sub (n x y : ℝ × ℝ) : expostDot n (x - y) = expostDot n x - expostDot n y := by
  simp only [expostDot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem expostDot_smul (n d : ℝ × ℝ) (e : ℝ) : expostDot n (e • d) = e * expostDot n d := by
  simp only [expostDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostNormal_line (n₀ : ℝ × ℝ) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (y v w : ℝ × ℝ) (e : ℝ) :
    expostDot (expostNormal n₀ B (y + e • v)) w =
      expostDot (expostNormal n₀ B y) w + e * expostDot (B v) w := by
  simp only [expostDot, expostNormal, map_add, map_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem expostOpenSquare_line {x : ℝ × ℝ} (hx : x ∈ expostOpenSquare) (d : ℝ × ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, x + e • d ∈ expostOpenSquare := by
  have hc : Continuous fun e : ℝ => x + e • d := by fun_prop
  have h : Tendsto (fun e : ℝ => x + e • d) (𝓝 0) (𝓝 x) := by
    have := hc.tendsto 0
    simpa only [zero_smul, add_zero] using this
  exact h.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)

theorem expost_small_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ e : ℝ in 𝓝 0, 0 < a + e * b := by
  have hc : Continuous fun e : ℝ => a + e * b := by fun_prop
  have h : Tendsto (fun e : ℝ => a + e * b) (𝓝 0) (𝓝 a) := by
    have := hc.tendsto 0
    simpa only [zero_mul, add_zero] using this
  exact h.eventually (lt_mem_nhds ha)

theorem expost_eventually_right {p : ℝ → Prop} (h : ∀ᶠ e in 𝓝 (0 : ℝ), p e) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), p e := h.filter_mono nhdsWithin_le_nhds

/-- A vector with prescribed inner products with `n` and with a vector that is not parallel to
`n`. -/
theorem expost_exists_direction {n m : ℝ × ℝ} (h : expostDot m (expostRot n) ≠ 0) (s t : ℝ) :
    ∃ d, expostDot n d = s ∧ expostDot m d = t := by
  have h' : m.2 * n.1 - m.1 * n.2 ≠ 0 := by
    intro h0
    apply h
    simp only [expostDot, expostRot]
    linarith
  refine ⟨((s * m.2 - t * n.2) / (m.2 * n.1 - m.1 * n.2),
    (t * n.1 - s * m.1) / (m.2 * n.1 - m.1 * n.2)), ?_, ?_⟩
  · simp only [expostDot]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h']
    ring
  · simp only [expostDot]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h']
    ring

/-- If the decision is `a` along a direction from `x` and `b` along the opposite direction, then `x`
is critical. -/
theorem expost_critical_of_line {n : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}
    (hq : IsExPostMonotone n q) {x y d : ℝ × ℝ} (hx : x ∈ expostOpenSquare)
    (hy : y ∈ expostOpenSquare) (h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), q (x + e • d) y)
    (h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ¬ q (x + e • -d) y) : IsExPostCritical n q x y := by
  intro z hz
  constructor
  · intro hpos
    by_contra hne
    obtain ⟨e, h3, h4, h5⟩ := (h1.and ((expost_eventually_right (expostOpenSquare_line hx d)).and
      (expost_eventually_right (expost_small_pos hpos (-expostDot (n y) d))))).exists
    have h6 := hq y hy _ h4 z hz h3 hne
    rw [expostDot_line] at h6
    rw [expostDot_sub] at h5
    linarith
  · intro hneg hqz
    obtain ⟨e, h3, h4, h5⟩ := (h2.and ((expost_eventually_right (expostOpenSquare_line hx (-d))).and
      (expost_eventually_right (expost_small_pos (neg_pos.2 hneg) (expostDot (n y) (-d)))))).exists
    have h6 := hq y hy z hz _ h4 hqz h3
    rw [expostDot_line] at h6
    rw [expostDot_sub] at h5
    linarith

/-- A rule that is not constant in the signal of an agent has a critical signal. -/
theorem expost_exists_critical {n : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}
    (hq : IsExPostMonotone n q) {y u u' : ℝ × ℝ} (hy : y ∈ expostOpenSquare)
    (hu : u ∈ expostOpenSquare) (hu' : u' ∈ expostOpenSquare) (h : q u y) (h' : ¬ q u' y) :
    ∃ x ∈ expostOpenSquare, IsExPostCritical n q x y := by
  let S : Set ℝ := {s | ∃ z ∈ expostOpenSquare, q z y ∧ expostDot (n y) z = s}
  have hSn : S.Nonempty := ⟨_, u, hu, h, rfl⟩
  have hSl : ∀ s ∈ S, expostDot (n y) u' ≤ s := by
    rintro s ⟨z, hz, hqz, rfl⟩
    exact hq y hy z hz u' hu' hqz h'
  have hSb : BddBelow S := ⟨_, hSl⟩
  have h1 : expostDot (n y) u' ≤ sInf S := le_csInf hSn hSl
  have h2 : sInf S ≤ expostDot (n y) u := csInf_le hSb ⟨u, hu, h, rfl⟩
  obtain ⟨x, hx, hxS⟩ : ∃ x ∈ expostOpenSquare, expostDot (n y) x = sInf S := by
    rcases (h1.trans h2).eq_or_lt with he | hlt
    · exact ⟨u, hu, le_antisymm (he ▸ h1) h2⟩
    · have hpos := sub_pos.2 hlt
      have hconv : Convex ℝ expostOpenSquare := (convex_Ioo 0 1).prod (convex_Ioo 0 1)
      refine ⟨u' + ((sInf S - expostDot (n y) u') /
        (expostDot (n y) u - expostDot (n y) u')) • (u - u'), ?_, ?_⟩
      · exact hconv.add_smul_sub_mem hu' hu
          ⟨div_nonneg (sub_nonneg.2 h1) hpos.le, (div_le_one hpos).2 (by linarith)⟩
      · rw [expostDot_line, expostDot_sub, div_mul_cancel₀ _ hpos.ne']
        ring
  refine ⟨x, hx, fun z hz => ⟨fun hpos => ?_, fun hneg hqz => ?_⟩⟩
  · rw [expostDot_sub, hxS] at hpos
    obtain ⟨s, ⟨w, hw, hqw, rfl⟩, hs⟩ := exists_lt_of_csInf_lt hSn (sub_pos.1 hpos)
    by_contra hne
    exact absurd (hq y hy w hw z hz hqw hne) (not_le.2 hs)
  · rw [expostDot_sub, hxS] at hneg
    exact absurd (csInf_le hSb ⟨z, hz, hqz, rfl⟩) (not_le.2 (sub_neg.1 hneg))

variable {n₀ r₀ : ℝ × ℝ} {B C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ → Prop}

/-- If `x` is critical at `y`, then it is critical at every signal `w` of the other agent for which
the other agent has the same relative utility as at `y`. -/
theorem expost_critical_transport (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare)
    (h : IsExPostCritical (expostNormal n₀ B) q x y) {e : ℝ} (he : 0 < e)
    (hw : y + e • expostRot (expostNormal r₀ C x) ∈ expostOpenSquare)
    (hγ : expostDot (C (expostRot (expostNormal n₀ B y)))
      (expostRot (expostNormal r₀ C x)) ≠ 0) :
    IsExPostCritical (expostNormal n₀ B) q x (y + e • expostRot (expostNormal r₀ C x)) := by
  have hY : expostDot (expostNormal r₀ C x) (expostRot (expostNormal r₀ C x)) = 0 := by
    simp only [expostDot, expostRot]
    ring
  set n := expostNormal n₀ B y with hn
  set Y := expostRot (expostNormal r₀ C x) with hYdef
  -- a direction in which `a` becomes better for both agents
  obtain ⟨d, hd1, hd2⟩ : ∃ d, 0 < expostDot n d ∧ 0 < expostDot (C d) Y := by
    have hlin : ∀ u : ℝ, expostDot (C (n + u • expostRot n)) Y =
        expostDot (C n) Y + u * expostDot (C (expostRot n)) Y := by
      intro u
      simp only [expostDot, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨n + ((1 - expostDot (C n) Y) / expostDot (C (expostRot n)) Y) • expostRot n, ?_, ?_⟩
    · have h1 : n ≠ 0 := by
        intro h0
        apply hγ
        rw [h0]
        have : expostRot (0 : ℝ × ℝ) = 0 := by simp [expostRot]
        rw [this, map_zero]
        simp [expostDot]
      rw [expostDot_line]
      have h2 : expostDot n (expostRot n) = 0 := by
        simp only [expostDot, expostRot]
        ring
      rw [h2, mul_zero, add_zero]
      simp only [expostDot]
      rcases eq_or_ne n.1 0 with h3 | h3
      · have h4 : n.2 ≠ 0 := fun h4 => h1 (Prod.ext h3 h4)
        nlinarith [mul_self_pos.2 h4, mul_self_nonneg n.1]
      · nlinarith [mul_self_pos.2 h3, mul_self_nonneg n.2]
    · rw [hlin, div_mul_cancel₀ _ hγ]
      linarith
  refine expost_critical_of_line hq hx hw (d := d) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hx d), self_mem_nhdsWithin]
      with s hs hs0
    have hs0' : 0 < s := hs0
    have h1 : q (x + s • d) y := (h _ hs).1 (by
      rw [add_sub_cancel_left, expostDot_smul]
      exact mul_pos hs0' hd1)
    by_contra h2
    have h3 := hq' _ hs y hy _ hw h1 h2
    rw [expostDot_line, expostNormal_line _ _ _ _ Y, hY] at h3
    nlinarith [mul_pos he (mul_pos hs0' hd2)]
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hx (-d)), self_mem_nhdsWithin]
      with s hs hs0 h2
    have hs0' : 0 < s := hs0
    have h1 : ¬ q (x + s • -d) y := (h _ hs).2 (by
      rw [add_sub_cancel_left, expostDot_smul]
      have : expostDot n (-d) = -expostDot n d := by
        simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
        ring
      rw [this]
      nlinarith [mul_pos hs0' hd1])
    have h3 := hq' _ hs _ hw y hy h2 h1
    have h4 : expostDot (C (-d)) Y = -expostDot (C d) Y := by
      rw [map_neg]
      simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [expostDot_line, expostNormal_line _ _ _ _ Y, hY, h4] at h3
    nlinarith [mul_pos he (mul_pos hs0' hd2)]

/-- If `x` is critical at `y`, then `y` is critical at `x`. -/
theorem expost_critical_swap (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare)
    (h : IsExPostCritical (expostNormal n₀ B) q x y)
    (hβ : expostDot (B (expostRot (expostNormal r₀ C x)))
      (expostRot (expostNormal n₀ B y)) ≠ 0) :
    IsExPostCritical (expostNormal r₀ C) (fun y x => q x y) y x := by
  set n := expostNormal n₀ B y with hn
  set r := expostNormal r₀ C x with hr
  -- a direction in which the other agent gains and the marginal utilities turn
  obtain ⟨v, hv1, hv2⟩ : ∃ v, 0 < expostDot r v ∧ expostDot (B v) (expostRot n) = 1 := by
    have hlin : ∀ u : ℝ, expostDot (B (r + u • expostRot r)) (expostRot n) =
        expostDot (B r) (expostRot n) + u * expostDot (B (expostRot r)) (expostRot n) := by
      intro u
      simp only [expostDot, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨r + ((1 - expostDot (B r) (expostRot n)) /
      expostDot (B (expostRot r)) (expostRot n)) • expostRot r, ?_, ?_⟩
    · have h1 : r ≠ 0 := by
        intro h0
        apply hβ
        rw [h0]
        have : expostRot (0 : ℝ × ℝ) = 0 := by simp [expostRot]
        rw [this, map_zero]
        simp [expostDot]
      rw [expostDot_line]
      have h2 : expostDot r (expostRot r) = 0 := by
        simp only [expostDot, expostRot]
        ring
      rw [h2, mul_zero, add_zero]
      simp only [expostDot]
      rcases eq_or_ne r.1 0 with h3 | h3
      · have h4 : r.2 ≠ 0 := fun h4 => h1 (Prod.ext h3 h4)
        nlinarith [mul_self_pos.2 h4, mul_self_nonneg r.1]
      · nlinarith [mul_self_pos.2 h3, mul_self_nonneg r.2]
    · rw [hlin, div_mul_cancel₀ _ hβ]
      ring
  -- for `w = y + s v` with `s ≠ 0` some direction is good at `y` and bad at `w`
  have hdir : ∀ s : ℝ, s ≠ 0 → ∃ d, expostDot n d = 1 ∧
      expostDot (expostNormal n₀ B (y + s • v)) d = -1 := by
    intro s hs
    refine expost_exists_direction ?_ 1 (-1)
    rw [expostNormal_line, hv2, ← hn]
    have : expostDot n (expostRot n) = 0 := by
      simp only [expostDot, expostRot]
      ring
    rw [this, zero_add, mul_one]
    exact hs
  have hpt : ∀ (s : ℝ) (d : ℝ × ℝ), ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ expostOpenSquare ∧
      0 < expostDot (expostNormal r₀ C (x + δ • d)) v := by
    intro _ d
    have h1 := expost_small_pos hv1 (expostDot (C d) v)
    obtain ⟨δ, h2, h3, h4⟩ := ((expost_eventually_right (expostOpenSquare_line hx d)).and
      ((expost_eventually_right h1).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))).exists
    exact ⟨δ, h4, h2, by rwa [expostNormal_line]⟩
  refine expost_critical_of_line hq' hy hx (d := v) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hy v), self_mem_nhdsWithin]
      with s hs hs0
    have hs0' : 0 < s := hs0
    obtain ⟨d, hd1, hd2⟩ := hdir s hs0'.ne'
    obtain ⟨δ, hδ, hz, hzv⟩ := hpt s d
    have h1 : q (x + δ • d) y := (h _ hz).1 (by
      rw [add_sub_cancel_left, expostDot_smul, ← hn, hd1]
      linarith)
    have h2 : q (x + δ • d) (y + s • v) := by
      by_contra h2
      have h3 := hq' _ hz y hy _ hs h1 h2
      rw [expostDot_line] at h3
      nlinarith [mul_pos hs0' hzv]
    by_contra h4
    have h5 := hq _ hs _ hz x hx h2 h4
    rw [expostDot_line, hd2] at h5
    linarith
  · filter_upwards [nhdsWithin_le_nhds (expostOpenSquare_line hy (-v)), self_mem_nhdsWithin]
      with s hs hs0 h4
    have hs0' : 0 < s := hs0
    have e : y + s • -v = y + (-s) • v := by rw [smul_neg, neg_smul]
    rw [e] at hs h4
    obtain ⟨d, hd1, hd2⟩ := hdir (-s) (neg_ne_zero.2 hs0'.ne')
    obtain ⟨δ, hδ, hz, hzv⟩ := hpt s (-d)
    have hneg : ∀ m : ℝ × ℝ, expostDot m (-d) = -expostDot m d := by
      intro m
      simp only [expostDot, Prod.fst_neg, Prod.snd_neg]
      ring
    have h1 : ¬ q (x + δ • -d) y := (h _ hz).2 (by
      rw [add_sub_cancel_left, expostDot_smul, ← hn, hneg, hd1]
      linarith)
    have h2 : ¬ q (x + δ • -d) (y + (-s) • v) := by
      intro h2
      have h3 := hq' _ hz _ hs y hy h2 h1
      rw [expostDot_line] at h3
      nlinarith [mul_pos hs0' hzv]
    have h5 := hq _ hs x hx _ hz h4 h2
    rw [expostDot_line, hneg, hd2] at h5
    linarith

/-- The sign condition for constancy: at all signals the number `(B Y) ⬝ X` and the number
`(C X) ⬝ Y` have opposite signs, where `X` is a direction in which agent 1 is indifferent, given the
signal `y` of agent 2, and `Y` a direction in which agent 2 is indifferent, given `x`. -/
def IsExPostTwisted (n₀ r₀ : ℝ × ℝ) (B C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) : Prop :=
  ∀ x ∈ expostOpenSquare, ∀ y ∈ expostOpenSquare,
    expostDot (B (expostRot (expostNormal r₀ C x))) (expostRot (expostNormal n₀ B y)) *
      expostDot (C (expostRot (expostNormal n₀ B y))) (expostRot (expostNormal r₀ C x)) < 0

/-- Under the sign condition no signal is critical. -/
theorem expost_no_critical (hs : IsExPostTwisted n₀ r₀ B C)
    (hq : IsExPostMonotone (expostNormal n₀ B) q)
    (hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y) {x y : ℝ × ℝ}
    (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare) :
    ¬ IsExPostCritical (expostNormal n₀ B) q x y := by
  intro h
  have hrot : ∀ m : ℝ × ℝ, expostDot m (expostRot m) = 0 := by
    intro m
    simp only [expostDot, expostRot]
    ring
  obtain ⟨l, hx1, hl⟩ := ((expost_eventually_right (expostOpenSquare_line hx
    (expostRot (expostNormal n₀ B y)))).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hl' : 0 < l := hl
  set X := expostRot (expostNormal n₀ B y) with hX
  -- `x + l X` is critical at `y` as well
  have h1 : IsExPostCritical (expostNormal n₀ B) q (x + l • X) y := by
    intro z hz
    have e : expostDot (expostNormal n₀ B y) (z - (x + l • X)) =
        expostDot (expostNormal n₀ B y) (z - x) := by
      rw [expostDot_sub, expostDot_line, hX, hrot, expostDot_sub]
      ring
    rw [e]
    exact h z hz
  obtain ⟨p, hy1, hp⟩ := ((expost_eventually_right (expostOpenSquare_line hy
    (expostRot (expostNormal r₀ C (x + l • X))))).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hp' : 0 < p := hp
  have hs1 := hs _ hx1 y hy
  have hs0 := hs _ hx y hy
  have hγ := (mul_ne_zero_iff.1 hs1.ne).2
  have h2 := expost_critical_transport hq hq' hx1 hy h1 hp' hy1 hγ
  have h3 := expost_critical_swap hq hq' hx hy h (mul_ne_zero_iff.1 hs0.ne).1
  rw [← hX] at hs1
  set Y := expostRot (expostNormal r₀ C (x + l • X)) with hY
  -- the relative utilities at the profile `(x, y + p Y)`
  have e1 : expostDot (expostNormal n₀ B (y + p • Y)) (x - (x + l • X)) =
      -(l * p) * expostDot (B Y) X := by
    have : x - (x + l • X) = (-l) • X := by rw [sub_add_cancel_left, neg_smul]
    rw [this, expostDot_smul, expostNormal_line, hX, hrot]
    ring
  have e2 : expostDot (expostNormal r₀ C x) (y + p • Y - y) = -(l * p) * expostDot (C X) Y := by
    have h4 := expostNormal_line r₀ C x X Y l
    rw [show expostDot (expostNormal r₀ C (x + l • X)) Y = 0 from hrot _] at h4
    rw [add_sub_cancel_left, expostDot_smul]
    have : expostDot (expostNormal r₀ C x) Y = -(l * expostDot (C X) Y) := by linarith
    rw [this]
    ring
  have hlp := mul_pos hl' hp'
  rcases mul_neg_iff.1 hs1 with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · exact (h2 x hx).2 (by rw [e1]; nlinarith) ((h3 _ hy1).1 (by rw [e2]; nlinarith))
  · exact (h3 _ hy1).2 (by rw [e2]; nlinarith) ((h2 x hx).1 (by rw [e1]; nlinarith))

/-- **Only constant rules are ex post incentive-compatible** (Börgers, p. 162, the finding of
Jehiel, Meyer-ter-Vehn, Moldovanu and Zame, for an explicit class of utility functions). Two agents
with signals in the open square, two alternatives `True` and `False`; the relative utilities of the
agents are `(n₀ + B y) ⬝ x` and `(r₀ + C x) ⬝ y`. Under the sign condition `IsExPostTwisted`, the
rule of every ex post incentive-compatible mechanism, with arbitrary transfers, is constant. -/
theorem claim_9_4_only_constant (hs : IsExPostTwisted n₀ r₀ B C)
    {v : Fin 2 → Prop → (Fin 2 → expostOpenSquare) → ℝ}
    (hv0 : ∀ θ, v 0 True θ - v 0 False θ = expostDot (expostNormal n₀ B (θ 1)) (θ 0))
    (hv1 : ∀ θ, v 1 True θ - v 1 False θ = expostDot (expostNormal r₀ C (θ 0)) (θ 1))
    {f : (Fin 2 → expostOpenSquare) → Prop} {t : Fin 2 → (Fin 2 → expostOpenSquare) → ℝ}
    (h : IsExPostIC (Θ := fun _ => expostOpenSquare) v f t) : ∀ θ θ', f θ = f θ' := by
  classical
  let q : ℝ × ℝ → ℝ × ℝ → Prop := fun x y =>
    ∃ (hx : x ∈ expostOpenSquare) (hy : y ∈ expostOpenSquare), f ![⟨x, hx⟩, ⟨y, hy⟩]
  have hqf : ∀ θ, q (θ 0) (θ 1) ↔ f θ := by
    intro θ
    have e : ![(⟨θ 0, (θ 0).2⟩ : expostOpenSquare), ⟨θ 1, (θ 1).2⟩] = θ := by
      funext i
      fin_cases i <;> rfl
    exact ⟨fun ⟨_, _, h⟩ => e ▸ h, fun h => ⟨(θ 0).2, (θ 1).2, e.symm ▸ h⟩⟩
  -- monotonicity in the signal of one agent
  have key : ∀ (i : Fin 2) (θ : Fin 2 → expostOpenSquare) (y : expostOpenSquare), f θ →
      ¬ f (update θ i y) → v i True (update θ i y) - v i False (update θ i y) ≤
        v i True θ - v i False θ := by
    intro i θ y h1 h2
    have h3 := h i θ y
    have h4 := h i (update θ i y) (θ i)
    rw [update_idem, update_eq_self] at h4
    unfold expostPayoff at h3 h4
    rw [eq_true h1, eq_false h2] at h3 h4
    linarith
  have hq : IsExPostMonotone (expostNormal n₀ B) q := by
    rintro y hy u hu u' hu' ⟨_, _, h1⟩ h2
    have h3 := key 0 ![⟨u, hu⟩, ⟨y, hy⟩] ⟨u', hu'⟩ h1
    have e : update ![(⟨u, hu⟩ : expostOpenSquare), ⟨y, hy⟩] 0 ⟨u', hu'⟩ =
        ![⟨u', hu'⟩, ⟨y, hy⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e, hv0, hv0] at h3
    exact h3 fun h4 => h2 ⟨hu', hy, h4⟩
  have hq' : IsExPostMonotone (expostNormal r₀ C) fun y x => q x y := by
    rintro x hx u hu u' hu' ⟨_, _, h1⟩ h2
    have h3 := key 1 ![⟨x, hx⟩, ⟨u, hu⟩] ⟨u', hu'⟩ h1
    have e : update ![(⟨x, hx⟩ : expostOpenSquare), ⟨u, hu⟩] 1 ⟨u', hu'⟩ =
        ![⟨x, hx⟩, ⟨u', hu'⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [e, hv1, hv1] at h3
    exact h3 fun h4 => h2 ⟨hx, hu', h4⟩
  have hs' : IsExPostTwisted r₀ n₀ C B := fun y hy x hx => by
    rw [mul_comm]
    exact hs x hx y hy
  -- constancy in each argument
  have c1 : ∀ y ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
      q u y → q u' y := by
    intro y hy u hu u' hu' h1
    by_contra h2
    obtain ⟨x, hx, hc⟩ := expost_exists_critical hq hy hu hu' h1 h2
    exact expost_no_critical hs hq hq' hx hy hc
  have c2 : ∀ x ∈ expostOpenSquare, ∀ u ∈ expostOpenSquare, ∀ u' ∈ expostOpenSquare,
      q x u → q x u' := by
    intro x hx u hu u' hu' h1
    by_contra h2
    obtain ⟨y, hy, hc⟩ := expost_exists_critical hq' hx hu hu' h1 h2
    exact expost_no_critical hs' hq' hq hy hx hc
  have c3 : ∀ θ θ', f θ → f θ' := fun θ θ' h1 => (hqf θ').1
    (c2 _ (θ' 0).2 _ (θ 1).2 _ (θ' 1).2 (c1 _ (θ 1).2 _ (θ 0).2 _ (θ' 0).2 ((hqf θ).2 h1)))
  exact fun θ θ' => propext ⟨c3 θ θ', c3 θ' θ⟩

/-- The utilities of the instance: from the alternative `True` agent 1 has `x₁ + x₂ y₁` and agent 2
has `y₁ + y₂ (1 + x₂)`; from `False` both have zero. -/
noncomputable def expostTwistedUtility (i : Fin 2) (o : Prop)
    (θ : Fin 2 → expostOpenSquare) : ℝ :=
  open Classical in if o then (if i = 0 then (θ 0).1.1 + (θ 0).1.2 * (θ 1).1.1 else
    (θ 1).1.1 + (θ 1).1.2 * (1 + (θ 0).1.2)) else 0

/-- **An instance of `claim_9_4_only_constant`** (Börgers, p. 162): if the utilities from `a` are
`x₁ + x₂ y₁` and `y₁ + y₂ (1 + x₂)` and those from `b` are zero, then no matter which transfers are
used, only constant rules are ex post incentive-compatible. -/
theorem claim_9_4_only_constant_instance {f : (Fin 2 → expostOpenSquare) → Prop}
    {t : Fin 2 → (Fin 2 → expostOpenSquare) → ℝ}
    (h : IsExPostIC (Θ := fun _ => expostOpenSquare) expostTwistedUtility f t) :
    ∀ θ θ', f θ = f θ' := by
  let B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.inr ℝ ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)
  let C : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.inr ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ)
  have hB : ∀ z, B z = (0, z.1) := fun _ => rfl
  have hC : ∀ z, C z = (0, z.2) := fun _ => rfl
  refine claim_9_4_only_constant (n₀ := (1, 0)) (r₀ := (1, 1)) (B := B) (C := C) ?_ ?_ ?_ h
  · rintro x ⟨-, hx, -⟩ y -
    simp only [expostDot, expostRot, expostNormal, hB, hC, Prod.fst_add, Prod.snd_add]
    have : 0 < x.2 := hx
    linarith
  · intro θ
    simp only [expostTwistedUtility, expostDot, expostNormal, hB, Prod.fst_add, Prod.snd_add,
      ↓reduceIte]
    ring
  · intro θ
    simp only [expostTwistedUtility, expostDot, expostNormal, hC, Prod.fst_add, Prod.snd_add,
      ↓reduceIte, one_ne_zero]
    ring

end Borgers.VotingInterdependence
