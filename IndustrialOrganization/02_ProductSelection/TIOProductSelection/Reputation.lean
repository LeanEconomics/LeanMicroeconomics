/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymmetric information and reputation: the two-period model

Tirole, §2.6.2.2, pp. 123-125, with footnote 54 and Exercise 2.8 (Answers, p. 128).

Two periods, qualities `s ∈ {0, 1}` at unit costs `c₁ > c₀ ≥ 0`, identical consumers with per-period
utility `θs_t − p_t`, `θ > c₁`. The monopolist is honest (always high quality) with probability
`x₁ ∈ (0, 1)`, dishonest otherwise; the dishonest one supplies the low quality in period 2. If the
product is bought in period 1, the dishonest monopolist supplies the high quality with probability
`α`; consumers who observe the high quality hold the posterior `x₂ = x₁/(x₁ + (1 − x₁)α)` and pay
`θx₂` in period 2, so the dishonest monopolist's gain from high quality is
`δ·max(θx₂ − c₀, 0) − (c₁ − c₀)` (`repGain`).

* `claim_2_6_2_2_a`: if `c₁ − c₀ > δ(θ − c₀)` the low quality is dominant (`α = 0`) and the
first-period
  price is `θx₁`.
* `claim_2_6_2_2_b`: if `c₁ − c₀ < δ(θx₁ − c₀)` the unique equilibrium has `α = 1` (investment in
  reputation) and first-period price `θ`.
* `claim_2_6_2_2_c` and Exercise 2.8: if `δ(θ − c₀) > c₁ − c₀ > δ(θx₁ − c₀)` the unique equilibrium
has
  the dishonest monopolist randomise with
  `α = x₁[δ(θ − c₀) − (c₁ − c₀)]/((1 − x₁)(c₁ − c₀ + δc₀))`, the posterior solving
  `c₁ − c₀ = δ(θx₂ − c₀)`, and the price `θ[x₁ + (1 − x₁)α]`; `exercise_2_8_limit`: `α → 0` as `x₁
→ 0`.
* `claim_2_6_2_2_d`: the equilibrium probability is `α = min(1, max(0, α*))` in all three regimes,
and
  the first-period price decreases with the cost saving `c₁ − c₀`.
-/

namespace TIO.ProductSelection

/-- Posterior probability of honesty after observing high quality: `x₁/(x₁ + (1 − x₁)α)`. -/
noncomputable def repPosterior (x₁ α : ℝ) : ℝ := x₁ / (x₁ + (1 - x₁) * α)

/-- The dishonest monopolist's gain from supplying the high quality in period 1:
`δ·max(θx₂ − c₀, 0) − (c₁ − c₀)` (a low quality reveals dishonesty and yields `0` in period 2). -/
noncomputable def repGain (θ c₀ c₁ δ x₁ α : ℝ) : ℝ :=
  δ * max (θ * repPosterior x₁ α - c₀) 0 - (c₁ - c₀)

/-- An equilibrium mixing probability: `α ∈ [0, 1]`, and the dishonest monopolist mixes only when
indifferent. -/
def IsRepEq (θ c₀ c₁ δ x₁ α : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < repGain θ c₀ c₁ δ x₁ α → α = 1) ∧
    (repGain θ c₀ c₁ δ x₁ α < 0 → α = 0)

/-- The first-period price `E(θs₁) = θ[x₁ + (1 − x₁)α]`. -/
def repPrice (θ x₁ α : ℝ) : ℝ := θ * (x₁ + (1 - x₁) * α)

/-- The closed-form mixing probability of Exercise 2.8. -/
noncomputable def repAlpha (θ c₀ c₁ δ x₁ : ℝ) : ℝ :=
  x₁ * (δ * (θ - c₀) - (c₁ - c₀)) / ((1 - x₁) * (c₁ - c₀ + δ * c₀))

theorem repPosterior_mem {x₁ α : ℝ} (hx : 0 < x₁) (hx1 : x₁ < 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    x₁ ≤ repPosterior x₁ α ∧ repPosterior x₁ α ≤ 1 := by
  have hd : 0 < x₁ + (1 - x₁) * α := by nlinarith [hα.1]
  unfold repPosterior
  constructor
  · rw [le_div_iff₀ hd]
    have : x₁ + (1 - x₁) * α ≤ 1 := by nlinarith [hα.2, hα.1]
    exact mul_le_of_le_one_right hx.le this
  · rw [div_le_one hd]; nlinarith [hα.1]

/-- **Claim** (Tirole, §2.6.2.2, p. 125). If `c₁ − c₀ > δ(θ − c₀)` the dishonest monopolist has a
dominant strategy, the low quality in the first period: in every equilibrium `α = 0`, and the
first-period price is `θx₁`. -/
theorem claim_2_6_2_2_a {θ c₀ c₁ δ x₁ α : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 ≤ δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) (hdom : δ * (θ - c₀) < c₁ - c₀) :
    (∀ a ∈ Set.Icc (0 : ℝ) 1, repGain θ c₀ c₁ δ x₁ a < 0) ∧
      (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = 0) ∧ repPrice θ x₁ 0 = θ * x₁ := by
  have hbound : δ * max (θ - c₀) 0 < c₁ - c₀ := by
    rcases le_total c₀ θ with h | h
    · rw [max_eq_left (by linarith)]; exact hdom
    · rw [max_eq_right (by linarith), mul_zero]; linarith
  have hneg : ∀ a ∈ Set.Icc (0 : ℝ) 1, repGain θ c₀ c₁ δ x₁ a < 0 := by
    intro a ha
    have hp := (repPosterior_mem hx hx1 ha).2
    have hp0 : 0 ≤ repPosterior x₁ a := hx.le.trans (repPosterior_mem hx hx1 ha).1
    have : max (θ * repPosterior x₁ a - c₀) 0 ≤ max (θ - c₀) 0 := by
      rcases le_total 0 θ with h | h
      · exact max_le_max (by nlinarith) le_rfl
      · exact max_le (le_max_of_le_right (by nlinarith)) (le_max_right _ _)
    unfold repGain
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  refine ⟨hneg, ⟨fun h => h.2.2 (hneg α h.1), fun h => ?_⟩, by simp [repPrice]⟩
  subst h
  refine ⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h (not_lt.2 (hneg 0 ⟨le_rfl, zero_le_one⟩).le),
    fun _ => rfl⟩

/-- **Claim** (Tirole, §2.6.2.2, p. 125): investment in reputation. If `c₁ − c₀ < δ(θx₁ − c₀)` the
unique equilibrium has both types supply the high quality (`α = 1`): the posterior is still `x₁`,
consumers pay `θx₁` in period 2, which makes the high quality worthwhile; the first-period price
is `θ`. -/
theorem claim_2_6_2_2_b {θ c₀ c₁ δ x₁ α : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hx : 0 < x₁)
    (hx1 : x₁ < 1) (hpool : c₁ - c₀ < δ * (θ * x₁ - c₀)) :
    (∀ a ∈ Set.Icc (0 : ℝ) 1, 0 < repGain θ c₀ c₁ δ x₁ a) ∧
      (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = 1) ∧ repPrice θ x₁ 1 = θ ∧
      repPosterior x₁ 1 = x₁ := by
  have hpos : ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 < repGain θ c₀ c₁ δ x₁ a := by
    intro a ha
    have hp := (repPosterior_mem hx hx1 ha).1
    have : θ * x₁ - c₀ ≤ max (θ * repPosterior x₁ a - c₀) 0 :=
      le_max_of_le_left (by nlinarith)
    unfold repGain
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  refine ⟨hpos, ⟨fun h => h.2.1 (hpos α h.1), fun h => ?_⟩, by simp [repPrice],
    by simp [repPosterior]⟩
  subst h
  exact ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl,
    fun h => absurd h (not_lt.2 (hpos 1 ⟨zero_le_one, le_rfl⟩).le)⟩

/-- **Claim** (Tirole, §2.6.2.2, p. 125) and **Exercise 2.8** (Answers, p. 128). If
`δ(θ − c₀) > c₁ − c₀ > δ(θx₁ − c₀)`, the unique equilibrium has the dishonest monopolist randomise
between the high and the low quality: it chooses the high quality with probability
`α = x₁[δ(θ − c₀) − (c₁ − c₀)]/((1 − x₁)(c₁ − c₀ + δc₀)) ∈ (0, 1)`, the posterior `x₂` satisfying
the
indifference `c₁ − c₀ = δ(θx₂ − c₀)`; consumers pay `θ[x₁ + (1 − x₁)α]` in period 1. -/
theorem claim_2_6_2_2_c {θ c₀ c₁ δ x₁ α : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ < c₁) (hδ : 0 < δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) (hhi : c₁ - c₀ < δ * (θ - c₀))
    (hlo : δ * (θ * x₁ - c₀) < c₁ - c₀) :
    (IsRepEq θ c₀ c₁ δ x₁ α ↔ α = repAlpha θ c₀ c₁ δ x₁) ∧
      0 < repAlpha θ c₀ c₁ δ x₁ ∧ repAlpha θ c₀ c₁ δ x₁ < 1 ∧
      c₁ - c₀ = δ * (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) := by
  have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
  have hd : 0 < (1 - x₁) * (c₁ - c₀ + δ * c₀) := mul_pos (by linarith) hD
  have hθ : 0 < θ := by nlinarith
  have hA0 : 0 < repAlpha θ c₀ c₁ δ x₁ := div_pos (mul_pos hx (by linarith)) hd
  have hA1 : repAlpha θ c₀ c₁ δ x₁ < 1 := by
    unfold repAlpha
    rw [div_lt_one hd]
    nlinarith
  -- the posterior after high quality at `α*`
  have hpost : repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) = (c₁ - c₀ + δ * c₀) / (δ * θ) := by
    have h1x : 1 - x₁ ≠ 0 := by linarith
    have e1 : (1 - x₁) * repAlpha θ c₀ c₁ δ x₁ =
        x₁ * (δ * (θ - c₀) - (c₁ - c₀)) / (c₁ - c₀ + δ * c₀) := by
      unfold repAlpha
      rw [mul_div_assoc', div_eq_div_iff hd.ne' hD.ne']
      ring
    have e2 : x₁ + (1 - x₁) * repAlpha θ c₀ c₁ δ x₁ = x₁ * (δ * θ) / (c₁ - c₀ + δ * c₀) := by
      rw [e1, eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']
      ring
    unfold repPosterior
    rw [e2, div_div_eq_mul_div, mul_div_mul_left _ _ hx.ne']
  have hind : c₁ - c₀ = δ * (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) := by
    rw [hpost]; field_simp; ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hA0, hA1, hind⟩
  · obtain ⟨hmem, h1, h0⟩ := h
    -- `α = 0` would make the high quality strictly profitable, `α = 1` strictly unprofitable
    have hα0 : α ≠ 0 := by
      intro h'
      have : 0 < repGain θ c₀ c₁ δ x₁ α := by
        rw [h']
        simp only [repGain, repPosterior, mul_zero, add_zero, div_self hx.ne', mul_one]
        have : c₀ < θ := by
          by_contra hcon; push Not at hcon; nlinarith
        rw [max_eq_left (by linarith)]
        linarith
      have := h1 this
      linarith
    have hα1 : α ≠ 1 := by
      intro h'
      have : repGain θ c₀ c₁ δ x₁ α < 0 := by
        rw [h']
        simp only [repGain, repPosterior, mul_one]
        rw [show x₁ + (1 - x₁) = 1 by ring, div_one]
        rcases le_total (θ * x₁ - c₀) 0 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      have := h0 this
      linarith
    -- hence indifference
    have hg : repGain θ c₀ c₁ δ x₁ α = 0 := by
      rcases lt_trichotomy (repGain θ c₀ c₁ δ x₁ α) 0 with hl | he | hg
      · exact absurd (h0 hl) hα0
      · exact he
      · exact absurd (h1 hg) hα1
    have hαpos : 0 < α := lt_of_le_of_ne hmem.1 (Ne.symm hα0)
    have hden : 0 < x₁ + (1 - x₁) * α := by nlinarith [hmem.2]
    unfold repGain at hg
    have hmax : max (θ * repPosterior x₁ α - c₀) 0 = θ * repPosterior x₁ α - c₀ := by
      rcases le_total (θ * repPosterior x₁ α - c₀) 0 with hle | hle
      · rw [max_eq_right hle] at hg; linarith
      · exact max_eq_left hle
    rw [hmax] at hg
    unfold repPosterior at hg
    unfold repAlpha
    rw [eq_div_iff hd.ne']
    field_simp at hg
    nlinarith
  · subst h
    have hval : max (θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀) 0 = (c₁ - c₀) / δ := by
      have e : θ * repPosterior x₁ (repAlpha θ c₀ c₁ δ x₁) - c₀ = (c₁ - c₀) / δ := by
        rw [hind]; field_simp
      rw [e, max_eq_left (div_nonneg (by linarith) hδ.le)]
    have hg : repGain θ c₀ c₁ δ x₁ (repAlpha θ c₀ c₁ δ x₁) = 0 := by
      unfold repGain; rw [hval]; field_simp; ring
    refine ⟨⟨hA0.le, hA1.le⟩, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- **Exercise 2.8** (Tirole, p. 125): "note that `lim_{x₁→0} α = 0`. Interpret." When the initial
probability of honesty is small, the dishonest type cannot choose the high quality with
non-negligible probability: otherwise consumers would put most of the weight on him, lowering the
benefits from reputation. -/
theorem exercise_2_8_limit {θ c₀ c₁ δ : ℝ} (hD : 0 < c₁ - c₀ + δ * c₀) :
    Filter.Tendsto (repAlpha θ c₀ c₁ δ) (nhds 0) (nhds 0) := by
  have hc : ContinuousAt (repAlpha θ c₀ c₁ δ) 0 := by
    unfold repAlpha
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp only [sub_zero, one_mul]; exact hD.ne'
  have h0 : repAlpha θ c₀ c₁ δ 0 = 0 := by simp [repAlpha]
  have := hc.tendsto
  rwa [h0] at this

/-- The equilibrium probability `min(1, max(0, α*))` of the three regimes. -/
noncomputable def repAlphaClamp (θ c₀ c₁ δ x₁ : ℝ) : ℝ := min 1 (max 0 (repAlpha θ c₀ c₁ δ x₁))

/-- **Claim** (Tirole, §2.6.2.2, p. 125). Outside the borderline cases, the equilibrium probability
of high quality is `min(1, max(0, α*))` in all three regimes; as `α*` decreases with the cost saving
`c₁ − c₀ > 0`, the first-period price `θ[x₁ + (1 − x₁)α]` decreases with it: the higher the
incentive
to keep a reputation, the higher the first-period price. -/
theorem claim_2_6_2_2_d {θ c₀ δ x₁ : ℝ} (hθ : 0 < θ) (hc₀ : 0 ≤ c₀) (hδ : 0 < δ)
    (hx : 0 < x₁) (hx1 : x₁ < 1) :
    AntitoneOn (fun c₁ => repPrice θ x₁ (repAlphaClamp θ c₀ c₁ δ x₁)) (Set.Ioi c₀) ∧
      ∀ c₁ α, c₀ < c₁ → c₁ - c₀ ≠ δ * (θ - c₀) → c₁ - c₀ ≠ δ * (θ * x₁ - c₀) →
        IsRepEq θ c₀ c₁ δ x₁ α → α = repAlphaClamp θ c₀ c₁ δ x₁ := by
  have hx1' : 0 < 1 - x₁ := by linarith
  have hanti : AntitoneOn (fun c₁ => repAlpha θ c₀ c₁ δ x₁) (Set.Ioi c₀) := by
    intro a ha b hb hab
    simp only [repAlpha]
    have ha' : 0 < a - c₀ + δ * c₀ := by have := ha.out; nlinarith
    have hb' : 0 < b - c₀ + δ * c₀ := by have := hb.out; nlinarith
    rw [div_le_div_iff₀ (mul_pos hx1' hb') (mul_pos hx1' ha')]
    have key : x₁ * (δ * (θ - c₀) - (a - c₀)) * ((1 - x₁) * (b - c₀ + δ * c₀)) -
        x₁ * (δ * (θ - c₀) - (b - c₀)) * ((1 - x₁) * (a - c₀ + δ * c₀)) =
        x₁ * (1 - x₁) * (δ * θ) * (b - a) := by ring
    have : 0 ≤ x₁ * (1 - x₁) * (δ * θ) * (b - a) :=
      mul_nonneg (mul_nonneg (mul_pos hx hx1').le (mul_pos hδ hθ).le) (sub_nonneg.2 hab)
    linarith
  refine ⟨fun a ha b hb hab => ?_, fun c₁ α hc hne1 hne2 heq => ?_⟩
  · simp only [repPrice, repAlphaClamp]
    have := hanti ha hb hab
    have : min 1 (max 0 (repAlpha θ c₀ b δ x₁)) ≤ min 1 (max 0 (repAlpha θ c₀ a δ x₁)) :=
      min_le_min le_rfl (max_le_max le_rfl this)
    apply mul_le_mul_of_nonneg_left _ hθ.le
    linarith [mul_le_mul_of_nonneg_left this hx1'.le]
  · have hD : 0 < c₁ - c₀ + δ * c₀ := by nlinarith
    have hd : 0 < (1 - x₁) * (c₁ - c₀ + δ * c₀) := mul_pos hx1' hD
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · rcases lt_or_gt_of_ne hne2 with h2 | h2
      · -- `c₁ − c₀ < δ(θx₁ − c₀)`: `α = 1` and `α* ≥ 1`
        have := (claim_2_6_2_2_b hθ.le hδ.le hx hx1 h2).2.1.1 heq
        rw [this, repAlphaClamp, min_eq_left]
        apply le_max_of_le_right
        unfold repAlpha
        rw [le_div_iff₀ hd]
        have key : x₁ * (δ * (θ - c₀) - (c₁ - c₀)) - 1 * ((1 - x₁) * (c₁ - c₀ + δ * c₀)) =
            δ * (θ * x₁ - c₀) - (c₁ - c₀) := by ring
        linarith
      · -- the mixing regime
        have hcc := claim_2_6_2_2_c (α := α) hc₀ hc hδ hx hx1 h1 h2
        rw [hcc.1.1 heq, repAlphaClamp, max_eq_right hcc.2.1.le, min_eq_right hcc.2.2.1.le]
    · -- `c₁ − c₀ > δ(θ − c₀)`: `α = 0` and `α* ≤ 0`
      have := (claim_2_6_2_2_a (α := α) hc₀ hc hδ.le hx hx1 h1).2.1.1 heq
      rw [this, repAlphaClamp, max_eq_left, min_eq_right zero_le_one]
      unfold repAlpha
      apply div_nonpos_of_nonpos_of_nonneg _ hd.le
      nlinarith

end TIO.ProductSelection
