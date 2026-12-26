/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import MWGSocialChoice.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Euclidean rationalizable profiles: the two constructions

Chambers and Echenique, *Revealed Preference Theory*, §11.2.1, pp. 164-166: policy positions are
points of `ℝᵈ`, a voter with ideal point `y` ranks positions by their distance to `y`
(`MWG.SocialChoice.euclidPref y`), and a profile on an abstract set `X` is Euclidean rationalizable
when alternatives and ideal points can be placed in `ℝᵈ` accordingly.

This module has the "if" half of Theorem 11.6: every profile is rationalizable when
`d ≥ |X| - 1` (`rationalizable_of_card_alternatives`, with one placement of the alternatives for all
profiles) and when `d ≥ |N|` (`rationalizable_of_card_agents`).

Departures. The book places the alternatives of the first construction on the unit vectors of
`ℝᵈ⁺¹` and identifies a hyperplane with `ℝᵈ`; we place them at the origin and the unit vectors of
`ℝᵈ` (the book's version is `claim_11_2_simplex` and `claim_11_2_simplex_ideal_point`). The printed
ideal point has the wrong sign (`claim_11_2_simplex_ideal_point_printed_false`). For the second
construction the book uses the implicit function theorem; the same equation is quadratic along a
line, and the intermediate value theorem is enough (`claim_11_2_perturbation`).
-/

namespace CE.SocialChoice

open CE.Foundations

/-- The space `ℝᵈ` of policy positions with its Euclidean norm, p. 164. -/
abbrev PolicySpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {N X : Type*}

/-- A profile `R` of relations on `X` is Euclidean rationalizable in dimension `d`, p. 164: there
are a placement `ρ` (not necessarily one-to-one) and ideal points `y` such that agent `i` ranks
alternatives by the distance of their positions to `y i`. -/
def EuclideanRationalizable (d : ℕ) (R : N → X → X → Prop) : Prop :=
  ∃ (ρ : X → PolicySpace d) (y : N → PolicySpace d),
    ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z)

/-- Euclidean preferences compare squared distances. -/
theorem euclidPref_iff_sq {E : Type*} [NormedAddCommGroup E] (y a b : E) :
    MWG.SocialChoice.euclidPref y a b ↔ ‖a - y‖ ^ 2 ≤ ‖b - y‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- If squared distances are a constant minus a utility, the distance represents the preference. -/
theorem euclidPref_iff_of_sq {E : Type*} [NormedAddCommGroup E] {R : X → X → Prop} {u : X → ℝ}
    (hu : Represents u R) {ρ : X → E} {y : E} {c : ℝ} (h : ∀ x, ‖ρ x - y‖ ^ 2 = c - u x) (x z : X) :
    R x z ↔ MWG.SocialChoice.euclidPref y (ρ x) (ρ z) := by
  rw [euclidPref_iff_sq, h, h, hu x z]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Rationalizable profiles consist of preference relations. -/
theorem EuclideanRationalizable.isPreference {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) (i : N) : IsPreference (R i) := by
  obtain ⟨ρ, y, h⟩ := h
  refine ⟨fun x z => ?_, fun a b c hab hbc => ?_⟩
  · rw [h, h]
    exact le_total _ _
  · rw [h] at hab hbc ⊢
    exact le_trans hab hbc

/-- Restricting a rationalizable profile to some agents and alternatives, with repetitions allowed,
keeps it rationalizable. -/
theorem EuclideanRationalizable.comp {N' X' : Type*} {d : ℕ} {R : N → X → X → Prop}
    (h : EuclideanRationalizable d R) (g : N' → N) (f : X' → X) :
    EuclideanRationalizable d fun i x z => R (g i) (f x) (f z) := by
  obtain ⟨ρ, y, h⟩ := h
  exact ⟨fun x => ρ (f x), fun i => y (g i), fun i x z => h _ _ _⟩

/-! ### At most `d + 1` alternatives -/

/-- Expansion of the squared distance. -/
theorem euclidean_dist_sq {d : ℕ} (a y : PolicySpace d) :
    ‖a - y‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a y + ‖y‖ ^ 2 := norm_sub_sq_real a y

/-- At most `d + 1` alternatives can be placed in `ℝᵈ` once and for all: whatever the utility `u`,
some ideal point has squared distances equal to a constant minus `u`. -/
theorem euclidean_common_placement [Fintype X] {d : ℕ} (h : Fintype.card X ≤ d + 1) :
    ∃ ρ : X → PolicySpace d, ∀ u : X → ℝ, ∃ (y : PolicySpace d) (c : ℝ),
      ∀ x, ‖ρ x - y‖ ^ 2 = c - u x := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, fun u => ⟨0, 0, fun x => (hX.false x).elim⟩⟩
  have hc : Fintype.card {x : X // x ≠ x₀} ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    lia
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun x => if hx : x = x₀ then 0 else EuclideanSpace.single (g ⟨x, hx⟩) 1, fun u => ?_⟩
  let y : PolicySpace d := WithLp.toLp 2
    (Function.extend g (fun x => (u x - u x₀ + 1) / 2) 0)
  refine ⟨y, ‖y‖ ^ 2 + u x₀, fun x => ?_⟩
  rw [euclidean_dist_sq]
  by_cases hx : x = x₀
  · simp only [hx, ↓reduceDIte, norm_zero, inner_zero_left]
    ring
  · have hy : y (g ⟨x, hx⟩) = (u x - u x₀ + 1) / 2 :=
      g.injective.extend_apply (fun x => (u x - u x₀ + 1) / 2) 0 ⟨x, hx⟩
    simp only [hx, ↓reduceDIte, PiLp.norm_single, EuclideanSpace.inner_single_left,
      map_one, one_mul, norm_one, hy]
    ring

/-- **Theorem 11.6**, "if" with `d ≥ |X| - 1` (Chambers-Echenique, p. 165), for any set of agents:
one placement of the alternatives serves every profile of preference relations. -/
theorem rationalizable_of_card_alternatives [Fintype X] {d : ℕ} (h : Fintype.card X - 1 ≤ d) :
    ∃ ρ : X → PolicySpace d, ∀ R : N → X → X → Prop, (∀ i, IsPreference (R i)) →
      ∃ y : N → PolicySpace d,
        ∀ i x z, R i x z ↔ MWG.SocialChoice.euclidPref (y i) (ρ x) (ρ z) := by
  obtain ⟨ρ, hρ⟩ := euclidean_common_placement (X := X) (d := d) (by lia)
  refine ⟨ρ, fun R hR => ?_⟩
  choose u hu using fun i => theorem_1_1_countable (hR i)
  choose y c hy using fun i => hρ (u i)
  exact ⟨y, fun i => euclidPref_iff_of_sq (hu i) (hy i)⟩

/-- In the simplex construction of p. 165, the unit vector `1ₘ` is weakly closer than `1ₗ` to `y`
iff `yₘ ≥ yₗ`, and strictly closer iff `yₘ > yₗ`. -/
theorem claim_11_2_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (y : EuclideanSpace ℝ ι)
    (m l : ι) :
    (‖EuclideanSpace.single m (1 : ℝ) - y‖ ≤ ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔ y l ≤ y m) ∧
    (‖EuclideanSpace.single m (1 : ℝ) - y‖ < ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔
      y l < y m) := by
  have key : ∀ m l : ι,
      (‖EuclideanSpace.single m (1 : ℝ) - y‖ ≤ ‖EuclideanSpace.single l (1 : ℝ) - y‖ ↔
        y l ≤ y m) := by
    intro m l
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
    simp only [PiLp.norm_single, EuclideanSpace.inner_single_left, map_one, one_mul, norm_one]
    constructor <;> intro h <;> linarith
  exact ⟨key m l, by rw [← not_le, ← not_le, key l m]⟩

/-- The corrected ideal point of p. 165: with `yₗ = α (u l + λ)` and `α > 0`, the preference with
utility `u` is the Euclidean one. Suitable `λ > 0` and `α` put `y` in the simplex. -/
theorem claim_11_2_simplex_ideal_point {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (u : ι → ℝ) : ∃ α lam : ℝ, 0 < α ∧ 0 < lam ∧ (∀ l, 0 < α * (u l + lam)) ∧
      ∑ l, α * (u l + lam) = 1 ∧
      ∀ m l, u l ≤ u m ↔ MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  let lam : ℝ := ∑ l, |u l| + 1
  have hl : ∀ l, 0 < u l + lam := fun l => by
    have h1 : |u l| ≤ ∑ l, |u l| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (u i)) (Finset.mem_univ l)
    have h2 := neg_abs_le (u l)
    simp only [lam]
    linarith
  have hS : 0 < ∑ l, (u l + lam) := Finset.sum_pos (fun l _ => hl l) Finset.univ_nonempty
  refine ⟨(∑ l, (u l + lam))⁻¹, lam, inv_pos.2 hS, ?_, fun l => mul_pos (inv_pos.2 hS) (hl l),
    ?_, fun m l => ?_⟩
  · have : 0 ≤ ∑ l, |u l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    simp only [lam]
    linarith
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  · refine Iff.trans ?_ (claim_11_2_simplex _ m l).1.symm
    simp only [mul_le_mul_iff_right₀ (inv_pos.2 hS), add_le_add_iff_right]

/-- The ideal point printed on p. 165, `yₗ = α (-u l + λ)`, ranks the alternatives in the opposite
way, whatever `α > 0` and `λ`. -/
theorem claim_11_2_simplex_ideal_point_reversed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {α : ℝ} (hα : 0 < α) (lam : ℝ) (m l : ι) :
    MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (-u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) ↔ u m ≤ u l := by
  refine (claim_11_2_simplex _ m l).1.trans ?_
  simp only [mul_le_mul_iff_right₀ hα, add_le_add_iff_right, neg_le_neg_iff]

/-- With two alternatives and utility `(1, 0)` no choice of `α > 0` and `λ` makes the ideal point
printed on p. 165 represent the preference. -/
theorem claim_11_2_simplex_ideal_point_printed_false :
    ∃ u : Fin 2 → ℝ, ∀ α lam : ℝ, 0 < α →
      ¬ ∀ m l, u l ≤ u m ↔ MWG.SocialChoice.euclidPref (WithLp.toLp 2 fun l => α * (-u l + lam))
        (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  refine ⟨![1, 0], fun α lam hα h => ?_⟩
  have := (h 0 1).trans (claim_11_2_simplex_ideal_point_reversed _ hα lam 0 1)
  norm_num at this

/-! ### At most `d` agents -/

/-- The perturbation argument of pp. 165-166 without the implicit function theorem: for some
`α > 0` every alternative has a point `z = ρ x` that solves `-α (z · z) + zᵢ = uᵢ x` for all `i`. -/
theorem claim_11_2_perturbation [Finite X] {d : ℕ} (u : Fin d → X → ℝ) :
    ∃ α : ℝ, 0 < α ∧ ∃ ρ : X → PolicySpace d, ∀ i x, -α * ‖ρ x‖ ^ 2 + ρ x i = u i x := by
  have := Fintype.ofFinite X
  let B : ℝ := 1 + ∑ x, ∑ i, (u i x + 1) ^ 2
  have hS : ∀ x, ∑ i, (u i x + 1) ^ 2 ≤ B := fun x => by
    have h := Finset.single_le_sum (f := fun x => ∑ i, (u i x + 1) ^ 2)
      (fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ x)
    simp only [B]
    linarith
  have hB : 0 < B := by
    have : 0 ≤ ∑ x, ∑ i, (u i x + 1) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [B]
    linarith
  have hex : ∀ x, ∃ t : ℝ, B⁻¹ * ∑ i, (u i x + t) ^ 2 = t := by
    intro x
    have hf : ContinuousOn (fun t : ℝ => t - B⁻¹ * ∑ i, (u i x + t) ^ 2) (Set.Icc 0 1) := by
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) - B⁻¹ * ∑ i, (u i x + 0) ^ 2)
        (1 - B⁻¹ * ∑ i, (u i x + 1) ^ 2) := by
      constructor
      · have : 0 ≤ B⁻¹ * ∑ i, (u i x + 0) ^ 2 :=
          mul_nonneg (inv_pos.2 hB).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
        linarith
      · have := mul_le_mul_of_nonneg_left (hS x) (inv_pos.2 hB).le
        rw [inv_mul_cancel₀ hB.ne'] at this
        linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hf h0
    exact ⟨t, by simp only at ht; linarith⟩
  choose t ht using hex
  refine ⟨B⁻¹, inv_pos.2 hB, fun x => WithLp.toLp 2 fun i => u i x + t x, fun i x => ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination -ht x

/-- For `α > 0` the function `z ↦ -α (z · z) + zᵢ` represents the Euclidean preference with ideal
point `1ᵢ / (2 α)`, p. 166. -/
theorem claim_11_2_quadratic_euclidean {d : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin d) :
    Represents (fun z : PolicySpace d => -α * ‖z‖ ^ 2 + z i)
      (MWG.SocialChoice.euclidPref (EuclideanSpace.single i (1 / (2 * α)))) := by
  intro a b
  rw [euclidPref_iff_sq, euclidean_dist_sq, euclidean_dist_sq]
  simp only [EuclideanSpace.inner_single_right, conj_trivial]
  have h : ∀ s : ℝ, 2 * (1 / (2 * α) * s) = α⁻¹ * s := fun s => by field_simp
  rw [h, h, ← mul_le_mul_iff_right₀ hα]
  have h2 : ∀ s t : ℝ, α * (s - α⁻¹ * t + ‖EuclideanSpace.single i (1 / (2 * α))‖ ^ 2) =
      α * s - t + α * ‖EuclideanSpace.single i (1 / (2 * α))‖ ^ 2 := fun s t => by field_simp
  rw [h2, h2]
  constructor <;> intro h <;> linarith

/-- **Theorem 11.6**, "if" with `d ≥ |N|` (Chambers-Echenique, pp. 165-166). -/
theorem rationalizable_of_card_agents [Finite X] [Fintype N] {d : ℕ} (h : Fintype.card N ≤ d)
    (R : N → X → X → Prop) (hR : ∀ i, IsPreference (R i)) : EuclideanRationalizable d R := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin d).symm)
  choose u hu using fun i => theorem_1_1_countable (hR i)
  obtain ⟨α, hα, ρ, hρ⟩ := claim_11_2_perturbation (Function.extend e u 0)
  refine ⟨ρ, fun i => EuclideanSpace.single (e i) (1 / (2 * α)), fun i x z => ?_⟩
  refine Iff.trans ?_ (claim_11_2_quadratic_euclidean hα (e i) (ρ x) (ρ z)).symm
  simp only [hρ, e.injective.extend_apply]
  exact hu i x z

/-- **Theorem 11.6**, the "if" half: no profile of preference relations refutes the Euclidean model
in dimension `d ≥ min (|X| - 1) |N|`. -/
theorem theorem_11_6_sufficiency [Fintype X] [Fintype N] {d : ℕ}
    (h : min (Fintype.card X - 1) (Fintype.card N) ≤ d) (R : N → X → X → Prop)
    (hR : ∀ i, IsPreference (R i)) : EuclideanRationalizable d R := by
  rcases min_le_iff.1 h with h | h
  · obtain ⟨ρ, hρ⟩ := rationalizable_of_card_alternatives (N := N) h
    exact ⟨ρ, hρ R hR⟩
  · exact rationalizable_of_card_agents h R hR

end CE.SocialChoice
