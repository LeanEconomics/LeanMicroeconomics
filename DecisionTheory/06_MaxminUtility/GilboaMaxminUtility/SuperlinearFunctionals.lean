/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.Priors
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Superlinear functionals are minimal expected values

The analytic part of Theorem 9 (Gilboa, *Theory of Decision under Uncertainty*, p. 229), which the
book only cites from Gilboa and Schmeidler (1989). A functional on functions on the finite set `S`
that is monotone, positively homogeneous, superadditive and normalized on the constants `1` and
`-1` is the minimal expected value over a closed convex set of probabilities, and conversely.
The set consists of the probabilities whose expected values are never below the functional. At
every function some of them attains it, by the theorem of Hahn and Banach.
-/

namespace Gilboa.MaxminUtility

open Gilboa.ChoquetUtility

variable {S : Type*} [Fintype S]

/-- A **normalized superlinear functional** on functions on `S`. -/
structure IsSuperlinear (J : (S → ℝ) → ℝ) : Prop where
  mono : ∀ φ ψ : S → ℝ, (∀ s, φ s ≤ ψ s) → J φ ≤ J ψ
  smul : ∀ (a : ℝ) (φ : S → ℝ), 0 < a → J (a • φ) = a * J φ
  add : ∀ φ ψ : S → ℝ, J φ + J ψ ≤ J (φ + ψ)
  one : J (fun _ => 1) = 1
  neg_one : J (fun _ => -1) = -1

omit [Fintype S] in
theorem IsSuperlinear.zero {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) : J 0 = 0 := by
  have := h.smul 2 0 two_pos
  rw [smul_zero] at this
  linarith

/-- The set of priors of a functional: the probabilities whose expected values are never below
the functional. -/
def priorsOf (J : (S → ℝ) → ℝ) : Set (S → ℝ) :=
  {p | IsProbVector p ∧ ∀ φ, J φ ≤ priorMean p φ}

/-- A supporting probability exists at every function (Hahn-Banach). -/
theorem IsSuperlinear.exists_prior {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) (φ₀ : S → ℝ) :
    ∃ p ∈ priorsOf J, priorMean p φ₀ = J φ₀ := by
  classical
  -- a linear functional `g ≥ J` with equality at `φ₀`
  obtain ⟨g, hg, hg0⟩ : ∃ g : (S → ℝ) →ₗ[ℝ] ℝ, (∀ φ, J φ ≤ g φ) ∧ g φ₀ = J φ₀ := by
    let N : (S → ℝ) → ℝ := fun φ => -J (-φ)
    have hN1 : ∀ c : ℝ, 0 < c → ∀ φ, N (c • φ) = c * N φ := fun c hc φ => by
      simp only [N]
      rw [← smul_neg, h.smul c _ hc]
      ring
    have hN2 : ∀ φ ψ, N (φ + ψ) ≤ N φ + N ψ := fun φ ψ => by
      simp only [N]
      have := h.add (-φ) (-ψ)
      rw [neg_add]
      linarith
    have hback : ∀ g : (S → ℝ) →ₗ[ℝ] ℝ, (∀ φ, g φ ≤ N φ) → ∀ φ, J φ ≤ g φ := fun g hg φ => by
      have := hg (-φ)
      simp only [N, neg_neg, map_neg] at this
      linarith
    by_cases h0 : φ₀ = 0
    · obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⊥ : (S → ℝ) →ₗ.[ℝ] ℝ) N hN1 hN2
        fun x => by
          have hx : (x : S → ℝ) = 0 := (Submodule.mem_bot ℝ).1 x.2
          have hx' : x = 0 := Subtype.ext hx
          rw [hx', LinearPMap.map_zero]
          simp [N, h.zero]
      refine ⟨g, hback g hg, ?_⟩
      rw [h0, map_zero, h.zero]
    · obtain ⟨g, hg1, hg⟩ := exists_extension_of_le_sublinear
        (LinearPMap.mkSpanSingleton φ₀ (J φ₀) h0) N hN1 hN2 fun x => by
          obtain ⟨x, hx⟩ := x
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
          rw [LinearPMap.mkSpanSingleton'_apply]
          simp only [N, smul_eq_mul, RingHom.id_apply]
          rcases lt_trichotomy t 0 with ht | rfl | ht
          · rw [← neg_smul, h.smul (-t) _ (neg_pos.2 ht)]
            linarith
          · simp [h.zero]
          · have h1 := h.add (t • φ₀) (-(t • φ₀))
            rw [add_neg_cancel, h.zero, h.smul t _ ht] at h1
            linarith
      refine ⟨g, hback g hg, ?_⟩
      have h1 := hg1 ⟨φ₀, Submodule.mem_span_singleton_self φ₀⟩
      rwa [LinearPMap.mkSpanSingleton_apply] at h1
  obtain ⟨w, hw⟩ := exists_weights g
  have e : ∀ φ, g φ = priorMean w φ := fun φ => by
    rw [hw, priorMean]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  refine ⟨w, ⟨⟨fun s => ?_, le_antisymm ?_ ?_⟩, fun φ => by rw [← e]; exact hg φ⟩,
    by rw [← e, hg0]⟩
  · have h1 := (h.mono 0 (Pi.single s 1) fun t => by
      rw [Pi.single_apply, Pi.zero_apply]
      split_ifs <;> norm_num).trans (hg _)
    rw [h.zero, hw] at h1
    simpa [Pi.single_apply] using h1
  · have h1 := hg fun _ => -1
    rw [h.neg_one, hw] at h1
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib] at h1
    linarith
  · have h1 := hg fun _ => 1
    rw [h.one, hw] at h1
    simpa using h1

/-- **A normalized superlinear functional is a minimal expected value** over a closed convex set
of probabilities. -/
theorem IsSuperlinear.eq_minExp {J : (S → ℝ) → ℝ} (h : IsSuperlinear J) :
    IsPriorSet (priorsOf J) ∧ Convex ℝ (priorsOf J) ∧ ∀ φ, J φ = minExp (priorsOf J) φ := by
  have hne : (priorsOf J).Nonempty := by
    obtain ⟨p, hp, -⟩ := h.exists_prior 0
    exact ⟨p, hp⟩
  have hprob : ∀ p ∈ priorsOf J, IsProbVector p := fun p hp => hp.1
  have e : priorsOf J = {p | IsProbVector p} ∩ ⋂ φ, {p | J φ ≤ priorMean p φ} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  refine ⟨⟨hne, ?_, hprob⟩, ?_, fun φ => le_antisymm (le_minExp hne fun p hp => hp.2 φ) ?_⟩
  · rw [e]
    exact isClosed_isProbVector.inter
      (isClosed_iInter fun φ => isClosed_le continuous_const (priorMean_continuous φ))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
    refine ⟨isProbVector_combo hp hq ha hb hab, fun φ => ?_⟩
    rw [priorMean_combo]
    have h1 := mul_le_mul_of_nonneg_left (hp' φ) ha
    have h2 := mul_le_mul_of_nonneg_left (hq' φ) hb
    have h3 : J φ = a * J φ + b * J φ := by rw [← add_mul, hab, one_mul]
    linarith
  · obtain ⟨p, hp, hpe⟩ := h.exists_prior φ
    rw [← hpe]
    exact minExp_le hprob φ hp

/-- Every minimal expected value is a normalized superlinear functional. -/
theorem minExp_isSuperlinear {C : Set (S → ℝ)} (h : IsPriorSet C) : IsSuperlinear (minExp C) :=
  ⟨fun _ _ => minExp_mono h, fun _ φ ha => minExp_smul h φ ha.le, minExp_superadditive h,
    minExp_const h 1, minExp_const h (-1)⟩

/-- **Superlinear functionals and closed convex sets of priors correspond to each other**: the
functional is normalized and superlinear iff it is the minimal expected value over a closed convex
set of priors, and this set is unique. -/
theorem superlinear_iff_existsUnique {J : (S → ℝ) → ℝ} : IsSuperlinear J ↔
    ∃! C : Set (S → ℝ), (IsPriorSet C ∧ Convex ℝ C) ∧ ∀ φ, J φ = minExp C φ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h.eq_minExp
    exact ⟨_, ⟨⟨h1, h2⟩, h3⟩, fun D ⟨⟨d1, d2⟩, d3⟩ =>
      eq_of_minExp_eq d1 d2 h1 h2 fun φ => by rw [← d3, h3]⟩
  · rintro ⟨C, ⟨⟨h1, -⟩, h3⟩, -⟩
    rw [show J = minExp C from funext h3]
    exact minExp_isSuperlinear h1

end Gilboa.MaxminUtility
