/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.GeneralSupport

/-!
# Representing finite support functions on all prices

Kreps, Proposition 9.20c, pp. 217–218. The separation argument below adapts
`ClassicalDemand.integ_exists_supergradient` from the positive orthant to the
whole space. Its supporting functional and compact representation are derived.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- A continuous concave function on the whole space has a supergradient at every point. -/
theorem global_exists_supergradient {E : (Fin k → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ E)
    (hcont : Continuous E) (p : Fin k → ℝ) :
    ∃ g : Fin k → ℝ, ∀ q, E q ≤ E p + g ⬝ᵥ (q - p) := by
  set S : Set ((Fin k → ℝ) × ℝ) := {z | z.2 < E z.1} with hS
  have hSc : Convex ℝ S := by
    intro z hz z' hz' a b ha hb hab
    change z.2 < E z.1 at hz
    change z'.2 < E z'.1 at hz'
    change (a • z + b • z').2 < E (a • z + b • z').1
    have hconc := hc.2 (Set.mem_univ z.1) (Set.mem_univ z'.1) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc ⊢
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [hz, hz', mul_lt_mul_of_pos_left hz ha',
        mul_le_mul_of_nonneg_left hz'.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul] at hconc ⊢
      simp only [zero_smul, one_smul, zero_add] at hconc ⊢
      exact hz'
  have hSo : IsOpen S := isOpen_lt continuous_snd (hcont.comp continuous_fst)
  have hpS : ((p, E p) : (Fin k → ℝ) × ℝ) ∉ S := by
    change ¬ E p < E p
    exact lt_irrefl _
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hpS
  have hsplit : ∀ q : Fin k → ℝ, ∀ t : ℝ, f (q, t) = f (q, 0) + t * f (0, 1) := by
    intro q t
    have : ((q, t) : (Fin k → ℝ) × ℝ) = (q, 0) + t • ((0 : Fin k → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set c := f (0, 1) with hcdef
  have hc0 : 0 < c := by
    have := hf (p, E p - 1) (by dsimp [S]; linarith)
    rw [hsplit, hsplit p (E p)] at this
    nlinarith
  set a : (Fin k → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) ℝ) with ha
  have haq : ∀ q, a q = f (q, 0) := fun q => rfl
  refine ⟨-(1 / c) • gradientVec a, fun q => ?_⟩
  have key : E q ≤ (f (p, 0) + E p * c - f (q, 0)) / c := by
    apply le_of_forall_lt
    intro t ht
    have := hf (q, t) ht
    rw [hsplit, hsplit p (E p)] at this
    rw [lt_div_iff₀ hc0]
    linarith
  have hdot : (-(1 / c) • gradientVec a) ⬝ᵥ (q - p) = (f (p, 0) - f (q, 0)) / c := by
    rw [smul_dotProduct, ← integ_apply_eq_dot, map_sub, haq, haq, smul_eq_mul]
    field_simp
    ring
  rw [hdot]
  have : (f (p, 0) + E p * c - f (q, 0)) / c = E p + (f (p, 0) - f (q, 0)) / c := by
    field_simp
    ring
  linarith

/-- The all-price recovered set in equation (9.4). -/
def RecoveredSupportSet (π : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ p : Fin k → ℝ, p ⬝ᵥ z ≤ π p}

/-- All-price reconstruction gives a closed convex set. -/
theorem recoveredSupportSet_geometry (π : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredSupportSet π) ∧ Convex ℝ (RecoveredSupportSet π) := by
  have heq : RecoveredSupportSet π = ⋂ p : Fin k → ℝ, {z | p ⬝ᵥ z ≤ π p} := by
    ext z
    simp [RecoveredSupportSet]
  constructor
  · rw [heq]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · intro z hz w hw a b ha hb hab p
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc a * (p ⬝ᵥ z) + b * (p ⬝ᵥ w) ≤ a * π p + b * π p :=
          add_le_add (mul_le_mul_of_nonneg_left (hz p) ha)
            (mul_le_mul_of_nonneg_left (hw p) hb)
      _ = π p := by rw [← add_mul, hab, one_mul]

/-- Proposition 9.20c: every finite convex homogeneous function is an attained support
function of a compact convex set. -/
theorem proposition_9_20_c {π : (Fin k → ℝ) → ℝ} (hc : ConvexOn ℝ Set.univ π)
    (hh : ∀ p : Fin k → ℝ, ∀ a : ℝ, 0 < a → π (a • p) = a * π p) :
    IsCompact (RecoveredSupportSet π) ∧ Convex ℝ (RecoveredSupportSet π) ∧
      ∀ p : Fin k → ℝ, ∃ z ∈ supply (RecoveredSupportSet π) p,
        p ⬝ᵥ z = π p ∧ profitFn (RecoveredSupportSet π) p = (π p : EReal) := by
  refine ⟨(proposition_9_20_b (recoveredSupportSet_geometry π).1).mp ?_,
    (recoveredSupportSet_geometry π).2, ?_⟩
  · intro p
    exact ⟨π p, by rintro _ ⟨z, hz, rfl⟩; exact hz p⟩
  · intro p
    have hcont : Continuous (-π) := continuousOn_univ.mp (hc.neg.continuousOn isOpen_univ)
    obtain ⟨g, hg⟩ := global_exists_supergradient hc.neg hcont p
    have hs : ∀ q, π p + (-g) ⬝ᵥ (q - p) ≤ π q := by
      intro q
      have h := hg q
      simp only [Pi.neg_apply] at h
      rw [neg_dotProduct]
      linarith
    have h2 := hs ((2 : ℝ) • p)
    have hhf := hs ((1 / 2 : ℝ) • p)
    rw [hh p 2 (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
    rw [hh p (1 / 2) (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhf
    have heq : (-g) ⬝ᵥ p = π p := by linarith
    have hmem : -g ∈ RecoveredSupportSet π := by
      intro q
      have hq := hs q
      rw [dotProduct_sub, heq, add_sub_cancel] at hq
      rwa [dotProduct_comm] at hq
    have hmax : -g ∈ supply (RecoveredSupportSet π) p := by
      refine ⟨hmem, fun z hz => ?_⟩
      rw [dotProduct_comm p (-g), heq]
      exact hz p
    refine ⟨-g, hmax, by rwa [dotProduct_comm], ?_⟩
    rw [profitFn_eq_of_mem_supply hmax, dotProduct_comm p (-g), heq]

end Kreps.CompetitiveFirms
