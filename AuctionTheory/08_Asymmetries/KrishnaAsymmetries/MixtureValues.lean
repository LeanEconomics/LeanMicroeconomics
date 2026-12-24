/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.IndependentSignals

/-!
# Private values that are independent given an unobserved variable with two outcomes

Tools for Problem 8.2 of Krishna, *Auction Theory* (p. 125). The variable `Z` takes two values with
probability `1/2` each; given `Z` the private values are independent draws from `D` or from `E`.

* `affiliated_mixture`: the values are affiliated if the likelihood ratio of `E` and `D` is
  nondecreasing.
* `mixtureModel`: the symmetric model.
* `mixture_highestCdf`, `mixture_hazard`: the conditional distribution of the highest rival value,
  and the rate `g(t | t) / G(t | t)`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- **A mixture of two product densities is affiliated** if the likelihood ratio `l` is
nondecreasing. -/
theorem affiliated_mixture {n : ℕ} {a l : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t) (hl : Monotone l)
    (hl0 : ∀ t, 0 ≤ l t) : Affiliated fun x : Fin n → ℝ =>
      1 / 2 * ∏ i, a (x i) + 1 / 2 * ∏ i, a (x i) * l (x i) := by
  have e : (fun x : Fin n → ℝ => 1 / 2 * ∏ i, a (x i) + 1 / 2 * ∏ i, a (x i) * l (x i)) =
      fun x => (∏ i, a (x i)) * (1 / 2 * (1 + ∏ i, l (x i))) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  have hp0 : ∀ x : Fin n → ℝ, 0 ≤ ∏ i, l (x i) := fun x => Finset.prod_nonneg fun i _ => hl0 _
  have hmono : ∀ x y : Fin n → ℝ, x ≤ y → ∏ i, l (x i) ≤ ∏ i, l (y i) := fun x y hxy =>
    Finset.prod_le_prod₀ (fun i _ => hl0 _) fun i _ => hl (hxy i)
  have hmod : ∀ x y : Fin n → ℝ, (∏ i, l (x i)) * ∏ i, l (y i) =
      (∏ i, l ((x ⊔ y) i)) * ∏ i, l ((x ⊓ y) i) := fun x y => by
    simp only [← Finset.prod_mul_distrib, Pi.sup_apply, Pi.inf_apply]
    exact Finset.prod_congr rfl fun i _ => (affiliated_eq_of_linearOrder l _ _).symm
  rw [e]
  refine (affiliated_of_independent fun _ => a).mul ?_
    (fun _ => Finset.prod_nonneg fun _ _ => ha _) fun x => by have := hp0 x; positivity
  refine Affiliated.const_mul (fun x y => ?_) _
  have h1 := hmono _ _ (le_sup_left : x ≤ x ⊔ y)
  have h2 := hmono _ _ (inf_le_left : x ⊓ y ≤ x)
  have h3 := hmono _ _ (le_sup_right : y ≤ x ⊔ y)
  have h4 := hmod x y
  have hx := hp0 x
  have hy := hp0 y
  have hi := hp0 (x ⊓ y)
  set p := ∏ i, l (x i)
  set q := ∏ i, l (y i)
  set s := ∏ i, l ((x ⊔ y) i)
  set m := ∏ i, l ((x ⊓ y) i)
  have key : p + q ≤ s + m := by
    rcases hx.eq_or_lt with h | h
    · linarith
    · have : p * (p + q) ≤ p * (s + m) := by nlinarith
      exact le_of_mul_le_mul_left this h
  nlinarith

variable {k : ℕ} {D E : ValueDist}

/-- The joint density of the values. -/
noncomputable def mixtureDens (D E : ValueDist) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  1 / 2 * ∏ i, D.f (x i) + 1 / 2 * ∏ i, E.f (x i)

/-- The assumptions: the two distributions have the same bounded support, and the joint density is
affiliated. -/
structure IsMixture (D E : ValueDist) (k : ℕ) : Prop where
  same : E.ω = D.ω
  bounded : D.ω < ⊤
  aff : Affiliated (mixtureDens D E (k + 2))

/-- The model with values drawn from `D` only. -/
theorem IsMixture.left (h : IsMixture D E k) : IndepValues D k fun x => x 0 :=
  indepValues_private D (D.integrable_id_of_finite h.bounded) k

/-- The model with values drawn from `E` only. -/
theorem IsMixture.right (h : IsMixture D E k) : IndepValues E k fun x => x 0 :=
  indepValues_private E (E.integrable_id_of_finite (h.same ▸ h.bounded)) k

theorem integrable_prod_density {n : ℕ} (D : ValueDist) :
    Integrable fun x : Fin n → ℝ => ∏ i, D.f (x i) :=
  not_imp_comm.1 integral_undef (by rw [integral_prod_density D]; exact one_ne_zero)

/-- **The symmetric model with private values that are independent given `Z`.** -/
noncomputable def mixtureModel (h : IsMixture D E k) : SymmetricModel k where
  ω := D.ω
  f := mixtureDens D E (k + 2)
  u x := x 0
  ω_pos := D.ω_pos
  f_meas := ((indepModel h.left).f_meas.const_mul _).add ((indepModel h.right).f_meas.const_mul _)
  f_nonneg x := add_nonneg (mul_nonneg (by norm_num) ((indepModel h.left).f_nonneg x))
    (mul_nonneg (by norm_num) ((indepModel h.right).f_nonneg x))
  f_one := by
    unfold mixtureDens
    rw [integral_add ((integrable_prod_density D).const_mul _)
      ((integrable_prod_density E).const_mul _), integral_const_mul, integral_const_mul,
      integral_prod_density, integral_prod_density]
    norm_num
  f_symm σ x := by
    have h1 := (indepModel h.left).f_symm σ x
    have h2 := (indepModel h.right).f_symm σ x
    exact congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) h1 h2
  f_aff := h.aff
  f_zero x hx := by
    have h1 : ∏ i, D.f (x i) = 0 := (indepModel h.left).f_zero x hx
    have h2 : ∏ i, E.f (x i) = 0 := (indepModel h.right).f_zero x (by
      change x ∉ cube (k + 2) E.ω
      rwa [h.same])
    rw [mixtureDens, h1, h2]; ring
  u_meas := measurable_pi_apply 0
  u_symm _ _ _ := rfl
  u_mono _ _ _ _ hxy := hxy 0
  u_zero := rfl
  u_int := by
    refine (((indepModel h.left).u_int.const_mul (1 / 2)).add
      ((indepModel h.right).u_int.const_mul (1 / 2))).congr (.of_forall fun x => ?_)
    change 1 / 2 * (x 0 * ∏ i, D.f (x i)) + 1 / 2 * (x 0 * ∏ i, E.f (x i)) =
      x 0 * (1 / 2 * ∏ i, D.f (x i) + 1 / 2 * ∏ i, E.f (x i))
    ring
  u_int_slice t _ := by
    have hs : ∀ D : ValueDist, Integrable fun w : Fin (k + 1) → ℝ =>
        ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) := fun D => by
      simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
      exact (integrable_prod_density D).const_mul _
    exact (((hs D).const_mul _).add ((hs E).const_mul _)).const_mul t

variable (h : IsMixture D E k)

theorem mixture_private : ∀ x ∈ cube (k + 2) (mixtureModel h).ω, (mixtureModel h).u x = x 0 :=
  fun _ _ => rfl

theorem mixture_marg (t : ℝ) : (mixtureModel h).marg t = 1 / 2 * D.f t + 1 / 2 * E.f t := by
  have hs : ∀ D : ValueDist, Integrable fun w : Fin (k + 1) → ℝ =>
      ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) := fun D => by
    simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
    exact (integrable_prod_density D).const_mul _
  rw [← indepModel_marg h.left, ← indepModel_marg h.right]
  refine (integral_add ((hs D).const_mul _) ((hs E).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

theorem mixture_pairMass (t s : ℝ) : (mixtureModel h).pairMass t s =
    1 / 2 * (D.f t * (D.f s * D.F s ^ k)) + 1 / 2 * (E.f t * (E.f s * E.F s ^ k)) := by
  rw [← indepModel_pairMass h.left, ← indepModel_pairMass h.right]
  refine (integral_add ((indepModel_finiteAt h.left t s).const_mul _)
    ((indepModel_finiteAt h.right t s).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

theorem mixture_finiteAt (t s : ℝ) : (mixtureModel h).FiniteAt t s :=
  ((indepModel_finiteAt h.left t s).const_mul (1 / 2)).add
    ((indepModel_finiteAt h.right t s).const_mul (1 / 2))

theorem mixture_types {t : ℝ} (ht : t ∈ openSupport D.ω) : t ∈ (mixtureModel h).types := by
  rw [SymmetricModel.mem_types, mixture_marg]
  have h1 := D.f_pos t ht.1 ht.2
  have h2 := E.f_nonneg t
  positivity

/-- **`G(y | t)`** is the average of `F(y | z)^{N-1}` with the posterior probabilities of `z`. -/
theorem mixture_highestCdf {t : ℝ} (ht : t ∈ openSupport D.ω) (y : ℝ) :
    (mixtureModel h).highestCdf t y =
      (D.f t * D.F y ^ (k + 1) + E.f t * E.F y ^ (k + 1)) / (D.f t + E.f t) := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have key : ∀ {D : ValueDist} (hD : IndepValues D k fun x => x 0), t ∈ openSupport D.ω →
      Integrable (fun s => D.f s * D.F s ^ k) ∧
      D.F y ^ (k + 1) = (k + 1) * ∫ s in Set.Iic y, D.f s * D.F s ^ k := fun {D} hD ht => by
    have hp := D.f_pos t ht.1 ht.2
    have h1 := indepModel_open_subset hD ht
    have h2 := SymmetricModel.integrable_highestDensity h1
    have h3 := SymmetricModel.highestCdf_eq_integral h1 y
    have e : ∀ s, (indepModel hD).highestDensity t s = (k + 1) * (D.f s * D.F s ^ k) := fun s => by
      rw [SymmetricModel.highestDensity, indepModel_pairMass, indepModel_marg]
      field_simp
    rw [indepModel_highestCdf hD h1] at h3
    simp only [e] at h3
    rw [integral_const_mul] at h3
    refine ⟨?_, h3⟩
    have h4 : Integrable fun s => ((k : ℝ) + 1)⁻¹ * (indepModel hD).highestDensity t s :=
      h2.const_mul _
    refine h4.congr (.of_forall fun s => ?_)
    simp only [e]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  obtain ⟨i1, e1⟩ := key h.left ht
  obtain ⟨i2, e2⟩ := key h.right hE
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  rw [SymmetricModel.highestCdf_eq_integral (mixture_types h ht), e1, e2]
  have e : ∀ s, (mixtureModel h).highestDensity t s =
      (k + 1) / (D.f t + E.f t) * (D.f t * (D.f s * D.F s ^ k) + E.f t * (E.f s * E.F s ^ k)) :=
    fun s => by
      rw [SymmetricModel.highestDensity, mixture_pairMass, mixture_marg]
      field_simp
  simp only [e]
  rw [integral_const_mul, integral_add (i1.integrableOn.const_mul _) (i2.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]
  field_simp

/-- **`g(t | t) / G(t | t)`.** -/
theorem mixture_hazard {t : ℝ} (ht : t ∈ openSupport D.ω) : (mixtureModel h).hazard t =
    (k + 1) * (D.f t ^ 2 * D.F t ^ k + E.f t ^ 2 * E.F t ^ k) /
      (D.f t * D.F t ^ (k + 1) + E.f t * E.F t ^ (k + 1)) := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  have hF := D.F_pos ht.1
  have hF' := E.F_pos ht.1
  rw [SymmetricModel.hazard, mixture_highestCdf h ht, SymmetricModel.highestDensity,
    mixture_pairMass, mixture_marg]
  field_simp

theorem mixture_cdf_pos {t : ℝ} (ht : t ∈ openSupport D.ω) :
    0 < (mixtureModel h).highestCdf t t := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  have hF := D.F_pos ht.1
  have hF' := E.F_pos ht.1
  rw [mixture_highestCdf h ht]
  positivity

end Krishna.Asymmetries
