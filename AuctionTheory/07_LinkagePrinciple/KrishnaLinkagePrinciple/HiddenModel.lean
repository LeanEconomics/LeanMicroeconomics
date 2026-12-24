/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.PublicModel

/-!
# The auction without the public signal as a symmetric model

Krishna, *Auction Theory*, §7.2 (p. 108): if the public signal is not revealed, the bidders are in
the symmetric model of Chapter 6 with the marginal density of the signals and the value
`E[u(S, X) | X = x]`. The predicate `PublicModel.IsHidden P M` says that `M` is this model.

* `PublicModel.HasHidden P`: integrability, and a positive marginal density at all profiles other
  than `0`.
* `PublicModel.hidden`: the model without public information; `isHidden_hidden`.
* `mean_mono_profile`: `E[γ(S, x) | X = x]` is nondecreasing in the profile `x`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k}

/-- Conditions under which the public signal can be integrated out: finite expectations, and a
positive marginal density of the signals at all profiles in `[0, ω]^N` other than `0`. -/
structure HasHidden (P : PublicModel k) : Prop where
  int : ∀ x, Integrable fun s => P.f s x
  int_u : ∀ x, x ≠ (fun _ => 0) → Integrable fun s => P.u s x * P.f s x
  off : ∀ᵐ s, s ∉ P.states → ∀ x, P.f s x = 0
  pos : ∀ x ∈ cube (k + 2) P.ω, x ≠ (fun _ => 0) → 0 < ∫ s, P.f s x
  int_slice : ∀ t, 0 < (∫ w : Fin (k + 1) → ℝ, ∫ s, P.f s (Fin.cons t w)) →
    Integrable fun w : Fin (k + 1) → ℝ => ∫ s, P.u s (Fin.cons t w) * P.f s (Fin.cons t w)

/-- **`E[γ(S, x) | X = x]` is nondecreasing in `x`** for every nondecreasing `γ`, because the public
signal and the signals of the bidders are affiliated. -/
theorem mean_mono_profile {γ : ℝ → (Fin (k + 2) → ℝ) → ℝ}
    (hγ : ∀ s ∈ closedSupport P.ωS, ∀ s' ∈ closedSupport P.ωS, ∀ x ∈ cube (k + 2) P.ω,
      ∀ x' ∈ cube (k + 2) P.ω, s ≤ s' → x ≤ x' → γ s x ≤ γ s' x')
    (hγm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => γ p.1 p.2) {x x' : Fin (k + 2) → ℝ}
    (hxx : x ≤ x') (hi : Integrable fun s => γ s x * P.f s x)
    (hi' : Integrable fun s => γ s x' * P.f s x') (hp : 0 < ∫ s, P.f s x)
    (hp' : 0 < ∫ s, P.f s x') :
    (∫ s, γ s x * P.f s x) / (∫ s, P.f s x) ≤ (∫ s, γ s x' * P.f s x') / ∫ s, P.f s x' := by
  have hD : IsSublattice (cube (k + 2) P.ω ×ˢ closedSupport P.ωS) :=
    isSublattice_prod_set (isSublattice_cube _ _)
      ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have key := condMeanOn_mono (α := Fin (k + 2) → ℝ) (β := ℝ) (f := fun q => P.f q.2 q.1)
    (γ := fun q => γ q.2 q.1) (D := cube (k + 2) P.ω ×ˢ closedSupport P.ωS)
    (affiliatedLaw_of_linearOrder volume)
    (P.f_aff.comp (φ := fun q : (Fin (k + 2) → ℝ) × ℝ => (q.2, q.1)) (fun _ _ => rfl)
      fun _ _ => rfl)
    (P.f_meas.comp measurable_swap) (fun _ => P.f_nonneg _ _) hD
    ((measurableSet_cube _ _).prod (measurableSet_closedSupport _))
    (fun p hp => P.f_zero _ _ fun hc => hp ⟨hc.2, hc.1⟩)
    (fun p hp q hq hpq => hγ _ hp.2 _ hq.2 _ hp.1 _ hq.1 hpq.2 hpq.1)
    (hγm.comp measurable_swap) hxx MeasurableSet.univ MeasurableSet.univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) hi.integrableOn hi'.integrableOn
    (by rw [setIntegral_univ]; exact hp) (by rw [setIntegral_univ]; exact hp')
  unfold condMeanOn at key
  simpa only [setIntegral_univ] using key

/-- The value of the first bidder without public information: `E[u(S, x) | X = x]`, and `0` at the
null profile. -/
noncomputable def hiddenValue (P : PublicModel k) (x : Fin (k + 2) → ℝ) : ℝ :=
  ({fun _ => 0}ᶜ : Set (Fin (k + 2) → ℝ)).indicator
    (fun x => (∫ s, P.u s x * P.f s x) / ∫ s, P.f s x) x

theorem hiddenValue_of_ne {x : Fin (k + 2) → ℝ} (h : x ≠ fun _ => 0) :
    P.hiddenValue x = (∫ s, P.u s x * P.f s x) / ∫ s, P.f s x := Set.indicator_of_mem h _

theorem hiddenValue_zero : P.hiddenValue (fun _ => 0) = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton _)) _

theorem hiddenValue_nonneg (x : Fin (k + 2) → ℝ) : 0 ≤ P.hiddenValue x :=
  Set.indicator_nonneg (fun _ _ => div_nonneg (integral_nonneg fun _ => uf_nonneg _ _)
    (integral_nonneg fun _ => P.f_nonneg _ _)) x

theorem HasHidden.value_mul (h : P.HasHidden) {x : Fin (k + 2) → ℝ} (hx : x ≠ fun _ => 0) :
    P.hiddenValue x * ∫ s, P.f s x = ∫ s, P.u s x * P.f s x := by
  rw [hiddenValue_of_ne hx]
  by_cases hc : x ∈ cube (k + 2) P.ω
  · exact div_mul_cancel₀ _ (h.pos x hc hx).ne'
  · have : ∀ s, P.f s x = 0 := fun s => P.f_zero s x fun h' => hc h'.2
    simp only [this, mul_zero, integral_zero]

/-- **The model without public information** (Krishna, p. 108). -/
noncomputable def hidden (P : PublicModel k) (h : P.HasHidden) : SymmetricModel k where
  ω := P.ω
  f x := ∫ s, P.f s x
  u := P.hiddenValue
  ω_pos := P.ω_pos
  f_meas := (P.f_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  f_nonneg x := integral_nonneg fun _ => P.f_nonneg _ _
  f_one := by
    have hi := integrable_f (P := P)
    have h1 := P.f_one
    rw [Measure.volume_eq_prod] at hi h1
    rw [← h1, integral_prod_symm _ hi]
  f_symm σ x := integral_congr_ae (.of_forall fun s => P.f_symm s σ x)
  f_aff := Affiliated.integral_left (affiliatedLaw_of_linearOrder volume) P.f_aff P.f_meas
    (fun _ => P.f_nonneg _ _) h.int
  f_zero x hx := by
    have : ∀ s, P.f s x = 0 := fun s => P.f_zero s x fun h' => hx h'.2
    simp only [this, integral_zero]
  u_meas := by
    refine Measurable.indicator (Measurable.div ?_ ?_) (measurableSet_singleton _).compl
    · exact ((P.u_meas.mul P.f_meas).comp
        measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    · exact (P.f_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  u_symm σ x y := by
    by_cases h0 : (Fin.cons x y : Fin (k + 2) → ℝ) = fun _ => 0
    · have hx : x = 0 := by simpa using congrFun h0 0
      have hy : y = fun _ => 0 := funext fun j => by simpa using congrFun h0 j.succ
      subst hx; subst hy; rfl
    · have h0' : (Fin.cons x (y ∘ σ) : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun h' => h0 (by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using congrFun h' 0
        · simpa using congrFun h' (σ.symm j).succ)
      rw [hiddenValue_of_ne h0, hiddenValue_of_ne h0']
      simp only [P.u_symm, (P.f_symm _).fin_cons]
  u_mono x hx y hy hxy := by
    by_cases h0 : x = fun _ => 0
    · rw [h0, hiddenValue_zero]; exact hiddenValue_nonneg y
    · have h0' : y ≠ fun _ => 0 := fun h' => h0 (funext fun j =>
        le_antisymm ((hxy j).trans_eq (congrFun h' j)) (mem_cube.1 hx j).1)
      rw [hiddenValue_of_ne h0, hiddenValue_of_ne h0']
      exact mean_mono_profile P.u_mono P.u_meas hxy (h.int_u x h0) (h.int_u y h0') (h.pos x hx h0)
        (h.pos y hy h0')
  u_zero := hiddenValue_zero
  u_int := by
    have h1 := P.u_int
    rw [Measure.volume_eq_prod] at h1
    refine h1.integral_prod_right.congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (fun _ : Fin (k + 2) => (0 : ℝ)))] with x hx
    exact (h.value_mul hx).symm
  u_int_slice t ht := (h.int_slice t ht).congr
    ((cons_ne_zero_ae t).mono fun w hw => (h.value_mul hw).symm)

/-- `hidden` is the model without public information in the sense of `IsHidden`. -/
theorem isHidden_hidden (h : P.HasHidden) : P.IsHidden (P.hidden h) where
  ω_eq := rfl
  int := h.int
  int_u := h.int_u
  off := h.off
  density _ := rfl
  value _ hx := h.value_mul hx

end PublicModel

end Krishna.LinkagePrinciple
