/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.SonnenscheinMantelDebreu
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The homothetic consumer dual to an indirect utility function

Chambers and Echenique, *Revealed Preference Theory*, Section 9.2 (pp. 134-135): the duality step of
the proof of Theorem 9.4, which the book calls routine.

The book defines `uⁱ(x) = inf {gⁱ(p) : p · x ≤ 1, p ∈ K'}` with `K'` a cone of prices and
`gⁱ(t p) = gⁱ(p) - log t`. At `x = 0` this infimum is `-∞`. We work with its exponential, which only
involves the normalized prices `Q` of the cone:

`U(x) = min_{q ∈ Q} (q · x) exp (g(q))` (`dualUtility`).

It is continuous, concave, homogeneous of degree one and strictly increasing on all of
`ℝⁿ₊` (`dualUtility_spec`, `dualUtility_regular`), and `log U = u` for `x ≠ 0`
(`claim_9_2_utility`).

The demand at `p ∈ Q` and income `M` is `M X` when `X ≥ 0`, `p · X = 1` and
`exp (g(p) - g(q)) ≤ q · X` for all `q ∈ Q` (`dualUtility_demand_mem`). If `p` is a relative
interior point of `Q` and `-X` gives the derivatives of `g` at `p` along the simplex, it is the
only one (`dualUtility_demand`): this replaces the appeal to Roy's identity.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- A preference on `ℝⁿ₊` is **homothetic**: `x ≽ y` implies `t x ≽ t y` for `t > 0`. -/
def HomotheticOnOrthant (R : Pref n) : Prop :=
  ∀ x y x' y' : nonnegOrthant n, ∀ t : ℝ, 0 < t → R x y → (x' : Fin n → ℝ) = t • (x : Fin n → ℝ) →
    (y' : Fin n → ℝ) = t • (y : Fin n → ℝ) → R x' y'

/-- The properties of preferences in Theorem 9.4 (p. 134): continuous, convex, homothetic and
monotonic. -/
structure HomotheticRegular (R : Pref n) : Prop where
  isPreference : IsPreference R
  continuous : ContinuousPref R
  convex : ConvexPref R
  homothetic : HomotheticOnOrthant R
  monotonic : MonotonicPref R

/-- The utility `U(x) = min_{q ∈ Q} (q · x) exp (g(q))` dual to `g` on the normalized prices `Q`. -/
noncomputable def dualUtility (Q : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf ((fun q => q ⬝ᵥ x * Real.exp (g q)) '' Q)

/-- For compact nonempty `Q` and continuous `g` the minimum is attained, and `U` is continuous. -/
theorem dualUtility_spec {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) :
    Continuous (dualUtility Q g) ∧ (∀ x, ∀ q ∈ Q, dualUtility Q g x ≤ q ⬝ᵥ x * Real.exp (g q)) ∧
      ∀ x, ∃ q ∈ Q, dualUtility Q g x = q ⬝ᵥ x * Real.exp (g q) := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have : Nonempty Q := hne.to_subtype
  have hg' : Continuous fun q : Q => g q := continuousOn_iff_continuous_domRestrict.1 hg
  obtain ⟨F, hF, hF1, hF2⟩ := sr_iInf_attained
    (f := fun (x : Fin n → ℝ) (q : Q) => (q : Fin n → ℝ) ⬝ᵥ x * Real.exp (g q)) (by
      refine Continuous.mul ?_ (Real.continuous_exp.comp (hg'.comp continuous_snd))
      exact continuous_finsetSum _ fun l _ =>
        (((continuous_apply l).comp continuous_subtype_val).comp continuous_snd).mul
          ((continuous_apply l).comp continuous_fst))
  have hFU : dualUtility Q g = F := by
    funext x
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := hF2 x
      exact ⟨q, q.2, hq.symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hF1 x ⟨q, hq⟩
  rw [hFU]
  exact ⟨hF, fun x q hq => hF1 x ⟨q, hq⟩, fun x => by
    obtain ⟨q, hq⟩ := hF2 x
    exact ⟨q, q.2, hq⟩⟩

theorem dualUtility_smul {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    dualUtility Q g (t • x) = t * dualUtility Q g x := by
  obtain ⟨-, h1, h2⟩ := dualUtility_spec hQ hne hg
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, he⟩ := h2 x
    have := h1 (t • x) q hq
    rw [dotProduct_smul, smul_eq_mul, mul_assoc, ← he] at this
    exact this
  · obtain ⟨q, hq, he⟩ := h2 (t • x)
    rw [he, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 x q hq) ht

theorem dualUtility_concave {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) :
    ConcaveOn ℝ (nonnegOrthant n) (dualUtility Q g) := by
  obtain ⟨-, h1, h2⟩ := dualUtility_spec hQ hne hg
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb _ => ?_⟩
  obtain ⟨q, hq, he⟩ := h2 (a • x + b • y)
  rw [he, dotProduct_add, dotProduct_smul, dotProduct_smul]
  have h3 := mul_le_mul_of_nonneg_left (h1 x q hq) ha
  have h4 := mul_le_mul_of_nonneg_left (h1 y q hq) hb
  simp only [smul_eq_mul]
  linarith

/-- For strictly positive prices `Q` the preference represented by `U` is strictly monotonic. -/
theorem dualUtility_strictlyMonotonic {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q)
    (hne : Q.Nonempty) (hpos : ∀ q ∈ Q, StrictlyPositive q) {g : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g Q) : StrictlyMonotonicPref
      (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) := by
  obtain ⟨-, h1, h2⟩ := dualUtility_spec hQ hne hg
  have hu : Represents (fun x : nonnegOrthant n => dualUtility Q g x)
    (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) := fun _ _ => Iff.rfl
  refine (claim_1_2_utility_strictlyMonotonic hu).2 fun x y hxy => ?_
  obtain ⟨q, hq, he⟩ := h2 y
  have h3 := h1 x q hq
  obtain ⟨hle, k, hk⟩ := Pi.lt_def.1 (show (x : Fin n → ℝ) < y from hxy)
  have h4 : q ⬝ᵥ (x : Fin n → ℝ) < q ⬝ᵥ (y : Fin n → ℝ) :=
    Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (hle l) (hpos q hq l).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hk (hpos q hq k)⟩
  simp only [he]
  exact h3.trans_lt (mul_lt_mul_of_pos_right h4 (Real.exp_pos _))

/-- **The properties of `uⁱ`** (Chambers-Echenique, p. 135, "it is routine to verify"): for prices
`Q` in the simplex the preference represented by `U` is continuous, convex, homothetic and
monotonic. -/
theorem dualUtility_regular {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q)
    (hne : Q.Nonempty) (hQS : Q ⊆ priceSimplex n) {g : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g Q) :
    HomotheticRegular
      (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) := by
  obtain ⟨h0, h1, h2⟩ := dualUtility_spec hQ hne hg
  have hu : Represents (fun x : nonnegOrthant n => dualUtility Q g x)
    (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) := fun _ _ => Iff.rfl
  have hsm : MonotonicPref
      (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) := by
    refine (claim_1_2_utility_monotonic hu).2 fun y x hxy => ?_
    obtain ⟨q, hq, he⟩ := h2 y
    have h3 := h1 x q hq
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < q k := Finset.exists_lt_of_sum_lt (f := fun _ => 0)
      (by rw [(hQS hq).2]; simp)
    have h4 : q ⬝ᵥ (x : Fin n → ℝ) < q ⬝ᵥ (y : Fin n → ℝ) :=
      Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (hxy l).le ((hQS hq).1 l))
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (hxy k) hk⟩
    simp only [he]
    exact h3.trans_lt (mul_lt_mul_of_pos_right h4 (Real.exp_pos _))
  refine ⟨hu.isPreference, claim_1_2_utility_continuous hu (h0.comp continuous_subtype_val),
    convexPref_of_concaveOn hu (dualUtility_concave hQ hne hg), ?_, hsm⟩
  intro x y x' y' t ht hxy hx hy
  simp only [hx, hy, dualUtility_smul hQ hne hg ht.le]
  exact mul_le_mul_of_nonneg_left hxy ht.le

/-- **Demand of the dual consumer.** If `X ≥ 0`, `p · X = 1` and `exp (g(p) - g(q)) ≤ q · X` on `Q`,
then `M X` is a best bundle at the price `p ∈ Q` and the income `M ≥ 0`, and the indirect utility is
`M exp (g(p))`: the book's `vⁱ(p, M) = gⁱ(p) + log M` (p. 135). -/
theorem dualUtility_demand_mem {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) {p X : Fin n → ℝ} (hp : p ∈ Q)
    (hX0 : ∀ l, 0 ≤ X l) (hX1 : p ⬝ᵥ X = 1)
    (hX : ∀ q ∈ Q, Real.exp (g p - g q) ≤ q ⬝ᵥ X) {M : ℝ} (hM : 0 ≤ M) :
    M • X ∈ demandSet (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) p M ∧
      dualUtility Q g (M • X) = M * Real.exp (g p) := by
  have hne : Q.Nonempty := ⟨p, hp⟩
  obtain ⟨-, h1, h2⟩ := dualUtility_spec hQ hne hg
  have hU : dualUtility Q g X = Real.exp (g p) := by
    refine le_antisymm (by simpa [hX1] using h1 X p hp) ?_
    obtain ⟨q, hq, he⟩ := h2 X
    rw [he]
    have := mul_le_mul_of_nonneg_right (hX q hq) (Real.exp_pos (g q)).le
    rwa [← Real.exp_add, sub_add_cancel] at this
  have hU' : dualUtility Q g (M • X) = M * Real.exp (g p) := by
    rw [dualUtility_smul hQ hne hg hM, hU]
  refine ⟨⟨fun l => mul_nonneg hM (hX0 l), ?_, fun y hy => ?_⟩, hU'⟩
  · rw [dotProduct_smul, hX1, smul_eq_mul, mul_one]
  · simp only [hU']
    exact (h1 y p hp).trans (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le)

/-- **Uniqueness of the demand of the dual consumer.** If moreover `p` is a relative interior point
of `Q` in the simplex and the derivative of `g` at `p` in every direction `v` with `∑ vₗ = 0` is
`-(v · X)`, then `M X` is the only best bundle, for `M > 0`. -/
theorem dualUtility_demand {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q) {p X : Fin n → ℝ} (hp : p ∈ Q)
    (hp1 : ∑ l, p l = 1) (hX0 : ∀ l, 0 ≤ X l) (hX1 : p ⬝ᵥ X = 1)
    (hX : ∀ q ∈ Q, Real.exp (g p - g q) ≤ q ⬝ᵥ X)
    (hint : ∀ v : Fin n → ℝ, ∑ l, v l = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ Q)
    (hder : ∀ v : Fin n → ℝ, ∑ l, v l = 0 → HasDerivAt (fun t : ℝ => g (p + t • v)) (-(v ⬝ᵥ X)) 0)
    {M : ℝ} (hM : 0 < M) :
    demandSet (fun x y : nonnegOrthant n => dualUtility Q g y ≤ dualUtility Q g x) p M =
      {M • X} := by
  have hne : Q.Nonempty := ⟨p, hp⟩
  obtain ⟨-, h1, -⟩ := dualUtility_spec hQ hne hg
  obtain ⟨hmem, hU⟩ := dualUtility_demand_mem hQ hg hp hX0 hX1 hX hM.le
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, ?_⟩
  rintro x ⟨hx0, hxM, hbest⟩
  have h2 := hbest ⟨_, hmem.1⟩ hmem.2.1
  simp only [hU] at h2
  -- `x' = x / M` satisfies the same inequalities as `X`
  set x' := M⁻¹ • x with hx'
  have h3 : ∀ q ∈ Q, 1 + (g p - g q) ≤ q ⬝ᵥ x' := by
    intro q hq
    have h4 := h2.trans (h1 x q hq)
    have h5 : Real.exp (g p - g q) ≤ q ⬝ᵥ x' := by
      rw [hx', dotProduct_smul, smul_eq_mul, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      calc Real.exp (g p) = M⁻¹ * (M * Real.exp (g p)) := by field_simp
        _ ≤ M⁻¹ * (q ⬝ᵥ x * Real.exp (g q)) := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hM).le
        _ = M⁻¹ * q ⬝ᵥ x * Real.exp (g q) := by ring
    linarith [Real.add_one_le_exp (g p - g q)]
  have hpx : p ⬝ᵥ x' = 1 := by
    refine le_antisymm ?_ (by simpa using h3 p hp)
    rw [hx', dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hM, mul_one]
    exact hxM
  have hdir : ∀ v : Fin n → ℝ, ∑ l, v l = 0 → v ⬝ᵥ x' = v ⬝ᵥ X := by
    intro v hv
    have hd : HasDerivAt (fun t : ℝ => t * (v ⬝ᵥ x') + g (p + t • v)) (v ⬝ᵥ x' + -(v ⬝ᵥ X)) 0 := by
      have := (hasDerivAt_mul_const (x := (0 : ℝ)) (v ⬝ᵥ x')).add (hder v hv)
      exact this
    have hmin : IsLocalMin (fun t : ℝ => t * (v ⬝ᵥ x') + g (p + t • v)) 0 := by
      filter_upwards [hint v hv] with t ht
      have := h3 _ ht
      rw [add_dotProduct, smul_dotProduct, hpx, smul_eq_mul] at this
      simp only [zero_mul, zero_smul, add_zero, zero_add]
      linarith
    have := hmin.hasDerivAt_eq_zero hd
    linarith
  have hxX : x' = X := by
    funext j
    have h5 := hdir (Pi.single j 1 - p) (by simp [Finset.sum_sub_distrib, hp1])
    simp only [sub_dotProduct, single_dotProduct, one_mul, hpx, hX1] at h5
    linarith
  rw [← hxX, hx', smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

/-- **The utility function of the book** (Chambers-Echenique, p. 135). Let `Q` be a compact set of
strictly positive prices in the simplex, `K'` the cone `{p ≫ 0 : p / ∑ pₗ ∈ Q}`, and let `g` satisfy
`g(t p) = g(p) - log t`. For a bundle `x ≥ 0`, `x ≠ 0`, the infimum of `g(p)` over the `p ∈ K'` with
`p · x ≤ 1` is attained and equals `log U(x)`; it is log-homogeneous in `x`. For `x = 0` the
infimum is `-∞`, so that the book's `uⁱ` is not real valued there. -/
theorem claim_9_2_utility (hn : 0 < n) {Q : Set (Fin n → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (hQS : Q ⊆ priceSimplexInt n) {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g Q)
    (hgh : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → g (t • p) = g p - Real.log t) :
    (∀ x ∈ nonnegOrthant n, x ≠ 0 →
      IsLeast (g '' {p | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ Q ∧ p ⬝ᵥ x ≤ 1})
          (Real.log (dualUtility Q g x)) ∧
        ∀ t : ℝ, 0 < t → Real.log (dualUtility Q g (t • x)) =
          Real.log (dualUtility Q g x) + Real.log t) ∧
      ¬ BddBelow (g '' {p | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ Q ∧
        p ⬝ᵥ (0 : Fin n → ℝ) ≤ 1}) := by
  obtain ⟨-, h1, h2⟩ := dualUtility_spec hQ hne hg
  have hcone : ∀ q ∈ Q, ∀ t : ℝ, 0 < t → StrictlyPositive (t • q) ∧
      (∑ l, (t • q) l)⁻¹ • (t • q) ∈ Q := by
    intro q hq t ht
    refine ⟨fun l => mul_pos ht ((hQS hq).1 l), ?_⟩
    have : ∑ l, (t • q) l = t := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hQS hq).2, mul_one]
    rw [this, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact hq
  constructor
  · intro x hx hx0
    have hdot : ∀ q ∈ Q, 0 < q ⬝ᵥ x := by
      intro q hq
      refine lt_of_le_of_ne (dot_nonneg_of_nonneg (fun l => ((hQS hq).1 l).le) hx) fun h => hx0 ?_
      exact eq_zero_of_dot_nonpos (hQS hq).1 hx h.symm.le
    obtain ⟨q₀, hq₀, he⟩ := h2 x
    have hUpos : 0 < dualUtility Q g x := by
      rw [he]
      exact mul_pos (hdot q₀ hq₀) (Real.exp_pos _)
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_⟩
    · have h3 := inv_pos.2 (hdot q₀ hq₀)
      refine ⟨(q₀ ⬝ᵥ x)⁻¹ • q₀, ⟨(hcone q₀ hq₀ _ h3).1, (hcone q₀ hq₀ _ h3).2, ?_⟩, ?_⟩
      · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (hdot q₀ hq₀).ne']
      · rw [hgh q₀ (hQS hq₀).1 _ h3, he, Real.log_mul (hdot q₀ hq₀).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_inv]
        ring
    · rintro _ ⟨p, ⟨hp, hpQ, hpx⟩, rfl⟩
      obtain ⟨hs, -⟩ := normalize_simplex hn hp
      set s := (∑ l, p l)⁻¹
      have h3 := h1 x _ hpQ
      have h4 : s • p ⬝ᵥ x ≤ s := by
        rw [smul_dotProduct, smul_eq_mul]
        nlinarith
      have h5 : dualUtility Q g x ≤ s * Real.exp (g (s • p)) :=
        h3.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
      have h6 := Real.log_le_log hUpos h5
      rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp, hgh p hp s hs] at h6
      linarith
    · rw [dualUtility_smul hQ hne hg ht.le, Real.log_mul ht.ne' hUpos.ne', add_comm]
  · rintro ⟨b, hb⟩
    obtain ⟨q, hq⟩ := hne
    have ht := Real.exp_pos (g q - b + 1)
    have h3 : b ≤ g (Real.exp (g q - b + 1) • q) :=
      hb ⟨_, ⟨(hcone q hq _ ht).1, (hcone q hq _ ht).2, by simp⟩, rfl⟩
    rw [hgh q (hQS hq).1 _ ht, Real.log_exp] at h3
    linarith

end CE.GeneralEquilibrium
