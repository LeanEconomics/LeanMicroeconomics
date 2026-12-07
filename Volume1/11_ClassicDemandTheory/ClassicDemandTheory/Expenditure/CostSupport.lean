/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.Basic

/-!
Attributed local copy of Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CostSupport.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Compact minimization and nonconvex Shephard differentiation

Selected proofs copied from MWGProduction/Cost.lean at repository commit 1d3b13b.
Only imports, namespace and documentation are adapted. These prove the general
optimization facts needed in Kreps I, Propositions 10.5–10.6 and 10.14.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice Filter Topology

variable {n : ℕ}

/-- Adapted supporting result from MWG Production, dot_nonneg_of_nonneg. -/
theorem dot_nonneg_of_nonneg {w z : Fin n → ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ w ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)

/-- Adapted supporting result from MWG Production, bddBelow_of_subset_nonneg. -/
theorem bddBelow_of_subset_nonneg {V : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z})
    {w : Fin n → ℝ} (hw : 0 ≤ w) : BddBelow ((fun z => w ⬝ᵥ z) '' V) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact dot_nonneg_of_nonneg hw (hV hz)⟩

/-- Adapted supporting result from MWG Production, vcost_mono. -/
theorem vcost_mono {V V' : Set (Fin n → ℝ)} (hV : V ⊆ {z | 0 ≤ z}) (hsub : V' ⊆ V)
    (hne : V'.Nonempty) {w : Fin n → ℝ} (hw : 0 ≤ w) : supportFn V w ≤ supportFn V' w :=
  csInf_le_csInf (bddBelow_of_subset_nonneg hV hw) (hne.image _) (Set.image_mono hsub)

/-- Adapted supporting result from MWG Production, vcost_iii. -/
theorem vcost_iii {V : Set (Fin n → ℝ)} (hcl : IsClosed V) (hc : Convex ℝ V)
    (hup : ∀ z ∈ V, ∀ z', z ≤ z' → z' ∈ V) (hV : V ⊆ {z | 0 ≤ z}) (z : Fin n → ℝ) :
    z ∈ V ↔ ∀ w : Fin n → ℝ, StrictlyPositive w → supportFnE V w ≤ ((w ⬝ᵥ z : ℝ) : EReal) := by
  constructor
  · intro hz w _
    exact iInf₂_le z hz
  · intro h
    by_contra hz
    rcases V.eq_empty_or_nonempty with hV0 | hne
    · have := h 1 (fun _ => one_pos)
      rw [hV0] at this
      simp [supportFnE] at this
    obtain ⟨q, c, hqz, hqV⟩ := separation_section_3_F hcl hc hz
    have hq0 : 0 ≤ q := by
      intro l
      by_contra hl0
      have hl : q l < 0 := not_le.mp hl0
      obtain ⟨v, hv⟩ := hne
      set t := (|c| + |q ⬝ᵥ v| + 1) / (-q l) with ht
      have htpos : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have hmem : v + t • Pi.single l 1 ∈ V :=
        hup v hv _ (le_add_of_nonneg_right (smul_nonneg htpos (Pi.single_nonneg.mpr zero_le_one)))
      have := hqV _ hmem
      rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at this
      have h2 : t * q l = -(|c| + |q ⬝ᵥ v| + 1) := by
        rw [ht, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hl.ne, mul_one]
      rw [h2] at this
      linarith [neg_abs_le c, le_abs_self (q ⬝ᵥ v)]
    set s := ∑ i, |z i| with hs
    set ε := (c - q ⬝ᵥ z) / (2 * (s + 1)) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
    set w := q + ε • (1 : Fin n → ℝ) with hw
    have hwpos : StrictlyPositive w := fun l => by
      simp only [hw, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      have hql : 0 ≤ q l := hq0 l
      linarith
    have hlow : (c : EReal) ≤ supportFnE V w := by
      refine le_iInf₂ fun v hv => EReal.coe_le_coe_iff.mpr ?_
      have h1 := hqV v hv
      have h2 : 0 ≤ ε • (1 : Fin n → ℝ) ⬝ᵥ v :=
        dot_nonneg_of_nonneg (smul_nonneg hεpos.le (fun _ => zero_le_one)) (hV hv)
      rw [hw, add_dotProduct]
      linarith
    have hup' := hlow.trans (h w hwpos)
    have h3 := EReal.coe_le_coe_iff.mp hup'
    rw [hw, add_dotProduct, smul_dotProduct, smul_eq_mul] at h3
    have h4 : (1 : Fin n → ℝ) ⬝ᵥ z ≤ s := by
      simp only [dotProduct, Pi.one_apply, one_mul, hs]
      exact Finset.sum_le_sum fun i _ => le_abs_self (z i)
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
    have h5 : ε * (s + 1) = (c - q ⬝ᵥ z) / 2 := by
      rw [hε]
      field_simp
    nlinarith

/-- Adapted supporting result from MWG Production, supportFn_hasFDerivAt_of_compact. -/
theorem supportFn_hasFDerivAt_of_compact {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p x : Fin n → ℝ} (hx : x ∈ supportArgmin K p) (huniq : ∀ y ∈ supportArgmin K p, y = x) :
    HasFDerivAt (supportFn K) (dualityDotCLM x) p := by
  have hbdd : ∀ q : Fin n → ℝ, BddBelow ((fun y => q ⬝ᵥ y) '' K) := fun q =>
    (hK.image (by fun_prop : Continuous fun y => q ⬝ᵥ y)).isBounded.bddBelow
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hRx : ‖x‖ ≤ R := hR x hx.1
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / (n + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  -- the far part of `K` is compact; its minimal excess cost is positive
  set Kf := K ∩ {y | ε' ≤ ‖y - x‖} with hKf
  have hKfc : IsCompact Kf :=
    hK.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨η, hηpos, hη⟩ : ∃ η > 0, ∀ y ∈ Kf, p ⬝ᵥ x + η ≤ p ⬝ᵥ y := by
    rcases Kf.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (Set.notMem_empty _)⟩
    obtain ⟨y0, hy0, hmin⟩ := hKfc.exists_isMinOn hne
      (by fun_prop : Continuous fun y => p ⬝ᵥ y).continuousOn
    have hlt : p ⬝ᵥ x < p ⬝ᵥ y0 := by
      rcases (hx.2 y0 hy0.1).lt_or_eq with h | h
      · exact h
      · exfalso
        have := huniq y0 ⟨hy0.1, fun z hz => h ▸ hx.2 z hz⟩
        have h3 : ε' ≤ ‖y0 - x‖ := hy0.2
        rw [this, sub_self, norm_zero] at h3
        linarith
    refine ⟨p ⬝ᵥ y0 - p ⬝ᵥ x, by linarith, fun y hy => ?_⟩
    have := hmin hy
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hball : ∀ᶠ q in 𝓝 p, ‖q - p‖ * (n * (2 * R)) ≤ η := by
    have hc : Tendsto (fun q : Fin n → ℝ => ‖q - p‖ * (n * (2 * R))) (𝓝 p) (𝓝 0) := by
      have : Tendsto (fun q : Fin n → ℝ => ‖q - p‖) (𝓝 p) (𝓝 0) := tendsto_norm_sub_self p
      simpa using this.mul_const (n * (2 * R))
    exact hc.eventually (eventually_le_nhds hηpos)
  filter_upwards [hball] with q hq
  have hup : supportFn K q ≤ q ⬝ᵥ x := supportFn_le (hbdd q) hx.1
  have hlow : supportFn K p + x ⬝ᵥ (q - p) - ε * ‖q - p‖ ≤ supportFn K q := by
    apply le_supportFn ⟨x, hx.1⟩
    intro y hy
    rw [supportFn_eq_of_mem_argmin hx]
    have hdot := duality_abs_dotProduct_le (q - p) (y - x)
    have hyx : ‖y - x‖ ≤ 2 * R := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ 2 * R := by linarith [hR y hy]
    have hkey : q ⬝ᵥ y = p ⬝ᵥ x + x ⬝ᵥ (q - p) + (p ⬝ᵥ y - p ⬝ᵥ x) + (q - p) ⬝ᵥ (y - x) := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm x q, dotProduct_comm x p]
      ring
    rw [hkey]
    have hpy := hx.2 y hy
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hqp := norm_nonneg (q - p)
    by_cases hfar : ε' ≤ ‖y - x‖
    · have h1 := hη y ⟨hy, hfar⟩
      have h2 : |(q - p) ⬝ᵥ (y - x)| ≤ η := by
        calc |(q - p) ⬝ᵥ (y - x)| ≤ n * (‖q - p‖ * ‖y - x‖) := hdot
          _ ≤ n * (‖q - p‖ * (2 * R)) := by gcongr
          _ ≤ η := by linarith
      have := neg_abs_le ((q - p) ⬝ᵥ (y - x))
      nlinarith [mul_nonneg hε.le hqp]
    · rw [not_le] at hfar
      have h2 : |(q - p) ⬝ᵥ (y - x)| ≤ ε * ‖q - p‖ := by
        calc |(q - p) ⬝ᵥ (y - x)| ≤ n * (‖q - p‖ * ‖y - x‖) := hdot
          _ ≤ n * (‖q - p‖ * ε') := by gcongr
          _ ≤ ε * ‖q - p‖ := by
            rw [hε']
            have : (n : ℝ) * (‖q - p‖ * (ε / (n + 1))) = ε * ‖q - p‖ * (n / (n + 1)) := by
              field_simp
            rw [this]
            have hfrac : (n : ℝ) / (n + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            calc ε * ‖q - p‖ * (n / (n + 1)) ≤ ε * ‖q - p‖ * 1 :=
                  mul_le_mul_of_nonneg_left hfrac (mul_nonneg hε.le hqp)
              _ = ε * ‖q - p‖ := mul_one _
      have := neg_abs_le ((q - p) ⬝ᵥ (y - x))
      linarith
  rw [dualityDotCLM_apply, Real.norm_eq_abs, abs_le]
  have hsp : supportFn K p = p ⬝ᵥ x := supportFn_eq_of_mem_argmin hx
  have hxq : x ⬝ᵥ (q - p) = q ⬝ᵥ x - p ⬝ᵥ x := by
    rw [dotProduct_sub, dotProduct_comm x q, dotProduct_comm x p]
  have := mul_nonneg hε.le (norm_nonneg (q - p))
  constructor <;> linarith

/-- Adapted supporting result from MWG Production, vcost_shephard. -/
theorem vcost_shephard {V : Set (Fin n → ℝ)} (hcl : IsClosed V) (hV : V ⊆ {z | 0 ≤ z})
    {w z : Fin n → ℝ} (hw : StrictlyPositive w) (hz : supportArgmin V w = {z}) :
    HasFDerivAt (supportFn V) (dualityDotCLM z) w := by
  have hzm : z ∈ supportArgmin V w := by rw [hz]; rfl
  set M := 4 * (w ⬝ᵥ z) + 1 with hM
  set K := V ∩ {y | w ⬝ᵥ y ≤ M} with hK
  have hwz : 0 ≤ w ⬝ᵥ z := dot_nonneg_of_nonneg (fun i => (hw i).le) (hV hzm.1)
  have hzK : z ∈ K := ⟨hzm.1, show w ⬝ᵥ z ≤ M by rw [hM]; linarith⟩
  -- `K` is compact
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hKc : IsCompact K := by
    set R := ∑ j, M / w j with hR
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg hM0 (hw j).le
    apply (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset
    · exact hcl.inter (isClosed_le (by fun_prop) continuous_const)
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      intro i
      have hy0 : 0 ≤ y := hV hy.1
      have hyi : 0 ≤ y i := hy0 i
      have hyM : w ⬝ᵥ y ≤ M := hy.2
      rw [Real.norm_eq_abs, abs_of_nonneg hyi]
      have h1 : w i * y i ≤ w ⬝ᵥ y :=
        Finset.single_le_sum (f := fun j => w j * y j)
          (fun j _ => mul_nonneg (hw j).le (hy0 j)) (Finset.mem_univ i)
      have h2 : y i ≤ M / w i := by
        rw [le_div_iff₀ (hw i)]
        linarith
      have h3 : M / w i ≤ R :=
        Finset.single_le_sum (f := fun j => M / w j)
          (fun j _ => div_nonneg hM0 (hw j).le) (Finset.mem_univ i)
      linarith
  -- the minimizer on `K` is unique
  have hzK' : z ∈ supportArgmin K w := ⟨hzK, fun y hy => hzm.2 y hy.1⟩
  have huniqK : ∀ y ∈ supportArgmin K w, y = z := by
    intro y hy
    have : y ∈ supportArgmin V w := by
      refine ⟨hy.1.1, fun v hv => ?_⟩
      exact (hy.2 z hzK).trans (hzm.2 v hv)
    rw [hz] at this
    exact this
  have hdK := supportFn_hasFDerivAt_of_compact hKc hzK' huniqK
  -- `μ_V = μ_K` near `w`
  have hnear : ∀ᶠ q in 𝓝 w, ∀ i, w i / 2 ≤ q i ∧ q i ≤ 2 * w i := by
    rw [eventually_all]
    intro i
    have hc : Continuous fun q : Fin n → ℝ => q i := continuous_apply i
    have h1 : ∀ᶠ q in 𝓝 w, w i / 2 < q i :=
      hc.continuousAt.eventually (eventually_gt_nhds (by linarith [hw i]))
    have h2 : ∀ᶠ q in 𝓝 w, q i < 2 * w i :=
      hc.continuousAt.eventually (eventually_lt_nhds (by linarith [hw i]))
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq1.le, hq2.le⟩
  have heq : supportFn V =ᶠ[𝓝 w] supportFn K := by
    filter_upwards [hnear] with q hq
    have hq0 : 0 ≤ q := fun i => show (0 : ℝ) ≤ q i by linarith [hw i, (hq i).1]
    apply le_antisymm
    · exact vcost_mono hV Set.inter_subset_left ⟨z, hzK⟩ hq0
    · apply le_csInf (Set.Nonempty.image (fun y => q ⬝ᵥ y) ⟨z, hzm.1⟩)
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvK : w ⬝ᵥ v ≤ M
      · exact supportFn_le (bddBelow_of_subset_nonneg
          (fun y hy => hV hy.1) hq0) ⟨hv, hvK⟩
      · rw [not_le] at hvK
        have hv0 := hV hv
        have h1 : w ⬝ᵥ v ≤ 2 * (q ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            have hvi : 0 ≤ v i := hv0 i
            nlinarith [(hq i).1]
        have h2 : q ⬝ᵥ z ≤ 2 * (w ⬝ᵥ z) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by
            have hzi : 0 ≤ z i := hV hzm.1 i
            nlinarith [(hq i).2]
        have h3 := supportFn_le (bddBelow_of_subset_nonneg
          (fun y hy => hV hy.1) hq0) hzK
        linarith
  exact hdK.congr_of_eventuallyEq heq

end Kreps.ClassicDemandTheory.Expenditure
