/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.VCGMechanism

/-!
# The VCG mechanism among efficient mechanisms

Krishna, *Auction Theory*, §16.2, p. 230: Proposition 16.2. The VCG mechanism is compared with every
efficient, incentive compatible and individually rational mechanism, for arbitrary independent laws
of the value vectors.

Efficient allocations need not be unique, so "the VCG mechanism" depends on a selection.

* `efficient_payoff_eq`: in every efficient and incentive compatible mechanism a buyer's expected
  payoff is that in the VCG mechanism plus a constant. The selections may differ.
* `proposition_16_2`: the expected payment of each buyer, for each of his value vectors, is at most
  that in the VCG mechanism with the same allocation rule.
* `proposition_16_2_noTies`: the same for the VCG mechanism with any efficient allocation rule, if
  ties have probability zero.
* `proposition_16_2_printed_false`: with ties and a different selection an efficient mechanism can
  give a higher expected payment of one buyer.
* `proposition_16_2_revenue`: the expected revenue of the VCG mechanism is maximal for every
  selection, with or without ties.
* `footnote_16_1_efficient`: randomised efficient allocation rules.
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- If `A` is efficient when buyer `i` has the value vector `s x`, then `x(Aⁱ)` is a subgradient of
`t ↦ W(t x, ω⁻ⁱ)` at `s`. -/
theorem efficient_subgradient {ω : ι → PackageValue K} {i : ι} {x : PackageValue K} (s t : ℝ)
    {A : Allocation ι K} (hA : IsEfficient (Function.update ω i (s • x)) A) :
    maxWelfare (Function.update ω i (s • x)) + (t - s) * x (A.1 i) ≤
      maxWelfare (Function.update ω i (t • x)) := by
  refine le_trans (le_of_eq ?_) (welfare_le_max _ A)
  rw [equation_16_2 hA, welfare_update, welfare_update]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a deterministic efficient rule, `∫₀¹ qⁱ(t x) · x dt` is the expected payoff in the VCG
mechanism, whatever the selection. -/
theorem efficient_ray_dot {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hm : ∀ A, MeasurableSet {x | M.alloc x = A})
    (hS : EfficientOn X M.alloc) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  rw [← efficient_ray hX hμ hx
    (V := fun t ω => x ((M.alloc (Function.update ω i (t • x))).1 i))
    (fun t _ => integrable_alloc_comp hm (fun A => x (A.1 i)) i (t • x))
    fun s hs t _ ω hω => efficient_subgradient s t
      (hS _ (update_mem hω ((hX i).smul_mem hx hs.1 hs.2)))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (integral_value_eq hm i x (t • x)).symm

/-- In every efficient and incentive compatible mechanism the expected payoff of buyer `i` is his
expected payoff in the VCG mechanism plus his payoff at the value vector `0`. The efficient
allocation rules of the two mechanisms may differ. -/
theorem efficient_payoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) :
    interimPayoff μ M i x x =
      interimPayoff μ M i 0 0 + interimPayoff μ (vcg S) i x x := by
  rw [(equation_16_1 hX hM hIC hx).2, efficient_ray_dot hX hμ hM.meas hE hx,
    vcg_payoff_eq hX hμ hS hx]

/-- Krishna, p. 230: the expected payoff of a buyer in the VCG mechanism is the lowest among all
efficient, incentive compatible and individually rational mechanisms. -/
theorem efficient_payoff_ge {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) :
    interimPayoff μ (vcg S) i x x ≤ interimPayoff μ M i x x := by
  rw [efficient_payoff_eq hX hμ hM hE hIC hS hx]
  linarith [hIR i 0 (hX i).zero_mem]

/-- **Proposition 16.2** (Krishna, p. 230): the expected payment of each buyer, at each of his value
vectors, in an efficient, incentive compatible and individually rational mechanism is at most his
expected payment in the VCG mechanism with the same allocation rule, which is itself efficient,
incentive compatible and individually rational. The laws of the value vectors are arbitrary. -/
theorem proposition_16_2 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) :
    (IsRegular μ X (vcg M.alloc) ∧ IsIC μ X (vcg M.alloc) ∧ IsIR μ X (vcg M.alloc)) ∧
      ∀ i, ∀ x ∈ X i, interimPay μ M i x ≤ interimPay μ (vcg M.alloc) i x := by
  have hV := vcg_isRegular hX hμ hM.meas hE
  refine ⟨⟨hV, claim_16_vcg_ic hX hμ hM.meas hE, (claim_16_vcg_ir hX hμ hE).1⟩,
    fun i x hx => ?_⟩
  have h1 := efficient_payoff_ge hX hμ hM hE hIC hIR hE hx
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hV x hx] at h1
  have h2 : allocProb μ (vcg M.alloc) i x = allocProb μ M i x := rfl
  rw [h2] at h1
  linarith

/-- Ties do not matter: for each value vector `z` of buyer `i` and almost all values of the others,
buyer `i`'s value of his package is the same in all efficient allocations. This holds in
particular if the efficient allocation is almost surely unique. -/
def NoTies (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) : Prop :=
  ∀ i, ∀ z ∈ X i, ∀ᵐ ω ∂(Measure.pi μ), ∀ A B : Allocation ι K,
    IsEfficient (Function.update ω i z) A → IsEfficient (Function.update ω i z) B →
      z (A.1 i) = z (B.1 i)

/-- **Proposition 16.2** (Krishna, p. 230) for the VCG mechanism with a fixed efficient allocation
rule `S`: if ties have probability zero, then the expected payment of each buyer is at most that in
the VCG mechanism, whatever efficient allocation rule the other mechanism uses. -/
theorem proposition_16_2_noTies {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) (hT : NoTies μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) (i : ι) {x : PackageValue K}
    (hx : x ∈ X i) : interimPay μ M i x ≤ interimPay μ (vcg S) i x := by
  have hV := vcg_isRegular hX hμ hm hS
  have h1 := efficient_payoff_ge hX hμ hM hE hIC hIR hS hx
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hV x hx] at h1
  have h2 : dot (allocProb μ (vcg S) i x) x = dot (allocProb μ M i x) x := by
    rw [← integral_value_eq hM.meas, ← integral_value_eq hV.meas]
    refine integral_congr_ae ?_
    filter_upwards [hT i x hx, hμ.ae_all] with ω hω hωX
    exact hω _ _ (hS _ (update_mem hωX hx)) (hE _ (update_mem hωX hx))
  linarith

/-! ### Expected revenue -/

omit [Fintype K] [DecidableEq K] in
/-- Drawing a report from `μ i` and the others' values from the prior gives the prior. -/
theorem measurePreserving_report (μ : ι → Measure (PackageValue K))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : PackageValue K × (ι → PackageValue K) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hmeas : Measurable fun p : PackageValue K × (ι → PackageValue K) =>
      Function.update p.2 i p.1 := measurable_update'.comp measurable_swap
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun p : PackageValue K × (ι → PackageValue K) => Function.update p.2 i p.1) ⁻¹'
      Set.univ.pi s = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj; simpa using h.1
      · simpa [Function.update_of_ne hj] using h.2 j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype K] [DecidableEq K] in
/-- An ex ante expectation is the expectation of the interim expectations. -/
theorem integral_report {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {h : (ι → PackageValue K) → ℝ} (hh : Integrable h (Measure.pi μ)) :
    Integrable (fun z => ∫ ω, h (Function.update ω i z) ∂(Measure.pi μ)) (μ i) ∧
      ∫ x, h x ∂(Measure.pi μ) = ∫ z, ∫ ω, h (Function.update ω i z) ∂(Measure.pi μ) ∂(μ i) := by
  have hp := measurePreserving_report μ i
  have h1 : Integrable (fun p : PackageValue K × (ι → PackageValue K) =>
      h (Function.update p.2 i p.1)) ((μ i).prod (Measure.pi μ)) :=
    hp.integrable_comp_of_integrable hh
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1]
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hh.aestronglyMeasurable)

/-- The seller's expected revenue in the mechanism `M` under truth-telling. -/
noncomputable def expectedRevenue (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) :
    ℝ :=
  ∫ x, ∑ i, M.pay x i ∂(Measure.pi μ)

omit [DecidableEq ι] in
/-- The realised value of a buyer's package has an expectation if the values do. -/
theorem integrable_own_value {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    (hv : ∀ i T, Integrable (fun x => x T) (μ i)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (i : ι) :
    Integrable (fun x => x i ((S x).1 i)) (Measure.pi μ) := by
  have h1 : ∀ T, Integrable (fun x : ι → PackageValue K => x i T) (Measure.pi μ) := fun T =>
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hv i T)
  refine Integrable.mono' (g := fun x => ∑ T, |x i T|)
    (integrable_finsetSum _ fun T _ => (h1 T).abs)
    (measurable_joint hm (fun A => measurable_value i (A.1 i)) measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun T => |x i T|) (fun T _ => abs_nonneg _) (Finset.mem_univ _)

/-- The VCG payments have ex ante expectations if the values do. -/
theorem integrable_vcgPay {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    (hv : ∀ i T, Integrable (fun x => x T) (μ i)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) (i : ι) :
    Integrable (fun x => vcgPay S x i) (Measure.pi μ) := by
  refine Integrable.mono' (integrable_own_value hv hm i)
    (measurable_vcgPay hm i).aestronglyMeasurable ?_
  filter_upwards [hμ.ae_all] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (vcgPay_nonneg hS (fun i => (hX i).zero_mem) hx i)]
  exact vcgPay_le hS (fun i => (hX i).zero_mem) hx ((hX i).value _ (hx i)).nonneg

/-- **Claim** (Krishna, p. 230): the VCG mechanism raises the highest expected revenue among all
efficient, incentive compatible and individually rational mechanisms. This holds for every
selection of efficient allocations in the VCG mechanism, also if ties have positive probability. The
expectations of the values and of the payments are assumed to exist. -/
theorem proposition_16_2_revenue {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    (hv : ∀ i T, Integrable (fun x => x T) (μ i))
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M)
    (hpay : ∀ i, Integrable (fun x => M.pay x i) (Measure.pi μ)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    expectedRevenue μ M ≤ expectedRevenue μ (vcg S) := by
  have hpayV := integrable_vcgPay hX hμ hv hm hS
  have hu : ∀ i, Integrable (fun x => x i ((M.alloc x).1 i) - M.pay x i) (Measure.pi μ) :=
    fun i => (integrable_own_value hv hM.meas i).sub (hpay i)
  have huV : ∀ i, Integrable (fun x => x i ((S x).1 i) - vcgPay S x i) (Measure.pi μ) :=
    fun i => (integrable_own_value hv hm i).sub (hpayV i)
  -- each buyer's ex ante payoff is at least that in the VCG mechanism
  have hle : ∀ i, ∫ x, (x i ((S x).1 i) - vcgPay S x i) ∂(Measure.pi μ) ≤
      ∫ x, (x i ((M.alloc x).1 i) - M.pay x i) ∂(Measure.pi μ) := fun i => by
    have h1 := integral_report i (hu i)
    have h2 := integral_report i (huV i)
    rw [h1.2, h2.2]
    refine integral_mono_ae h2.1 h1.1 ?_
    filter_upwards [hμ i] with z hz
    simp only [Function.update_self]
    exact efficient_payoff_ge hX hμ hM hE hIC hIR hS hz
  -- total payoffs plus revenue equal maximal welfare in both mechanisms
  have hW : ∫ x, ∑ i, x i ((M.alloc x).1 i) ∂(Measure.pi μ) =
      ∫ x, ∑ i, x i ((S x).1 i) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_all] with x hx
    have h1 := equation_16_2 (hE x hx)
    have h2 := equation_16_2 (hS x hx)
    exact h1.symm.trans h2
  have e1 : ∫ x, ∑ i, x i ((M.alloc x).1 i) ∂(Measure.pi μ) = expectedRevenue μ M +
      ∑ i, ∫ x, (x i ((M.alloc x).1 i) - M.pay x i) ∂(Measure.pi μ) := by
    rw [expectedRevenue, ← integral_finsetSum _ fun i _ => hu i,
      ← integral_add (integrable_finsetSum _ fun i _ => hpay i)
        (integrable_finsetSum _ fun i _ => hu i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_sub_distrib]
    ring
  have e2 : ∫ x, ∑ i, x i ((S x).1 i) ∂(Measure.pi μ) = expectedRevenue μ (vcg S) +
      ∑ i, ∫ x, (x i ((S x).1 i) - vcgPay S x i) ∂(Measure.pi μ) := by
    have hp : ∀ i, Integrable (fun x => (vcg S).pay x i) (Measure.pi μ) := hpayV
    rw [expectedRevenue, ← integral_finsetSum _ fun i _ => huV i,
      ← integral_add (integrable_finsetSum _ fun i _ => hp i)
        (integrable_finsetSum _ fun i _ => huV i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_sub_distrib, vcg]
    ring
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
  linarith

/-! ### Ties -/

/-- **Proposition 16.2 is false for a fixed selection if ties have positive probability** (Krishna,
p. 230). One object and two buyers who both value it at `1`. If the VCG mechanism gives the object
to buyer `1` in case of a tie, buyer `0` pays nothing. The mechanism that gives the object to buyer
`0` in case of a tie and charges the VCG payments for this selection is also efficient, incentive
compatible and individually rational, and buyer `0` pays `1`. -/
theorem proposition_16_2_printed_false :
    ∃ (μ : Fin 2 → Measure (PackageValue (Fin 1))) (S : AllocationRule (Fin 2) (Fin 1))
      (M : DirectMechanism (Fin 2) (Fin 1)) (x : PackageValue (Fin 1)),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ IsCarried μ (fun _ => {y | IsPackageValue y}) ∧
      (∀ A, MeasurableSet {x | S x = A}) ∧ EfficientOn (fun _ => {y | IsPackageValue y}) S ∧
      IsRegular μ (fun _ => {y | IsPackageValue y}) M ∧
      EfficientOn (fun _ => {y | IsPackageValue y}) M.alloc ∧
      IsIC μ (fun _ => {y | IsPackageValue y}) M ∧ IsIR μ (fun _ => {y | IsPackageValue y}) M ∧
      IsPackageValue x ∧ interimPay μ (vcg S) 0 x < interimPay μ M 0 x := by
  obtain ⟨S₀, hm₀, hE₀, hs₀⟩ := exists_measurable_rule (giveAll 0 : Allocation (Fin 2) (Fin 1))
  obtain ⟨S₁, hm₁, hE₁, hs₁⟩ := exists_measurable_rule (giveAll 1 : Allocation (Fin 2) (Fin 1))
  have h1 : IsPackageValue (oneGood 1) := isPackageValue_oneGood zero_le_one
  let μ : Fin 2 → Measure (PackageValue (Fin 1)) := fun _ => Measure.dirac (oneGood 1)
  have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    simp only [μ]; infer_instance
  have hX : ∀ _ : Fin 2, IsTypeSet {y : PackageValue (Fin 1) | IsPackageValue y} :=
    fun _ => isTypeSet_all
  have hc : IsCarried μ (fun _ => {y | IsPackageValue y}) := fun i => by
    simp only [μ]
    exact (ae_dirac_iff (hX 0).closed.measurableSet).2 h1
  have hpi : Measure.pi μ = Measure.dirac fun _ => oneGood 1 := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [μ, Measure.dirac_apply' _ (hs _), Fin.prod_univ_two]
    by_cases ha : oneGood 1 ∈ s 0 <;> by_cases hb : oneGood 1 ∈ s 1 <;>
      simp [Fin.forall_fin_two, ha, hb]
  have hown : ∀ j : Fin 2, owner (giveAll j : Allocation (Fin 2) (Fin 1)) 0 = j := fun j =>
    (mem_alloc_iff _ _ _).1 (by simp)
  have heff : ∀ j : Fin 2, IsEfficient (fun _ : Fin 2 => oneGood 1) (giveAll j) := fun j =>
    (isEfficient_oneGood (fun _ => 1) _).2 fun _ => le_rfl
  have hupd : Function.update (fun _ : Fin 2 => oneGood 1) 0 (oneGood 1) =
      fun _ => oneGood 1 := Function.update_eq_self _ _
  have hx1 : ∀ i : Fin 2, (fun _ : Fin 2 => oneGood 1) i ∈
      (fun _ : Fin 2 => {y | IsPackageValue y}) i := fun _ => h1
  have hpay : ∀ (S : AllocationRule (Fin 2) (Fin 1)) (j : Fin 2),
      (∀ A, MeasurableSet {x | S x = A}) →
      EfficientOn (fun _ => {y | IsPackageValue y}) S → S (fun _ => oneGood 1) = giveAll j →
      interimPay μ (vcg S) 0 (oneGood 1) = if j = 0 then 1 else 0 := by
    intro S j hm hE hj
    have hpm : Measurable fun ω : Fin 2 → PackageValue (Fin 1) =>
        vcgPay S (Function.update ω 0 (oneGood 1)) 0 :=
      (measurable_vcgPay hm 0).comp measurable_update_left
    change ∫ ω, vcgPay S (Function.update ω 0 (oneGood 1)) 0 ∂(Measure.pi μ) = _
    rw [hpi, integral_dirac' _ _ hpm.stronglyMeasurable, hupd,
      equation_16_4 hE (fun _ => isPackageValue_zero) hx1, hj]
    have hW : maxWelfare (Function.update (fun _ : Fin 2 => oneGood 1) 0 0) = 1 := by
      rw [← oneGood_zero, update_oneGood (fun _ => 1)]
      refine (maxWelfare_eq_of (giveAll 1) ?_ fun B => ?_).1
      · rw [welfare_oneGood, hown]; simp
      · rw [welfare_oneGood]
        generalize owner B 0 = k
        fin_cases k <;> simp
    rw [hW]
    have hO : othersWelfare (fun _ : Fin 2 => oneGood 1) 0
        (giveAll j : Allocation (Fin 2) (Fin 1)).1 = if j = 1 then 1 else 0 := by
      have : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [othersWelfare, this, Finset.sum_singleton]
      simp [oneGood, giveAll]
    rw [hO]
    fin_cases j <;> simp
  refine ⟨μ, S₁, vcg S₀, oneGood 1, hμp, hc, hm₁, hE₁ _, vcg_isRegular hX hc hm₀ (hE₀ _), hE₀ _,
    claim_16_vcg_ic hX hc hm₀ (hE₀ _), (claim_16_vcg_ir hX hc (hE₀ _)).1, h1, ?_⟩
  rw [hpay S₁ 1 hm₁ (hE₁ _) (hs₁ _ (heff 1)), hpay S₀ 0 hm₀ (hE₀ _) (hs₀ _ (heff 0))]
  norm_num

/-- A buyer's value of a single object is uniform on `[0, 1]`. -/
noncomputable def uniformGood : Measure (PackageValue (Fin 1)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map oneGood

/-- `oneGood` is measurable. -/
theorem measurable_oneGood : Measurable oneGood := by
  refine measurable_pi_iff.2 fun T => ?_
  by_cases h : 0 ∈ T
  · simp only [oneGood, h, ↓reduceIte]
    exact measurable_id
  · simp [oneGood, h]

/-- Every value vector for one object is `oneGood v`, where `v` is the value of the object. -/
theorem eq_oneGood {x : PackageValue (Fin 1)} (hx : IsPackageValue x) : x = oneGood (x {0}) := by
  funext T
  by_cases h : 0 ∈ T
  · have : T = {0} := by ext a; fin_cases a; simp [h]
    simp [oneGood, this]
  · have : T = ∅ := by ext a; fin_cases a; simp [h]
    simp [oneGood, this, hx.empty]

/-- An instance of the hypotheses of Propositions 16.1 and 16.2, with ties of probability zero: one
object and any number of buyers with independent uniformly distributed values. -/
theorem noTies_instance :
    (∀ _ : ι, IsProbabilityMeasure uniformGood) ∧
      (∀ _ : ι, IsTypeSet {x : PackageValue (Fin 1) | IsPackageValue x}) ∧
      IsCarried (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) ∧
      (∀ (_ : ι) T, Integrable (fun x => x T) uniformGood) ∧
      NoTies (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) := by
  have hX := isTypeSet_all (K := Fin 1)
  have hP0 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hP : IsProbabilityMeasure uniformGood :=
    (Measure.isProbabilityMeasure_map_iff measurable_oneGood.aemeasurable).2 hP0
  have hc : IsCarried (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) := fun _ => by
    refine (ae_map_iff measurable_oneGood.aemeasurable hX.closed.measurableSet).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact isPackageValue_oneGood hv.1
  refine ⟨fun _ => hP, fun _ => hX, hc, fun _ T => ?_, fun i z hz => ?_⟩
  · refine Integrable.of_bound (measurable_pi_apply T).aestronglyMeasurable 1 ?_
    refine (ae_map_iff measurable_oneGood.aemeasurable
      (measurableSet_le (measurable_pi_apply T).norm measurable_const)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    by_cases h : 0 ∈ T <;> simp [oneGood, h, abs_of_nonneg hv.1, hv.2]
  have hne : ∀ j : ι, ∀ᵐ ω ∂(Measure.pi fun _ : ι => uniformGood), ω j {0} ≠ z {0} := by
    intro j
    refine (measurePreserving_eval (fun _ : ι => uniformGood) j).quasiMeasurePreserving.ae
      (p := fun x => x {0} ≠ z {0}) ?_
    refine (ae_map_iff measurable_oneGood.aemeasurable
      ((measurable_pi_apply _) (measurableSet_singleton (z {0})).compl)).2 ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (z {0}))] with v hv
    simpa [oneGood] using hv
  filter_upwards [hc.ae_all, ae_all_iff.2 hne] with ω hω hωne A B hA hB
  have hz' := eq_oneGood hz
  have hωe : ω = fun j => oneGood (ω j {0}) := funext fun j => eq_oneGood (hω j)
  set v : ι → ℝ := Function.update (fun j => ω j {0}) i (z {0}) with hv
  have he : Function.update ω i z = fun j => oneGood (v j) := by
    conv_lhs => rw [hωe, hz', update_oneGood]
  rw [he, isEfficient_oneGood] at hA hB
  have hvi : v i = z {0} := by simp [hv]
  have hkey : ∀ C D : Allocation ι (Fin 1), (∀ j, v j ≤ v (owner C 0)) →
      (∀ j, v j ≤ v (owner D 0)) → owner C 0 = i → owner D 0 = i := by
    intro C D hC hD hCi
    by_contra hDi
    have h1 : v (owner D 0) = v i := le_antisymm (hCi ▸ hC _) (hD i)
    rw [hvi, hv, Function.update_of_ne hDi] at h1
    exact hωne _ h1
  have hmem : (0 : Fin 1) ∈ A.1 i ↔ (0 : Fin 1) ∈ B.1 i := by
    rw [mem_alloc_iff, mem_alloc_iff]
    exact ⟨hkey A B hA hB, hkey B A hB hA⟩
  have hAB : A.1 i = B.1 i := by
    ext a; fin_cases a; exact hmem
  rw [hAB]

/-! ### Randomised efficient rules -/

/-- **Footnote 1** (Krishna, p. 228) for Proposition 16.2: let a randomised mechanism be incentive
compatible, and let it choose only efficient allocations with positive probability. Then the
expected payoff of buyer `i` is his payoff at the value vector `0` plus his expected payoff in the
VCG mechanism. If the former is nonnegative, his expected payment is at most the expected value of
his package less his payoff in the VCG mechanism. -/
theorem footnote_16_1_efficient {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) {M : RandomMechanism ι K}
    (hM : M.IsRegular μ X) (hIC : M.IsIC μ X)
    (hE : ∀ y, (∀ i, y i ∈ X i) → ∀ σ, M.lottery y σ ≠ 0 → IsEfficient y (ofAssign σ))
    {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    M.interimPayoff μ i x x = M.interimPayoff μ i 0 0 + interimPayoff μ (vcg S) i x x ∧
      (0 ≤ M.interimPayoff μ i 0 0 →
        M.interimPay μ i x ≤ dot (M.allocProb μ i x) x - interimPayoff μ (vcg S) i x x) := by
  have hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ X i := fun t ht => (hX i).smul_mem hx ht.1 ht.2
  have h1 : ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x =
      interimPayoff μ (vcg S) i x x := by
    rw [vcg_payoff_eq hX hμ hS hx, ← efficient_ray hX hμ hx
      (V := fun t ω => M.value (Function.update ω i (t • x)) i x)
      (fun t ht => (RandomMechanism.interimPayoff_eq hM x (hq t ht)).1.1)
      fun s hs t _ ω hω => ?_]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact (RandomMechanism.interimPayoff_eq hM x (hq t ht)).1.2.symm
    · set y := Function.update ω i (s • x) with hy
      have hyX := update_mem hω (hq s hs)
      have h2 : ∑ σ, M.lottery y σ * (maxWelfare y + (t - s) * x ((ofAssign σ).1 i)) ≤
          ∑ σ, M.lottery y σ * maxWelfare (Function.update ω i (t • x)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        by_cases h0 : M.lottery y σ = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (efficient_subgradient s t (hE y hyX σ h0))
            (M.nonneg _ _)
      rw [← Finset.sum_mul, M.sum_one, one_mul] at h2
      refine le_trans (le_of_eq ?_) h2
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.sum_one, one_mul,
        RandomMechanism.value, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by ring
  have h3 := (footnote_16_1_payoff hX hM hIC hx).2
  rw [h1] at h3
  refine ⟨h3, fun h0 => ?_⟩
  have h4 := (RandomMechanism.interimPayoff_eq hM x hx).2
  linarith

end Krishna.NonidenticalObjects
