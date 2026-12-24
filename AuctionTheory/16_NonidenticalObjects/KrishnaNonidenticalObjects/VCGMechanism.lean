/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Mechanisms
import MWGMechanismDesign.Quasilinear
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The VCG mechanism for nonidentical objects

Krishna, *Auction Theory*, §16.2, pp. 229-230.

* `vcg_strategyProof`, `claim_16_dominant`: truth-telling is weakly dominant. This is derived from
  Groves' theorem, MWG Proposition 23.C.4.
* `exists_measurable_rule`: efficient allocation rules with well-defined expectations exist.
* `vcg_isRegular`, `claim_16_vcg_ic`, `claim_16_vcg_ir`: the VCG mechanism is incentive compatible
  and individually rational for arbitrary independent laws, without any moment condition.
* `efficient_ray`: the expected payoff in the VCG mechanism is the integral of (16.1) for every
  efficient allocation rule, whatever its selection.

**Departure.** (16.5) is printed with the welfare at the reported values
(`equation_16_5_printed_false`).
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- Krishna, p. 229: the VCG mechanism with the allocation rule `S`. -/
def vcg (S : AllocationRule ι K) : DirectMechanism ι K := ⟨S, vcgPay S⟩

/-! ### Dominance -/

/-- **Claim** (Krishna, p. 230), in the terms of MWG, Section 23.C: the VCG mechanism is a Groves
mechanism, so truth-telling is a dominant strategy equilibrium. The types of buyer `i` are the
elements of `𝒳ⁱ`. -/
theorem vcg_strategyProof {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) :
    MWG.MechanismDesign.StrategyProof
      (MWG.MechanismDesign.qlU
        (fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i)) fun _ => 0)
      fun θ => (S fun j => (θ j).1, fun i => -vcgPay S (fun j => (θ j).1) i) := by
  have hco : ∀ (θ : (j : ι) → {x // x ∈ X j}) (i : ι) (a : {x // x ∈ X i}),
      (fun j => (Function.update θ i a j).1) = Function.update (fun j => (θ j).1) i a.1 := by
    intro θ i a
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have h := MWG.MechanismDesign.proposition_23_C_4
    (v := fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i)) (fun _ => 0)
    (k := fun θ => S fun j => (θ j).1) (fun θ B => hS _ (fun j => (θ j).2) B)
    (h := fun i θ => -othersWelfare (fun j => (θ j).1) i
      (S (Function.update (fun j => (θ j).1) i 0)).1) (fun i θ a => by
        simp only [hco, Function.update_idem, othersWelfare_update])
  have he : (fun θ : (j : ι) → {x // x ∈ X j} => ((S fun j => (θ j).1 : Allocation ι K),
      fun i => -vcgPay S (fun j => (θ j).1) i)) = fun θ => (S fun j => (θ j).1,
        MWG.MechanismDesign.grovesTransfer
          (fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i))
          (fun θ => S fun j => (θ j).1) (fun i θ => -othersWelfare (fun j => (θ j).1) i
            (S (Function.update (fun j => (θ j).1) i 0)).1) θ) := by
    funext θ
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [vcgPay, MWG.MechanismDesign.grovesTransfer, othersWelfare]
    ring
  rw [he]
  exact h

/-- **Claim** (Krishna, pp. 229-230): in the VCG mechanism truth-telling is weakly dominant:
whatever the reports of the others, no report gives buyer `i` more than his true value vector. -/
theorem claim_16_dominant {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i) {i : ι}
    {z : PackageValue K} (hz : z ∈ X i) :
    x i ((S (Function.update x i z)).1 i) - vcgPay S (Function.update x i z) i ≤
      x i ((S x).1 i) - vcgPay S x i := by
  have h := vcg_strategyProof hS i (fun j => ⟨x j, hx j⟩) ⟨z, hz⟩
  have hco : (fun j => (Function.update (fun j => (⟨x j, hx j⟩ : {y // y ∈ X j})) i
      ⟨z, hz⟩ j).1) = Function.update x i z := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [MWG.MechanismDesign.qlU, hco] at h
  linarith

/-! ### One object: a test case -/

/-- The value vector of a buyer who values a single object at `v`. -/
def oneGood (v : ℝ) : PackageValue (Fin 1) := fun S => if 0 ∈ S then v else 0

/-- `oneGood v` satisfies the standing assumptions for `v ≥ 0`. -/
theorem isPackageValue_oneGood {v : ℝ} (hv : 0 ≤ v) : IsPackageValue (oneGood v) := by
  refine ⟨by simp [oneGood], fun S T hST => ?_⟩
  by_cases hS : 0 ∈ S
  · simp [oneGood, hS, hST hS]
  · by_cases hT : 0 ∈ T <;> simp [oneGood, hS, hT, hv]

omit [DecidableEq ι] in
/-- With one object, welfare is the value of the buyer who receives it. -/
theorem welfare_oneGood (v : ι → ℝ) (A : Allocation ι (Fin 1)) :
    welfare (fun i => oneGood (v i)) A.1 = v (owner A 0) := by
  classical
  simp [welfare, oneGood, mem_alloc_iff]

omit [DecidableEq ι] in
/-- With one object, an allocation is efficient iff the object goes to a buyer with the highest
value. -/
theorem isEfficient_oneGood (v : ι → ℝ) (A : Allocation ι (Fin 1)) :
    IsEfficient (fun i => oneGood (v i)) A ↔ ∀ j, v j ≤ v (owner A 0) := by
  classical
  refine ⟨fun h j => ?_, fun h B => ?_⟩
  · have := h (giveAll j)
    rw [welfare_oneGood, welfare_oneGood] at this
    have hj : owner (giveAll j : Allocation ι (Fin 1)) 0 = j :=
      (mem_alloc_iff _ _ _).1 (by simp)
    rwa [hj] at this
  · rw [welfare_oneGood, welfare_oneGood]; exact h _

omit [Fintype ι] in
/-- Changing one buyer's value of the single object. -/
theorem update_oneGood (v : ι → ℝ) (i : ι) (z : ℝ) :
    Function.update (fun j => oneGood (v j)) i (oneGood z) =
      fun j => oneGood (Function.update v i z j) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The value vector `0` with one object. -/
theorem oneGood_zero : oneGood 0 = 0 := by funext S; simp [oneGood]

/-- **Equation (16.5) is false as printed** (Krishna, p. 229). One object, buyer `0` values it at
`1` and buyer `1` at `0`. If buyer `0` reports `2`, his payoff is `1`, but
`W(z⁰, x¹) - W(0, x¹) = 2`. The first term `W(zⁱ, x⁻ⁱ)` is not maximised by truth-telling either:
it is larger at the report `2`. -/
theorem equation_16_5_printed_false :
    ∃ (S : AllocationRule (Fin 2) (Fin 1)) (x : Fin 2 → PackageValue (Fin 1))
      (z : PackageValue (Fin 1)),
      EfficientOn (fun _ => {y | IsPackageValue y}) S ∧ (∀ i, IsPackageValue (x i)) ∧
      IsPackageValue z ∧
      x 0 ((S (Function.update x 0 z)).1 0) - vcgPay S (Function.update x 0 z) 0 ≠
        maxWelfare (Function.update x 0 z) - maxWelfare (Function.update x 0 0) ∧
      maxWelfare x < maxWelfare (Function.update x 0 z) := by
  obtain ⟨S, hS⟩ := exists_efficient_rule (ι := Fin 2) (K := Fin 1)
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v]
  have hx : ∀ i, IsPackageValue (oneGood (v i)) := fun i => isPackageValue_oneGood (hv i)
  have hz : IsPackageValue (oneGood 2) := isPackageValue_oneGood (by norm_num)
  have hW : ∀ u : Fin 2 → ℝ, (∀ j, u j ≤ u 0) → maxWelfare (fun i => oneGood (u i)) = u 0 := by
    intro u hu
    refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
    · rw [welfare_oneGood, (mem_alloc_iff _ _ _).1 (?_ : (0 : Fin 1) ∈ (giveAll 0).1 (0 : Fin 2))]
      simp
    · rw [welfare_oneGood]; exact hu _
  have hW1 : maxWelfare (fun i => oneGood (v i)) = 1 := by
    rw [hW v (by intro j; fin_cases j <;> simp [v])]; simp [v]
  have hW2 : maxWelfare (Function.update (fun i => oneGood (v i)) 0 (oneGood 2)) = 2 := by
    rw [update_oneGood, hW _ (by intro j; fin_cases j <;> simp [v])]; simp
  have hW0 : maxWelfare (Function.update (fun i => oneGood (v i)) 0 0) = 0 := by
    rw [← oneGood_zero, update_oneGood, hW _ (by intro j; fin_cases j <;> simp [v])]; simp
  refine ⟨S, fun i => oneGood (v i), oneGood 2, hS _, hx, hz, ?_, by rw [hW1, hW2]; norm_num⟩
  have hd := claim_16_dominant (hS fun _ => {y | IsPackageValue y})
    (x := fun i => oneGood (v i)) hx (i := 0) hz
  rw [equation_16_5_truthful (hS fun _ => {y | IsPackageValue y})
    (fun _ => isPackageValue_zero) hx 0, hW1, hW0] at hd
  rw [hW2, hW0]
  intro he
  rw [he] at hd
  norm_num at hd

/-! ### Efficient rules with expectations -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq K] [Fintype K] in
/-- The value of a fixed package is a measurable function of the profile. -/
theorem measurable_value (i : ι) (T : Finset K) :
    Measurable fun x : ι → PackageValue K => x i T :=
  (measurable_pi_apply T).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
/-- The set of profiles at which `A` is efficient is measurable. -/
theorem measurableSet_efficient (A : Allocation ι K) :
    MeasurableSet {x : ι → PackageValue K | IsEfficient x A} := by
  classical
  have hw : ∀ B : ι → Finset K, Measurable fun x : ι → PackageValue K => welfare x B :=
    fun B => Finset.measurable_sum _ fun i _ => measurable_value i (B i)
  have : {x : ι → PackageValue K | IsEfficient x A} =
      ⋂ B : Allocation ι K, {x | welfare x B.1 ≤ welfare x A.1} := by
    ext x; simp [IsEfficient]
  rw [this]
  exact MeasurableSet.iInter fun B => measurableSet_le (hw _) (hw _)

omit [DecidableEq ι] in
/-- There is a measurable allocation rule that is efficient at every profile. It can be chosen to
select a given allocation whenever that allocation is efficient. -/
theorem exists_measurable_rule (A₀ : Allocation ι K) :
    ∃ S : AllocationRule ι K, (∀ A, MeasurableSet {x | S x = A}) ∧
      (∀ X : ι → Set (PackageValue K), EfficientOn X S) ∧ ∀ x, IsEfficient x A₀ → S x = A₀ := by
  classical
  have : Nonempty (Allocation ι K) := ⟨A₀⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Allocation ι K)
  have hne : ∀ x : ι → PackageValue K,
      (Finset.univ.filter fun k : Fin n => IsEfficient x (e.symm k)).Nonempty := fun x => by
    obtain ⟨A, hA⟩ := Finite.exists_max fun A : Allocation ι K => welfare x A.1
    exact ⟨e A, by simpa [IsEfficient] using hA⟩
  let S₁ : AllocationRule ι K := fun x => e.symm (Finset.min' _ (hne x))
  have hS₁ : ∀ x, IsEfficient x (S₁ x) := fun x =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).2
  have hmS₁ : ∀ A, MeasurableSet {x | S₁ x = A} := fun A => by
    have : {x : ι → PackageValue K | S₁ x = A} = {x | IsEfficient x A} ∩
        ⋂ k : Fin n, ⋂ (_ : k < e A), {x | IsEfficient x (e.symm k)}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro rfl
        refine ⟨hS₁ x, fun k hk hkE => ?_⟩
        have := Finset.min'_le (Finset.univ.filter fun k : Fin n => IsEfficient x (e.symm k)) k
          (by simpa using hkE)
        simp only [S₁, Equiv.apply_symm_apply] at hk
        exact absurd hk (not_lt.2 this)
      · rintro ⟨hA, hlt⟩
        rw [Equiv.symm_apply_eq]
        refine le_antisymm (Finset.min'_le _ _ (by simpa using hA)) ?_
        refine Finset.le_min' _ _ _ fun k hk => ?_
        by_contra hkA
        exact hlt k (not_le.1 hkA) (Finset.mem_filter.1 hk).2
    rw [this]
    exact (measurableSet_efficient A).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (measurableSet_efficient _).compl)
  refine ⟨fun x => if IsEfficient x A₀ then A₀ else S₁ x, fun A => ?_, fun X x _ => ?_,
    fun x hx => by simp only [hx, ↓reduceIte]⟩
  · have : {x : ι → PackageValue K | (if IsEfficient x A₀ then A₀ else S₁ x) = A} =
        ({x | IsEfficient x A₀} ∩ {_x | A₀ = A}) ∪ ({x | IsEfficient x A₀}ᶜ ∩ {x | S₁ x = A}) := by
      ext x
      by_cases hx : IsEfficient x A₀ <;> simp [hx]
    rw [this]
    exact ((measurableSet_efficient A₀).inter (MeasurableSet.const _)).union
      ((measurableSet_efficient A₀).compl.inter (hmS₁ A))
  · by_cases hx : IsEfficient x A₀
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]; exact hS₁ x

omit [DecidableEq ι] in
/-- A measurable function of the profile and of the allocation chosen at a measurable function of
the profile is measurable. -/
theorem measurable_joint {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    {F : (ι → PackageValue K) → Allocation ι K → ℝ} (hF : ∀ A, Measurable fun x => F x A)
    {g : (ι → PackageValue K) → ι → PackageValue K} (hg : Measurable g) :
    Measurable fun x => F x (S (g x)) := by
  intro t ht
  have : (fun x => F x (S (g x))) ⁻¹' t =
      ⋃ A : Allocation ι K, (g ⁻¹' {x | S x = A}) ∩ ((fun x => F x A) ⁻¹' t) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun A => (hg (hS A)).inter (hF A ht)

/-- The VCG payments are measurable functions of the reports. -/
theorem measurable_vcgPay {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    (i : ι) : Measurable fun x => vcgPay S x i := by
  have hF : ∀ A : Allocation ι K, Measurable fun x : ι → PackageValue K =>
      othersWelfare x i A.1 := fun A =>
    Finset.measurable_sum _ fun j _ => measurable_value j (A.1 j)
  exact (measurable_joint hS hF (measurable_update_left (a := i) (x := 0))).sub
    (measurable_joint hS hF measurable_id)

/-- The VCG mechanism has well-defined expectations: the payment after the report `z` lies between
`0` and `z(K)`. No moments of the value distributions are needed. -/
theorem vcg_isRegular {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    IsRegular μ X (vcg S) := by
  refine ⟨hm, fun i z hz => ?_⟩
  refine Integrable.of_bound
    ((measurable_vcgPay hm i).comp measurable_update_left).aestronglyMeasurable (z Finset.univ) ?_
  filter_upwards [hμ.ae_all] with ω hω
  have hω' := update_mem hω hz
  have h0 : ∀ i, 0 ∈ X i := fun i => (hX i).zero_mem
  have hzv := (hX i).value z hz
  have h1 := vcgPay_nonneg hS h0 hω' i
  have h2 := vcgPay_le hS h0 hω' (i := i) (by simpa using hzv.nonneg)
  rw [Function.update_self] at h2
  change ‖vcgPay S (Function.update ω i z) i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2.trans (hzv.mono _ _ (Finset.subset_univ _))

/-- Expected payoffs from different reports are compared pointwise. -/
theorem interimPayoff_mono {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hμ : IsCarried μ X) {M : DirectMechanism ι K}
    (hM : IsRegular μ X M) {i : ι} {x z : PackageValue K} (hx : x ∈ X i) (hz : z ∈ X i)
    (h : ∀ y, (∀ j, y j ∈ X j) → y i = x →
      x ((M.alloc (Function.update y i z)).1 i) - M.pay (Function.update y i z) i ≤
        x ((M.alloc y).1 i) - M.pay y i) :
    interimPayoff μ M i x z ≤ interimPayoff μ M i x x := by
  refine integral_mono_ae
    ((integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i z).sub (hM.integ i z hz))
    ((integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i x).sub (hM.integ i x hx)) ?_
  filter_upwards [hμ.ae_all] with ω hω
  have := h (Function.update ω i x) (update_mem hω hx) (by simp)
  rwa [Function.update_idem] at this

/-- **Claim** (Krishna, p. 230): the VCG mechanism is incentive compatible. -/
theorem claim_16_vcg_ic {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    IsIC μ X (vcg S) := by
  intro i x hx z hz
  refine interimPayoff_mono hμ (vcg_isRegular hX hμ hm hS) hx hz fun y hy hyx => ?_
  have := claim_16_dominant hS hy hz
  rwa [hyx] at this

/-- **Claim** (Krishna, p. 230): the expected payoff of buyer `i` in the VCG mechanism is
the expectation of `W(x) - W(0, x⁻ⁱ)`, for every efficient allocation rule. -/
theorem vcg_payoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι} {x : PackageValue K}
    (hx : x ∈ X i) :
    interimPayoff μ (vcg S) i x x =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_all] with ω hω
  have := equation_16_5_truthful hS (fun i => (hX i).zero_mem) (update_mem hω hx) i
  rwa [Function.update_self, Function.update_idem] at this

/-- **Claim** (Krishna, p. 230): the VCG mechanism is individually rational, and the payoff of a
buyer with value vector `0` is `0`. -/
theorem claim_16_vcg_ir {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hS : EfficientOn X S) :
    IsIR μ X (vcg S) ∧ ∀ i, interimPayoff μ (vcg S) i 0 0 = 0 := by
  refine ⟨fun i x hx => ?_, fun i => ?_⟩
  · rw [vcg_payoff_eq hX hμ hS hx]
    refine integral_nonneg fun ω => sub_nonneg.2 ?_
    have : Nonempty ι := ⟨i⟩
    have h := maxWelfare_zero_le (x := Function.update ω i x) (i := i)
      (by simpa using ((hX i).value x hx).nonneg)
    rwa [Function.update_idem] at h
  · rw [vcg_payoff_eq hX hμ hS (hX i).zero_mem]
    simp

/-! ### Efficient mechanisms -/

omit [DecidableEq ι] in
/-- `W(x)` is a measurable function of the profile. -/
theorem measurable_maxWelfare [Nonempty ι] :
    Measurable fun x : ι → PackageValue K => maxWelfare x := by
  classical
  obtain ⟨S, hm, hS, -⟩ := exists_measurable_rule (ι := ι) (K := K)
    (giveAll (Classical.arbitrary ι))
  have h : (fun x : ι → PackageValue K => maxWelfare x) = fun x => welfare x (S x).1 := by
    funext x
    exact equation_16_2 (hS (fun _ => Set.univ) x fun _ => Set.mem_univ _)
  rw [h]
  exact measurable_joint hm
    (fun A => Finset.measurable_sum _ fun i _ => measurable_value i (A.1 i)) measurable_id

/-- The gain in welfare from buyer `i`'s presence has an expectation. -/
theorem integrable_gain {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {i : ι} {x : PackageValue K} (hx : IsPackageValue x) :
    Integrable (fun ω => maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
      (Measure.pi μ) := by
  have : Nonempty ι := ⟨i⟩
  refine Integrable.of_bound ((measurable_maxWelfare.comp measurable_update_left).sub
    (measurable_maxWelfare.comp measurable_update_left)).aestronglyMeasurable (x Finset.univ) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  have h1 := maxWelfare_zero_le (x := Function.update ω i x) (i := i) (by simpa using hx.nonneg)
  rw [Function.update_idem] at h1
  have h2 : maxWelfare (Function.update ω i x) ≤
      x Finset.univ + maxWelfare (Function.update ω i 0) := maxWelfare_le fun A => by
    rw [welfare_update]
    exact add_le_add (hx.mono _ _ (Finset.subset_univ _)) (othersWelfare_le ω i A)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- The key step for Proposition 16.2. For any way `v(t)` of evaluating along the ray `t x` the
package that buyer `i` receives in efficient allocations, `∫₀¹ v` is the expected payoff in the VCG
mechanism. The selection of the efficient allocations, random or not, does not matter. -/
theorem efficient_ray {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) {V : ℝ → (ι → PackageValue K) → ℝ}
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (V t) (Measure.pi μ))
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, (∀ j, ω j ∈ X j) →
      maxWelfare (Function.update ω i (s • x)) + (t - s) * V s ω ≤
        maxWelfare (Function.update ω i (t • x))) :
    ∫ t in (0 : ℝ)..1, (∫ ω, V t ω ∂(Measure.pi μ)) =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  have hgain := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) => integrable_gain (μ := μ) (i := i)
    ((hX i).value _ ((hX i).smul_mem hx ht.1 ht.2))
  have h := (ray_integral (U := fun t : ℝ => ∫ ω, (maxWelfare (Function.update ω i (t • x)) -
    maxWelfare (Function.update ω i 0)) ∂(Measure.pi μ))
    (g := fun t => ∫ ω, V t ω ∂(Measure.pi μ)) fun s hs t ht => by
      rw [← integral_const_mul, ← integral_add (hgain s hs) ((hV s hs).const_mul _)]
      refine integral_mono_ae ((hgain s hs).add ((hV s hs).const_mul _)) (hgain t ht) ?_
      filter_upwards [hμ.ae_all] with ω hω
      have := hsub s hs t ht ω hω
      linarith).2
  simp only [one_smul, zero_smul, sub_self, integral_zero, zero_add] at h
  exact h.symm

end Krishna.NonidenticalObjects
