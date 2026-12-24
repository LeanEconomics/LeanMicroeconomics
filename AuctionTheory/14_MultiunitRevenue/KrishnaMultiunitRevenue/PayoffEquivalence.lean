/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.AuctionForms
import KrishnaMultiunitRevenue.SubgradientIntegrals
import KrishnaMultiunitPrivate.TwoBidderUniform
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Revenue equivalence with value vectors

Krishna, *Auction Theory*, §14.1 (pp. 204-206) and the chapter notes (p. 211).

* `maxPayoff`: the function `U^i` of (14.2); `allocVec`: the function `q^i` on the value vectors.
* `equation_14_1`, `equation_14_2`, `equation_14_3`, `claim_14_payoff_convex`, `equation_14_4`,
  `equation_14_5`: the steps of the argument, for the equilibria of an arbitrary auction form.
* `proposition_14_1`: two auctions with the same allocation rule have the same payoff and payment
  functions up to additive constants. `proposition_14_1_zero`: the constants vanish if the type with
  the value vector `0` pays nothing.
* `payoff_equivalence`: a more general form. The signals need not be the value vectors, the
  equilibrium conditions are needed for the types in a set `T` only, and only the expected *values*
  `q^i(x) · x` of the allocations have to agree.
* `proposition_14_1_ae`: it is enough that the allocation probabilities agree for almost all types.
* `claim_14_path_independent`, `claim_14_selection`: the chapter notes.
* `expRevenue_eq`, `claim_14_revenue`: expected revenue is the sum of the expected payments.

No differentiability is assumed: `U^i` has bounded subgradients, so it is Lipschitz continuous.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {B B' : ι → Type*} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- **Equation (14.2)** (Krishna, p. 204): `U^i(v) = max_z q^i(z) · v - m^i(z)`, the highest payoff
that bidder `i` can get with the values `v` by acting like one of the types `z`. -/
noncomputable def maxPayoff (A : AuctionForm ι K B) (μ : ∀ i, Measure (X i))
    (β : ∀ i, X i → B i) (i : ι) (v : Fin K → ℝ) : ℝ :=
  sSup (Set.range fun z : X i => A.allocProb μ β i (β i z) ⬝ᵥ v - A.expPay μ β i (β i z))

/-! ### General signals -/

variable [∀ i, MeasurableSingletonClass (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {val : ∀ i, X i → BidVec K} {A : AuctionForm ι K B}
  {β : ∀ i, X i → B i} {T : ∀ i, Set (X i)}

/-- (14.1) and (14.2) for general signals: in equilibrium the payoff of a type in `T` is
`U^i(val_i(t))`, the maximum in (14.2). -/
theorem maxPayoff_eq (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β)
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β) {i : ι} {t : X i} (ht : t ∈ T i) :
    IsGreatest (Set.range fun z : X i =>
        A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z))
      (A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t)) ∧
    maxPayoff A μ β i (val i t).1 =
      A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t) := by
  have h1 : IsGreatest (Set.range fun z : X i =>
        A.allocProb μ β i (β i z) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i z))
      (A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 - A.expPay μ β i (β i t)) := by
    refine ⟨⟨t, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h2 := heq i t ht (β i z)
    rwa [AuctionForm.interim_eq hval h, AuctionForm.interim_eq hval h] at h2
  exact ⟨h1, h1.csSup_eq⟩

/-- The value vectors of the types in `T`. -/
def valueVectors (val : ∀ i, X i → BidVec K) (T : ∀ i, Set (X i)) (i : ι) : Set (Fin K → ℝ) :=
  {v | ∃ t ∈ T i, (val i t).1 = v}

open Classical in
/-- A type in `T` with the value vector `v`. -/
noncomputable def typeOf (val : ∀ i, X i → BidVec K) (T : ∀ i, Set (X i)) (i : ι) (t₀ : X i)
    (v : Fin K → ℝ) : X i :=
  if h : v ∈ valueVectors val T i then h.choose else t₀

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (X i)] in
omit [∀ i, MeasurableSingletonClass (X i)] in
theorem typeOf_spec {i : ι} {t₀ : X i} {v : Fin K → ℝ} (h : v ∈ valueVectors val T i) :
    typeOf val T i t₀ v ∈ T i ∧ (val i (typeOf val T i t₀ v)).1 = v := by
  unfold typeOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- (14.3) for general signals: the allocation probabilities are subgradients of `U^i`. -/
theorem maxPayoff_subgradient (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β)
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β) (i : ι) (t₀ : X i) :
    IsSubgradientOn (valueVectors val T i) (maxPayoff A μ β i)
      fun v => A.allocProb μ β i (β i (typeOf val T i t₀ v)) := by
  intro x hx z hz
  obtain ⟨hx1, hx2⟩ := typeOf_spec (t₀ := t₀) hx
  obtain ⟨hz1, hz2⟩ := typeOf_spec (t₀ := t₀) hz
  have h1 := maxPayoff_eq hval h heq hx1
  have h2 := maxPayoff_eq hval h heq hz1
  have h3 := h2.1.2 ⟨typeOf val T i t₀ x, rfl⟩
  rw [hx2] at h1
  rw [hz2] at h2 h3
  rw [h1.2, h2.2, dotProduct_sub]
  dsimp only at h3 ⊢
  linarith

/-- **Revenue equivalence**, general form. Two auctions `A` and `A'` and equilibria of them are
given, for the same independent signals. The equilibrium conditions may be restricted to the types
in sets `T i` whose value vectors include with `x` also `s x`, for `0 ≤ s ≤ 1`. If for every type
the expected value `q(t) · x` of the units that he wins is the same in both auctions, then the
payoffs differ by the same constant for all types, and so do the payments. The constants are
determined by a type `t₀` with the value vector `0`. -/
theorem payoff_equivalence {A' : AuctionForm ι K B'} {β' : ∀ i, X i → B' i}
    (hval : ∀ i, Measurable (val i)) (h : A.IsRegular μ β) (h' : A'.IsRegular μ β')
    (heq : (A.game (SignalStructure.indep μ) val).IsBNEOn T β)
    (heq' : (A'.game (SignalStructure.indep μ) val).IsBNEOn T β') {i : ι}
    (hray : ∀ t ∈ T i, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ t' ∈ T i, (val i t').1 = s • (val i t).1)
    (hq : ∀ t ∈ T i, A.allocProb μ β i (β i t) ⬝ᵥ (val i t).1 =
      A'.allocProb μ β' i (β' i t) ⬝ᵥ (val i t).1) {t₀ : X i} (ht₀ : t₀ ∈ T i)
    (hv₀ : (val i t₀).1 = 0) {t : X i} (ht : t ∈ T i) :
    (A'.game (SignalStructure.indep μ) val).interim β' i t (β' i t) =
        (A.game (SignalStructure.indep μ) val).interim β i t (β i t) +
          (A.expPay μ β i (β i t₀) - A'.expPay μ β' i (β' i t₀)) ∧
      A'.expPay μ β' i (β' i t) = A.expPay μ β i (β i t) -
        (A.expPay μ β i (β i t₀) - A'.expPay μ β' i (β' i t₀)) := by
  have hmem : ∀ t ∈ T i, (val i t).1 ∈ valueVectors val T i := fun t ht => ⟨t, ht, rfl⟩
  have hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • (val i t).1 ∈ valueVectors val T i := fun s hs =>
    hray t ht s hs
  have h1 := (subgradient_ray (maxPayoff_subgradient hval h heq i t₀) zero_le_one
    (fun v _ k => AuctionForm.abs_allocProb_le h i _ k) hs).2
  have h2 := (subgradient_ray (maxPayoff_subgradient hval h' heq' i t₀) zero_le_one
    (fun v _ k => AuctionForm.abs_allocProb_le h' i _ k) hs).2
  have h3 : ∫ s in (0 : ℝ)..1, A.allocProb μ β i (β i (typeOf val T i t₀ (s • (val i t).1))) ⬝ᵥ
      (val i t).1 = ∫ s in (0 : ℝ)..1, A'.allocProb μ β' i (β' i (typeOf val T i t₀
        (s • (val i t).1))) ⬝ᵥ (val i t).1 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs1 => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs1
    obtain ⟨h4, h5⟩ := typeOf_spec (t₀ := t₀) (hs s ⟨hs1.1.le, hs1.2⟩)
    have h6 := hq _ h4
    rw [h5, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h6
    exact mul_left_cancel₀ hs1.1.ne' h6
  have e1 := (maxPayoff_eq hval h heq ht).2
  have e2 := (maxPayoff_eq hval h' heq' ht).2
  have e3 := (maxPayoff_eq hval h heq ht₀).2
  have e4 := (maxPayoff_eq hval h' heq' ht₀).2
  rw [hv₀, dotProduct_zero, zero_sub] at e3 e4
  rw [AuctionForm.interim_eq hval h, AuctionForm.interim_eq hval h', ← e1, ← e2, h1, h2, h3, e3, e4]
  have h7 := hq t ht
  rw [h1, h3, e3] at e1
  rw [h2, e4] at e2
  constructor <;> linarith

/-! ### Value vectors as signals -/

variable {ω : ℝ} {ν : ι → Measure (valueSet ω K)} [∀ i, IsProbabilityMeasure (ν i)]
  {γ : ∀ i, valueSet ω K → B i}

/-- The set of value vectors contains with `x` also `s x`, for `0 ≤ s ≤ 1`. -/
theorem smul_mem_valueSet {x : Fin K → ℝ} (hx : x ∈ valueSet ω K) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : s • x ∈ valueSet ω K := by
  refine ⟨fun k l hkl => mul_le_mul_of_nonneg_left (hx.1 hkl) hs.1, fun k => ?_⟩
  have h1 := hx.2 k
  refine ⟨mul_nonneg hs.1 h1.1, ?_⟩
  calc s * x k ≤ 1 * x k := mul_le_mul_of_nonneg_right hs.2 h1.1
    _ ≤ ω := by rw [one_mul]; exact h1.2

theorem convex_valueSet : Convex ℝ (valueSet ω K) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k l hkl => add_le_add (mul_le_mul_of_nonneg_left (hx.1 hkl) ha)
    (mul_le_mul_of_nonneg_left (hy.1 hkl) hb), fun k => ?_⟩
  have h1 := hx.2 k
  have h2 := hy.2 k
  change 0 ≤ a * x k + b * y k ∧ a * x k + b * y k ≤ ω
  constructor
  · exact add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
  · have h3 := mul_le_mul_of_nonneg_left h1.2 ha
    have h4 := mul_le_mul_of_nonneg_left h2.2 hb
    have h5 : a * ω + b * ω = ω := by rw [← add_mul, hab, one_mul]
    linarith

open Classical in
/-- **p. 204** (Krishna): the vector `q^i(z)` of the probabilities of winning the units, as a
function of the value vector `z` that bidder `i` acts on. It is set to `0` outside `𝒳`. -/
noncomputable def allocVec (A : AuctionForm ι K B) (ν : ι → Measure (valueSet ω K))
    (γ : ∀ i, valueSet ω K → B i) (i : ι) (v : Fin K → ℝ) : Fin K → ℝ :=
  if h : v ∈ valueSet ω K then A.allocProb ν γ i (γ i ⟨v, h⟩) else 0

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem allocVec_coe (i : ι) (x : valueSet ω K) :
    allocVec A ν γ i x = A.allocProb ν γ i (γ i x) := by
  simp only [allocVec, x.2, ↓reduceDIte]

theorem abs_allocVec_le (h : A.IsRegular ν γ) (i : ι) (v : Fin K → ℝ) (k : Fin K) :
    |allocVec A ν γ i v k| ≤ 1 := by
  unfold allocVec
  split_ifs with hv
  · exact AuctionForm.abs_allocProb_le h i ⟨v, hv⟩ k
  · simp

/-- **Equation (14.1)** (Krishna, p. 204): in equilibrium no type gains by acting like another
type. -/
theorem equation_14_1 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x z : valueSet ω K) :
    allocVec A ν γ i z ⬝ᵥ x.1 - A.expPay ν γ i (γ i z) ≤
      allocVec A ν γ i x ⬝ᵥ x.1 - A.expPay ν γ i (γ i x) := by
  rw [allocVec_coe, allocVec_coe]
  exact (maxPayoff_eq (fun _ => measurable_valueBid) h
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq) (Set.mem_univ x)).1.2 ⟨z, rfl⟩

/-- **Equation (14.2)** (Krishna, p. 204): the equilibrium payoff is the maximum of
`q^i(z) · x - m^i(z)` over all `z`. -/
theorem equation_14_2 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    IsGreatest (Set.range fun z : valueSet ω K =>
        allocVec A ν γ i z ⬝ᵥ x.1 - A.expPay ν γ i (γ i z)) (maxPayoff A ν γ i x) ∧
      maxPayoff A ν γ i x =
        (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) ∧
      maxPayoff A ν γ i x = allocVec A ν γ i x ⬝ᵥ x.1 - A.expPay ν γ i (γ i x) := by
  have h1 := maxPayoff_eq (i := i) (fun _ => measurable_valueBid) h
    ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq) (Set.mem_univ x)
  simp only [allocVec_coe]
  have h2 : maxPayoff A ν γ i x = _ := h1.2
  rw [AuctionForm.interim_eq (fun _ => measurable_valueBid) h, h2]
  exact ⟨h1.1, rfl, rfl⟩

/-- **Equation (14.3)** (Krishna, p. 205): `U^i(z) ≥ U^i(x) + q^i(x) · (z - x)` for all `x` and
`z`; the vector `q^i(x)` is a subgradient of `U^i` at `x`. -/
theorem equation_14_3 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι) :
    IsSubgradientOn (valueSet ω K) (maxPayoff A ν γ i) (allocVec A ν γ i) := by
  intro x hx z hz
  have h1 := (equation_14_2 h heq i ⟨x, hx⟩).2.2
  have h2 := (equation_14_2 h heq i ⟨z, hz⟩).2.2
  have h3 := equation_14_1 h heq i ⟨z, hz⟩ ⟨x, hx⟩
  dsimp only at h1 h2 h3
  rw [h1, h2, dotProduct_sub]
  linarith

/-- **p. 205** (Krishna): the function `U^i` is convex on `𝒳`, and it is (Lipschitz) continuous. -/
theorem claim_14_payoff_convex (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι) :
    ConvexOn ℝ (valueSet ω K) (maxPayoff A ν γ i) ∧
      LipschitzOnWith (Real.toNNReal K) (maxPayoff A ν γ i) (valueSet ω K) := by
  refine ⟨subgradient_convexOn convex_valueSet (equation_14_3 h heq i), ?_⟩
  have h1 := subgradient_lipschitz (equation_14_3 h heq i) zero_le_one
    fun v _ k => abs_allocVec_le h i v k
  simpa using h1

/-- **Equation (14.4)** and the text on pp. 205-206 (Krishna): the function `V(t) = U^i(t x)` is
convex and continuous on `[0, 1]`, it is differentiable almost everywhere, and
`V(1) = V(0) + ∫₀¹ V'(t) dt`. At every `t ∈ (0, 1)` at which `V` is differentiable,
`V'(t) = q^i(t x) · x`. -/
theorem equation_14_4 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    let V := fun t : ℝ => maxPayoff A ν γ i (t • x.1)
    ConvexOn ℝ (Set.Icc 0 1) V ∧ ContinuousOn V (Set.Icc 0 1) ∧
      (∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ V t) ∧
        V 1 = V 0 + ∫ t in (0 : ℝ)..1, deriv V t ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ d, HasDerivAt V d t →
            d = allocVec A ν γ i (t • x.1) ⬝ᵥ x.1 := by
  intro V
  obtain ⟨h1, h2⟩ := claim_14_payoff_convex h heq i
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x.1 ∈ valueSet ω K := fun t ht => smul_mem_valueSet x.2 ht
  have hconv : ConvexOn ℝ (Set.Icc 0 1) V := by
    refine ⟨convex_Icc 0 1, fun s hs1 t ht a b ha hb hab => ?_⟩
    have h3 := h1.2 (hs s hs1) (hs t ht) ha hb hab
    have h4 : (a • s + b • t) • x.1 = a • s • x.1 + b • t • x.1 := by
      rw [add_smul, smul_assoc, smul_assoc]
    change maxPayoff A ν γ i ((a • s + b • t) • x.1) ≤ _
    rw [h4]
    exact h3
  have hcont : ContinuousOn V (Set.Icc 0 1) :=
    h2.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hs
  obtain ⟨h3, -, h4⟩ := claim_14_convex_line hconv hcont
  refine ⟨hconv, hcont, h3, h4, fun t ht d hd => ?_⟩
  have h5 : HasDerivAt (fun s : ℝ => s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1))
      (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) t := by
    simpa using (hasDerivAt_id t).mul_const (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)
  have h6 : IsLocalMin (fun s => V s - s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)) t := by
    change ∀ᶠ s in nhds t, V t - t * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) ≤
      V s - s * (allocVec A ν γ i (t • x.1) ⬝ᵥ x.1)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs1
    have h7 := equation_14_3 h heq i _ (hs t ⟨ht.1.le, ht.2.le⟩) _ (hs s ⟨hs1.1.le, hs1.2.le⟩)
    rw [← sub_smul, dotProduct_smul, smul_eq_mul, sub_mul] at h7
    change V t + _ ≤ V s at h7
    linarith
  have h8 := IsLocalMin.hasDerivAt_eq_zero h6 (hd.sub h5)
  linarith

/-- **Equation (14.5)** (Krishna, p. 206): `U^i(x) = U^i(0) + ∫₀¹ q^i(t x) · x dt` for every
`x ∈ 𝒳`, in every equilibrium of every auction. The integral exists. -/
theorem equation_14_5 (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    (x : valueSet ω K) :
    IntervalIntegrable (fun t : ℝ => allocVec A ν γ i (t • x.1) ⬝ᵥ x.1) volume 0 1 ∧
      maxPayoff A ν γ i x = maxPayoff A ν γ i 0 +
        ∫ t in (0 : ℝ)..1, allocVec A ν γ i (t • x.1) ⬝ᵥ x.1 :=
  subgradient_ray (equation_14_3 h heq i) zero_le_one (fun v _ k => abs_allocVec_le h i v k)
    fun _ hs => smul_mem_valueSet x.2 hs

/-- **Notes to Chapter 14** (Krishna, p. 211): the calculation of the payoff does not depend on the
path. For every continuously differentiable path `α : [0, 1] → 𝒳` from `0` to `x`,
`U^i(x) = U^i(0) + ∫₀¹ q^i(α(t)) · α'(t) dt`. -/
theorem claim_14_path_independent (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    {α α' : ℝ → Fin K → ℝ} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ valueSet ω K)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (α' t) (Set.Icc 0 1) t)
    (hc : ContinuousOn α' (Set.Icc 0 1)) (h0 : α 0 = 0) :
    IntervalIntegrable (fun t => allocVec A ν γ i (α t) ⬝ᵥ α' t) volume 0 1 ∧
      maxPayoff A ν γ i (α 1) = maxPayoff A ν γ i 0 +
        ∫ t in (0 : ℝ)..1, allocVec A ν γ i (α t) ⬝ᵥ α' t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hL : LipschitzOnWith (Real.toNNReal C) α (Set.Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C)
  rw [← h0]
  exact subgradient_path (equation_14_3 h heq i) zero_le_one
    (fun v _ k => abs_allocVec_le h i v k) hα hL (Filter.Eventually.of_forall fun t ht =>
      (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    fun t ht z hz => equation_14_3 h heq i _ (hα t ht) z hz

/-- **Notes to Chapter 14** (Krishna, p. 211): the integral does not depend on the selection from
the subgradient mapping. If `p(t)` is any subgradient of `U^i` at `α(t)`, the integral of
`p(t) · α'(t)` is equal to that of `q^i(α(t)) · α'(t)`. -/
theorem claim_14_selection (h : A.IsRegular ν γ)
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ) (i : ι)
    {α α' : ℝ → Fin K → ℝ} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ valueSet ω K)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (α' t) (Set.Icc 0 1) t)
    (hc : ContinuousOn α' (Set.Icc 0 1)) (h0 : α 0 = 0) {p : ℝ → Fin K → ℝ}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ valueSet ω K,
      maxPayoff A ν γ i (α t) + p t ⬝ᵥ (z - α t) ≤ maxPayoff A ν γ i z) :
    IntervalIntegrable (fun t => p t ⬝ᵥ α' t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, p t ⬝ᵥ α' t = ∫ t in (0 : ℝ)..1, allocVec A ν γ i (α t) ⬝ᵥ α' t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hL : LipschitzOnWith (Real.toNNReal C) α (Set.Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have h1 := subgradient_path (equation_14_3 h heq i) zero_le_one
    (fun v _ k => abs_allocVec_le h i v k) hα hL (Filter.Eventually.of_forall fun t ht =>
      (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hp
  have h2 := (claim_14_path_independent h heq i hα hd hc h0).2
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h0] at h2
  linarith

variable {A' : AuctionForm ι K B'} {γ' : ∀ i, valueSet ω K → B' i}

/-- **Proposition 14.1** (Krishna, p. 206), **revenue equivalence for multiunit auctions**. The
value vectors of the bidders are independent, with arbitrary distributions on `𝒳`. Consider
equilibria of two auctions with the same allocation rule, that is, with the same probabilities
`q_k^i(z^i)` that bidder `i` wins his `k`-th unit. Then the equilibrium payoff functions of bidder
`i` differ by an additive constant, and so do his expected payment functions. -/
theorem proposition_14_1 (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hq : ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z)) :
    ∃ c : ℝ, ∀ x : valueSet ω K,
      (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
          (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) + c ∧
        A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) - c := by
  by_cases hne : Nonempty (valueSet ω K)
  · obtain ⟨x₀⟩ := hne
    have h0 : (0 : Fin K → ℝ) ∈ valueSet ω K := by
      simpa using smul_mem_valueSet x₀.2 (s := 0) ⟨le_rfl, zero_le_one⟩
    refine ⟨_, fun x => payoff_equivalence (T := fun _ => Set.univ)
      (fun _ => measurable_valueBid) h h' ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq)
      ((IncompleteGame.isBNE_iff_isBNEOn_univ _ _).1 heq') (fun t _ s hs =>
        ⟨⟨_, smul_mem_valueSet t.2 hs⟩, Set.mem_univ _, rfl⟩) (fun t _ => by rw [hq t])
      (t₀ := ⟨0, h0⟩) (Set.mem_univ _) rfl (Set.mem_univ x)⟩
  · exact ⟨0, fun x => absurd ⟨x⟩ hne⟩

/-- **p. 206** (Krishna): if moreover the type with the value vector `0` pays nothing in both
auctions, the expected payments (and payoffs) are the same. -/
theorem proposition_14_1_zero (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hq : ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z))
    (hm : ∀ z : valueSet ω K, z.1 = 0 → A.expPay ν γ i (γ i z) = 0)
    (hm' : ∀ z : valueSet ω K, z.1 = 0 → A'.expPay ν γ' i (γ' i z) = 0) (x : valueSet ω K) :
    (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
        (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) ∧
      A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) := by
  obtain ⟨c, hc⟩ := proposition_14_1 h h' heq heq' i hq
  have h0 : (0 : Fin K → ℝ) ∈ valueSet ω K := by
    simpa using smul_mem_valueSet x.2 (s := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := (hc ⟨0, h0⟩).2
  rw [hm _ rfl, hm' _ rfl] at h1
  have h2 : c = 0 := by linarith
  have h3 := hc x
  rwa [h2, add_zero, sub_zero] at h3

/-- Every relatively open part of `𝒳` has positive volume. -/
theorem valueSet_volume_pos (hω : 0 < ω) {O : Set (Fin K → ℝ)} (hO : IsOpen O)
    (hne : (O ∩ valueSet ω K).Nonempty) : 0 < volume (O ∩ valueSet ω K) := by
  obtain ⟨x, hxO, hx⟩ := hne
  exact ((hO.inter isOpen_openValueSet).measure_pos volume
    (openValueSet_dense hω hx hO hxO)).trans_le
      (measure_mono (Set.inter_subset_inter_right _ openValueSet_subset))

/-- Proposition 14.1 if the allocation probabilities agree only **almost everywhere** on `𝒳`. If the
value vector of bidder `i` has a density that is positive almost everywhere on `𝒳`, this means: for
almost all types. The conclusion for the payoffs holds for all types, and that for the payments for
all types at which the allocation probabilities agree. -/
theorem proposition_14_1_ae (hω : 0 < ω) (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ') (i : ι)
    (hν : volume.restrict (valueSet ω K) ≪ (ν i).map ((↑) : valueSet ω K → Fin K → ℝ))
    (hq : ∀ᵐ z ∂(ν i), A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z)) :
    ∃ c : ℝ, ∀ x : valueSet ω K,
      (A'.game (SignalStructure.indep ν) fun _ => valueBid).interim γ' i x (γ' i x) =
          (A.game (SignalStructure.indep ν) fun _ => valueBid).interim γ i x (γ i x) + c ∧
        (A.allocProb ν γ i (γ i x) = A'.allocProb ν γ' i (γ' i x) →
          A'.expPay ν γ' i (γ' i x) = A.expPay ν γ i (γ i x) - c) := by
  have hem : MeasurableEmbedding ((↑) : valueSet ω K → Fin K → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_valueSet ω K)
  have h1 : ∀ᵐ v : Fin K → ℝ, v ∈ valueSet ω K → allocVec A' ν γ' i v = allocVec A ν γ i v := by
    rw [← ae_restrict_iff' (measurableSet_valueSet ω K)]
    refine hν.ae_le ?_
    refine (hem.ae_map_iff).2 ?_
    filter_upwards [hq] with z hz
    rw [allocVec_coe, allocVec_coe, hz]
  have h2 := subgradient_ae_unique (fun x hx t ht => smul_mem_valueSet hx ht)
    (fun O hO hne => valueSet_volume_pos hω hO hne) (equation_14_3 h' heq' i)
    (equation_14_3 h heq i) zero_le_one (fun v _ k => abs_allocVec_le h' i v k)
    (fun v _ k => abs_allocVec_le h i v k) h1
  refine ⟨maxPayoff A' ν γ' i 0 - maxPayoff A ν γ i 0, fun x => ?_⟩
  have h3 := h2 x x.2
  have h4 := equation_14_2 h heq i x
  have h5 := equation_14_2 h' heq' i x
  constructor
  · rw [← h4.2.1, ← h5.2.1]
    linarith
  · intro h6
    have h7 := h4.2.2
    have h8 := h5.2.2
    rw [allocVec_coe] at h7 h8
    rw [← h6] at h8
    linarith

/-! ### Expected revenue -/

/-- The expected revenue of the seller. -/
noncomputable def expRevenue (A : AuctionForm ι K B) (μ : ∀ i, Measure (X i))
    (β : ∀ i, X i → B i) : ℝ :=
  ∫ x, ∑ i, A.pay (playAt β x) i ∂(Measure.pi μ)

/-- The expected revenue is the sum of the expected payments of the bidders. -/
theorem expRevenue_eq
    (hi : ∀ i, Integrable (fun x => A.pay (playAt β x) i) (Measure.pi μ))
    (h : A.IsRegular μ β) :
    (∀ i, Integrable (fun t => A.expPay μ β i (β i t)) (μ i)) ∧
      expRevenue A μ β = ∑ i, ∫ t, A.expPay μ β i (β i t) ∂(μ i) := by
  have key : ∀ i, Integrable (fun t => A.expPay μ β i (β i t)) (μ i) ∧
      ∫ x, A.pay (playAt β x) i ∂(Measure.pi μ) = ∫ t, A.expPay μ β i (β i t) ∂(μ i) := fun i => by
    let G : IncompleteGame B X := ⟨SignalStructure.indep μ, fun i b _ => A.pay b i⟩
    have h1 := G.exAnte_update_eq β i (β i) (by rw [Function.update_eq_self]; exact hi i)
    rw [Function.update_eq_self] at h1
    have h2 : (G.prior.map fun x => x i) = μ i := (measurePreserving_eval μ i).map_eq
    have h3 : ∀ t, G.interim β i t (β i t) = A.expPay μ β i (β i t) := fun t =>
      IncompleteGame.interim_indep μ (fun i b _ => A.pay b i) β i t (β i t) (h.pay_meas i t)
    simp only [h2, h3] at h1
    exact h1
  refine ⟨fun i => (key i).1, ?_⟩
  rw [expRevenue, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => (key i).2

/-- **p. 206** (Krishna): if two auctions have the same allocation rule in equilibrium and the type
with the value vector `0` pays nothing, the expected revenue is the same. -/
theorem claim_14_revenue {A' : AuctionForm ι K B'} {γ' : ∀ i, valueSet ω K → B' i}
    (h : A.IsRegular ν γ) (h' : A'.IsRegular ν γ')
    (hi : ∀ i, Integrable (fun x => A.pay (playAt γ x) i) (Measure.pi ν))
    (hi' : ∀ i, Integrable (fun x => A'.pay (playAt γ' x) i) (Measure.pi ν))
    (heq : (A.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ)
    (heq' : (A'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE γ')
    (hq : ∀ i, ∀ z : valueSet ω K, A.allocProb ν γ i (γ i z) = A'.allocProb ν γ' i (γ' i z))
    (h0 : ∀ i, ∀ z : valueSet ω K, z.1 = 0 → A.expPay ν γ i (γ i z) = 0)
    (h0' : ∀ i, ∀ z : valueSet ω K, z.1 = 0 → A'.expPay ν γ' i (γ' i z) = 0) :
    expRevenue A ν γ = expRevenue A' ν γ' := by
  rw [(expRevenue_eq hi h).2, (expRevenue_eq hi' h').2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (proposition_14_1_zero h h' heq heq' i (hq i) (h0 i) (h0' i) x).2.symm

/-- **p. 204** (Krishna): the direct mechanisms are the auction forms in which the actions are the
value vectors; that such a mechanism is incentive compatible means that truth-telling is an
equilibrium. Proposition 14.1 contains the case of two incentive compatible mechanisms with the same
allocation rule `q`. -/
theorem claim_14_direct {M M' : AuctionForm ι K fun _ => valueSet ω K}
    (h : M.IsRegular ν fun _ z => z) (h' : M'.IsRegular ν fun _ z => z)
    (heq : (M.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE fun _ z => z)
    (heq' : (M'.game (SignalStructure.indep ν) fun _ => valueBid).IsBNE fun _ z => z) (i : ι)
    (hq : ∀ z, M.allocProb ν (fun _ z => z) i z = M'.allocProb ν (fun _ z => z) i z) :
    ∃ c : ℝ, ∀ x, M'.expPay ν (fun _ z => z) i x = M.expPay ν (fun _ z => z) i x - c := by
  obtain ⟨c, hc⟩ := proposition_14_1 h h' heq heq' i hq
  exact ⟨c, fun x => (hc x).2⟩

end Krishna.MultiunitRevenue
