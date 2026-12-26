/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.EquilibriumPath
import Mathlib.Probability.Martingale.Basic

/-!
# The price path is a martingale

Krishna, *Auction Theory*, §15.1.3 and §15.2.2 (pp. 219-220, 224).

* `setIntegral_rank`: for independent draws, given the `k` highest values `Y₁, …, Y_k`, the
  expectation of `Y_{k+q}` is `restMean D (n - k) q Y_k`. It is a statement about all integrals of
  functions of `(Y₁, …, Y_k)`.
* `first_price_condExp`, `second_price_condExp`: with `N` bidders, the equilibrium price in every
  auction of both formats is the conditional expectation of `X_(K+1)`, the `K + 1`-st highest of all
  values, given the highest values that have been revealed.
* `first_price_martingale`, `second_price_martingale`: the sequences of prices are martingales with
  respect to the information in the announced prices; `first_next_price`, `second_next_price` are
  the book's `E[P_{k+1} given P_k = p_k] = p_k`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-! ### The next values given the highest ones -/

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kths (A : Finset ι) (k : ℕ) :
    Measurable fun (v : ι → ℝ) (l : Fin k) => kth A (l + 1) v :=
  measurable_pi_iff.2 fun _ => measurable_kth A _

omit [DecidableEq ι] in
theorem integrable_restMean_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k r q : ℕ}
    (h1 : 1 ≤ k) (hkA : k ≤ A.card) (hq : q ≤ r) :
    Integrable (fun v => restMean D r q (kth A k v)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine (integrable_kth hD A k).mono'
    ((isBidFunction_restMean D q r hq).cont.measurable.comp
      (measurable_kth A k)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hkA v
  rw [hj, Real.norm_eq_abs, abs_of_nonneg (restMean_nonneg D hq (hv j).1.le)]
  exact restMean_le D q r hq (hv j).1.le

omit [DecidableEq ι] in
/-- **The value of the next bidders given the highest values.** Let `Y₁ ≥ ⋯ ≥ Y_n` be the values of
the bidders in `A`, independent draws given that they lie in the lower set `s`. For every bounded
measurable function `G` of `(Y₁, …, Y_k)`, the expectations of `G Y_{k+q}` and of
`G restMean D (n - k) q Y_k` are equal. -/
theorem setIntegral_rank (hD : Integrable (fun x => x) D.law) (q k : ℕ) : ∀ (A : Finset ι)
    (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), IsLowerSet s → Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      k + 1 + q ≤ A.card →
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) * kth A (k + 1 + q) v
        ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        restMean D (A.card - (k + 1)) q (kth A (k + 1) v) ∂(Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  induction k with
  | zero =>
    intro A s G hs hG ⟨C, hC⟩ hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hGm := (hG.comp (measurable_kths A 1)).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    have i1 := ((integrable_kth hD A (0 + 1 + q)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    have i2 := ((integrable_restMean_kth hD (A := A) (k := 0 + 1) (r := A.card - (0 + 1)) (q := q)
      le_rfl (by omega) (by omega)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    simp only [Function.comp_def] at i1 i2
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) = fun _ => t := by
      intro w hw
      funext l
      have : (l : ℕ) = 0 := by omega
      rw [this]
      exact kth_one_update hj hw
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hk1 : ∀ w ∈ Below (A.erase j) (Set.Iio t), kth A (0 + 1) (Function.update w j t) = t :=
      fun w hw => kth_one_update hj hw
    have hq1 : 0 + 1 + q = q + 1 := by omega
    have e1 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          kth A (0 + 1 + q) (Function.update w j t) =
        G (fun _ => t) * kth A (q + 1) (Function.update w j t) := fun w hw => by rw [hv w hw, hq1]
    have e2 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          restMean D (A.card - (0 + 1)) q (kth A (0 + 1) (Function.update w j t)) =
        G (fun _ => t) * restMean D (A.card - (0 + 1)) q t := fun w hw => by
      simp only [hk1 w hw, hv w hw]
    simp only
    rw [setIntegral_congr_fun hmB e1, setIntegral_congr_fun hmB e2, integral_const_mul,
      setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj,
      setIntegral_kth_update hD hj (by omega), smul_eq_mul]
    exact mul_left_comm _ _ _
  | succ k ih =>
    intro A s G hs hG ⟨C, hC⟩ hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hGm := (hG.comp (measurable_kths A (k + 1 + 1))).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    have i1 := ((integrable_kth hD A (k + 1 + 1 + q)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    have i2 := ((integrable_restMean_kth hD (A := A) (k := k + 1 + 1) (r := A.card - (k + 1 + 1))
      (q := q) (by omega) (by omega) (by omega)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    simp only [Function.comp_def] at i1 i2
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (k + 1 + 1) => kth A (l + 1) (Function.update w j t)) =
          Fin.cons t fun l : Fin (k + 1) => kth (A.erase j) (l + 1) w := by
      intro w hw
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.val_zero, zero_add, Fin.cons_zero]
        exact kth_one_update hj hw
      · simp only [Fin.val_succ, Fin.cons_succ]
        exact kth_update (by omega) (by omega) hj hw
    have hcons : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 1 + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun l => ?_
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply l
    have h := ih (A.erase j) (Set.Iio t) (fun z => G (Fin.cons t z)) (isLowerSet_Iio t)
      (hG.comp hcons) ⟨C, fun z => hC _⟩ (by omega)
    simp only
    rw [setIntegral_congr_fun hmB (g := fun w => G (Fin.cons t fun l : Fin (k + 1) =>
        kth (A.erase j) (l + 1) w) * kth (A.erase j) (k + 1 + q) w) fun w hw => by
          simp only [hv w hw]
          rw [show k + 1 + 1 + q = k + 1 + q + 1 by omega, kth_update (by omega) (by omega) hj hw],
      h]
    refine setIntegral_congr_fun hmB fun w hw => ?_
    simp only [hv w hw]
    rw [kth_update (by omega) (by omega) hj hw, hc,
      show A.card - 1 - (k + 1) = A.card - (k + 1 + 1) by omega]

/-- The information in the `k` highest of all values. -/
noncomputable abbrev topInfo (ι : Type*) [Fintype ι] (k : ℕ) : MeasurableSpace (ι → ℝ) :=
  MeasurableSpace.comap (fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v) inferInstance

omit [DecidableEq ι] in
theorem measurable_topVec (k : ℕ) :
    Measurable fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v :=
  measurable_pi_iff.2 fun _ => measurable_orderStat _

omit [DecidableEq ι] in
theorem topInfo_le (k : ℕ) : topInfo ι k ≤ MeasurableSpace.pi := (measurable_topVec k).comap_le

omit [DecidableEq ι] in
theorem measurable_topInfo {k l : ℕ} (hl : l < k) :
    Measurable[topInfo ι k] fun v : ι → ℝ => orderStat (l + 1) v :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) (⟨l, hl⟩ : Fin k)).comp
    (comap_measurable fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v)

omit [DecidableEq ι] in
theorem topInfo_mono {k k' : ℕ} (h : k ≤ k') : topInfo ι k ≤ topInfo ι k' := by
  refine Measurable.comap_le ?_
  exact @measurable_pi_iff _ _ _ (topInfo ι k') _ _ |>.2 fun l => measurable_topInfo (by omega)

omit [DecidableEq ι] in
/-- **The `K + 1`-st highest value given the highest `k + 1` values**: its conditional expectation
is `restMean D (N - k - 1) q X_(k+1)`, where `K = k + q`. -/
theorem condExp_orderStat (hD : Integrable (fun x => x) D.law) {k q : ℕ}
    (hN : k + 1 + q ≤ Fintype.card ι) :
    (fun v : ι → ℝ => restMean D (Fintype.card ι - (k + 1)) q (orderStat (k + 1) v))
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (k + 1 + q) | topInfo ι (k + 1)] := by
  classical
  have := D.isProbabilityMeasure_law
  have hint1 : Integrable (orderStat (k + 1 + q)) (Measure.pi fun _ : ι => D.law) :=
    integrable_orderStat hD _
  have hint2 : Integrable (fun v : ι → ℝ =>
      restMean D (Fintype.card ι - (k + 1)) q (orderStat (k + 1) v))
      (Measure.pi fun _ : ι => D.law) := by
    have := integrable_restMean_kth hD (A := (Finset.univ : Finset ι)) (k := k + 1)
      (r := Fintype.card ι - (k + 1)) (q := q) (by omega) (by rw [Finset.card_univ]; omega)
      (by omega)
    simpa only [kth_univ] using this
  refine ae_eq_condExp_of_forall_setIntegral_eq (topInfo_le _) hint1
    (fun s _ _ => hint2.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨B, hB, rfl⟩ := hs
    have h := setIntegral_rank hD q k (Finset.univ : Finset ι) Set.univ (B.indicator fun _ => 1)
      isLowerSet_univ (measurable_const.indicator hB)
      ⟨1, fun z => by by_cases hz : z ∈ B <;> simp [hz]⟩ (by rwa [Finset.card_univ])
    simp only [below_univ, Measure.restrict_univ, kth_univ, Finset.card_univ] at h
    have hBm : MeasurableSet ((fun (v : ι → ℝ) (l : Fin (k + 1)) => orderStat (l + 1) v) ⁻¹' B) :=
      measurable_topVec _ hB
    have e : ∀ g : (ι → ℝ) → ℝ, ∫ v in (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
        orderStat (l + 1) v) ⁻¹' B, g v ∂(Measure.pi fun _ : ι => D.law) =
        ∫ v, B.indicator (fun _ => (1 : ℝ)) (fun l : Fin (k + 1) => orderStat (l + 1) v) * g v
          ∂(Measure.pi fun _ : ι => D.law) := fun g => by
      rw [← integral_indicator hBm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : (fun l : Fin (k + 1) => orderStat (l + 1) v) ∈ B
      · simp only [Set.indicator_of_mem hv, one_mul]
        exact Set.indicator_of_mem (s := (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
          orderStat (l + 1) v) ⁻¹' B) hv _
      · simp only [Set.indicator_of_notMem hv, zero_mul]
        exact Set.indicator_of_notMem (s := (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
          orderStat (l + 1) v) ⁻¹' B) hv _
    rw [e, e]
    exact h.symm
  · exact ((isBidFunction_restMean D q _ (by omega)).cont.measurable.comp
      (measurable_topInfo (Nat.lt_succ_self k))).aestronglyMeasurable

/-! ### Martingales from conditional expectations -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Type*} [Preorder κ]

/-- If `P_k = E[Z given 𝓕_k]` almost surely for increasing `σ`-algebras `𝓕_k`, then `P_k` is the
conditional expectation of the later value `P_l` given every countable family of earlier values that
includes `P_k`. -/
theorem condExp_of_projections {P Q : κ → Ω → ℝ} {Z : Ω → ℝ} {𝓕 : κ → MeasurableSpace Ω}
    (hle : ∀ k, 𝓕 k ≤ m₀) (hmono : Monotone 𝓕) (hP : ∀ k, StronglyMeasurable (P k))
    (hPQ : ∀ k, P k =ᵐ[μ] Q k) (hQ : ∀ k, Measurable[𝓕 k] (Q k))
    (hZ : ∀ k, Q k =ᵐ[μ] μ[Z | 𝓕 k]) (hZi : Integrable Z μ) {k l : κ} (hkl : k ≤ l) {J : Type*}
    [Countable J] (u : J → κ) (hu : ∀ j, u j ≤ k) (hk : ∃ j, u j = k) :
    μ[P l | MeasurableSpace.comap (fun ω j => P (u j) ω) MeasurableSpace.pi] =ᵐ[μ] P k := by
  have hint : ∀ k, Integrable (P k) μ := fun k =>
    integrable_condExp.congr ((hPQ k).trans (hZ k)).symm
  have hPm : Measurable fun ω j => P (u j) ω :=
    measurable_pi_iff.2 fun j => (hP (u j)).measurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hPm.comap_le (hint l)
    (fun s _ _ => (hint k).integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨B, hB, rfl⟩ := hs
    have hQm : Measurable[𝓕 k] fun ω j => Q (u j) ω :=
      @measurable_pi_iff _ _ _ (𝓕 k) _ _ |>.2 fun j => (hQ (u j)).mono (hmono (hu j)) le_rfl
    have hS : MeasurableSet[𝓕 k] ((fun ω j => Q (u j) ω) ⁻¹' B) := hQm hB
    have hae : (fun ω j => P (u j) ω) ⁻¹' B =ᵐ[μ] (fun ω j => Q (u j) ω) ⁻¹' B := by
      have h : ∀ᵐ ω ∂μ, ∀ j, P (u j) ω = Q (u j) ω := ae_all_iff.2 fun j => hPQ (u j)
      filter_upwards [h] with ω hω
      have : (fun j => P (u j) ω) = fun j => Q (u j) ω := funext hω
      exact propext (by simp only [Set.mem_preimage, this] : _ ↔ _)
    have key : ∀ k', k ≤ k' → ∫ ω in (fun ω j => P (u j) ω) ⁻¹' B, P k' ω ∂μ =
        ∫ ω in (fun ω j => Q (u j) ω) ⁻¹' B, Z ω ∂μ := fun k' hk' => by
      rw [setIntegral_congr_set hae, setIntegral_congr_ae (hle k _ hS)
        (((hPQ k').trans (hZ k')).mono fun ω hω _ => hω)]
      exact setIntegral_condExp (hle k') hZi (hmono hk' _ hS)
    rw [key k le_rfl, key l hkl]
  · obtain ⟨j, rfl⟩ := hk
    have h : Measurable[MeasurableSpace.comap (fun ω j => P (u j) ω) MeasurableSpace.pi]
        (P (u j)) := (measurable_pi_apply (X := fun _ : J => ℝ) j).comp
      (comap_measurable fun ω j => P (u j) ω)
    exact h.aestronglyMeasurable

/-- If `P_k = E[Z given 𝓕_k]` almost surely for increasing `σ`-algebras `𝓕_k`, then `P` is a
martingale with respect to the information in `P` itself. -/
theorem martingale_natural [Countable κ] {P Q : κ → Ω → ℝ} {Z : Ω → ℝ}
    {𝓕 : κ → MeasurableSpace Ω} (hle : ∀ k, 𝓕 k ≤ m₀) (hmono : Monotone 𝓕)
    (hP : ∀ k, StronglyMeasurable (P k)) (hPQ : ∀ k, P k =ᵐ[μ] Q k)
    (hQ : ∀ k, Measurable[𝓕 k] (Q k)) (hZ : ∀ k, Q k =ᵐ[μ] μ[Z | 𝓕 k]) (hZi : Integrable Z μ) :
    Martingale P (Filtration.natural P hP) μ := by
  refine ⟨Filtration.stronglyAdapted_natural hP, fun k l hkl => ?_⟩
  rw [Filtration.natural_eq_comap]
  exact condExp_of_projections hle hmono hP hPQ hQ hZ hZi hkl
    (fun j : Set.Iic k => (j : κ)) (fun j => j.2) ⟨⟨k, le_rfl⟩, rfl⟩

/-! ### The equilibrium prices -/

/-- The price paths are measurable functions of the values. -/
theorem measurable_pricePath {R : PriceRule ι} (hR : IsMeasurableRule R) {σ : Strategy}
    (hσ : IsMeasurableStrategy σ) (K k : ℕ) : Measurable (pricePath R σ K k) := by
  refine measurable_expect (Z := ι → ℝ) (s := fun v j => σ (v j)) (Φ := fun _ => priceAt k) hR
    (fun j h hh => ?_) (fun r hr => ?_) K _ (IsMeasurableRecord.const [])
  · obtain ⟨n, p, hp, hhp⟩ := hh
    simp only [hhp]
    exact (hσ n).comp ((measurable_pi_apply j).prodMk (measurable_pi_iff.2 hp))
  · obtain ⟨n, ws, p, hp, hrp⟩ := hr
    by_cases hk : k < n
    · have : (fun z => priceAt k (r z)) = p ⟨k, hk⟩ := by
        funext z; simp [priceAt, hrp, hk]
      rw [this]; exact hp _
    · have : (fun z => priceAt k (r z)) = fun _ => 0 := by
        funext z; simp [priceAt, hrp, hk]
      rw [this]; exact measurable_const

/-- **p. 220** (Krishna). In the first-price format the price in auction `k + 1` is almost surely
the conditional expectation of the `K + 1`-st highest value, given the `k + 1` highest values. -/
theorem first_price_condExp (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (K + 1) | topInfo ι (k + 1)] := by
  have h := condExp_orderStat (ι := ι) hD (k := k) (q := K - k) (by omega)
  rw [show k + 1 + (K - k) = K + 1 by omega] at h
  refine Filter.EventuallyEq.trans ?_ h
  filter_upwards [first_pricePath (D := D) hK hk] with v hv
  rw [hv, firstBid, show Fintype.card ι - 1 - k = Fintype.card ι - (k + 1) by omega]

/-- **p. 224** (Krishna). In the second-price format the price in auction `k + 1` is almost surely
the conditional expectation of the `K + 1`-st highest value, given the `k + 2` highest values. -/
theorem second_price_condExp (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (K + 1) | topInfo ι (k + 2)] := by
  have h := condExp_orderStat (ι := ι) hD (k := k + 1) (q := K - 1 - k) (by omega)
  rw [show k + 1 + 1 + (K - 1 - k) = K + 1 by omega] at h
  refine Filter.EventuallyEq.trans ?_ h
  filter_upwards [second_pricePath (D := D) hK hk] with v hv
  rw [hv, secondBid, show Fintype.card ι - 2 - k = Fintype.card ι - (k + 1 + 1) by omega]

theorem stronglyMeasurable_first_price {K : ℕ} (hK : K < Fintype.card ι) (k : ℕ) :
    StronglyMeasurable (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k) :=
  (measurable_pricePath isMeasurableRule_first (isMeasurable_firstStrategy D hK) K
    k).stronglyMeasurable

theorem stronglyMeasurable_second_price {K : ℕ} (hK : K < Fintype.card ι) (k : ℕ) :
    StronglyMeasurable (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k) :=
  (measurable_pricePath isMeasurableRule_second (isMeasurable_secondStrategy D hK) K
    k).stronglyMeasurable

omit [DecidableEq ι] in
theorem measurable_bid_orderStat {φ : ℝ → ℝ} (hφ : Measurable φ) {k l : ℕ} (hl : l < k) :
    Measurable[topInfo ι k] fun v : ι → ℝ => φ (orderStat (l + 1) v) :=
  hφ.comp (measurable_topInfo hl)

/-- **The price path is a martingale** (Krishna, p. 220). In the equilibrium of the sequential
first-price auctions, the sequence of prices `P₁, …, P_K` is a martingale with respect to the
information contained in the announced prices. -/
theorem first_price_martingale (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) :
    Martingale (fun k : Fin K => pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k)
      (Filtration.natural _ fun k => stronglyMeasurable_first_price (D := D) hK k)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine martingale_natural (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 1))
    (Q := fun k v => firstBid D (Fintype.card ι) K k (orderStat (k + 1) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.succ_le_succ h)) _ (fun k => first_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_firstBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (first_pricePath (D := D) hK k.2)).trans
      (first_price_condExp hD hK k.2))
    (integrable_orderStat hD _)

/-- **p. 224** (Krishna). In the equilibrium of the sequential second-price auctions, the sequence
of prices is also a martingale with respect to the information contained in the announced prices. -/
theorem second_price_martingale (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) :
    Martingale
      (fun k : Fin K => pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
      (Filtration.natural _ fun k => stronglyMeasurable_second_price (D := D) hK k)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine martingale_natural (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 2))
    (Q := fun k v => secondBid D (Fintype.card ι) K k (orderStat (k + 2) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.add_le_add_right h 2)) _ (fun k => second_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_secondBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (second_pricePath (D := D) hK k.2)).trans
      (second_price_condExp hD hK k.2))
    (integrable_orderStat hD _)

/-- **p. 220** (Krishna): `E[P_{k+1} given P_k] = P_k` in the sequential first-price auctions; more
generally for every later price `P_l`. The conditional expectation is given the price `P_k`
alone. -/
theorem first_next_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k l : ℕ} (hkl : k ≤ l) (hl : l < K) :
    (Measure.pi fun _ : ι => D.law)[pricePath (firstRule ι)
      (firstStrategy D (Fintype.card ι) K) K l | MeasurableSpace.comap (fun v (_ : Unit) =>
        pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v) MeasurableSpace.pi]
      =ᵐ[Measure.pi fun _ => D.law]
    pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k := by
  have := D.isProbabilityMeasure_law
  exact condExp_of_projections (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 1))
    (P := fun k => pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k)
    (Q := fun k v => firstBid D (Fintype.card ι) K k (orderStat (k + 1) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.succ_le_succ h))
    (fun k => stronglyMeasurable_first_price hK k) (fun k => first_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_firstBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (first_pricePath (D := D) hK k.2)).trans
      (first_price_condExp hD hK k.2))
    (integrable_orderStat hD _) (k := ⟨k, by omega⟩) (l := ⟨l, hl⟩) hkl
    (fun _ : Unit => ⟨k, by omega⟩) (fun _ => le_rfl) ⟨(), rfl⟩

/-- **p. 224** (Krishna): `E[P_{k+1} given P_k] = P_k` in the sequential second-price auctions. -/
theorem second_next_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k l : ℕ} (hkl : k ≤ l) (hl : l < K) :
    (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
      (secondStrategy D (Fintype.card ι) K) K l | MeasurableSpace.comap (fun v (_ : Unit) =>
        pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v) MeasurableSpace.pi]
      =ᵐ[Measure.pi fun _ => D.law]
    pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k := by
  have := D.isProbabilityMeasure_law
  exact condExp_of_projections (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 2))
    (P := fun k => pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
    (Q := fun k v => secondBid D (Fintype.card ι) K k (orderStat (k + 2) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.add_le_add_right h 2))
    (fun k => stronglyMeasurable_second_price hK k) (fun k => second_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_secondBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (second_pricePath (D := D) hK k.2)).trans
      (second_price_condExp hD hK k.2))
    (integrable_orderStat hD _) (k := ⟨k, by omega⟩) (l := ⟨l, hl⟩) hkl
    (fun _ : Unit => ⟨k, by omega⟩) (fun _ => le_rfl) ⟨(), rfl⟩

/-- **Expected prices** (Krishna, pp. 220-224): in both formats the expected price in every auction
is `E[X_(K+1)]`, the expected `K + 1`-st highest value. -/
theorem expected_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k : ℕ} (hk : k < K) :
    ∫ v, pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) ∧
    ∫ v, pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  constructor
  · rw [integral_congr_ae (first_price_condExp hD hK hk), integral_condExp (topInfo_le _)]
  · rw [integral_congr_ae (second_price_condExp hD hK hk), integral_condExp (topInfo_le _)]

end Krishna.SequentialSales
