/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.SymmetricModel
import KrishnaSequentialSales.CappedStrategies

/-!
# Equilibrium of the sequential first-price auctions

Krishna, *Auction Theory*, Propositions 15.1 and 15.2 (pp. 214-219).

`firstStrategy D N K` bids `β^I_k(x)` in auction `k`, or `β^I_k(y)` if the announced prices reveal
that no active rival has a value above `y < x`. Fix a bidder `i` with value `x`, and suppose that
the others follow this strategy and that the `n` active rivals' values are independent draws, given
that they lie in the lower set `s`. If `m` objects remain, then

* no plan gives `i` more than `E[max(x - Y_m, 0)]`, where `Y_m` is the `m`-th highest value of the
  active rivals (`first_le`): the price that `i` pays when he wins is on average at least `Y_m`;
* the strategy gives exactly this (`first_eq`).

Both are proved by induction over the number of auctions that remain, and they hold after every
record. Hence `firstStrategy` is a symmetric equilibrium (`firstStrategy_isSymmetricEq`), and it is
optimal after every history (`firstStrategy_sequentially_optimal`), given the belief that the active
rivals' values are independent draws below all revealed values.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- Krishna, pp. 215-219: in auction `k` bid `β^I_k(x)`, or `β^I_k(y)` if the smallest value `y`
that is revealed by the announced prices is below `x`. -/
noncomputable def firstStrategy (D : ValueDist) (N K : ℕ) : Strategy :=
  cappedStrategy (firstBid D N K) D.ω

theorem isMeasurable_firstStrategy (D : ValueDist) {N K : ℕ} (hK : K < N) :
    IsMeasurableStrategy (firstStrategy D N K) :=
  isMeasurableStrategy_capped (fun k => (isBidFunction_firstBid D hK k).strict)
    fun k => (isBidFunction_firstBid D hK k).cont.measurable

omit [DecidableEq ι] in
/-- Almost surely all values lie in the interior of the support. -/
theorem ae_mem_support (D : ValueDist) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ j, v j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  rw [ae_all_iff]
  exact fun j => (measurePreserving_eval (fun _ : ι => D.law) j).quasiMeasurePreserving.ae
    D.ae_mem_openSupport

omit [DecidableEq ι] in
theorem integrable_gain (hD : Integrable (fun x => x) D.law) (A : Finset ι) (m : ℕ) (x : ℝ) :
    Integrable (fun v => max (x - kth A m v) 0) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  exact ((integrable_const x).sub (integrable_kth hD A m)).pos_part

theorem integrable_gain_update (hD : Integrable (fun x => x) D.law) (A : Finset ι) {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    IntegrableOn (fun w => max (x - kth A (m + 1) (Function.update w j t)) 0)
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  exact ((integrable_const x).sub (integrable_kth_update hD A hA hj t)).pos_part

/-- The expected value of `x - Y_{m+1}` when `j` has the highest value `t`. -/
theorem setIntegral_sub_kth_update (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), (x - kth A (m + 1) (Function.update w j t))
      ∂(Measure.pi fun _ => D.law) =
        D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) := by
  have := D.isProbabilityMeasure_law
  rw [integral_sub (integrable_const x).integrableOn (integrable_kth_update hD A hA hj t),
    setIntegral_kth_update hD hj hA, setIntegral_const, prob_below_Iio,
    Finset.card_erase_of_mem hj, smul_eq_mul]
  ring

theorem setIntegral_sub_kth_update_le (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ≤
      ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  rw [← setIntegral_sub_kth_update hD hA hj]
  exact setIntegral_mono ((integrable_const x).sub (integrable_kth_update hD A hA hj t))
    (integrable_gain_update hD A hA hj t x) fun w => le_max_left _ _

theorem setIntegral_gain_update_of_le (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) {t x : ℝ} (htx : t ≤ x) :
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) =
        D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) := by
  rw [← setIntegral_sub_kth_update hD hA hj]
  refine setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) fun w hw => ?_
  exact max_eq_left (sub_nonneg.2 ((kth_update_le (by omega) hA hw).trans htx))

/-- The gain when the highest rival `j` is removed. -/
theorem setIntegral_gain_update_succ {A : Finset ι} {m : ℕ} (hm : 1 ≤ m) (hA : m + 1 ≤ A.card)
    {j : ι} (hj : j ∈ A) (t x : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) =
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth (A.erase j) m w) 0
      ∂(Measure.pi fun _ => D.law) :=
  setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) fun w hw => by
    simp only [kth_update hm hA hj hw]

/-- **No plan is better** (Krishna, pp. 214-219). After any record `r`, if the others follow
`firstStrategy` and the active rivals' values are independent draws from the lower set `s` of
possible values, the expected profit of any plan `a` is at most the expectation of
`max(x - Y_m, 0)`. -/
theorem first_le (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι) (i : ι)
    (x : ℝ) (a : List ℝ → ℝ) (m : ℕ) : ∀ (r : List (ι × ℝ)) (s : Set ℝ), i ∈ active r →
      (active r).card + r.length = Fintype.card ι → r.length + m = K → IsLowerSet s →
      s ⊆ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r)) →
      IntegrableOn (fun v => expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) m r)
        (Below ((active r).erase i) s) (Measure.pi fun _ => D.law) →
      ∫ v in Below ((active r).erase i) s, expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) m r
        ∂(Measure.pi fun _ => D.law) ≤
      ∫ v in Below ((active r).erase i) s, max (x - kth ((active r).erase i) m v) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  induction m with
  | zero =>
    intro r s hi _ _ _ _ _
    simp only [expect_zero, profit_of_mem_active hi, integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  | succ m ih =>
    intro r s hi hcard hKm hs hsR hint
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    set b := a (announced r)
    have hbid : firstBid D N K r.length = restMean D A.card (m + 1) := by
      rw [firstBid, hAc]; congr 1; omega
    set W := {t | t ∈ s ∧ firstBid D N K r.length t < b} with hW
    have hWlow : IsLowerSet W := fun u u' huu' hu =>
      ⟨hs huu' hu.1, ((isBidFunction_firstBid D hK _).mono huu').trans_lt hu.2⟩
    have hsm := hs.ordConnected.measurableSet
    have hWm := hWlow.ordConnected.measurableSet
    have hWs : W ⊆ s := fun u hu => hu.1
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hgi := (integrable_gain hD A (m + 1) x).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs hint, setIntegral_below hne hs hgi]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr := Finset.mem_erase.1 hj
    have hI := integrable_below hs hj hint
    have hJ := integrable_below hs hj hgi
    have hIae := ae_integrable_below hs hj hint
    rw [← Set.union_sdiff_cancel hWs, setIntegral_union Set.disjoint_sdiff_right
      (hsm.diff hWm) (hI.mono_set hWs) (hI.mono_set Set.sdiff_subset),
      setIntegral_union Set.disjoint_sdiff_right (hsm.diff hWm) (hJ.mono_set hWs)
        (hJ.mono_set Set.sdiff_subset)]
    refine add_le_add ?_ ?_
    · -- bidder `i` wins now
      have h1 : ∫ t in W, ∫ w in Below (A.erase j) (Set.Iio t), expect (firstRule ι)
          (plansAt (firstStrategy D N K) i a (Function.update w j t)) (profit i x) (m + 1) r
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in W, D.F t ^ (A.card - 1) * (x - b) ∂D.law := by
        refine setIntegral_congr_ae hWm ?_
        filter_upwards [D.ae_mem_openSupport] with t ht htW
        have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
            expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
              (profit i x) (m + 1) r = x - b := by
          filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
          exact first_top_win hβ hi hma (openSupport_subset_closedSupport _ ht) (hsR htW.1) hw
            (fun l => openSupport_subset_closedSupport _ (hwω l)) htW.2
        rw [setIntegral_congr_ae (measurableSet_below _ measurableSet_Iio) h2, setIntegral_const,
          prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
      rw [h1]
      have h3 := setIntegral_weight_le hD (r := A.card) (q := m) hmA hWlow (b := b)
        fun t ht => hbid ▸ ht.2.le
      have hn : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
      have hw1 := integrable_weight_mul (D := D) (integrable_const (μ := D.law) (1 : ℝ)) A.card
      have hiF : Integrable (fun t => D.F t ^ (A.card - 1)) D.law :=
        Integrable.of_bound (D.F_continuous.pow _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg u) _)]
            exact pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))
      have hiM : Integrable (fun t => D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t) D.law :=
        (integrable_restMean hD (by omega)).bdd_mul (c := 1)
          (D.F_continuous.pow _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg u) _)]
            exact pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))
      have h4 : ∫ t in W, D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t ∂D.law ≤
          ∫ t in W, D.F t ^ (A.card - 1) * b ∂D.law := by
        simp only [mul_assoc, integral_const_mul] at h3
        exact le_of_mul_le_mul_left h3 hn
      calc ∫ t in W, D.F t ^ (A.card - 1) * (x - b) ∂D.law
          ≤ ∫ t in W, D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ∂D.law := by
            simp only [mul_sub]
            rw [integral_sub (hiF.mul_const x).integrableOn (hiF.mul_const b).integrableOn,
              integral_sub (hiF.mul_const x).integrableOn hiM.integrableOn]
            linarith
        _ ≤ _ := by
            refine setIntegral_mono ?_ (hJ.mono_set hWs)
              fun t => setIntegral_sub_kth_update_le hD hmA hj t x
            simp only [mul_sub]
            exact ((hiF.mul_const x).sub hiM).integrableOn
    · -- bidder `i` loses now
      refine setIntegral_mono_ae_restrict (hI.mono_set Set.sdiff_subset)
        (hJ.mono_set Set.sdiff_subset) ?_
      have hne' : ∀ᵐ t ∂D.law, t ∈ openSupport D.ω → firstBid D N K r.length t ≠ b := by
        have h0 := Krishna.PrivateValues.law_eq_zero_of_strictMonoOn (hβ r.length) b
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht _
        exact ht
      rw [Filter.EventuallyLE, ae_restrict_iff' (hsm.diff hWm)]
      rw [ae_restrict_iff' hsm] at hIae
      filter_upwards [D.ae_mem_openSupport, hne', hIae] with t ht hneb hint' htW
      have hts := htW.1
      have hbt : b < firstBid D N K r.length t :=
        lt_of_le_of_ne (not_lt.1 fun h => htW.2 ⟨hts, h⟩) (hneb ht).symm
      have htc := openSupport_subset_closedSupport _ ht
      have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
            (profit i x) (m + 1) r =
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a w) (profit i x) m
            (r ++ [(j, firstBid D N K r.length t)]) := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose hβ hj htc (hsR hts) hw
          (fun l => openSupport_subset_closedSupport _ (hwω l)) hbt
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      have hint2 := (hint' hts).congr_fun_ae ((ae_restrict_iff' hmB).2 h2)
      rw [setIntegral_congr_ae hmB h2]
      have hact : (active (r ++ [(j, firstBid D N K r.length t)])).erase i = A.erase j := by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : i ∈ active (r ++ [(j, firstBid D N K r.length t)]) := by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      have hann : announced (r ++ [(j, firstBid D N K r.length t)]) =
          announced r ++ [firstBid D N K (announced r).length t] := by
        rw [announced_append, length_announced]
      have hih := ih (r ++ [(j, firstBid D N K r.length t)]) (Set.Iio t) hir
        (by rw [card_active_append hjr.2]; simp only [List.length_append, List.length_singleton]
            omega)
        (by simp only [List.length_append, List.length_singleton]; omega) (isLowerSet_Iio t)
        (by rw [hann]; exact Iio_subset_lowerBounds_append hβ htc (hsR hts))
        (by rw [hact]; exact hint2)
      rw [hact] at hih
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [expect_zero, profit_of_mem_active hir, integral_zero]
        exact integral_nonneg fun w => le_max_right _ _
      · rw [setIntegral_gain_update_succ hpos hmA hj t x]
        exact hih

/-! ### The strategy attains the bound -/

/-- The profit of a bidder who follows `firstStrategy` is between `0` and his value, whatever the
others do. -/
theorem first_profit_mem {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (s : ι → List ℝ → ℝ)
    (hs : s i = firstStrategy D (Fintype.card ι) K x) {m : ℕ} {r : List (ι × ℝ)}
    (hi : i ∈ active r) (hm : m ≤ (active r).card) :
    expect (firstRule ι) s (profit i x) m r ∈ Set.Icc 0 x := by
  refine expect_mem (convex_Icc 0 x) (fun r => profit i x r ∈ Set.Icc 0 x) (fun r hr w hw => ?_)
    (fun r hr => hr) m r hm (by rw [profit_of_mem_active hi]; exact ⟨le_rfl, hx.1⟩)
  rw [profit_append]
  by_cases hwi : w = i
  · subst hwi
    have hc := cap_mem (β := firstBid D (Fintype.card ι) K) hx (announced r)
    have h1 : firstRule ι (active r) (fun j => s j (announced r)) w =
        firstBid D (Fintype.card ι) K (announced r).length
          (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r)) := by
      rw [firstRule, hs]; rfl
    rw [profit_of_mem_active hw, h1]
    have h2 := restMean_nonneg D (r := Fintype.card ι - 1 - (announced r).length)
      (q := K - (announced r).length) (by omega) hc.1
    have h3 := restMean_le D (K - (announced r).length)
      (Fintype.card ι - 1 - (announced r).length) (by omega) hc.1
    have h4 := cap_le (β := firstBid D (Fintype.card ι) K) (ω := D.ω) x (announced r)
    simp only [↓reduceIte, zero_add, firstBid]
    exact ⟨by unfold firstBid at *; linarith, by unfold firstBid at *; linarith⟩
  · simpa [hwi] using hr

theorem first_integrable {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) :
    Integrable (fun v => expect (firstRule ι) (plansAt (firstStrategy D (Fintype.card ι) K) i
      (firstStrategy D (Fintype.card ι) K x) v) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurable_firstStrategy D hK
  refine Integrable.of_bound (measurable_expect_profit isMeasurableRule_first hσ i x (hσ.plan x) m
    r).aestronglyMeasurable x (Filter.Eventually.of_forall fun v => ?_)
  have h := first_profit_mem hK hx (plansAt (firstStrategy D (Fintype.card ι) K) i
      (firstStrategy D (Fintype.card ι) K x) v) (plansAt_self _ _ _ _) hi hm
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **The strategy attains the bound of `first_le`** (Krishna, pp. 214-219). After any record `r`
with `m ≥ 1` objects left, if the others follow `firstStrategy` and the active rivals' values are
independent draws from the lower set `s`, a bidder with value `x ∈ [0, ω]` who follows
`firstStrategy` has the expected profit `E[max(x - Y_m, 0)]`. The set `s` consists of possible
values of an active rival; if `x` is not one of them, `s` is the set of the values up to the
cap. -/
theorem first_eq (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (m : ℕ) : ∀ (r : List (ι × ℝ)) (s : Set ℝ),
      1 ≤ m → i ∈ active r →
      (active r).card + r.length = Fintype.card ι → r.length + m = K → IsLowerSet s →
      s ⊆ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r)) →
      (x ∉ s → Set.Iio (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r)) ⊆ s ∧
        s ⊆ Set.Iic (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r))) →
      ∫ v in Below ((active r).erase i) s, expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) v)
        (profit i x) m r ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below ((active r).erase i) s, max (x - kth ((active r).erase i) m v) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  induction m with
  | zero => intro r s h1; omega
  | succ m ih =>
    intro r s _ hi hcard hKm hs hsR hxs
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hint := (first_integrable hK hx hi hma).integrableOn (s := Below A s)
    set a := firstStrategy D N K x with ha
    set c := cap (firstBid D N K) D.ω x (announced r) with hc
    have hcω : c ∈ closedSupport D.ω := cap_mem hx _
    have hcx : c ≤ x := cap_le _ _
    have hcs : Set.Iio c ⊆ s := by
      by_cases h : x ∈ s
      · exact fun u hu => hs ((le_of_lt hu).trans hcx) h
      · exact (hxs h).1
    have hcs' : ∀ u ∈ s, c < u → x < u ∧ x ∈ s := by
      intro u hu hcu
      by_cases h : x ∈ s
      · rw [hc, cap_eq_self (hsR h)] at hcu
        exact ⟨hcu, h⟩
      · exact absurd ((hxs h).2 hu) (not_le.2 hcu)
    have hb : a (announced r) = firstBid D N K r.length c := by
      rw [ha, firstStrategy, cappedStrategy, length_announced]
    have hbid : firstBid D N K r.length = restMean D A.card (m + 1) := by
      rw [firstBid, hAc]; congr 1; omega
    have hsm := hs.ordConnected.measurableSet
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hgi := (integrable_gain hD A (m + 1) x).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs hint, setIntegral_below hne hs hgi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_erase.1 hj
    have hI := integrable_below hs hj hint
    have hJ := integrable_below hs hj hgi
    rw [← Set.union_sdiff_cancel hcs, setIntegral_union Set.disjoint_sdiff_right
      (hsm.diff measurableSet_Iio) (hI.mono_set hcs) (hI.mono_set Set.sdiff_subset),
      setIntegral_union Set.disjoint_sdiff_right (hsm.diff measurableSet_Iio) (hJ.mono_set hcs)
        (hJ.mono_set Set.sdiff_subset)]
    congr 1
    · -- bidder `i` wins now
      have h1 : ∫ t in Set.Iio c, ∫ w in Below (A.erase j) (Set.Iio t), expect (firstRule ι)
          (plansAt (firstStrategy D N K) i a (Function.update w j t)) (profit i x) (m + 1) r
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in Set.Iio c, D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c) ∂D.law := by
        refine setIntegral_congr_ae measurableSet_Iio ?_
        filter_upwards [D.ae_mem_openSupport] with t ht htW
        have htc := openSupport_subset_closedSupport _ ht
        have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
            expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
              (profit i x) (m + 1) r = x - firstBid D N K r.length c := by
          filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
          rw [← hb]
          exact first_top_win hβ hi hma htc (hsR (hcs htW)) hw
            (fun l => openSupport_subset_closedSupport _ (hwω l))
            (by rw [hb]; exact hβ _ htc hcω htW)
        rw [setIntegral_congr_ae (measurableSet_below _ measurableSet_Iio) h2, setIntegral_const,
          prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
      have h2 : ∫ t in Set.Iio c, ∫ w in Below (A.erase j) (Set.Iio t),
          max (x - kth A (m + 1) (Function.update w j t)) 0
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in Set.Iio c, D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ∂D.law :=
        setIntegral_congr_fun measurableSet_Iio fun t ht =>
          setIntegral_gain_update_of_le hD hmA hj ((le_of_lt ht).trans hcx)
      rw [h1, h2]
      have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
      have hiF : Integrable (fun t => A.card * D.F t ^ (A.card - 1) * x) D.law :=
        integrable_weight_mul (integrable_const x) A.card
      have hiM := integrable_weight_mul
        (integrable_restMean hD (r := A.card - 1) (q := m) (by omega)) A.card
      refine mul_left_cancel₀ hn ?_
      rw [← integral_const_mul, ← integral_const_mul]
      have e1 : ∀ t, (A.card : ℝ) * (D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c)) =
          A.card * D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c) := fun t => by ring
      have e2 : ∀ t, (A.card : ℝ) * (D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t)) =
          A.card * D.F t ^ (A.card - 1) * x -
            A.card * D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t := fun t => by ring
      simp only [e1, e2]
      rw [integral_sub hiF.integrableOn hiM.integrableOn, integral_mul_const, integral_mul_const,
        setIntegral_weight_one D (by omega), setIntegral_weight D (by omega), hbid]
      ring
    · -- bidder `i` loses now
      refine setIntegral_congr_ae (hsm.diff measurableSet_Iio) ?_
      have hnec : ∀ᵐ t ∂D.law, t ≠ c := by rw [ae_iff]; simp
      filter_upwards [D.ae_mem_openSupport, hnec] with t ht htne htW
      have hts := htW.1
      have hct : c < t := lt_of_le_of_ne (not_lt.1 htW.2) htne.symm
      obtain ⟨hxt, hxs'⟩ := hcs' t hts hct
      have htc := openSupport_subset_closedSupport _ ht
      have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
            (profit i x) (m + 1) r =
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a w) (profit i x) m
            (r ++ [(j, firstBid D N K r.length t)]) := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose hβ hj htc (hsR hts) hw
          (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by rw [hb]; exact hβ _ hcω htc hct)
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      rw [setIntegral_congr_ae hmB h2]
      have hact : (active (r ++ [(j, firstBid D N K r.length t)])).erase i = A.erase j := by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : i ∈ active (r ++ [(j, firstBid D N K r.length t)]) := by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      have hann : announced (r ++ [(j, firstBid D N K r.length t)]) =
          announced r ++ [firstBid D N K (announced r).length t] := by
        rw [announced_append, length_announced]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [expect_zero, profit_of_mem_active hir, integral_zero]
        refine (setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_).symm
        rw [kth_one_update hj hw]
        exact max_eq_right (sub_nonpos.2 hxt.le)
      · have hih := ih (r ++ [(j, firstBid D N K r.length t)]) (Set.Iio t) hpos hir
          (by rw [card_active_append hjr.2]
              simp only [List.length_append, List.length_singleton]
              omega)
          (by simp only [List.length_append, List.length_singleton]; omega) (isLowerSet_Iio t)
          (by rw [hann]; exact Iio_subset_lowerBounds_append hβ htc (hsR hts))
          (fun h => absurd hxt h)
        rw [hact] at hih
        rw [setIntegral_gain_update_succ hpos hmA hj t x]
        exact hih

/-! ### Equilibrium -/

/-- The equilibrium profit, `E[max(x - Y_K, 0)]`: the bidder wins an object iff his value exceeds
the `K`-th highest value of the others, and on average he pays that value. -/
theorem first_interimPayoff (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    interimPayoff (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i x
      (firstStrategy D (Fintype.card ι) K x) =
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have h := first_eq hD hK i hx K [] Set.univ h1 (by simp) (by simp) (by simp) isLowerSet_univ
    (by simp) (fun h => absurd trivial h)
  simpa [interimPayoff, continuationPayoff] using h

theorem first_interimPayoff_le (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) (i : ι) (x : ℝ) (a : List ℝ → ℝ) :
    interimPayoff (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i x a ≤
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  by_cases hint : Integrable (fun v => expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) K [])
      (Measure.pi fun _ : ι => D.law)
  · have h := first_le hD hK i x a K [] Set.univ (by simp) (by simp) (by simp) isLowerSet_univ
      (by simp) (by simpa using hint)
    simpa [interimPayoff, continuationPayoff] using h
  · rw [interimPayoff, continuationPayoff, integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

/-- **Propositions 15.1 and 15.2** (Krishna, pp. 217, 219), equilibrium. `K` objects are sold in a
sequence of first-price auctions to `N > K` bidders with single-unit demand, whose values are
independent draws from `D` with a finite mean. Then `firstStrategy` is a symmetric equilibrium: no
plan, however it depends on the announced prices, gives a bidder more. -/
theorem firstStrategy_isSymmetricEq (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) := fun i x hx a => by
  rw [first_interimPayoff hD h1 hK i hx]
  exact first_interimPayoff_le hD hK i x a

/-- The belief of bidder `i` after the record `r`: the values are independent draws, conditional on
the event that the values of the active rivals of `i` lie in `s`. -/
noncomputable def belief (D : ValueDist) (r : List (ι × ℝ)) (i : ι) (s : Set ℝ) :
    Measure (ι → ℝ) :=
  ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (Below ((active r).erase i) s)

theorem integral_belief (r : List (ι × ℝ)) (i : ι) (s : Set ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ v, g v ∂(belief D r i s) =
      ((Measure.pi fun _ : ι => D.law) (Below ((active r).erase i) s))⁻¹.toReal *
        ∫ v in Below ((active r).erase i) s, g v ∂(Measure.pi fun _ : ι => D.law) := by
  rw [belief, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]

/-- If no bidder wins twice, `N - k` bidders are active after `k` auctions. -/
theorem card_active {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) :
    (active r).card + r.length = Fintype.card ι := by
  have h : active r = Finset.univ \ (r.map Prod.fst).toFinset := by
    ext j; simp [mem_active]
  have hle := Finset.card_le_univ (r.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hr, List.length_map] at hle
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), List.toFinset_card_of_nodup hr,
    List.length_map, Finset.card_univ]
  omega

/-- **Sequential rationality** (Krishna, pp. 214-215). After *every* record `r` of fewer than `K`
auctions, that is, whatever prices have been announced and whatever bidder `i` himself has bid
before, `firstStrategy` is optimal for `i` against every plan for the remaining auctions, given that
the others follow it and that the values of the active rivals are independent draws conditional on
being at most every revealed value. -/
theorem firstStrategy_sequentially_optimal (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) (hrK : r.length < K)
    {i : ι} (hi : i ∈ active r) {x : ℝ} (hx : x ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    continuationPayoff (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      (belief D r i (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (K - r.length) r i x a ≤
    continuationPayoff (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      (belief D r i (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (K - r.length) r i x (firstStrategy D (Fintype.card ι) K x) := by
  have hs : IsLowerSet (lowerBounds
      (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))) := fun u u' huu' hu t ht =>
    le_trans huu' (hu ht)
  unfold continuationPayoff
  rw [integral_belief, integral_belief]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [first_eq hD hK i hx (K - r.length) r _ (by omega) hi (card_active hr) (by omega) hs
    subset_rfl fun h => ⟨Iio_cap_subset x _, lowerBounds_subset_Iic_cap h⟩]
  by_cases hint : IntegrableOn (fun v => expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) (K - r.length) r)
      (Below ((active r).erase i)
        (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (Measure.pi fun _ : ι => D.law)
  · exact first_le hD hK i x a (K - r.length) r _ hi (card_active hr) (by omega) hs subset_rfl hint
  · rw [integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

end Krishna.SequentialSales
