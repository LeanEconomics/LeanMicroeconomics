/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DemandShading

/-!
# The payoff in the uniform-price auction, unit by unit

Krishna, *Auction Theory*, §13.4 (pp. 192-193).

* `uniformPrice_units_identity`: the payoff of a bidder is a sum over the units of terms each of
  which depends only on the bid for one unit and on the bids to be defeated for this unit and the
  one before it.
* `uniformPrice_payoff_le_units`, `le_uniformPrice_payoff_units`, `uniformPrice_payoff_eq_units`:
  bounds for the payoff with a lottery among tied bids, and an exact formula without ties.
* `integral_max_sub`: `E[max {b - Y, 0}] = ∫₀ᵇ P(Y ≤ t) dt`. `integral_unitSurplus`: the expected
  value of the terms above in terms of the distribution functions of the bids to be defeated.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-! ### An identity -/

/-- The bid that has to be defeated to win one unit less than with unit `l` (units are numbered
from `0`); it is irrelevant for the first unit. -/
noncomputable def prevBid (B : ι → Fin K → ℝ) (i : ι) (l : Fin K) : ℝ :=
  if (l : ℕ) = 0 then 0 else competing B i (Fin.rev ⟨l - 1, (Nat.sub_le _ _).trans_lt l.2⟩)

/-- The contribution of unit `m` (numbered from `0`) to the payoff if its value is `x`, the bid
for it is `b`, the bid to be defeated is `c`, and the one for the unit before it is `c'`. -/
noncomputable def unitSurplus (m : ℕ) (x b c c' : ℝ) : ℝ :=
  (if c < b then x + m * b - (m + 1) * c else 0) - m * max (b - c') 0

/-- An upper bound for the additional gain on a unit if the bid for it is tied. -/
noncomputable def unitTie (x b c : ℝ) : ℝ := if c = b then max (x - b) 0 else 0

variable [Nontrivial ι]

/-- **p. 193** (Krishna), for any number of units: for every way of breaking ties, the payoff in the
uniform-price auction is a sum of terms each of which involves the bid for one unit only. -/
theorem uniformPrice_units_identity {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) {S : Finset (ι × Fin K)} (hS : IsWinning B S) :
    totalValue (fun k => x k - clearingPrice B) (units S i) =
      ∑ l : Fin K, ((if (l : ℕ) < units S i then
        x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) -
          (l : ℕ) * max (B i l - prevBid B i l) 0) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [totalValue]
  set n := units S i with hn
  have hnK : n ≤ K := units_le S i
  set c : Fin K → ℝ := fun l => competing B i (Fin.rev l) with hc
  have hcm : Monotone c := fun l m hlm => competing_antitone B i (Fin.rev_le_rev.2 hlm)
  -- the bid to be defeated for the unit before unit `m`
  set C : ℕ → ℝ := fun m => if h : 0 < m ∧ m ≤ K then c ⟨m - 1, by omega⟩ else 0 with hC
  have hCs : ∀ m (h : m < K), C (m + 1) = c ⟨m, h⟩ := fun m h => by
    simp only [hC, Nat.succ_pos, Nat.succ_le_of_lt h, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hCp : ∀ l : Fin K, (l : ℕ) ≠ 0 → prevBid B i l = C l := fun l hl => by
    have h1 : 0 < (l : ℕ) ∧ (l : ℕ) ≤ K := ⟨Nat.pos_of_ne_zero hl, l.2.le⟩
    simp only [prevBid, hl, ↓reduceIte, hC, h1, and_self, ↓reduceDIte, hc]
  have hwon : ∀ l : Fin K, (l : ℕ) < n → c l ≤ B i l := fun l hl => hS.competing_le hB hl
  have hlost : ∀ l : Fin K, n ≤ (l : ℕ) → B i l ≤ c l := fun l hl => hS.le_competing hB hl
  -- the revenue raised from the bidder, computed from the first `j` units
  set R : ℕ → ℝ := fun j => if j ≤ n then j * C j else
    if h : n < K then n * max (B i ⟨n, h⟩) (C n) else 0 with hR
  set T : Fin K → ℝ := fun l => (if (l : ℕ) < n then
    x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * c l else 0) -
      (l : ℕ) * max (B i l - prevBid B i l) 0 with hT
  have key : ∀ j ≤ K, totalValue T j = totalValue x (min j n) - R j := by
    intro j
    induction j with
    | zero => intro _; simp [totalValue_zero, hR]
    | succ j ih =>
      intro hj
      have hjK : j < K := hj
      rw [show j + 1 = ((⟨j, hjK⟩ : Fin K) : ℕ) + 1 from rfl, totalValue_succ]
      change totalValue T j + T ⟨j, hjK⟩ = totalValue x (min (j + 1) n) - R (j + 1)
      rw [ih hjK.le]
      have hmul : ((j : ℕ) : ℝ) * max (B i ⟨j, hjK⟩ - prevBid B i ⟨j, hjK⟩) 0 =
          j * max (B i ⟨j, hjK⟩ - C j) 0 := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · rw [hCp ⟨j, hjK⟩ hj0]
      rcases lt_trichotomy j n with h | h | h
      · have h1 : min j n = j := min_eq_left h.le
        have h2 : min (j + 1) n = j + 1 := min_eq_left h
        have h3 : R j = j * C j := ite_eq_left h.le
        have h4 : R (j + 1) = ((j + 1 : ℕ) : ℝ) * C (j + 1) := ite_eq_left (Nat.succ_le_of_lt h)
        have h5 : totalValue x (j + 1) = totalValue x j + x ⟨j, hjK⟩ :=
          totalValue_succ x ⟨j, hjK⟩
        have h6 : ((j : ℕ) : ℝ) * max (B i ⟨j, hjK⟩ - C j) 0 = j * (B i ⟨j, hjK⟩ - C j) := by
          by_cases hj0 : j = 0
          · simp [hj0]
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            rw [max_eq_left]
            have h7 : C (m + 1) ≤ c ⟨m + 1, hjK⟩ := by
              rw [hCs m (by omega)]
              exact hcm (Fin.mk_le_mk.2 (Nat.le_succ m))
            linarith [hwon ⟨m + 1, hjK⟩ h]
        rw [h1, h2, h3, h4, h5, hCs j hjK]
        simp only [hT, h, ↓reduceIte]
        rw [hmul, h6]
        push_cast
        ring
      · have h1 : min j n = j := min_eq_left h.le
        have h2 : min (j + 1) n = j := by omega
        have h3 : R j = j * C j := ite_eq_left h.le
        have h4 : R (j + 1) = j * max (B i ⟨j, hjK⟩) (C j) := by
          have h5 : ¬ j + 1 ≤ n := by omega
          have h6 : n < K := h ▸ hjK
          simp only [hR, h5, ↓reduceIte, h6, ↓reduceDIte]
          subst h
          rfl
        rw [h1, h2, h3, h4]
        have hnn : ¬ j < n := by omega
        simp only [hT, hnn, ↓reduceIte]
        rw [hmul]
        have h5 : max (B i ⟨j, hjK⟩) (C j) = C j + max (B i ⟨j, hjK⟩ - C j) 0 := by
          rw [← max_add_add_left]
          simp
        rw [h5]
        ring
      · have h1 : min j n = n := min_eq_right h.le
        have h2 : min (j + 1) n = n := by omega
        have h3 : R (j + 1) = R j := by
          have h5 : ¬ j + 1 ≤ n := by omega
          have h6 : ¬ j ≤ n := by omega
          simp only [hR, h5, h6, ↓reduceIte]
        rw [h1, h2, h3]
        have h4 : ¬ j < n := by omega
        simp only [hT, h4, ↓reduceIte]
        rw [hmul]
        have h5 : max (B i ⟨j, hjK⟩ - C j) 0 = 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          refine max_eq_right (sub_nonpos.2 ?_)
          rw [hCs m (by omega)]
          exact (hB i (Fin.mk_le_mk.2 (Nat.le_succ m))).trans
            (hlost ⟨m, by omega⟩ (by change n ≤ m; omega))
        rw [h5]
        ring
  have h1 := key K le_rfl
  have h2 : totalValue T K = ∑ l, T l := Finset.sum_congr rfl fun l _ => ite_eq_left l.2
  rw [← h2, h1, min_eq_right hnK, ← totalValue_sub_totalValue]
  congr 1
  rw [totalValue_eq_sum_fin _ hnK]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the price
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have h3 : ¬ K ≤ n := by omega
    have h4 : n < K := by omega
    simp only [hR, h3, h4, ↓reduceIte, ↓reduceDIte]
    simp [h0]
  · have h3 := claim_12_price_a hB hS (i := i) (k := ⟨n - 1, by omega⟩)
      (by change units S i = n - 1 + 1; omega)
    have h5 : C n = c ⟨n - 1, by omega⟩ := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have h6 := hCs m (by omega)
      rw [show m + 1 = n from hm.symm] at h6
      rw [h6]
      congr 1
      exact Fin.ext (by change m = n - 1; omega)
    rcases hnK.eq_or_lt with h4 | h4
    · have h6 := h3.2 (by change n - 1 + 1 = K; omega)
      have h7 : K ≤ n := h4.ge
      simp only [hR, h7, ↓reduceIte]
      have h8 : C K = C n := congrArg C h4.symm
      have h9 : (n : ℝ) = K := by exact_mod_cast h4
      rw [h6, h8, h5, h9]
    · have h6 := h3.1 ⟨n, h4⟩ (by change n = n - 1 + 1; omega)
      have h7 : ¬ K ≤ n := not_le.2 h4
      simp only [hR, h7, h4, ↓reduceIte, ↓reduceDIte]
      rw [h6, h5]

/-- The payoff is at most the sum of the contributions of the units, with a gain at every tie. -/
theorem uniformPrice_payoff_le_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) :
    (uniformPrice ι K).payoff B i (totalValue x) ≤ ∑ l : Fin K,
      (unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) +
        unitTie (x l) (B i l) (competing B i (Fin.rev l))) := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : (if (l : ℕ) < units S i then
      x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) ≤
      (if competing B i (Fin.rev l) < B i l then
        x l + (l : ℕ) * B i l - ((l : ℕ) + 1) * competing B i (Fin.rev l) else 0) +
        unitTie (x l) (B i l) (competing B i (Fin.rev l)) := by
    unfold unitTie
    by_cases h : (l : ℕ) < units S i
    · have h2 := hS.competing_le hB h
      rcases h2.eq_or_lt with h3 | h3
      · simp only [h, h3, lt_self_iff_false, ↓reduceIte, zero_add]
        exact (le_of_eq (by ring)).trans (le_max_left _ _)
      · simp only [h, h3, h3.ne, ↓reduceIte, add_zero, le_refl]
    · have h2 := hS.le_competing hB (not_lt.1 h)
      simp only [h, not_lt.2 h2, ↓reduceIte, zero_add]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
  unfold unitSurplus
  linarith

/-- If no bid exceeds the marginal value, the payoff is at least the sum of the contributions of
the units, without any gain at ties. -/
theorem le_uniformPrice_payoff_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    {x : Fin K → ℝ} (hx : ∀ l, B i l ≤ x l) :
    ∑ l : Fin K, unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) ≤
      (uniformPrice ι K).payoff B i (totalValue x) := by
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_le_sum fun l _ => ?_
  unfold unitSurplus
  refine sub_le_sub_right ?_ _
  by_cases h : (l : ℕ) < units S i
  · have h2 := hS.competing_le hB h
    simp only [h, ↓reduceIte]
    split_ifs with h3
    · exact le_rfl
    · rw [le_antisymm h2 (not_lt.1 h3)]
      linarith [hx l]
  · have h2 := hS.le_competing hB (not_lt.1 h)
    simp only [h, not_lt.2 h2, ↓reduceIte, le_refl]

/-- Without ties, the payoff is the sum of the contributions of the units. -/
theorem uniformPrice_payoff_eq_units {B : ι → Fin K → ℝ} (hB : ∀ j, Antitone (B j)) (i : ι)
    (x : Fin K → ℝ) (h : ∀ l, competing B i (Fin.rev l) ≠ B i l) :
    (uniformPrice ι K).payoff B i (totalValue x) =
      ∑ l : Fin K, unitSurplus l (x l) (B i l) (competing B i (Fin.rev l)) (prevBid B i l) := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => ?_
  rw [uniformPrice_units_identity hB i x hS]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold unitSurplus
  congr 1
  by_cases h1 : (l : ℕ) < units S i
  · have h2 := lt_of_le_of_ne (hS.competing_le hB h1) (h l)
    simp only [h1, h2, ↓reduceIte]
  · have h2 := hS.le_competing hB (not_lt.1 h1)
    simp only [h1, not_lt.2 h2, ↓reduceIte]

/-! ### Expected values -/

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- For a random variable `Y ≥ 0`, `E[max {b - Y, 0}]` is the integral of the distribution function
from `0` to `b`. -/
theorem integral_max_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => max (b - Y w) 0) P ∧
      ∫ w, max (b - Y w) 0 ∂P = ∫ t in (0 : ℝ)..b, P.real {w | Y w ≤ t} := by
  have hint : Integrable (fun w => max (b - Y w) 0) P := by
    refine Integrable.of_bound (C := b)
      ((measurable_const.sub hY).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [h0] with w hw
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hb
  refine ⟨hint, ?_⟩
  set S : Set (Ω × ℝ) := {q | Y q.1 ≤ q.2} with hS
  have hSm : MeasurableSet S := measurableSet_le (hY.comp measurable_fst) measurable_snd
  have h1 : ∀ᵐ w ∂P, max (b - Y w) 0 =
      ∫ t in Set.Ioc 0 b, S.indicator (fun _ => (1 : ℝ)) (w, t) := by
    filter_upwards [h0] with w hw
    have h2 : (fun t => S.indicator (fun _ => (1 : ℝ)) (w, t)) =
        (Set.Ici (Y w)).indicator fun _ => 1 := by
      funext t
      simp [Set.indicator_apply, hS]
    rw [h2, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    rcases hw.eq_or_lt with h3 | h3
    · have h4 : Set.Ioc 0 b ∩ Set.Ici (Y w) = Set.Ioc 0 b :=
        Set.inter_eq_left.2 fun t ht => by rw [← h3]; exact ht.1.le
      rw [h4, ← h3, sub_zero, max_eq_left hb, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hb]
    · have h4 : Set.Ioc 0 b ∩ Set.Ici (Y w) = Set.Icc (Y w) b := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨-, h5⟩, h6⟩; exact ⟨h6, h5⟩
        · rintro ⟨h5, h6⟩; exact ⟨⟨h3.trans_le h5, h6⟩, h5⟩
      rw [h4, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm, max_comm]
  rw [integral_congr_ae h1, integral_integral_swap (f := fun w t =>
    S.indicator (fun _ => (1 : ℝ)) (w, t)) ((integrable_const (1 : ℝ)).indicator hSm),
    intervalIntegral.integral_of_le hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h2 : (fun w => S.indicator (fun _ => (1 : ℝ)) (w, t)) =
      {w | Y w ≤ t}.indicator fun _ => 1 := by
    funext w
    simp [Set.indicator_apply, hS]
  change ∫ w, S.indicator (fun _ => (1 : ℝ)) (w, t) ∂P = _
  rw [h2, integral_indicator_const _ (measurableSet_le hY measurable_const), smul_eq_mul, mul_one]

/-- **p. 193** (Krishna), without densities: the expected contribution of a unit in terms of the
distribution functions of the bid to be defeated for this unit and for the one before it. -/
theorem integral_unitSurplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Y' : Ω → ℝ} (hY : Measurable Y) (hY' : Measurable Y')
    (h0 : ∀ᵐ w ∂P, 0 ≤ Y w) (h0' : ∀ᵐ w ∂P, 0 ≤ Y' w) (m : ℕ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun w => unitSurplus m x b (Y w) (Y' w)) P ∧
      ∫ w, unitSurplus m x b (Y w) (Y' w) ∂P = P.real {w | Y w < b} * (x - b) +
        (m + 1) * (∫ t in (0 : ℝ)..b, P.real {w | Y w ≤ t}) -
          m * ∫ t in (0 : ℝ)..b, P.real {w | Y' w ≤ t} := by
  have h1 := integral_max_sub hY h0 hb
  have h2 := integral_max_sub hY' h0' hb
  have hm : MeasurableSet {w | Y w < b} := measurableSet_lt hY measurable_const
  have h3 : ∀ w, unitSurplus m x b (Y w) (Y' w) = {w | Y w < b}.indicator (fun _ => x - b) w +
      (m + 1) * max (b - Y w) 0 - m * max (b - Y' w) 0 := fun w => by
    unfold unitSurplus
    by_cases h : Y w < b
    · have h4 : w ∈ {w | Y w < b} := h
      rw [Set.indicator_of_mem h4, max_eq_left (by linarith : 0 ≤ b - Y w)]
      simp only [h, ↓reduceIte]
      ring
    · have h4 : w ∉ {w | Y w < b} := h
      rw [Set.indicator_of_notMem h4, max_eq_right (by linarith : b - Y w ≤ 0)]
      simp only [h, ↓reduceIte]
      ring
  simp only [h3]
  have i1 : Integrable ({w | Y w < b}.indicator fun _ => x - b) P :=
    (integrable_const _).indicator hm
  have i2 : Integrable (fun w => ((m : ℝ) + 1) * max (b - Y w) 0) P := h1.1.const_mul _
  have i3 : Integrable (fun w => (m : ℝ) * max (b - Y' w) 0) P := h2.1.const_mul _
  refine ⟨(i1.add i2).sub i3, ?_⟩
  have e1 := integral_sub (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1
  rw [e1, e2, integral_indicator_const _ hm, integral_const_mul, integral_const_mul, h1.2, h2.2,
    smul_eq_mul]

end Krishna.MultiunitPrivate
