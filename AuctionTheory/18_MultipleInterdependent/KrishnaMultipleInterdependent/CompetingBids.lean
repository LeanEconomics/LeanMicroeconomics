/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.MultiunitValues
import KrishnaMultiunitPrivate.VickreyAuction

/-!
# Marginal values and competing bids cross once

Krishna, *Auction Theory*, §18.1.1, pp. 252-253. The signals of the others are fixed and the signal
of buyer `i` varies.

* `V.competingValues x i l`: the competing bid `c_l^{-i}(x)`, the `l`-th highest of the others'
  marginal values, counted from `0`. To win unit `k` (from `0`) buyer `i` must defeat the one with
  the index `Fin.rev k`, the book's `c_{K-k+1}`.
* `competing_raise`: if `v_k^i ≥ c_l` at some signal of buyer `i`, then `v_k^i > c_l` at all his
  higher signals. This holds for the units `k` and `l` with `k + l ≤ K + 1` in the book's counting,
  which covers `l = K - k + 1`. The identity of the buyer whose value is `c_l` may change along the
  way, and (18.2) is used only where it is assumed.
* `claim_18_crosses_once`, `claim_18_crosses_locally`: the statement of p. 252 for these `k`, `l`.
* `claim_18_crosses_once_printed_false`: for other units it fails, because (18.2) says nothing about
  values that are not among the `K` highest.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-! ### Order statistics are continuous -/

/-- Adding a constant to all members of a family shifts its order statistics. -/
theorem orderStat_add_const {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card α) (x : α → ℝ) (d : ℝ) :
    orderStat k (fun a => x a + d) = orderStat k x + d := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [orderStat_le_iff hk hkn, ← le_sub_iff_add_le, orderStat_le_iff hk hkn]
  simp only [sub_lt_iff_lt_add]

/-- An order statistic is a continuous function of the family. -/
theorem continuous_orderStat {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card α) : Continuous fun x : α → ℝ => orderStat k x := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun x y => ?_)
  rw [← orderStat_add_const hk hkn]
  refine orderStat_mono hk hkn fun a => ?_
  have h := dist_le_pi_dist x y a
  rw [Real.dist_eq] at h
  linarith [le_abs_self (x a - y a)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- **Competing bids** `c^{-i}(x)` (Krishna, p. 252): the `K` highest marginal values of the buyers
other than `i` at the signals `x`, in decreasing order. -/
noncomputable def competingValues (x : ι → ℝ) (i : ι) (l : Fin K) : ℝ :=
  competing (V.marginals x) i l

variable {V} [Nontrivial ι]

/-- A competing bid is at most `y` iff at most `l` of the others' marginal values exceed `y`. -/
theorem competingValues_le_iff {x : ι → ℝ} {i : ι} {l : Fin K} {y : ℝ} :
    V.competingValues x i l ≤ y ↔
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y < V.v c.1 c.2 x).card ≤ l := by
  rw [competingValues, competing, orderStat_le_iff (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i))]
  exact Nat.lt_succ_iff

/-- A competing bid is less than `y` iff at most `l` of the others' marginal values reach `y`. -/
theorem competingValues_lt_iff {x : ι → ℝ} {i : ι} {l : Fin K} {y : ℝ} :
    V.competingValues x i l < y ↔
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y ≤ V.v c.1 c.2 x).card ≤ l := by
  rw [competingValues, competing, ← not_le, le_orderStat_iff (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i)), not_le]
  exact Nat.lt_succ_iff

/-- If buyer `i`'s value for unit `k` is at least `c_l` and `k + l ≤ K + 1` (counted from `1`), it
is among the `K` highest marginal values. -/
theorem amongHighest_of_competing {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k l : Fin K}
    (hl : l ≤ Fin.rev k) (h : V.competingValues x i l ≤ V.v i k x) :
    lowestWinningBid (V.marginals x) ≤ V.v i k x := by
  have hk := k.2
  rw [V.amongHighest_iff (by omega)]
  set S := Finset.univ.filter fun c : ι × Fin K => V.v i k x < V.v c.1 c.2 x with hS
  have h1 := card_rivalWins S i
  have h2 : rivalWins S i =
      Finset.univ.filter fun c : {j // j ≠ i} × Fin K => V.v i k x < V.v c.1 c.2 x := by
    ext c; simp [rivalWins, hS]
  have h3 : units S i ≤ k := by
    rw [← card_wonUnits, ← Fin.card_Iio k]
    refine Finset.card_le_card fun m hm => ?_
    rw [Finset.mem_Iio]
    by_contra hkm
    have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).2).2
    exact absurd (V.decreasing i x hx (not_lt.1 hkm)) (not_le.2 h4)
  have h5 := competingValues_le_iff.1 h
  rw [← h2] at h5
  have h6 : (l : ℕ) ≤ (Fin.rev k : ℕ) := hl
  rw [Fin.val_rev] at h6
  omega

omit [Nontrivial ι] in
/-- The signals of the others are fixed at `x`. At a signal `s` of buyer `i` at which his value for
unit `k` is among the `K` highest, every marginal value of another buyer that is not higher is lower
at slightly higher signals, and every one that is not lower is higher at slightly lower ones. -/
theorem SingleCrossing.near (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    {s : ℝ} (hs : s ∈ Set.Icc 0 (V.ω i))
    (htop : lowestWinningBid (V.marginals (Function.update x i s)) ≤
      V.v i k (Function.update x i s)) :
    ∀ᶠ t in nhdsWithin s (Set.Icc 0 (V.ω i)), ∀ c : {j // j ≠ i} × Fin K,
      (s < t → V.v c.1 c.2 (Function.update x i s) ≤ V.v i k (Function.update x i s) →
        V.v c.1 c.2 (Function.update x i t) < V.v i k (Function.update x i t)) ∧
      (t < s → V.v i k (Function.update x i s) ≤ V.v c.1 c.2 (Function.update x i s) →
        V.v i k (Function.update x i t) < V.v c.1 c.2 (Function.update x i t)) := by
  rw [Filter.eventually_all]
  intro c
  have hsb : Function.update x i s ∈ V.box := Valuations.update_mem_Icc hx hs
  have hder : ∀ j m, HasDerivWithinAt (fun t => V.v j m (Function.update x i t))
      (V.dv j m i (Function.update x i s)) (Set.Icc 0 (V.ω i)) s := by
    intro j m
    have := (V.equation_18_1 j m i hsb).1
    simpa only [Function.update_idem, Function.update_self] using this
  have hcont : ∀ j m, ContinuousWithinAt (fun t => V.v j m (Function.update x i t))
      (Set.Icc 0 (V.ω i)) s := fun j m => (hder j m).continuousWithinAt
  rcases lt_trichotomy (V.v c.1 c.2 (Function.update x i s)) (V.v i k (Function.update x i s))
    with hlt | heq | hgt
  · filter_upwards [(hcont c.1 c.2).eventually_lt (hcont i k) hlt] with t ht
    exact ⟨fun _ _ => ht, fun _ h => absurd h (not_le.2 hlt)⟩
  · have hd := (hder i k).sub (hder c.1 c.2)
    have hpos : 0 < V.dv i k i (Function.update x i s) - V.dv c.1 c.2 i (Function.update x i s) :=
      sub_pos.2 (hV i c.1 c.1.2 k c.2 _ hsb heq.symm htop)
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually_const_lt hpos
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1] with t ht htI
    have key : t ≠ s → 0 < (t - s)⁻¹ * ((V.v i k (Function.update x i t) -
        V.v c.1 c.2 (Function.update x i t))) := fun hne => by
      have := ht ⟨htI, hne⟩
      rw [slope_def_module] at this
      simpa [heq] using this
    constructor
    · intro hst _
      have h2 := key hst.ne'
      exact sub_pos.1 ((pos_iff_pos_of_mul_pos h2).1 (inv_pos.2 (sub_pos.2 hst)))
    · intro hts _
      have h2 := key hts.ne
      have h3 : (t - s)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hts)
      exact sub_neg.1 (neg_of_mul_pos_right h2 h3.le)
  · filter_upwards [(hcont i k).eventually_lt (hcont c.1 c.2) hgt] with t ht
    exact ⟨fun _ h => absurd h (not_le.2 hgt), fun _ _ => ht⟩

/-- **Local crossing** (Krishna, p. 252). If `v_k^i = c_l` at the signal `s` of buyer `i`, with
`k + l ≤ K + 1` counted from `1`, then `v_k^i > c_l` at slightly higher and `v_k^i < c_l` at
slightly lower signals: the marginal value has the greater slope. -/
theorem claim_18_crosses_locally (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k l : Fin K} (hl : l ≤ Fin.rev k) {s : ℝ} (hs : s ∈ Set.Icc 0 (V.ω i))
    (heq : V.v i k (Function.update x i s) = V.competingValues (Function.update x i s) i l) :
    ∀ᶠ t in nhdsWithin s (Set.Icc 0 (V.ω i)),
      (s < t → V.competingValues (Function.update x i t) i l < V.v i k (Function.update x i t)) ∧
      (t < s → V.v i k (Function.update x i t) <
        V.competingValues (Function.update x i t) i l) := by
  have hsb : Function.update x i s ∈ V.box := Valuations.update_mem_Icc hx hs
  filter_upwards [hV.near hx hs (amongHighest_of_competing hsb hl heq.ge)] with t ht
  constructor
  · intro hst
    rw [competingValues_lt_iff]
    refine (Finset.card_le_card fun c hc => ?_).trans (competingValues_le_iff.1 heq.ge)
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    by_contra h
    exact absurd ((ht c).1 hst (not_lt.1 h)) (not_lt.2 hc.2)
  · intro hts
    rw [← not_le, competingValues_le_iff, not_le]
    refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.univ.filter
      fun c : {j // j ≠ i} × Fin K =>
        V.v i k (Function.update x i s) ≤ V.v c.1 c.2 (Function.update x i s)) fun c hc => ?_)
    · rw [← not_le, ← competingValues_lt_iff, not_lt]
      exact heq.le
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, (ht c).2 hts hc.2⟩

omit [Nontrivial ι] in
/-- Marginal values are continuous in one signal. -/
theorem continuousOn_update (V : MultiunitValuations ι K) {x : ι → ℝ} (hx : x ∈ V.box) (i j : ι)
    (k : Fin K) : ContinuousOn (fun t => V.v j k (Function.update x i t)) (Set.Icc 0 (V.ω i)) :=
  (V.v_cont j k).comp (Continuous.continuousOn (f := Function.update x i)
    (continuous_const.update i continuous_id)) fun _ ht => Valuations.update_mem_Icc hx ht

/-- Competing bids are continuous in the signal of buyer `i`. -/
theorem competingValues_continuousOn (V : MultiunitValuations ι K) {x : ι → ℝ} (hx : x ∈ V.box)
    (i : ι) (l : Fin K) :
    ContinuousOn (fun t => V.competingValues (Function.update x i t) i l)
      (Set.Icc 0 (V.ω i)) := by
  have hc : ContinuousOn (fun t => fun c : {j // j ≠ i} × Fin K =>
      V.v c.1 c.2 (Function.update x i t)) (Set.Icc 0 (V.ω i)) :=
    continuousOn_pi.2 fun c => V.continuousOn_update hx i c.1 c.2
  exact (continuous_orderStat (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i))).comp_continuousOn hc

/-- **How (18.2) is used** (Krishna, pp. 252-253). If the marginal value `v_k^i` is at least `c_l`
at the signals `x`, and the signal of buyer `i` alone increases, then `v_k^i` is above `c_l`. Here
`k + l ≤ K + 1` if units are counted from `1`. -/
theorem competing_raise (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k l : Fin K}
    (hl : l ≤ Fin.rev k) (h : V.competingValues x i l ≤ V.v i k x) {t : ℝ} (ht : x i < t)
    (ht' : t ≤ V.ω i) :
    V.competingValues (Function.update x i t) i l < V.v i k (Function.update x i t) := by
  have hI : Set.Icc (x i) t ⊆ Set.Icc 0 (V.ω i) := Set.Icc_subset_Icc (hx.1 i) ht'
  have hweak : Set.Icc (x i) t ⊆ {s | V.competingValues (Function.update x i s) i l ≤
      V.v i k (Function.update x i s)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_
      (by simpa only [Set.mem_ofPred_eq, Function.update_eq_self] using h) ?_
    · rw [Set.inter_comm]
      exact isClosed_Icc.isClosed_le ((V.competingValues_continuousOn hx i l).mono hI)
        ((V.continuousOn_update hx i i k).mono hI)
    · rintro s ⟨hs, hs'⟩
      have hsI := hI (Set.Ico_subset_Icc_self hs')
      have hIoc : ∀ᶠ r in nhdsWithin s (Set.Ioi s), r ∈ Set.Ioc s t := Ioc_mem_nhdsGT hs'.2
      have hle : nhdsWithin s (Set.Ioi s) ≤ nhdsWithin s (Set.Icc 0 (V.ω i)) := by
        refine nhdsWithin_le_of_mem ?_
        filter_upwards [hIoc] with r hr
        exact ⟨hsI.1.trans hr.1.le, hr.2.trans ht'⟩
      rcases (show V.competingValues (Function.update x i s) i l ≤
        V.v i k (Function.update x i s) from hs).lt_or_eq with hlt | heq
      · exact ((V.competingValues_continuousOn hx i l s hsI).eventually_lt
          (V.continuousOn_update hx i i k s hsI) hlt).filter_mono hle |>.mono fun r hr => hr.le
      · filter_upwards [(claim_18_crosses_locally hV hx hl hsI heq.symm).filter_mono hle, hIoc]
          with r hr hr'
        exact (hr.1 hr'.1).le
  have hend : t ∈ Set.Icc (x i) t := ⟨ht.le, le_rfl⟩
  refine lt_of_le_of_ne (hweak hend) fun heq => ?_
  have hleft := claim_18_crosses_locally hV hx hl (hI hend) heq.symm
  have hIco : ∀ᶠ r in nhdsWithin t (Set.Iio t), r ∈ Set.Ico (x i) t := Ico_mem_nhdsLT ht
  have hle : nhdsWithin t (Set.Iio t) ≤ nhdsWithin t (Set.Icc 0 (V.ω i)) := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [hIco] with r hr
    exact hI ⟨hr.1, hr.2.le⟩
  obtain ⟨r, hr, hr'⟩ := ((hleft.filter_mono hle).and hIco).exists
  exact absurd (hweak ⟨hr'.1, hr'.2.le⟩) (not_le.2 (hr.2 hr'.2))

/-- **p. 252** (Krishna), for the units to which it applies: as functions of the signal of buyer
`i`, his marginal value `v_k^i` and the competing bid `c_l^{-i}` are equal at most once, if
`k + l ≤ K + 1` (units counted from `1`). This includes the bid `c_{K-k+1}` that unit `k` must
defeat. -/
theorem claim_18_crosses_once (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k l : Fin K} (hl : l ≤ Fin.rev k) :
    {s ∈ Set.Icc 0 (V.ω i) | V.v i k (Function.update x i s) =
      V.competingValues (Function.update x i s) i l}.Subsingleton := by
  have key : ∀ s ∈ Set.Icc 0 (V.ω i), ∀ t ∈ Set.Icc 0 (V.ω i), s < t →
      V.v i k (Function.update x i s) = V.competingValues (Function.update x i s) i l →
      V.v i k (Function.update x i t) ≠ V.competingValues (Function.update x i t) i l := by
    intro s hs t ht hst h
    have := competing_raise hV (Valuations.update_mem_Icc hx hs) hl h.ge (t := t)
      (by simpa using hst) ht.2
    rw [Function.update_idem] at this
    exact this.ne'
  rintro s ⟨hs, h⟩ t ⟨ht, h'⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd h' (key s hs t ht hlt h)
  · exact heq
  · exact absurd h (key t ht s hs hgt h')

end MultiunitValuations

/-! ### A counterexample for other units -/

/-- Two buyers and two units: `v_1^1 = 10 x_1`, `v_2^1 = x_1`, `v_1^2 = 10 x_2` and
`v_2^2 = x_2 (1 + 8 x_1^2)`, with signals in `[0, 1]`. -/
def twiceCrossingValue (i : Fin 2) (k : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if k = 0 then 10 * x i else if i = 0 then x 0 else x 1 * (1 + 8 * x 0 ^ 2)

/-- The partial derivatives of `twiceCrossingValue`. -/
def twiceCrossingDeriv (i : Fin 2) (k : Fin 2) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if k = 0 then (if i = j then 10 else 0) else if i = 0 then (if j = 0 then 1 else 0) else
    if j = 0 then 16 * x 0 * x 1 else 1 + 8 * x 0 ^ 2

/-- The valuations `twiceCrossingValue` satisfy the assumptions of §18.1. -/
def twiceCrossing : MultiunitValuations (Fin 2) 2 where
  ω _ := 1
  ω_pos _ := one_pos
  v := twiceCrossingValue
  dv := twiceCrossingDeriv
  hasFDeriv i k x _ := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 x
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases k
    · refine ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) i x).const_mul
        (10 : ℝ)).congr_fderiv ?_
      ext y
      fin_cases i <;> simp [twiceCrossingDeriv]
    · fin_cases i
      · refine h0.congr_fderiv ?_
        ext y
        simp [twiceCrossingDeriv]
      · refine (h1.mul (((h0.pow 2).const_mul (8 : ℝ)).const_add 1)).congr_fderiv ?_
        ext y
        simp [twiceCrossingDeriv]
        ring
  dv_cont i k j := by
    refine Continuous.continuousOn ?_
    unfold twiceCrossingDeriv
    split_ifs <;> fun_prop
  v_zero_nonneg i k := by
    fin_cases i <;> fin_cases k <;> simp [twiceCrossingValue]
  decreasing i x hx := by
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.2 0
    simp only [Pi.zero_apply] at h0 h1
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    fin_cases i
    · simp [twiceCrossingValue]; linarith
    · simp [twiceCrossingValue]; nlinarith [mul_nonneg h1 h0, mul_nonneg h1 (sub_nonneg.2 h2)]
  dv_nonneg i k j x hx := by
    have h0 := hx.1 0
    have h1 := hx.1 1
    simp only [Pi.zero_apply] at h0 h1
    unfold twiceCrossingDeriv
    split_ifs <;> positivity
  dv_own_pos i k x hx := by
    have h : 0 < 1 + 8 * x 0 ^ 2 := by positivity
    fin_cases i <;> fin_cases k <;> simp [twiceCrossingDeriv, h]

/-- The valuations `twiceCrossingValue` satisfy the multiunit single crossing condition. -/
theorem twiceCrossing_singleCrossing : twiceCrossing.SingleCrossing := by
  intro j i hij k l x hx heq hle
  have h0 : 0 ≤ x 0 := hx.1 0
  have h1 : 0 ≤ x 1 := hx.1 1
  have h2 : x 0 ≤ 1 := hx.2 0
  have h3 : x 1 ≤ 1 := hx.2 1
  rw [twiceCrossing.amongHighest_iff two_pos] at hle
  change twiceCrossingValue j k x = twiceCrossingValue i l x at heq
  change twiceCrossingDeriv i l j x < twiceCrossingDeriv j k j x
  -- the two second values are equal and among the highest only at the zero signals
  have hsecond : x 0 = x 1 * (1 + 8 * x 0 ^ 2) →
      (Finset.univ.filter fun c : Fin 2 × Fin 2 => x 0 < twiceCrossingValue c.1 c.2 x).card < 2 →
        x 0 * x 1 = 0 := by
    intro he hc
    by_contra hne
    have hp0 : 0 < x 0 := lt_of_le_of_ne h0 fun h => hne (by rw [← h, zero_mul])
    have hp1 : 0 < x 1 := lt_of_le_of_ne h1 fun h => hne (by rw [← h, mul_zero])
    have hsub : ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ⊆
        Finset.univ.filter fun c : Fin 2 × Fin 2 => x 0 < twiceCrossingValue c.1 c.2 x := by
      intro c hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simp only [twiceCrossingValue, ↓reduceIte]
        linarith
      · rw [Finset.mem_singleton.1 hc]
        simp only [twiceCrossingValue, ↓reduceIte]
        nlinarith [mul_nonneg h1 h0, mul_nonneg h1 (sub_nonneg.2 h2),
          mul_nonneg (mul_nonneg h1 h0) (sub_nonneg.2 h2)]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at this
    omega
  have hq : 0 < 1 + 8 * x 0 ^ 2 := by positivity
  have hj : j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk with rfl | rfl <;>
    rcases hl with rfl | rfl <;>
    simp only [twiceCrossingDeriv, twiceCrossingValue, one_ne_zero, zero_ne_one,
      ↓reduceIte] at heq ⊢
  · norm_num
  · by_contra hc
    rw [not_lt] at hc
    have h5 : 5 / 8 ≤ x 0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2), mul_nonneg hq.le (sub_nonneg.2 h3)]
  · exact one_pos
  · have h4 := hsecond heq hle
    nlinarith
  · norm_num
  · norm_num
  · exact hq
  · exact hq

/-- **p. 252** (Krishna), as printed, is false: under the single crossing condition a marginal value
`v_k^i` need not cross every competing bid `c_l^{-i}` at most once. In the example the second value
of buyer 1 is `x_1`, and with `x_2 = 1/6` the second competing bid is `(1 + 8 x_1^2)/6`. They are
equal at `x_1 = 1/4` and at `x_1 = 1/2`. Condition (18.2) does not apply to these values, which are
the two lowest of the four. -/
theorem claim_18_crosses_once_printed_false : twiceCrossing.SingleCrossing ∧
    ∃ x ∈ twiceCrossing.box, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t ∧
      ∀ r ∈ ({s, t} : Set ℝ), twiceCrossing.v 0 1 (Function.update x 0 r) =
        twiceCrossing.competingValues (Function.update x 0 r) 0 1 := by
  have hx : (fun _ => 1 / 6 : Fin 2 → ℝ) ∈ twiceCrossing.box :=
    ⟨fun _ => by simp, fun _ => by change (1 / 6 : ℝ) ≤ 1; norm_num⟩
  refine ⟨twiceCrossing_singleCrossing, fun _ => 1 / 6, hx, 1 / 4, by norm_num, 1 / 2,
    by norm_num, by norm_num, fun r hr => ?_⟩
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hr with rfl | rfl <;> norm_num
  have hb := Valuations.update_mem_Icc hx (j := 0) hrI
  rw [MultiunitValuations.competingValues, competing_of_two (j := 1)
    (fun j => twiceCrossing.marginals_antitone hb j) (by decide) (by decide)]
  simp only [MultiunitValuations.marginals, twiceCrossing, twiceCrossingValue, one_ne_zero,
    ↓reduceIte, Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne]
  rcases hr with rfl | rfl <;> norm_num

end Krishna.MultipleInterdependent
