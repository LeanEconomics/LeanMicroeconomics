/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.BayesianEquilibrium

/-!
# Uniqueness of the first-bid auction equilibrium without regularity assumptions

Tirole, footnote 18 (p. 435, Maskin-Riley) and Exercise 11.10 (p. 435, "the equilibrium bid
function is linear").

`BayesianEquilibrium` proves uniqueness only among strictly increasing bid functions
differentiable on `(0, 1)` with `b(0) = 0`. Here no regularity is assumed beyond measurability
of the strategy (needed for the expected payoff, an integral over the rival's type, to be
meaningful).

* **Tie rule.** Tirole's two-bidder payoff `fbPay` breaks ties by a fair coin. The `n`-bidder
  payoff `fbPayN` of `BayesianEquilibrium` counts ties as losses, and with that rule uniqueness
  is false: everybody bidding `1` is an equilibrium (`exercise_11_10_ties_lose_pooling`). The
  `n`-bidder model with ties broken uniformly at random is `fbPayNR` (winning probability
  `fbWinN`); the linear bid is an equilibrium of it (`exercise_11_10_random_ties`) and
  `fbPay` is its case `n = 2`, `α = 1` (`fbPay_eq_fbPayNR`).
* **Uniqueness** (`fb_unique_core`): every symmetric equilibrium bids
  `(n − 1)αt/((n − 1)α + 1)` at every type `t ∈ (0, 1]` and `b(0) ≤ 0`
  (`exercise_11_10_unique_general`, `footnote_11_18_unique_general`), and conversely
  (`exercise_11_10_unique_general_iff`, `footnote_11_18_unique_general_iff`). Type `0` is not
  pinned down: `b(0) = −1` also works (`exercise_11_10_bottom_type`,
  `footnote_11_18_bottom_type`).
* **Route**: no atoms in the bid distribution; the probability of outbidding a rival is
  nondecreasing in type (revealed preference), without flats at a positive level and positive
  for `t > 0`, so `b` is strictly increasing on `(0, 1]`; the envelope lemma `fb_envelope`
  (`U(t) = U(0) + ∫₀ᵗ s^γ ds`, no differentiability assumed) then pins `b`, type `0`'s
  optimality giving `U(0) = 0`. The measure theory used is dominated convergence
  (`fbBelow_eq_zero_of_lt`, `fbBelow_exists_pos`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set

/-! ### Random tie-breaking among `n` bidders -/

/-- The probability of winning with random tie-breaking against `m` independent rivals, each
bidding strictly below the bid with probability `L` and exactly at it with probability `T`:
with `k` tied rivals (probability `C(m, k) L^{m−k} T^k`) the bidder wins with probability
`1/(k + 1)`. -/
noncomputable def fbWinN (m : ℕ) (L T : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * L ^ (m - k) * T ^ k / (k + 1)

/-- Without ties the winning probability is `L^m`. -/
theorem fbWinN_zero (m : ℕ) (L : ℝ) : fbWinN m L 0 = L ^ m := by
  unfold fbWinN
  rw [Finset.sum_range_succ']
  simp

/-- The winning probability is at least `L^m` (win when every rival bids below). -/
theorem fbWinN_ge {m : ℕ} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : L ^ m ≤ fbWinN m L T := by
  unfold fbWinN
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ Finset.range m,
      (m.choose (k + 1) : ℝ) * L ^ (m - (k + 1)) * T ^ (k + 1) / ((k + 1 : ℕ) + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul, mul_one,
    Nat.cast_zero, zero_add, div_one] at this ⊢
  push_cast at this ⊢
  linarith

/-- With a positive tie probability the winning probability is positive. -/
theorem fbWinN_pos {m : ℕ} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) : 0 < fbWinN m L T := by
  unfold fbWinN
  refine Finset.sum_pos' (fun k _ => by positivity) ⟨m, Finset.self_mem_range_succ m, ?_⟩
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  positivity

/-- With a positive tie probability and `m ≥ 1`, the winning probability is strictly below
`(L + T)^m`, the probability of winning when every tie is won. -/
theorem fbWinN_lt {m : ℕ} (hm : 1 ≤ m) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    fbWinN m L T < (L + T) ^ m := by
  rw [add_comm, add_pow]
  unfold fbWinN
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨m, Finset.self_mem_range_succ m, ?_⟩
  · have h0 : 0 ≤ (m.choose k : ℝ) * L ^ (m - k) * T ^ k := by positivity
    have h1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    calc (m.choose k : ℝ) * L ^ (m - k) * T ^ k / (k + 1)
        ≤ (m.choose k : ℝ) * L ^ (m - k) * T ^ k := div_le_self h0 h1
      _ = T ^ k * L ^ (m - k) * m.choose k := by ring
  · simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
    have hTm : 0 < T ^ m := pow_pos hT m
    have : (1 : ℝ) < m + 1 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                 linarith
    exact div_lt_self hTm this

/-- With two bidders the winning probability is `L + T/2` (ties broken by a fair coin). -/
theorem fbWinN_one (L T : ℝ) : fbWinN 1 L T = L + T / 2 := by
  unfold fbWinN
  simp [Finset.sum_range_succ]
  ring

/-! ### The bid distribution of a measurable strategy -/

/-- The density `αx^{α−1}` is nonnegative on `[0, ∞)`. -/
theorem powDens_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 ≤ powDens α x :=
  mul_nonneg hα.le (Real.rpow_nonneg hx _)

/-- For a measurable event `P`, `x ↦ f(x) 1{P x}` is integrable on `[0, 1]`. -/
theorem fb_indic_integrable {α : ℝ} (hα : 0 < α) {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    IntervalIntegrable (fun x => powDens α x * (if P x then 1 else 0)) volume 0 1 := by
  have h := powDens_intervalIntegrable hα 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine (h.indicator hP).congr_fun (fun x _ => ?_) measurableSet_Ioc
  by_cases hx : P x <;> simp [hx]

/-- The probability of a bid below `c` is nonnegative. -/
theorem fbBelow_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ → ℝ) (c : ℝ) : 0 ≤ fbBelow α s c :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (powDens_nonneg hα hx.1) (by split_ifs <;> norm_num)

/-- The probability of a bid exactly at `c` is nonnegative. -/
theorem fbTie_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ → ℝ) (c : ℝ) : 0 ≤ fbTie α s c :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (powDens_nonneg hα hx.1) (by split_ifs <;> norm_num)

/-- `Prob{bid < c} + Prob{bid = c} ≤ Prob{bid < c'}` for `c < c'`. -/
theorem fbBelow_add_tie_le {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c c' : ℝ}
    (hcc : c < c') : fbBelow α s c + fbTie α s c ≤ fbBelow α s c' := by
  have i1 := fb_indic_integrable hα (P := fun x => s x < c) (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable hα (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  have i3 := fb_indic_integrable hα (P := fun x => s x < c')
    (measurableSet_lt hs measurable_const)
  unfold fbBelow fbTie
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_mono_on zero_le_one (i1.add i2) i3 fun x hx => ?_
  have hf := powDens_nonneg hα hx.1
  by_cases h1 : s x < c
  · simp [h1, hcc.trans' h1, h1.ne]
  · by_cases h2 : s x = c
    · simp [h2, hcc]
    · simp only [h1, h2, ite_false, mul_zero, add_zero]
      split_ifs <;> linarith

/-- `c ↦ Prob{bid < c}` is monotone. -/
theorem fbBelow_mono {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c c' : ℝ}
    (hcc : c ≤ c') : fbBelow α s c ≤ fbBelow α s c' := by
  rcases eq_or_lt_of_le hcc with h | h
  · rw [h]
  · linarith [fbBelow_add_tie_le hα hs h, fbTie_nonneg hα s c]

/-- A tie at `c` has positive probability only if some type `x ∈ (0, 1]` other than `x = c`
bids `c`. -/
theorem fbTie_witness {α : ℝ} {s : ℝ → ℝ} {c : ℝ} (h : fbTie α s c ≠ 0) :
    ∃ x ∈ Ioc (0 : ℝ) 1, x ≠ c ∧ s x = c := by
  by_contra hne
  push Not at hne
  apply h
  unfold fbTie
  have hp : ∀ᵐ x ∂volume, x ∉ ({c} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  filter_upwards [hp] with x hx hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  simp [hne x hmem hx]

/-- `Prob{bid < c}` only depends on the strategy on `(0, 1]`. -/
theorem fbBelow_congr {α : ℝ} {s s' : ℝ → ℝ} (h : ∀ x ∈ Ioc (0 : ℝ) 1, s x = s' x) (c : ℝ) :
    fbBelow α s c = fbBelow α s' c := by
  unfold fbBelow
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [h x hx]

/-- `Prob{bid = c}` only depends on the strategy on `(0, 1]`. -/
theorem fbTie_congr {α : ℝ} {s s' : ℝ → ℝ} (h : ∀ x ∈ Ioc (0 : ℝ) 1, s x = s' x) (c : ℝ) :
    fbTie α s c = fbTie α s' c := by
  unfold fbTie
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [h x hx]

/-- If the types in `(0, 1]` bidding below `c` are exactly those below `t ∈ [0, 1]`, then
`Prob{bid < c} = F(t) = t^α`. -/
theorem fbBelow_eq_of_iff {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} {c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, (s x < c ↔ x < t)) : fbBelow α s c = t ^ α := by
  unfold fbBelow
  rw [intervalIntegral.integral_congr_ae (g := fun x => powDens α x * (if x < t then 1 else 0))]
  · rw [be_step_integral (powDens_intervalIntegrable hα 0 1) ht.1 ht.2, powDens_cdf hα]
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp only [h x hx]

/-- If every type in `[x, t]` bids `c`, then `Prob{bid = c} ≥ F(t) − F(x)`. -/
theorem fbTie_ge {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c x t : ℝ}
    (hx : 0 ≤ x) (ht : t ≤ 1) (hxt : x ≤ t) (h : ∀ z ∈ Icc x t, s z = c) :
    t ^ α - x ^ α ≤ fbTie α s c := by
  have it := fb_indic_integrable hα (P := fun z => z < t) (measurableSet_lt measurable_id
    measurable_const)
  have ix := fb_indic_integrable hα (P := fun z => z < x) (measurableSet_lt measurable_id
    measurable_const)
  have ic := fb_indic_integrable hα (P := fun z => s z = c)
    (measurableSet_eq_fun hs measurable_const)
  have e1 := be_step_integral (powDens_intervalIntegrable hα 0 1) (hx.trans hxt) ht
  have e2 := be_step_integral (powDens_intervalIntegrable hα 0 1) hx (hxt.trans ht)
  rw [powDens_cdf hα] at e1 e2
  rw [← e1, ← e2, ← intervalIntegral.integral_sub it ix]
  unfold fbTie
  refine intervalIntegral.integral_mono_on zero_le_one (it.sub ix) ic fun z hz => ?_
  have hf := powDens_nonneg hα hz.1
  by_cases h1 : z < x
  · simp only [h1, h1.trans_le hxt, ite_true, mul_one, sub_self]
    split_ifs <;> linarith
  · by_cases h2 : z < t
    · simp [h1, h2, h z ⟨not_lt.1 h1, h2.le⟩]
    · simp only [h1, h2, ite_false, mul_zero, sub_self]
      split_ifs <;> linarith

/-- Left continuity of the bid distribution: if `Prob{bid < c} = 0` for every `c < d`, then
`Prob{bid < d} = 0` (dominated convergence along `c_k = d − 1/(k + 1)`). -/
theorem fbBelow_eq_zero_of_lt {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {d : ℝ}
    (h : ∀ c < d, fbBelow α s c = 0) : fbBelow α s d = 0 := by
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop)
    (F := fun k : ℕ => fun x => powDens α x * (if s x < d - 1 / ((k : ℝ) + 1) then 1 else 0))
    (f := fun x => powDens α x * (if s x < d then 1 else 0)) (powDens α)
    (Eventually.of_forall fun k => (fb_indic_integrable hα
      (P := fun x => s x < d - 1 / ((k : ℝ) + 1))
      (measurableSet_lt hs measurable_const)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf (by split_ifs <;> norm_num))]
      split_ifs <;> linarith)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => by
      by_cases hx : s x < d
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
        have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          gcongr
        have : s x < d - 1 / ((k : ℝ) + 1) := by linarith
        simp only
        rw [ite_eq_left hx, ite_eq_left this]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        have : ¬ s x < d - 1 / ((k : ℝ) + 1) := by
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          intro h'; exact hx (by linarith)
        simp only
        rw [ite_eq_right hx, ite_eq_right this])
  have h0 : (fun k : ℕ => ∫ x in (0 : ℝ)..1,
      powDens α x * (if s x < d - 1 / ((k : ℝ) + 1) then 1 else 0)) = fun _ => 0 := by
    funext k
    exact h _ (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                  linarith)
  rw [h0] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- Some bid is beaten with positive probability: `Prob{bid < k} → 1` as `k → ∞` (dominated
convergence). -/
theorem fbBelow_exists_pos {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) :
    ∃ c, 0 < fbBelow α s c := by
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop)
    (F := fun k : ℕ => fun x => powDens α x * (if s x < (k : ℝ) then 1 else 0))
    (f := powDens α) (powDens α)
    (Eventually.of_forall fun k => (fb_indic_integrable hα (P := fun x => s x < (k : ℝ))
      (measurableSet_lt hs measurable_const)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf (by split_ifs <;> norm_num))]
      split_ifs <;> linarith)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => by
      obtain ⟨n, hn⟩ := exists_nat_gt (s x)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      have : s x < (k : ℝ) := hn.trans_le (by exact_mod_cast hk)
      simp [this])
  rw [powDens_cdf hα, Real.one_rpow] at hT
  obtain ⟨k, hk⟩ := (hT.eventually (eventually_gt_nhds one_pos)).exists
  exact ⟨k, hk⟩

/-! ### The envelope (integral) form of the equilibrium payoff -/

/-- **Envelope lemma** (no differentiability assumed). Let `U` be the equilibrium payoff on
`[0, 1]` and `p(y)` the winning probability of type `y`, with `p(y) = y^γ` for `y ∈ (0, 1]` and
`p(0) ≥ 0`. If no type `t` gains by mimicking any type `y`, `U(y) + (t − y)p(y) ≤ U(t)`, then
`p(0) = 0` and `U(t) = U(0) + ∫₀ᵗ s^γ ds = U(0) + t^{γ+1}/(γ + 1)`. The payoff `U` is
`1`-Lipschitz, and its right derivative at `x` is squeezed between `x^γ` and `y^γ → x^γ`. -/
theorem fb_envelope {γ : ℝ} (hγ : 0 < γ) {U p : ℝ → ℝ}
    (hp : ∀ y ∈ Ioc (0 : ℝ) 1, p y = y ^ γ) (hp0 : 0 ≤ p 0)
    (henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, U y + (t - y) * p y ≤ U t) :
    p 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, U t = U 0 + t ^ (γ + 1) / (γ + 1) := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- `p(0) = 0`
  have hle : ∀ y ∈ Ioo (0 : ℝ) 1, p 0 ≤ y ^ γ := by
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have h1 := henv y hyI 0 h0I
    have h2 := henv 0 h0I y hyI
    rw [hp y ⟨hy.1, hy.2.le⟩] at h2
    have : y * p 0 ≤ y * y ^ γ := by linarith
    exact le_of_mul_le_mul_left this hy.1
  have hlim : Tendsto (fun y : ℝ => y ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hγ.ne'] at this
  have hp00 : p 0 = 0 :=
    le_antisymm (ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) hle)) hp0
  have hpall : ∀ y ∈ Icc (0 : ℝ) 1, p y = y ^ γ := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, hp00, Real.zero_rpow hγ.ne']
    · exact hp y ⟨h, hy.2⟩
  refine ⟨hp00, ?_⟩
  -- `U` is `1`-Lipschitz on `[0, 1]`
  have hp01 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p y ∧ p y ≤ 1 := fun y hy => by
    rw [hpall y hy]
    exact ⟨Real.rpow_nonneg hy.1 γ, Real.rpow_le_one hy.1 hy.2 hγ.le⟩
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, dist (U y) (U x) ≤ dist y x := by
    intro x hx y hy
    have h1 := henv y hy x hx
    have h2 := henv x hx y hy
    obtain ⟨hx0, hx1⟩ := hp01 x hx
    obtain ⟨hy0, hy1⟩ := hp01 y hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hxy) hx0,
        mul_le_mul_of_nonneg_left hy1 (sub_nonneg.2 hxy)]
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), abs_le]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hxy) hy0,
        mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 hxy)]
  have hUc : ContinuousOn U (Icc 0 1) := Metric.continuousOn_iff.2 fun x hx ε hε =>
    ⟨ε, hε, fun y hy hd => (hlip x hx y hy).trans_lt hd⟩
  have hγ1 : 0 < γ + 1 := by linarith
  have hgc : ContinuousOn (fun t : ℝ => t ^ (γ + 1) / (γ + 1)) (Icc 0 1) :=
    ((Real.continuous_rpow_const hγ1.le).div_const _).continuousOn
  -- right derivatives
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun t => U t - t ^ (γ + 1) / (γ + 1)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hU : HasDerivWithinAt U (x ^ γ) (Ici x) x := by
      refine hasDerivWithinAt_Ioi_iff_Ici.1 ?_
      rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (fun h => lt_irrefl x h)]
      have hup : Tendsto (fun y : ℝ => y ^ γ) (𝓝[>] x) (𝓝 (x ^ γ)) :=
        ((Real.continuousAt_rpow_const x γ (Or.inr hγ.le)).tendsto).mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x 1 := Ioo_mem_nhdsGT hx.2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (hev.mono fun y hy => ?_) (hev.mono fun y hy => ?_)
      · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
        have h1 := henv y hyI x hxI
        rw [hpall x hxI] at h1
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1)]
        linarith
      · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
        have h2 := henv x hxI y hyI
        rw [hpall y hyI] at h2
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 hy.1)]
        linarith
    have hg : HasDerivWithinAt (fun t : ℝ => t ^ (γ + 1) / (γ + 1)) (x ^ γ) (Ici x) x := by
      have := (Real.hasDerivAt_rpow_const (x := x) (p := γ + 1)
        (Or.inr (by linarith))).div_const (γ + 1)
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hγ1.ne'] at this
      exact this.hasDerivWithinAt
    have h := hU.sub hg
    rw [sub_self] at h
    exact h
  intro t ht
  have := constant_of_has_deriv_right_zero (hUc.sub hgc) hderiv t ht
  simp only [Pi.sub_apply, Real.zero_rpow hγ1.ne', zero_div, sub_zero] at this
  linarith

/-- If every type in `(0, t)` bids at most `c`, then `Prob{bid ≤ c} ≥ F(t) = t^α`. -/
theorem fbBelow_add_tie_ge {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ z ∈ Ioo (0 : ℝ) t, s z ≤ c) :
    t ^ α ≤ fbBelow α s c + fbTie α s c := by
  have it := fb_indic_integrable hα (P := fun z => z < t) (measurableSet_lt measurable_id
    measurable_const)
  have i1 := fb_indic_integrable hα (P := fun x => s x < c) (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable hα (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  have e := be_step_integral (powDens_intervalIntegrable hα 0 1) ht0 ht1
  rw [powDens_cdf hα] at e
  rw [← e]
  unfold fbBelow fbTie
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one it (i1.add i2) fun z hz => ?_
  have hf := powDens_nonneg hα hz.1.le
  by_cases hzt : z < t
  · rcases lt_or_eq_of_le (h z ⟨hz.1, hzt⟩) with h1 | h1
    · simp [hzt, h1, h1.ne]
    · simp [hzt, h1]
  · simp only [hzt, ite_false, mul_zero]
    have : 0 ≤ powDens α z * (if s z < c then 1 else 0) := mul_nonneg hf (by split_ifs <;> norm_num)
    have : 0 ≤ powDens α z * (if s z = c then 1 else 0) := mul_nonneg hf (by split_ifs <;> norm_num)
    linarith

/-! ### Every symmetric equilibrium is the linear one -/

/-- **Uniqueness core** (Maskin-Riley for `F(t) = t^α`, no regularity assumed). Let `m ≥ 1`
rivals with types drawn from `F(t) = t^α` use the measurable strategy `b`, ties being broken at
random (`fbWinN`), and suppose every type `t ∈ [0, 1]` maximises
`(t − c) · Prob{win | bid c}` over all real `c` at `c = b(t)`. Then
`b(t) = γ t/(γ + 1)` (`γ = mα`) for every `t ∈ (0, 1]`, and `b(0) ≤ 0`.

Steps: (1) the bid distribution has no atoms (a type above an atom gains by overbidding it, a
type below it loses money, and the atom contains a type `x ≠` its bid); (2) the probability
`q(t)` of outbidding a rival at `b(t)` is nondecreasing (revealed preference); (3) `q` has no
flat at a positive level (on a flat every type bids the same, an atom); (4) `q > 0` on `(0, 1]`
(otherwise the types in `(0, t)` all bid the essential infimum of the bids, an atom); hence
`b` is strictly increasing on `(0, 1]` and `q(t) = F(t)`; (5) the envelope lemma
`fb_envelope` gives `U(t) = ∫₀ᵗ s^γ ds` and pins `b`; type `0`'s optimality forces `U(0) = 0`. -/
theorem fb_unique_core {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {b : ℝ → ℝ} (hb : Measurable b)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (t - c) * fbWinN m (fbBelow α b c) (fbTie α b c) ≤
        (t - b t) * fbWinN m (fbBelow α b (b t)) (fbTie α b (b t))) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = (m * α) / (m * α + 1) * t) ∧ b 0 ≤ 0 := by
  have hG0 : ∀ c, 0 ≤ fbBelow α b c := fbBelow_nonneg hα b
  have hT0 : ∀ c, 0 ≤ fbTie α b c := fbTie_nonneg hα b
  have hm0 : m ≠ 0 := by omega
  -- (1) no atoms
  have hnoatom : ∀ c, fbTie α b c = 0 := by
    intro c
    by_contra hne
    obtain ⟨x, hx, hxc, hbx⟩ := fbTie_witness hne
    have hTpos : 0 < fbTie α b c := lt_of_le_of_ne (hT0 c) (Ne.symm hne)
    have hW : 0 < fbWinN m (fbBelow α b c) (fbTie α b c) := fbWinN_pos (hG0 c) hTpos
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hown := heq x hxI
    rw [hbx] at hown
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have h1 := hown x
      have hW' : 0 ≤ fbWinN m (fbBelow α b x) (fbTie α b x) :=
        (pow_nonneg (hG0 x) m).trans (fbWinN_ge (hG0 x) (hT0 x))
      have : (x - c) * fbWinN m (fbBelow α b c) (fbTie α b c) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hW
      rw [sub_self, zero_mul] at h1
      linarith
    · set B := fbWinN m (fbBelow α b c) (fbTie α b c) with hB
      set A := (fbBelow α b c + fbTie α b c) ^ m with hA
      have hAB : B < A := fbWinN_lt hm (hG0 c) hTpos
      have hA0 : 0 < A := hW.trans hAB
      set d := x - c with hd
      have hd0 : 0 < d := by rw [hd]; linarith
      set ε := d * (A - B) / (2 * A) with hε
      have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hAB; positivity
      have hεd : ε < d := by
        rw [hε, div_lt_iff₀ (by positivity)]
        nlinarith [hW]
      have hdev := hown (c + ε)
      have hWA : A ≤ fbWinN m (fbBelow α b (c + ε)) (fbTie α b (c + ε)) :=
        (pow_le_pow_left₀ (add_nonneg (hG0 c) (hT0 c))
          (fbBelow_add_tie_le hα hb (by linarith : c < c + ε)) m).trans
          (fbWinN_ge (hG0 _) (hT0 _))
      have h1 : (d - ε) * A ≤
          (x - (c + ε)) * fbWinN m (fbBelow α b (c + ε)) (fbTie α b (c + ε)) := by
        rw [show x - (c + ε) = d - ε by rw [hd]; ring]
        exact mul_le_mul_of_nonneg_left hWA (by linarith)
      have h2 : (d - ε) * A = d * (A + B) / 2 := by
        rw [hε]; field_simp; ring
      have h3 : d * (A - B) / 2 ≤ 0 := by
        have : (x - c) * B = d * B := by rw [hd]
        nlinarith
      have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hAB; positivity
      linarith
  have hW : ∀ c, fbWinN m (fbBelow α b c) (fbTie α b c) = fbBelow α b c ^ m := fun c => by
    rw [hnoatom c, fbWinN_zero]
  have heq' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (t - c) * fbBelow α b c ^ m ≤ (t - b t) * fbBelow α b (b t) ^ m := by
    intro t ht c
    have := heq t ht c
    rwa [hW, hW] at this
  -- (2) monotonicity of `q(t) = Prob{rival bid < b(t)}`
  have hmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t →
      fbBelow α b (b x) ≤ fbBelow α b (b t) := by
    intro x hx t ht hxt
    have h1 := heq' t ht (b x)
    have h2 := heq' x hx (b t)
    have : (t - x) * fbBelow α b (b x) ^ m ≤ (t - x) * fbBelow α b (b t) ^ m := by nlinarith
    exact (pow_le_pow_iff_left₀ (hG0 _) (hG0 _) hm0).1 (le_of_mul_le_mul_left this (by linarith))
  have hlt_b : ∀ x t, fbBelow α b (b x) < fbBelow α b (b t) → b x < b t := by
    intro x t h
    by_contra h'
    exact absurd (fbBelow_mono hα hb (not_lt.1 h')) (not_le.2 h)
  -- (3) no flat at a positive level
  have hflat : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t →
      fbBelow α b (b x) = fbBelow α b (b t) → 0 < fbBelow α b (b t) → False := by
    intro x hx t ht hxt hq hpos
    have hR : 0 < fbBelow α b (b t) ^ m := pow_pos hpos m
    have hbz : ∀ z ∈ Icc x t, b z = b x := by
      intro z hz
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans ht.2⟩
      have hqz : fbBelow α b (b z) = fbBelow α b (b t) := by
        rcases eq_or_lt_of_le hz.1 with h | h
        · rw [← h, hq]
        rcases eq_or_lt_of_le hz.2 with h' | h'
        · rw [h']
        exact le_antisymm (hmono z hzI t ht h') (hq ▸ hmono x hx z hzI h)
      have h1 := heq' z hzI (b x)
      have h2 := heq' x hx (b z)
      rw [hqz] at h1 h2
      rw [hq] at h1 h2
      have e1 : b z * fbBelow α b (b t) ^ m ≤ b x * fbBelow α b (b t) ^ m := by nlinarith
      have e2 : b x * fbBelow α b (b t) ^ m ≤ b z * fbBelow α b (b t) ^ m := by nlinarith
      exact le_antisymm (le_of_mul_le_mul_right e1 hR) (le_of_mul_le_mul_right e2 hR)
    have hge := fbTie_ge hα hb hx.1 ht.2 hxt.le hbz
    rw [hnoatom] at hge
    have := Real.rpow_lt_rpow hx.1 hxt hα
    linarith
  have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → 0 < fbBelow α b (b t) →
      fbBelow α b (b x) < fbBelow α b (b t) := fun x hx t ht hxt hpos =>
    lt_of_le_of_ne (hmono x hx t ht hxt) fun h => hflat x hx t ht hxt h hpos
  -- (4) every positive type outbids a rival with positive probability
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < fbBelow α b (b t) := by
    intro t ht
    by_contra hnot
    have hqt : fbBelow α b (b t) = 0 := le_antisymm (not_lt.1 hnot) (hG0 _)
    set Z := {c | fbBelow α b c = 0} with hZ
    have hZne : Z.Nonempty := ⟨b t, hqt⟩
    obtain ⟨k, hk⟩ := fbBelow_exists_pos hα hb
    have hZbdd : BddAbove Z := ⟨k, fun c hc => by
      by_contra h
      have := fbBelow_mono hα hb (not_le.1 h).le
      rw [show fbBelow α b c = 0 from hc] at this
      linarith⟩
    have hbelow : ∀ c < sSup Z, fbBelow α b c = 0 := by
      intro c hc
      obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
      exact le_antisymm ((fbBelow_mono hα hb hcc'.le).trans_eq hc') (hG0 c)
    have hGs := fbBelow_eq_zero_of_lt hα hb hbelow
    have hTs := hnoatom (sSup Z)
    have hall : ∀ z ∈ Ioo (0 : ℝ) t, b z ≤ sSup Z := by
      intro z hz
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
      have := hmono z hzI t ⟨ht.1.le, ht.2⟩ hz.2
      rw [hqt] at this
      exact le_csSup hZbdd (le_antisymm this (hG0 _))
    have hge := fbBelow_add_tie_ge hα hb ht.1.le ht.2 hall
    rw [hGs, hTs] at hge
    have := Real.rpow_pos_of_pos ht.1 α
    linarith
  -- hence `b` is strictly increasing on `(0, 1]` and `q(t) = F(t)`
  have hiff : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioc (0 : ℝ) 1, (b x < b t ↔ x < t) := by
    intro t ht x hx
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    constructor
    · intro hbxt
      by_contra hxt
      rcases eq_or_lt_of_le (not_lt.1 hxt) with h | h
      · rw [h] at hbxt; exact lt_irrefl _ hbxt
      · exact lt_asymm hbxt (hlt_b t x (hstrict t htI x hxI h (hpos x hx)))
    · intro hxt
      exact hlt_b x t (hstrict x hxI t htI hxt (hpos t ht))
  have hq : ∀ t ∈ Ioc (0 : ℝ) 1, fbBelow α b (b t) = t ^ α := fun t ht =>
    fbBelow_eq_of_iff hα ⟨ht.1.le, ht.2⟩ fun x hx => hiff t ht x hx
  -- (5) the envelope formula
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hp : ∀ y ∈ Ioc (0 : ℝ) 1, fbBelow α b (b y) ^ m = y ^ γ := by
    intro y hy
    rw [hq y hy, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le, hγdef, mul_comm]
  have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (y - b y) * fbBelow α b (b y) ^ m + (t - y) * fbBelow α b (b y) ^ m ≤
        (t - b t) * fbBelow α b (b t) ^ m := by
    intro t ht y _
    have := heq' t ht (b y)
    linarith
  obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * fbBelow α b (b t) ^ m)
    (p := fun t => fbBelow α b (b t) ^ m) hγ hp (pow_nonneg (hG0 _) m) henv
  have hγ1 : 0 < γ + 1 := by linarith
  have hlin : ∀ t ∈ Ioc (0 : ℝ) 1, b t = γ / (γ + 1) * t := by
    intro t ht
    have h := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    have : t - b t = t / (γ + 1) := by
      have h' : (t - b t) * t ^ γ = t / (γ + 1) * t ^ γ := by rw [h]; ring
      exact mul_right_cancel₀ htγ.ne' h'
    have e : b t = t - t / (γ + 1) := by linarith
    rw [e]
    field_simp
    ring
  refine ⟨hlin, ?_⟩
  -- `b(0) ≤ 0`: type `0` wins with probability `0`
  by_contra hb0
  push Not at hb0
  have hG : fbBelow α b (b 0) = 0 := (pow_eq_zero_iff hm0).1 hp00
  set β := γ / (γ + 1) with hβ
  have hβ0 : 0 < β := by positivity
  set y := min 1 (b 0 / β) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hby : b y ≤ b 0 := by
    rw [hlin y ⟨hy0, hy1⟩]
    calc β * y ≤ β * (b 0 / β) := by gcongr; exact min_le_right _ _
      _ = b 0 := by field_simp
  have := fbBelow_mono hα hb hby
  rw [hG, hq y ⟨hy0, hy1⟩] at this
  have := Real.rpow_pos_of_pos hy0 α
  linarith

/-! ### Exercise 11.10 with random tie-breaking -/

/-- **Exercise 11.10** (Tirole, p. 435) with Tirole's tie rule. The expected payoff of a bidder
of valuation `t` bidding `b` against `n − 1` rivals with independent valuations distributed as
`F(t) = t^α` who bid `s(x)`, the object going to a highest bidder and ties among highest
bidders being broken uniformly at random (`fbWinN`). `fbPayN` instead drops ties from the
winning probability (ties lose). -/
noncomputable def fbPayNR (α : ℝ) (n : ℕ) (s : ℝ → ℝ) (t b : ℝ) : ℝ :=
  (t - b) * fbWinN (n - 1) (fbBelow α s b) (fbTie α s b)

/-- Against strictly increasing rivals ties have probability zero, so the two tie rules agree. -/
theorem fbPayNR_of_strictMono (α : ℝ) (n : ℕ) {s : ℝ → ℝ} (hs : StrictMono s) (t b : ℝ) :
    fbPayNR α n s t b = fbPayN α n s t b := by
  unfold fbPayNR fbPayN
  rw [fbTie_eq_zero α hs, fbWinN_zero]

/-- **Exercise 11.10** (Tirole, p. 435), random tie-breaking: the linear bid
`b(t) = (n − 1)αt/((n − 1)α + 1)` is a symmetric Bayesian equilibrium. -/
theorem exercise_11_10_random_ties {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) (fun t => fbBidN α n * t) := by
  have hpos : 0 < fbBidN α n := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    unfold fbBidN
    positivity
  have hs : StrictMono (fun t : ℝ => fbBidN α n * t) := fun a b hab =>
    mul_lt_mul_of_pos_left hab hpos
  intro t ht d
  rw [fbPayNR_of_strictMono α n hs, fbPayNR_of_strictMono α n hs]
  exact exercise_11_10 hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), "the equilibrium bid function is linear", in full
generality (Maskin-Riley). With `n ≥ 2` bidders, `F(t) = t^α` (`α > 0`) and random
tie-breaking, every symmetric pure-strategy Bayesian equilibrium `b` (any measurable bid
function, no monotonicity, continuity, differentiability or boundary condition assumed) is the
linear bid `b(t) = (n − 1)αt/((n − 1)α + 1)` at every type `t ∈ (0, 1]`; type `0` may bid any
`b(0) ≤ 0` (`exercise_11_10_bottom_type`). -/
theorem exercise_11_10_unique_general {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ → ℝ}
    (hb : Measurable b) (heq : IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) ∧ b 0 ≤ 0 :=
  fb_unique_core hα (m := n - 1) (by omega) hb heq

/-- **Exercise 11.10** (Tirole, p. 435): the converse of `exercise_11_10_unique_general`. Any
bid function equal to the linear bid on `(0, 1]` with `b(0) ≤ 0` is a symmetric Bayesian
equilibrium (no measurability needed: it agrees with the linear bid off a null set). -/
theorem exercise_11_10_general_suff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ → ℝ}
    (hlin : ∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) (hb0 : b 0 ≤ 0) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b := by
  have hpos : 0 < fbBidN α n := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    unfold fbBidN
    positivity
  have hs : StrictMono (fun t : ℝ => fbBidN α n * t) := fun a b hab =>
    mul_lt_mul_of_pos_left hab hpos
  have hpay : ∀ t c, fbPayNR α n b t c = fbPayN α n (fun t => fbBidN α n * t) t c := by
    intro t c
    unfold fbPayNR
    rw [fbBelow_congr hlin, fbTie_congr hlin]
    exact fbPayNR_of_strictMono α n hs t c
  intro t ht d
  rw [hpay, hpay]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have hown : fbPayN α n (fun t => fbBidN α n * t) 0 (b 0) = 0 := by
      unfold fbPayN
      rw [fbBelow_linear hα hpos, max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
        hb0 hpos.le)), Real.zero_rpow hα.ne', zero_pow (by omega), mul_zero]
    have hstar := exercise_11_10 hα hn 0 ⟨le_rfl, zero_le_one⟩ d
    rw [hown]
    simpa [fbPayN] using hstar
  · rw [hlin t ⟨h, ht.2⟩]
    exact exercise_11_10 hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), the complete characterisation: a measurable bid
function is a symmetric Bayesian equilibrium (random tie-breaking) iff it is the linear bid on
`(0, 1]` and `b(0) ≤ 0`. -/
theorem exercise_11_10_unique_general_iff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    {b : ℝ → ℝ} (hb : Measurable b) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b ↔
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) ∧ b 0 ≤ 0 :=
  ⟨exercise_11_10_unique_general hα hn hb, fun h => exercise_11_10_general_suff hα hn h.1 h.2⟩

/-- **Exercise 11.10** (correction: `b(0) = 0` is not forced). Type `0` is indifferent among all
bids `b(0) ≤ 0`: the linear bid modified to `b(0) = −1` is still a symmetric Bayesian
equilibrium. -/
theorem exercise_11_10_bottom_type {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) (fun t => if t = 0 then -1 else fbBidN α n * t) :=
  exercise_11_10_general_suff hα hn (fun t ht => by simp [ht.1.ne']) (by norm_num)

/-- **Exercise 11.10** (correction: the tie rule matters). Under the rule of `fbPayN`, where
ties lose, uniqueness fails: every bidder bidding `1` whatever his valuation is a symmetric
Bayesian equilibrium (each type wins with probability `0` and any winning bid exceeds his
valuation), and it is not the linear bid. -/
theorem exercise_11_10_ties_lose_pooling {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayN α n) (Icc 0 1) (fun _ => 1) ∧ fbBidN α n * 1 ≠ 1 := by
  have hbelow : ∀ c, fbBelow α (fun _ => (1 : ℝ)) c = if 1 < c then 1 else 0 := by
    intro c
    unfold fbBelow
    by_cases h : (1 : ℝ) < c
    · simp only [h, ite_true, mul_one]
      rw [powDens_cdf hα, Real.one_rpow]
    · simp [h]
  refine ⟨fun t ht d => ?_, ?_⟩
  · unfold fbPayN
    rw [hbelow, hbelow, ite_eq_right (lt_irrefl 1), zero_pow (by omega), mul_zero]
    by_cases h : (1 : ℝ) < d
    · rw [ite_eq_left h, one_pow, mul_one]
      linarith [ht.2]
    · rw [ite_eq_right h, zero_pow (by omega), mul_zero]
  · have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have hγ : 0 < ((n - 1 : ℕ) : ℝ) * α := by positivity
    unfold fbBidN
    rw [mul_one]
    intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    linarith

/-! ### Footnote 18: the two-bidder uniform auction -/

/-- Tirole's two-bidder payoff (ties broken by a fair coin) is the random-tie payoff with
`n = 2` and `F(t) = t` (`α = 1`), for a measurable rival strategy. -/
theorem fbPay_eq_fbPayNR {s : ℝ → ℝ} (hs : Measurable s) (t c : ℝ) :
    fbPay s t c = fbPayNR 1 2 s t c := by
  have hpd : ∀ x, powDens 1 x = 1 := fun x => by simp [powDens]
  have i1 := fb_indic_integrable one_pos (P := fun x => s x < c)
    (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable one_pos (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  simp only [hpd, one_mul] at i1 i2
  unfold fbPay fbPayNR fbBelow fbTie
  rw [intervalIntegral.integral_const_mul, show 2 - 1 = 1 from rfl, fbWinN_one]
  congr 1
  simp only [hpd, one_mul]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add i1 (i2.div_const 2)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [fbWin]
  by_cases h1 : s x < c
  · simp [h1, h1.ne]
  · by_cases h2 : s x = c
    · simp [h2]
    · simp [h1, h2]

/-- **Footnote 18** (Tirole, p. 435; Maskin-Riley 1983) in full generality. In the two-bidder
first-price auction with uniform valuations and ties broken by a fair coin, every symmetric
pure-strategy Bayesian equilibrium `b` (any measurable bid function; no monotonicity,
continuity, differentiability or `b(0) = 0` assumed) bids `b(t) = t/2` at every type
`t ∈ (0, 1]`, and `b(0) ≤ 0`. -/
theorem footnote_11_18_unique_general {b : ℝ → ℝ} (hb : Measurable b)
    (heq : IsTSymBayesEq fbPay (Icc 0 1) b) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = t / 2) ∧ b 0 ≤ 0 := by
  have heq' : IsTSymBayesEq (fbPayNR 1 2) (Icc 0 1) b := fun t ht d => by
    rw [← fbPay_eq_fbPayNR hb, ← fbPay_eq_fbPayNR hb]
    exact heq t ht d
  obtain ⟨h1, h2⟩ := exercise_11_10_unique_general one_pos le_rfl hb heq'
  refine ⟨fun t ht => ?_, h2⟩
  rw [h1 t ht]
  norm_num [fbBidN]
  ring

/-- **Footnote 18** (Tirole, p. 435), the complete characterisation: a measurable bid function
is a symmetric Bayesian equilibrium of the uniform two-bidder auction iff `b(t) = t/2` on
`(0, 1]` and `b(0) ≤ 0`. -/
theorem footnote_11_18_unique_general_iff {b : ℝ → ℝ} (hb : Measurable b) :
    IsTSymBayesEq fbPay (Icc 0 1) b ↔ (∀ t ∈ Ioc (0 : ℝ) 1, b t = t / 2) ∧ b 0 ≤ 0 := by
  have hc : fbBidN 1 2 = 1 / 2 := by norm_num [fbBidN]
  have e : IsTSymBayesEq fbPay (Icc 0 1) b ↔ IsTSymBayesEq (fbPayNR 1 2) (Icc 0 1) b := by
    unfold IsTSymBayesEq
    simp only [fbPay_eq_fbPayNR hb]
  rw [e, exercise_11_10_unique_general_iff one_pos le_rfl hb, hc]
  refine and_congr_left' (forall₂_congr fun t _ => ?_)
  rw [div_mul_eq_mul_div, one_mul]

/-- **Footnote 18** (correction: `b(0) = 0` is not forced). Bidding `t/2` for `t > 0` and `−1` at
`t = 0` is a symmetric Bayesian equilibrium of the uniform two-bidder auction. -/
theorem footnote_11_18_bottom_type :
    IsTSymBayesEq fbPay (Icc 0 1) (fun t => if t = 0 then -1 else t / 2) := by
  have hb : Measurable (fun t : ℝ => if t = 0 then (-1 : ℝ) else t / 2) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.div_const 2)
  refine (footnote_11_18_unique_general_iff hb).2 ⟨fun t ht => by simp [ht.1.ne'], by norm_num⟩

end TIO.GameTheoryManual
