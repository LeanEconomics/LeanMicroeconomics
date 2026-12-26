/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.SalePeriods

/-!
# The equilibrium strategies of sequential auctions

Krishna, *Auction Theory*, pp. 213-224: equations (15.1)-(15.6), (15.9)-(15.11) and Propositions
15.1-15.3.

`Y_k` is the `k`-th highest value of the `N - 1` rivals of a bidder, `kth (univ.erase i) k`. Periods
are counted from `0`, so `firstBid D N K k` is the book's `β^I_{k+1}`; the conditional expectation
`condWin D A k x g` is `E[g given Y_{k+1} < x < Y_k]`. It is an elementary conditional expectation,
which needs an event of positive probability; the formulas therefore hold for `0 < x < ω`. The bid
functions are defined and continuous on all of `[0, ω]` and the equilibrium statements hold there.

The propositions say that no plan whatsoever, contingent on the announced prices in any way, does
better than the equilibrium strategy, for every value in `[0, ω]`. Optimality after every history of
prices is in `firstStrategy_sequentially_optimal` and `secondStrategy_sequentially_optimal`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

theorem card_rivals (i : ι) : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-! ### The bids as conditional expectations -/

/-- **Equation (15.10)** (Krishna, p. 219): `β_{k+1}(x) = E[Y_K given Y_{k+1} < x < Y_k]`, for every
auction `k + 1 ≤ K` and every `x` in `(0, ω)`. -/
theorem equation_15_10 (hD : Integrable (fun x => x) D.law) {K k : ℕ} (hK : K < Fintype.card ι)
    (hk : k < K) (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) K k x =
      condWin D (Finset.univ.erase i) k x (kth (Finset.univ.erase i) K) := by
  have hc := card_rivals i
  have h := condWin_kth (A := Finset.univ.erase i) (k := k) (q := K - k - 1) hD (by omega) hx
  rw [show k + 1 + (K - k - 1) = K by omega, hc, show K - k - 1 + 1 = K - k by omega] at h
  exact h.symm

/-- **Equation (15.9)** (Krishna, p. 218), last line:
`β_{k+1}(x) = E[β_{k+2}(Y_{k+1}) given Y_{k+1} < x < Y_k]`. -/
theorem equation_15_9 (hD : Integrable (fun x => x) D.law) {K k : ℕ} (hK : K < Fintype.card ι)
    (hk : k < K) (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) K k x = condWin D (Finset.univ.erase i) k x
      (fun v => firstBid D (Fintype.card ι) K (k + 1) (kth (Finset.univ.erase i) (k + 1) v)) := by
  have hc := card_rivals i
  have h := condWin_restMean (A := Finset.univ.erase i) (k := k) (q := K - (k + 1)) hD
    (by omega) hx
  rw [hc, show K - (k + 1) + 1 = K - k by omega,
    show Fintype.card ι - 1 - k - 1 = Fintype.card ι - 1 - (k + 1) by omega] at h
  exact h.symm

/-- **Equation (15.9)** (Krishna, p. 218), first two lines: `β_{k+1}(x)` is
`F(x)^{-(N-k-1)} ∫₀ˣ β_{k+2}(y) dF(y)^{N-k-1}`, the expectation of `β_{k+2}` at the highest of
`N - k - 1` draws given that it is below `x`. -/
theorem equation_15_9_integral (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) (x : ℝ) :
    firstBid D N K k x = 1 / D.F x ^ (N - 1 - k) * ∫ y in (0 : ℝ)..x,
      firstBid D N K (k + 1) y * ((N - 1 - k : ℕ) * D.F y ^ (N - 1 - k - 1) * D.f y) := by
  have h := restMean_succ_eq D (show 1 ≤ N - 1 - k by omega) (K - (k + 1))
  rw [show K - (k + 1) + 1 = K - k by omega] at h
  rw [firstBid, h, ValueDist.condBelow, highestDist_F,
    show N - 1 - k - 1 = N - 1 - (k + 1) by omega]
  rfl

/-- **Equation (15.6)** (Krishna, p. 217): in the last auction
`β_K(x) = E[Y_K given Y_K < x < Y_{K-1}]`. -/
theorem equation_15_6 (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K + 1 < Fintype.card ι)
    (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) (K + 1) K x =
      condWin D (Finset.univ.erase i) K x (kth (Finset.univ.erase i) (K + 1)) :=
  equation_15_10 hD hK (Nat.lt_succ_self K) i hx

/-- **Equation (15.3)** (Krishna, p. 215): with two objects, the bid `β₂(x)` in the second auction
is `F(x)^{-(N-2)} ∫₀ˣ y dF(y)^{N-2}`, the expectation of the highest of `N - 2` draws given that it
is below `x`, and it is `E[Y₂ given Y₂ < x < Y₁]`. -/
theorem equation_15_3 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) 2 1 x = 1 / D.F x ^ (Fintype.card ι - 2) * ∫ y in (0 : ℝ)..x,
        y * ((Fintype.card ι - 2 : ℕ) * D.F y ^ (Fintype.card ι - 3) * D.f y) ∧
    firstBid D (Fintype.card ι) 2 1 x =
      (highestDist D (Fintype.card ι - 2) (by omega)).condMeanBelow x ∧
    firstBid D (Fintype.card ι) 2 1 x =
      condWin D (Finset.univ.erase i) 1 x (kth (Finset.univ.erase i) 2) := by
  have h := equation_15_9_integral D hN (show 1 < 2 by omega) x
  simp only [show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega,
    show Fintype.card ι - 2 - 1 = Fintype.card ι - 3 by omega] at h
  have h2 : ∀ y, firstBid D (Fintype.card ι) 2 (1 + 1) y = y := fun y => by simp [firstBid]
  simp only [h2] at h
  refine ⟨h, ?_, equation_15_10 hD hN (by omega) i hx⟩
  rw [h, ValueDist.condMeanBelow, highestDist_F]
  rfl

/-- **Equation (15.5)** (Krishna, p. 217): with two objects, the bid `β₁(x)` in the first auction is
`F₁(x)^{-1} ∫₀ˣ β₂(y) f₁(y) dy`, where `F₁ = F^{N-1}` is the distribution of `Y₁`; it is
`E[β₂(Y₁) given Y₁ < x]` and `E[Y₂ given Y₁ < x]`. -/
theorem equation_15_5 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) 2 0 x = 1 / D.F x ^ (Fintype.card ι - 1) * ∫ y in (0 : ℝ)..x,
        firstBid D (Fintype.card ι) 2 1 y * highestPDF D (Fintype.card ι - 1) y ∧
    firstBid D (Fintype.card ι) 2 0 x = condWin D (Finset.univ.erase i) 0 x
      (fun v => firstBid D (Fintype.card ι) 2 1 (kth (Finset.univ.erase i) 1 v)) ∧
    firstBid D (Fintype.card ι) 2 0 x =
      condWin D (Finset.univ.erase i) 0 x (kth (Finset.univ.erase i) 2) :=
  ⟨equation_15_9_integral D hN (by omega) x, equation_15_9 hD hN (by omega) i hx,
    equation_15_10 hD hN (by omega) i hx⟩

omit [Fintype ι] [DecidableEq ι] in
/-- `E[g given Y₁ < x]`: for `k = 0` the conditioning event of `condWin` is `Y₁ < x`. -/
theorem winsAt_first {A : Finset ι} (x : ℝ) :
    (WinsAt A 0 x : Set (ι → ℝ)) = {v | kth A 1 v < x} := by
  ext v; simp [WinsAt]

/-- **Equation (15.2)** (Krishna, p. 215), and the corresponding formula on p. 218. For `k + 1`
earlier winners among the rivals, the conditional distribution function of `Y_{k+2}` given
`(Y₁, …, Y_{k+1})` is `z ↦ F(z)^{N-k-2} / F(Y_{k+1})^{N-k-2}` for `z ≤ Y_{k+1}`, in the sense that
both have the same integral against every bounded measurable function of `(Y₁, …, Y_{k+1})`. It is
the probability that the highest of `N - k - 2` draws is below `z`, given that it is below
`Y_{k+1}`. -/
theorem equation_15_2 (i : ι) {k : ℕ} (hk : k + 2 < Fintype.card ι) (z : ℝ)
    {G : (Fin (k + 1) → ℝ) → ℝ} (hG : Measurable G) (hGb : ∃ C, ∀ u, |G u| ≤ C) :
    ∫ v, G (fun l => kth (Finset.univ.erase i) (l + 1) v) *
        {v | kth (Finset.univ.erase i) (k + 2) v < z}.indicator (fun _ => 1) v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v, G (fun l => kth (Finset.univ.erase i) (l + 1) v) *
        (D.F (min z (kth (Finset.univ.erase i) (k + 1) v)) ^ (Fintype.card ι - k - 2) /
          D.F (kth (Finset.univ.erase i) (k + 1) v) ^ (Fintype.card ι - k - 2))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have hc := card_rivals i
  have h := setIntegral_next_lt (D := D) z k (Finset.univ.erase i) Set.univ G isLowerSet_univ hG hGb
    (by omega)
  simp only [below_univ, Measure.restrict_univ, hc] at h
  rwa [show Fintype.card ι - 1 - (k + 1) = Fintype.card ι - k - 2 by omega] at h

omit [DecidableEq ι] in
/-- **Equation (15.2)** (Krishna, p. 215), right-hand side: the probability that all draws in `B`
are below `z`, given that all are below `y`, is `F(z)^n / F(y)^n` for `z ≤ y`. -/
theorem equation_15_2_highest (B : Finset ι) {z y : ℝ} (hzy : z ≤ y) :
    (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (Below B (Set.Iio y))).real
      (Below B (Set.Iio z)) = D.F z ^ B.card / D.F y ^ B.card := by
  have := D.isProbabilityMeasure_law
  have hsub : Below B (Set.Iio z) ⊆ Below B (Set.Iio y) := fun v hv j hj =>
    lt_of_lt_of_le (hv j hj) hzy
  rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_below B measurableSet_Iio),
    Set.inter_eq_right.2 hsub, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, prob_below_Iio, prob_below_Iio, div_eq_inv_mul]

/-! ### The differential equations -/

theorem hasDerivAt_primitive (D : ValueDist) {g : ℝ → ℝ} (hg : Continuous g) {r : ℕ} {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, g y * (r * D.F y ^ (r - 1) * D.f y))
      (g x * (r * D.F x ^ (r - 1) * D.f x)) x := by
  have hg' : Continuous fun y => g y * (r * D.F y ^ (r - 1)) :=
    hg.mul (continuous_const.mul (D.F_continuous.pow _))
  have hi : IntervalIntegrable (fun y => g y * (r * D.F y ^ (r - 1) * D.f y)) volume 0 x := by
    refine ((D.f_int.intervalIntegrable (a := 0) (b := x)).continuousOn_mul
      hg'.continuousOn).congr fun y _ => ?_
    ring
  have hc : ContinuousOn (fun y => g y * (r * D.F y ^ (r - 1) * D.f y)) (openSupport D.ω) :=
    hg.continuousOn.mul ((continuous_const.mul (D.F_continuous.pow _)).continuousOn.mul D.f_cont)
  have hnh := (isOpen_openSupport D.ω).mem_nhds hx
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) x hx) (hc.continuousAt hnh)

/-- The equation in product form (Krishna, pp. 215, 216):
`(F(x)^{N-k-1} β_{k+1}(x))' = (N - k - 1) F(x)^{N-k-2} f(x) β_{k+2}(x)`. -/
theorem claim_15_ode_product (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => D.F x ^ (N - 1 - k) * firstBid D N K k x)
      ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x * firstBid D N K (k + 1) x) x := by
  have h := hasDerivAt_primitive D (isBidFunction_firstBid D hK (k + 1)).cont (r := N - 1 - k) hx
  rw [mul_comm]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy
  rw [equation_15_9_integral D hK hk y, ← mul_assoc, mul_one_div_cancel, one_mul]
  exact pow_ne_zero _ (D.F_pos hy.1).ne'

/-- **The differential equation for the bids** (Krishna, pp. 216, 218):
`β_{k+1}'(x) = ((N - k - 1) f(x) / F(x)) (β_{k+2}(x) - β_{k+1}(x))` on `(0, ω)`. -/
theorem claim_15_ode (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstBid D N K k) ((N - 1 - k : ℕ) * D.f x / D.F x *
      (firstBid D N K (k + 1) x - firstBid D N K k x)) x := by
  have hF := D.F_pos hx.1
  have h1 := claim_15_ode_product D hK hk hx
  have h2 := (D.hasDerivAt_F hx).pow (N - 1 - k)
  have h := h1.div h2 (pow_ne_zero _ hF.ne')
  have he : (fun x => D.F x ^ (N - 1 - k) * firstBid D N K k x) / (D.F ^ (N - 1 - k)) =ᶠ[nhds x]
      firstBid D N K k := by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy
    simp only [Pi.div_apply, Pi.pow_apply]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (D.F_pos hy.1).ne')
  refine (h.congr_of_eventuallyEq he.symm).congr_deriv ?_
  obtain ⟨r, hr⟩ : ∃ r, N - 1 - k = r + 1 := ⟨N - 1 - k - 1, by omega⟩
  simp only [Pi.pow_apply, hr, Nat.add_sub_cancel]
  field_simp
  ring

/-- The first factor of the differential equation is the ratio of the conditional density and
distribution function of `Y_{k+1}` given `Y_k = y` (Krishna, pp. 214-215, 218). -/
theorem claim_15_ratio (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hx : x ∈ openSupport D.ω)
    (hy : 0 < y) :
    HasDerivAt (fun z => D.F z ^ r / D.F y ^ r) (r * D.F x ^ (r - 1) * D.f x / D.F y ^ r) x ∧
    r * D.F x ^ (r - 1) * D.f x / D.F y ^ r / (D.F x ^ r / D.F y ^ r) = r * D.f x / D.F x := by
  have hF := (D.F_pos hx.1).ne'
  have hF' := (D.F_pos hy).ne'
  refine ⟨((D.hasDerivAt_F hx).pow r).div_const _, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- **Equation (15.1)** (Krishna, p. 214): the bid in the second of two auctions solves
`β₂'(x) = (f₂(x given Y₁ = y₁) / F₂(x given Y₁ = y₁)) (x - β₂(x))` with `β₂(0) = 0`, for every
`y₁`; here `F₂(x given Y₁ = y₁) = F(x)^{N-2} / F(y₁)^{N-2}`, by (15.2). -/
theorem equation_15_1 (D : ValueDist) {N : ℕ} (hN : 2 < N) {x y₁ : ℝ} (hx : x ∈ openSupport D.ω)
    (hy : 0 < y₁) :
    HasDerivAt (firstBid D N 2 1) (((N - 2 : ℕ) * D.F x ^ (N - 2 - 1) * D.f x / D.F y₁ ^ (N - 2)) /
      (D.F x ^ (N - 2) / D.F y₁ ^ (N - 2)) * (x - firstBid D N 2 1 x)) x ∧
    firstBid D N 2 1 0 = 0 := by
  refine ⟨?_, (isBidFunction_firstBid D hN 1).zero⟩
  have h := claim_15_ode D hN (show 1 < 2 by omega) hx
  rw [(claim_15_ratio D (show 1 ≤ N - 2 by omega) hx hy).2]
  have h2 : firstBid D N 2 (1 + 1) x = x := by simp [firstBid]
  rwa [h2, show N - 1 - 1 = N - 2 by omega] at h

/-- **Equation (15.4)** (Krishna, p. 216): the bid in the first of two auctions solves
`β₁'(x) = (f₁(x) / F₁(x)) (β₂(x) - β₁(x))` with `β₁(0) = 0`, where `F₁ = F^{N-1}` and `f₁` are the
distribution function and density of `Y₁`. -/
theorem equation_15_4 (D : ValueDist) {N : ℕ} (hN : 2 < N) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstBid D N 2 0) (highestPDF D (N - 1) x / D.F x ^ (N - 1) *
      (firstBid D N 2 1 x - firstBid D N 2 0 x)) x ∧ firstBid D N 2 0 0 = 0 := by
  refine ⟨?_, (isBidFunction_firstBid D hN 0).zero⟩
  have h := claim_15_ode D hN (show 0 < 2 by omega) hx
  refine h.congr_deriv ?_
  have hF := (D.F_pos hx.1).ne'
  obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 1 := ⟨N - 1 - 1, by omega⟩
  simp only [highestPDF, Nat.sub_zero, hm, Nat.add_sub_cancel, zero_add]
  field_simp
  ring

/-- **Uniqueness of the solution** (Krishna, pp. 214-218). For every continuous `g`, a function `b`
that is continuous at `0` with `b(0) = 0` and solves `b' = (r f / F) (g - b)` on `(0, ω)` is
determined there. With `equation_15_1`, `equation_15_4` and `claim_15_ode` this shows that the
first-order conditions with the boundary conditions have no other solutions than the bids. -/
theorem claim_15_ode_unique (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) {g b c : ℝ → ℝ}
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hbc : ContinuousWithinAt b (Set.Ici 0) 0)
    (hcc : ContinuousWithinAt c (Set.Ici 0) 0)
    (hb : ∀ x ∈ openSupport D.ω, HasDerivAt b (r * D.f x / D.F x * (g x - b x)) x)
    (hc : ∀ x ∈ openSupport D.ω, HasDerivAt c (r * D.f x / D.F x * (g x - c x)) x) :
    ∀ x ∈ openSupport D.ω, b x = c x := by
  set h : ℝ → ℝ := fun x => D.F x ^ r * (b x - c x) with hh
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt h 0 x := fun x hx => by
    have hF := (D.F_pos hx.1).ne'
    refine (((D.hasDerivAt_F hx).pow r).mul ((hb x hx).sub (hc x hx))).congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Pi.pow_apply, Pi.sub_apply, Nat.add_sub_cancel]
    field_simp
    ring
  have hconst : ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, h x = h y := fun x hx y hy =>
    (isOpen_openSupport D.ω).is_const_of_deriv_eq_zero (openSupport_convex D.ω).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  have hlim : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : ContinuousWithinAt h (Set.Ici 0) 0 :=
      (D.F_continuous.continuousWithinAt.pow r).mul (hbc.sub hcc)
    have h2 := h1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have h3 : h 0 = 0 := by simp [hh, hb0, hc0]
    rwa [h3] at h2
  intro x hx
  have hx0 : h x = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hconst x hx y ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hx.2⟩
  have hF := pow_pos (D.F_pos hx.1) r
  have : b x - c x = 0 := by
    rcases mul_eq_zero.1 hx0 with h' | h'
    · exact absurd h' hF.ne'
    · exact h'
  linarith

/-! ### The two formats -/

omit [DecidableEq ι] in
/-- **Equation (15.11)** (Krishna, p. 222): `β^II_{k+1}(x) = β^I_{k+2}(x)`, and this is the only
continuous solution. If a continuous function `b` gives in auction `k + 1` of the second-price
format, for every `x`, the same expected payment as `β^I_{k+2}`, that is
`E[b(Y_{k+1}); Y_{k+1} < x < Y_k] = E[β^I_{k+2}(Y_{k+1}); Y_{k+1} < x < Y_k]`, then `b = β^I_{k+2}`
on `(0, ω)`. -/
theorem equation_15_11_unique {g b : ℝ → ℝ} (hg : Continuous g) (hb : Continuous b)
    (hgi : Integrable g D.law) (hbi : Integrable b D.law) {A : Finset ι} {k : ℕ}
    (hA : k + 1 ≤ A.card)
    (h : ∀ x ∈ openSupport D.ω, ∫ v in WinsAt A k x, b (kth A (k + 1) v)
      ∂(Measure.pi fun _ => D.law) = ∫ v in WinsAt A k x, g (kth A (k + 1) v)
      ∂(Measure.pi fun _ => D.law)) : ∀ x ∈ openSupport D.ω, b x = g x := by
  have hprim : ∀ {φ : ℝ → ℝ} {x : ℝ}, x ∈ openSupport D.ω →
      ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law =
      ∫ y in (0 : ℝ)..x, φ y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) := by
    intro φ x hx
    rw [D.setIntegral_law_Iio _ hx.1.le]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  have heq : ∀ x ∈ openSupport D.ω,
      ∫ y in (0 : ℝ)..x, b y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) =
      ∫ y in (0 : ℝ)..x, g y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) := by
    intro x hx
    have h1 := setIntegral_winsAt hbi hb.measurable x hA
    have h2 := setIntegral_winsAt hgi hg.measurable x hA
    rw [h x hx, h2] at h1
    rw [← hprim hx, ← hprim hx]
    exact (mul_left_cancel₀ (winsAt_pos hA hx).ne' h1).symm
  intro x hx
  have h1 := hasDerivAt_primitive D hb (r := A.card - k) hx
  have h2 := hasDerivAt_primitive D hg (r := A.card - k) hx
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy using heq y hy))
  have hpos : (0 : ℝ) < (A.card - k : ℕ) * D.F x ^ (A.card - k - 1) * D.f x :=
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < A.card - k)) (pow_pos (D.F_pos hx.1) _))
      (D.f_pos_of_mem hx)
  exact mul_right_cancel₀ hpos.ne' h3

/-- **p. 219** (Krishna): a bidder who fails to win bids more in the next auction,
`β_{k+2}(x) > β_{k+1}(x)`, for `x > 0`. -/
theorem claim_15_bids_increase (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x < firstBid D N K (k + 1) x :=
  (firstBid_mem_Ioo D hK hk hx).2

/-- **p. 224** (Krishna): in every auction the bid in the second-price format exceeds the bid in the
first-price format, `β^II_{k+1}(x) > β^I_{k+1}(x)`, for `x > 0`. -/
theorem claim_15_second_higher (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x < secondBid D N K k x := by
  rw [secondBid_eq_firstBid]
  exact claim_15_bids_increase D hK hk hx

/-- Both comparisons are printed without a restriction on `x`; at `x = 0` all bids are `0`. -/
theorem claim_15_bids_printed_false (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    ¬ firstBid D N K k 0 < firstBid D N K (k + 1) 0 ∧
      ¬ firstBid D N K k 0 < secondBid D N K k 0 := by
  rw [(isBidFunction_firstBid D hK k).zero, (isBidFunction_firstBid D hK (k + 1)).zero,
    (isBidFunction_secondBid D hK k).zero]
  exact ⟨lt_irrefl _, lt_irrefl _⟩

/-! ### The propositions -/

/-- As long as no announced price reveals a value below `x`, the strategy of the first-price format
bids `β_{k+1}(x)` after `k` auctions: the announced prices do not matter (Krishna, pp. 215-218). -/
theorem firstStrategy_apply {N K : ℕ} {x : ℝ} {h : List ℝ}
    (hx : x ∈ lowerBounds (revealed (firstBid D N K) D.ω h)) :
    firstStrategy D N K x h = firstBid D N K h.length x := cappedStrategy_eq hx

/-- After the prices that the others' strategies announce for winners with values `y₀, …, y_{k-1}`
at least `x`, the bid is `β_{k+1}(x)`, whatever these values are. -/
theorem firstStrategy_on_path {N K k : ℕ} (hK : K < N) {x : ℝ} {y : Fin k → ℝ}
    (hy : ∀ l, y l ∈ closedSupport D.ω) (hxy : ∀ l, x ≤ y l) :
    firstStrategy D N K x (List.ofFn fun l : Fin k => firstBid D N K l (y l)) =
      firstBid D N K k x := by
  rw [firstStrategy_apply, List.length_ofFn]
  rintro t ⟨ht, l, hl⟩
  rw [List.getElem?_ofFn] at hl
  by_cases hlk : l < k
  · rw [dite_eq_left hlk, Option.some.injEq] at hl
    rw [← (isBidFunction_firstBid D hK l).strict.injOn (hy ⟨l, hlk⟩) ht hl]
    exact hxy _
  · rw [dite_eq_right hlk] at hl
    exact absurd hl (by simp)

/-- **The complete second-period strategy** (Krishna, p. 215): after the price that reveals the
value `y₁` of the winner, bid `β₂(x)` if `x ≤ y₁` and `β₂(y₁)` if `x > y₁`. -/
theorem claim_15_second_period {N : ℕ} (hN : 2 < N) {x y₁ : ℝ} (hy : y₁ ∈ closedSupport D.ω) :
    firstStrategy D N 2 x [firstBid D N 2 0 y₁] = firstBid D N 2 1 (min x y₁) := by
  have hr : revealed (firstBid D N 2) D.ω [firstBid D N 2 0 y₁] = {y₁} := by
    ext t
    simp only [revealed, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, k, hk⟩
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact ((isBidFunction_firstBid D hN 0).strict.injOn hy ht hk).symm
      · simp at hk
    · rintro rfl
      exact ⟨hy, 0, by simp⟩
  rw [firstStrategy, cappedStrategy, cap, hr]
  simp only [List.length_singleton]
  congr 1
  exact csInf_pair x y₁

/-- **Proposition 15.1** (Krishna, p. 217). Two objects are sold in sequential first-price auctions
to `N ≥ 3` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategies `β₁(x) = E[Y₂ given Y₁ < x]` in the first auction and
`β₂(x) = E[Y₂ given Y₂ < x < Y₁]` in the second one are a symmetric equilibrium, against all plans
for both auctions. In the second auction the bid is `β₂(x)` after every price that does not reveal a
value `y₁ < x` of the winner; after such a price it is `β₂(y₁)` (`claim_15_second_period`). -/
theorem proposition_15_1 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D 2 (firstStrategy D (Fintype.card ι) 2) ∧
    (∀ (i : ι), ∀ x ∈ openSupport D.ω, firstStrategy D (Fintype.card ι) 2 x [] =
      condWin D (Finset.univ.erase i) 0 x (kth (Finset.univ.erase i) 2)) ∧
    ∀ (i : ι), ∀ x ∈ openSupport D.ω, ∀ y₁ ∈ closedSupport D.ω, x ≤ y₁ →
      firstStrategy D (Fintype.card ι) 2 x [firstBid D (Fintype.card ι) 2 0 y₁] =
        condWin D (Finset.univ.erase i) 1 x (kth (Finset.univ.erase i) 2) := by
  refine ⟨firstStrategy_isSymmetricEq hD (by omega) hN, fun i x hx => ?_,
    fun i x hx y hy hxy => ?_⟩
  · rw [firstStrategy_apply (by simp [revealed]), ← equation_15_10 hD hN (by omega) i hx]
    rfl
  · rw [claim_15_second_period hN hy, min_eq_left hxy,
      ← equation_15_10 hD hN (by omega) i hx]

/-- **Proposition 15.2** (Krishna, p. 219). `K` objects are sold in sequential first-price auctions
to `N > K` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategy that bids `β_{k+1}(x) = E[Y_K given Y_{k+1} < x < Y_k]` in auction
`k + 1`, whatever values of at least `x` the announced prices have revealed, is a symmetric
equilibrium, against all plans for the `K` auctions. -/
theorem proposition_15_2 (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) ∧
    ∀ (i : ι), ∀ x ∈ openSupport D.ω, ∀ h : List ℝ, h.length < K →
      x ∈ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω h) →
      firstStrategy D (Fintype.card ι) K x h =
        condWin D (Finset.univ.erase i) h.length x (kth (Finset.univ.erase i) K) :=
  ⟨firstStrategy_isSymmetricEq hD h1 hK, fun i x hx h hh hr => by
    rw [firstStrategy_apply hr, ← equation_15_10 hD hK hh i hx]⟩

/-- **Proposition 15.3** (Krishna, p. 223). `K` objects are sold in sequential second-price auctions
to `N > K` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategy that bids the value in the last auction and
`β^II_{k+1}(x) = β^I_{k+2}(x)` in auction `k + 1 < K`, after all announced prices, is a symmetric
equilibrium, against all plans for the `K` auctions. -/
theorem proposition_15_3 (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) ∧
    (∀ x, ∀ h : List ℝ, h.length + 1 = K → secondStrategy D (Fintype.card ι) K x h = x) ∧
    ∀ x, ∀ h : List ℝ, h.length + 1 < K →
      secondStrategy D (Fintype.card ι) K x h = firstBid D (Fintype.card ι) K (h.length + 1) x :=
  ⟨secondStrategy_isSymmetricEq hD h1 hK, fun x _ hh => secondBid_last D _ hh.ge x,
    fun x _ _ => congrFun (secondBid_eq_firstBid D _ K _) x⟩

end Krishna.SequentialSales
