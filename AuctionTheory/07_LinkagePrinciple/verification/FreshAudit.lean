import KrishnaInterdependentValues.RevenueRanking
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import KrishnaInterdependentValues.WinnersCurse
import KrishnaInterdependentValues.TwoBidders
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected payments and expected prices in a standard auction

Krishna, *Auction Theory*, §7.1 and §7.3 (pp. 105-106 and 110). Let `β` be a symmetric equilibrium
of a standard auction `A`, and let the others follow `β`.

* `mimicPay M A β i z x`: `M^A(z, x)`, the expected payment of bidder `i` if he has the signal `x`
  and bids `β(z)`.
* `winPrice M A β i z x`: `W^A(z, x)`, his expected price conditional on winning.
* `mimicPay_eq_mul_winPrice`: `M^A(z, x) = G(z | x) W^A(z, x)` if only the winner pays.
* `IsIncreasingEq M A β`: `β` is a symmetric increasing equilibrium at which the object is always
  sold and expected payments are finite.
* `interim_eq`: the expected profit from the bid `β(z)` is `∫₀ᶻ v(x, y) g(y | x) dy - M^A(z, x)`.
* `IsIncreasingEq.incentive`: hence this difference is largest at `z = x`.
* `IsIncreasingEq.expRevenue_eq`: the expected revenue is `∑ᵢ E[M^A(X_i, X_i)]`.

The formats are the sealed-bid auctions of Chapter 2: the payments may depend on all the bids.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ}

/-- **`M^A(z, x)`** (Krishna, p. 110): the expected payment of bidder `i` with signal `x` who bids
as if his signal were `z`, when the others follow `β`. -/
noncomputable def mimicPay (M : SymmetricModel k) (A : Format (Fin (k + 2))) (β : ℝ → ℝ)
    (i : Fin (k + 2)) (z x : ℝ) : ℝ :=
  ∫ y, A.payment (Function.update (fun j => β (y j)) i (β z)) i ∂(M.signals.post i x)

/-- **`W^A(z, x)`** (Krishna, p. 105): the expected price paid by bidder `i` with signal `x` who
bids as if his signal were `z`, conditional on winning, that is, on `Y₁ < z`. -/
noncomputable def winPrice (M : SymmetricModel k) (A : Format (Fin (k + 2))) (β : ℝ → ℝ)
    (i : Fin (k + 2)) (z x : ℝ) : ℝ :=
  (∫ y in {y | highestRival y i < z}, A.payWin (Function.update (fun j => β (y j)) i (β z)) i
    ∂(M.signals.post i x)) / (M.signals.post i x).real {y | highestRival y i < z}

/-- The expected value of the object, counted only if `Y₁` is at most `z`:
`∫₀ᶻ v(x, y) g(y | x) dy`. -/
noncomputable def winValue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (z x : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 z, v x s ∂(M.highestLaw x)

/-- **A symmetric and increasing equilibrium of a standard auction** (Krishna, pp. 105-106): `β` is
strictly increasing on `[0, ω]`, the object is always sold, `β` is a Bayesian-Nash equilibrium
against all bids, and expected payments are finite. -/
structure IsIncreasingEq (M : SymmetricModel k) (A : Format (Fin (k + 2))) (β : ℝ → ℝ) : Prop where
  strict : StrictMonoOn β (closedSupport M.ω)
  sold : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s
  eq : M.IsSymmetricEq A β
  pay_int : ∀ i, ∀ x ∈ M.types, ∀ z ∈ closedSupport M.ω,
    Integrable (fun y => A.payment (Function.update (fun j => β (y j)) i (β z)) i)
      (M.signals.post i x)
  revenue_int : ∀ i, Integrable (fun y => A.payment (fun j => β (y j)) i) M.law

variable {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-! ### Winning -/

theorem measurableSet_rival_lt (i : Fin (k + 2)) (z : ℝ) :
    MeasurableSet {y : Fin (k + 2) → ℝ | highestRival y i < z} :=
  measurableSet_lt (measurable_highestRival i) measurable_const

/-- The conditional law of the highest signal of the others is `G(· | x)`, for every bidder. -/
theorem map_highestRival_post {x : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) :
    (M.signals.post i x).map (fun y => highestRival y i) = M.highestLaw x := by
  have e : (fun y : Fin (k + 2) → ℝ => highestRival y i) =
      SymmetricModel.topOther ∘ ownFirst i := by
    funext y; exact (SymmetricModel.topOther_ownFirst i y).symm
  have hc : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons x w : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
  rw [e, ← Measure.map_map SymmetricModel.measurable_topOther (measurable_ownFirst i),
    M.map_ownFirst_post hx i, Measure.map_map SymmetricModel.measurable_topOther hc,
    SymmetricModel.highestLaw]
  rfl

theorem highestLaw_Iio {x : ℝ} (z : ℝ) :
    (M.highestLaw x).real (Set.Iio z) = M.highestCdf x z :=
  measureReal_congr (Iio_ae_eq_Iic' (M.highestLaw_absolutelyContinuous x (measure_singleton z)))

/-- **The probability of winning** (Krishna, p. 106): a bidder with signal `x` who bids `β(z)` wins
if `Y₁ < z`, which has the probability `G(z | x)`. -/
theorem winning_probability {x : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) (z : ℝ) :
    (M.signals.post i x).real {y | highestRival y i < z} = M.highestCdf x z := by
  rw [← highestLaw_Iio, ← map_highestRival_post hx i,
    map_measureReal_apply (measurable_highestRival i) measurableSet_Iio]
  rfl

/-- Almost surely the bid `β(z)` wins if `Y₁ < z` and loses otherwise. -/
theorem ae_winProb (hβ : StrictMonoOn β (closedSupport M.ω))
    (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s) {x z : ℝ} (hx : x ∈ M.types)
    (hz : z ∈ closedSupport M.ω) (i : Fin (k + 2)) :
    ∀ᵐ y ∂(M.signals.post i x), y ∈ cube (k + 2) M.ω ∧
      winProb A.reserve (Function.update (fun j => β (y j)) i (β z)) i =
        {y | highestRival y i < z}.indicator (fun _ => 1) y := by
  filter_upwards [SymmetricModel.ae_no_tie hβ hx i (β z)] with y ⟨hy, hne⟩
  refine ⟨hy, ?_⟩
  by_cases h : highestRival y i < z
  · rw [Set.indicator_of_mem (show y ∈ {y | highestRival y i < z} from h)]
    refine winProb_of_forall_lt (by rw [Function.update_self]; exact hr z hz) fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact hβ (mem_cube.1 hy j) hz ((highestRival_lt_iff y i z).1 h j hj)
  · rw [Set.indicator_of_notMem (show y ∉ {y | highestRival y i < z} from h)]
    obtain ⟨j, hj, he⟩ := exists_highestRival_eq y i
    rw [he, not_lt] at h
    refine winProb_of_lt (j := j) ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact lt_of_le_of_ne (hβ.monotoneOn hz (mem_cube.1 hy j) h) (hne j hj).symm

/-! ### The expected profit -/

theorem integrable_val_post {x : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) :
    Integrable (M.val i) (M.signals.post i x) :=
  (M.integrable_post_iff hx i M.u).2 (M.integrable_u_belief hx)

/-- **The expected profit of a bidder with signal `x` who bids `β(z)`** (Krishna, pp. 106 and 110):
`∫₀ᶻ v(x, y) g(y | x) dy - M^A(z, x)`. The left side is the interim payoff in the auction. -/
theorem interim_eq (hv : M.IsReducedValue v) (hβ : StrictMonoOn β (closedSupport M.ω))
    (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s) {x z : ℝ} (hx : x ∈ M.types)
    (hz : z ∈ closedSupport M.ω) (i : Fin (k + 2))
    (hi : Integrable (fun y => A.payment (Function.update (fun j => β (y j)) i (β z)) i)
      (M.signals.post i x)) :
    (M.auction A).interim (fun _ => β) i x (β z) =
      winValue M v z x - mimicPay M A β i z x := by
  -- the same auction without payments
  set A₀ : Format (Fin (k + 2)) := ⟨A.reserve, fun _ _ => 0, fun _ _ => 0⟩ with hA₀
  have h0 : PaysByHighest A₀ fun _ _ => 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e1 := (SymmetricModel.interim_eq_setIntegral h0 hv hβ hx i (b := β z) (hr z hz)
    integrableOn_zero).2
  have e2 : ∀ y : Fin (k + 2) → ℝ,
      A₀.payoff (Function.update (fun j => β (y j)) i (β z)) i (M.val i y) =
        winProb A.reserve (Function.update (fun j => β (y j)) i (β z)) i * M.val i y := fun y => by
    simp [Format.payoff, hA₀]
  have i0 : Integrable (fun y => A₀.payoff (Function.update (fun j => β (y j)) i (β z)) i
      (M.val i y)) (M.signals.post i x) := by
    refine ((integrable_val_post hx i).indicator (measurableSet_rival_lt i z)).congr ?_
    filter_upwards [ae_winProb hβ hr hx hz i] with y hy
    rw [e2, hy.2]
    simp only [Set.indicator]
    split_ifs <;> simp
  have e3 : (M.auction A).interim (fun _ => β) i x (β z) =
      (M.auction A₀).interim (fun _ => β) i x (β z) - mimicPay M A β i z x := by
    refine Eq.trans ?_ (integral_sub i0 hi)
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (A.payoff_eq _ i (M.val i y)).trans (congrArg₂ (· - ·) (e2 y).symm rfl)
  rw [e3, e1, SymmetricModel.below_eq hβ hz]
  simp only [sub_zero]
  rw [setIntegral_congr_set (SymmetricModel.closed_ae_eq_Ioc hz x), winValue]

/-- **`M^A(z, x) = G(z | x) W^A(z, x)`** (Krishna, p. 110) for auctions in which only the winner
pays. If `G(z | x) = 0` both sides are zero. -/
theorem mimicPay_eq_mul_winPrice (hA : ∀ b i, A.payLose b i = 0)
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s)
    {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) (i : Fin (k + 2)) :
    mimicPay M A β i z x = M.highestCdf x z * winPrice M A β i z x := by
  have := (M.signals.post_spec i).markov
  have e1 : mimicPay M A β i z x = ∫ y in {y | highestRival y i < z},
      A.payWin (Function.update (fun j => β (y j)) i (β z)) i ∂(M.signals.post i x) := by
    rw [← integral_indicator (measurableSet_rival_lt i z)]
    refine integral_congr_ae ?_
    filter_upwards [ae_winProb hβ hr hx hz i] with y hy
    rw [Format.payment, hy.2, hA]
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [winPrice, winning_probability hx i z, ← e1]
  by_cases h : M.highestCdf x z = 0
  · rw [h, zero_mul, e1]
    have h1 : (M.signals.post i x) {y | highestRival y i < z} = 0 := by
      have := winning_probability hx i z
      rw [h, measureReal_def, ENNReal.toReal_eq_zero_iff] at this
      exact this.resolve_right (measure_ne_top _ _)
    rw [Measure.restrict_eq_zero.2 h1, integral_zero_measure]
  · rw [mul_div_cancel₀ _ h]

namespace IsIncreasingEq

/-- **Incentive compatibility** (Krishna, pp. 106 and 110): in equilibrium it is optimal to choose
`z = x`. -/
theorem incentive (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (i : Fin (k + 2)) {x z : ℝ}
    (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) :
    winValue M v z x - mimicPay M A β i z x ≤ winValue M v x x - mimicPay M A β i x x := by
  have hxc := M.types_subset hx
  rw [← interim_eq hv h.strict h.sold hx hz i (h.pay_int i x hx z hz),
    ← interim_eq hv h.strict h.sold hx hxc i (h.pay_int i x hx x hxc)]
  exact h.eq i x hx (β z)

/-- `M^A(x, x)` is the expected equilibrium payment of a bidder with signal `x`. -/
theorem mimicPay_self (i : Fin (k + 2)) (x : ℝ) : mimicPay M A β i x x =
    ∫ y, A.payment (fun j => β (y j)) i ∂(M.signals.post i x) := by
  refine integral_congr_ae ?_
  filter_upwards [(M.signals.post_spec i).own x] with y hy
  have : Function.update (fun j => β (y j)) i (β x) = fun j => β (y j) := by
    rw [← hy]; exact Function.update_eq_self i fun j => β (y j)
  rw [this]

/-- **The expected revenue** is the sum over the bidders of the averages of `M^A(X_i, X_i)`. -/
theorem expRevenue_eq (h : IsIncreasingEq M A β) :
    (∀ i, Integrable (fun x => mimicPay M A β i x x) (M.law.map fun y => y i)) ∧
      M.expRevenue A β = ∑ i, ∫ x, mimicPay M A β i x x ∂(M.law.map fun y => y i) := by
  have key := fun i => (M.signals.post_spec i).integral_eq (h.revenue_int i)
  simp only [mimicPay_self]
  refine ⟨fun i => (key i).1, ?_⟩
  unfold SymmetricModel.expRevenue Format.revenueAt
  rw [integral_finsetSum _ fun i _ => h.revenue_int i]
  exact Finset.sum_congr rfl fun i _ => (key i).2

end IsIncreasingEq

/-! ### Comparing two auctions type by type -/

theorem signalLaw_absolutelyContinuous (M : SymmetricModel k) (i : Fin (k + 2)) :
    (M.law.map fun y => y i) ≪ volume := by
  intro s hs
  obtain ⟨t, hst, ht, h0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  rw [Measure.map_apply (measurable_pi_apply i) ht]
  exact M.law_absolutelyContinuous ((Measure.quasiMeasurePreserving_eval
    (fun _ : Fin (k + 2) => (volume : Measure ℝ)) i).preimage_null h0)

/-- Almost every signal is a type in the interior `(0, ω)`. -/
theorem ae_signal_open (M : SymmetricModel k) (i : Fin (k + 2)) :
    ∀ᵐ x ∂(M.law.map fun y => y i), x ∈ M.types ∧ x ∈ openSupport M.ω := by
  have hac := signalLaw_absolutelyContinuous M i
  filter_upwards [M.ae_mem_types i, hac.ae_le (measure_eq_zero_iff_ae_notMem.1
    (measure_singleton (μ := volume) (0 : ℝ))), hac.ae_le (measure_eq_zero_iff_ae_notMem.1
    (measure_singleton (μ := volume) M.ω.toReal))] with x hx h0 h1
  have hxc := M.types_subset hx
  refine ⟨hx, lt_of_le_of_ne hxc.1 fun h => h0 h.symm, lt_of_le_of_ne hxc.2 fun h => h1 ?_⟩
  rw [← h, EReal.toReal_coe]; rfl

/-- **From payments type by type to expected revenues**: if almost every type of every bidder pays
at least as much in `A` as in `B`, then the expected revenue in `A` is at least that in `B`. -/
theorem expRevenue_mono {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ} (hA : IsIncreasingEq M A βA)
    (hB : IsIncreasingEq M B βB) (h : ∀ i, ∀ x ∈ M.types, x ∈ openSupport M.ω →
      mimicPay M B βB i x x ≤ mimicPay M A βA i x x) :
    M.expRevenue B βB ≤ M.expRevenue A βA := by
  obtain ⟨iA, eA⟩ := hA.expRevenue_eq
  obtain ⟨iB, eB⟩ := hB.expRevenue_eq
  rw [eA, eB]
  refine Finset.sum_le_sum fun i _ => integral_mono_ae (iB i) (iA i) ?_
  filter_upwards [ae_signal_open M i] with x hx using h i x hx.1 hx.2

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The linkage principle

Krishna, *Auction Theory*, §7.1 and §7.3 (pp. 105-107 and 110).

* `proposition_7_1`: two auctions in which only the winner pays. If the expected price on winning
  responds more strongly to the own signal in `A` than in `B`, `W₂^A(x, x) ≥ W₂^B(x, x)`, then the
  expected revenue in `A` is at least that in `B`.
* `proposition_7_2`: the same for the expected payments `M^A(z, x)` in arbitrary standard auctions.
* `equation_7_1`, `equation_7_3`, `equation_7_7`: the first-order conditions, derived from the
  incentive constraints.
* `nonneg_of_linear_ode`: the last step of the proof of Proposition 7.1. A function with
  `Δ' = -r Δ + e`, `r, e ≥ 0`, and the limit `0` at `0` is nonnegative. The rate `r = g / G` may
  have an infinite integral at `0`.

The book differentiates without comment. Here `W^A`, or `M^A`, is assumed to be differentiable as
a function of two variables at the points `(x, x)`, `0 < x < ω`, and `g(· | x)` and `v(x, ·)` to be
continuous at `x`. The conditions `W^A(0, 0) = 0` and `M^A(0, 0) = 0` are read as limits, since
winning with the signal `0` has probability zero. For comparisons with the first-price auction the
module `FirstPriceLowest` needs none of these conditions.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Calculus -/

/-- A nonnegativity criterion (the last step of the proof on p. 107). Suppose that `Δ' = -r Δ + e`
on `(0, ω)` with `r, e ≥ 0`, so that `Δ' ≥ 0` wherever `Δ ≤ 0`, and that `Δ(x) → 0` as `x → 0`.
Then `Δ ≥ 0`. -/
theorem nonneg_of_linear_ode {ω : EReal} {D r e : ℝ → ℝ}
    (hD : ∀ x ∈ openSupport ω, HasDerivAt D (-(r x) * D x + e x) x)
    (hr : ∀ x ∈ openSupport ω, 0 ≤ r x) (he : ∀ x ∈ openSupport ω, 0 ≤ e x)
    (h0 : Tendsto D (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : ∀ b ∈ openSupport ω, 0 ≤ D b := by
  intro b hb
  by_contra hneg
  push Not at hneg
  have hlt : D b < D b / 2 := by linarith
  obtain ⟨a, ha, hab⟩ : ∃ a, D b / 2 < D a ∧ a ∈ Set.Ioo 0 b :=
    ((h0.eventually_const_lt (by linarith : D b / 2 < 0)).and (Ioo_mem_nhdsGT hb.1)).exists
  have hop : ∀ x ∈ Set.Icc a b, x ∈ openSupport ω := fun x hx =>
    ⟨hab.1.trans_le hx.1, lt_of_le_of_lt (by exact_mod_cast hx.2) hb.2⟩
  have hc : ContinuousOn D (Set.Icc a b) := fun x hx =>
    (hD x (hop x hx)).continuousAt.continuousWithinAt
  have hK : IsCompact (Set.Icc a b ∩ D ⁻¹' Set.Ici (D b / 2)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  obtain ⟨c, ⟨hcI, hcD⟩, hmax⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hab.2.le⟩, ha.le⟩
  have hsub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hcI.1
  have hmono : MonotoneOn D (Set.Icc c b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c b) (hc.mono hsub) (fun x hx => ?_)
      fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hD x (hop x (hsub (Set.Ioo_subset_Icc_self hx)))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx' := hop x (hsub (Set.Ioo_subset_Icc_self hx))
      rw [(hD x hx').deriv]
      have h1 : D x < D b / 2 := by
        by_contra hge
        exact absurd (hmax ⟨hsub (Set.Ioo_subset_Icc_self hx), not_lt.1 hge⟩) (not_le.2 hx.1)
      nlinarith [mul_nonneg (hr x hx') (by linarith : 0 ≤ -D x), he x hx']
  have h2 := hmono ⟨le_rfl, hcI.2⟩ ⟨hcI.2, le_rfl⟩ hcI.2
  have h3 : D b / 2 ≤ D c := hcD
  linarith

/-- The partial derivatives and the derivative along the diagonal of a differentiable function of
two variables. -/
theorem diag_hasDerivAt {N : ℝ → ℝ → ℝ} {x : ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => N p.1 p.2) (x, x)) :
    HasDerivAt (fun z => N z x) (deriv (fun z => N z x) x) x ∧
      HasDerivAt (fun y => N x y) (deriv (fun y => N x y) x) x ∧
      HasDerivAt (fun y => N y y) (deriv (fun z => N z x) x + deriv (fun y => N x y) x) x := by
  have hF := h.hasFDerivAt
  set L := fderiv ℝ (fun p : ℝ × ℝ => N p.1 p.2) (x, x)
  have h1 : HasDerivAt (fun z => N z x) (L (1, 0)) x :=
    hF.comp_hasDerivAt (f := fun z : ℝ => (z, x)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x x))
  have h2 : HasDerivAt (fun y => N x y) (L (0, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (x, y)) x
      ((hasDerivAt_const x x).prodMk (hasDerivAt_id x))
  have h3 : HasDerivAt (fun y => N y y) (L (1, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (y, y)) x ((hasDerivAt_id x).prodMk (hasDerivAt_id x))
  refine ⟨h1.differentiableAt.hasDerivAt, h2.differentiableAt.hasDerivAt, ?_⟩
  rw [h1.deriv, h2.deriv, ← map_add]
  simpa using h3

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

theorem winValue_eq {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    winValue M v z x = ∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s := by
  rw [winValue, SymmetricModel.setIntegral_highestLaw hx measurableSet_Ioc,
    intervalIntegral.integral_of_le hz]

theorem integrable_v_density (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) :
    Integrable fun s => v x s * M.highestDensity x s := by
  have hi := (SymmetricModel.integrableOn_highestLaw_iff hx MeasurableSet.univ _).1
    (SymmetricModel.integrable_v hv hx).1.integrableOn
  rwa [integrableOn_univ] at hi

/-- The derivative of `∫₀ᶻ v(x, y) g(y | x) dy` at `z = x` is `v(x, x) g(x | x)`. -/
theorem hasDerivAt_winValue (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (hc : ContinuousAt (fun s => v x s * M.highestDensity x s) x) :
    HasDerivAt (fun z => winValue M v z x) (v x x * M.highestDensity x x) x := by
  have hi := integrable_v_density hv hx
  refine (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    ⟨Set.univ, univ_mem, hi.aestronglyMeasurable.restrict⟩ hc).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx0] with z hz using winValue_eq hx hz.le

/-- The derivative of `G(z | x)` at `z = x` is `g(x | x)`. -/
theorem hasDerivAt_highestCdf {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (hc : ContinuousAt (M.highestDensity x) x) :
    HasDerivAt (fun z => M.highestCdf x z) (M.highestDensity x x) x := by
  have hi := SymmetricModel.integrable_highestDensity hx
  refine (intervalIntegral.integral_hasDerivAt_right (a := 0) hi.intervalIntegrable
    ⟨Set.univ, univ_mem, hi.aestronglyMeasurable.restrict⟩ hc).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx0] with z hz using
    SymmetricModel.highestCdf_eq_interval hx hz.le

/-! ### First-order conditions -/

/-- **Incentive compatibility of a payment function** `N(z, x)`, the expected payment of a type `x`
who acts like `z` and wins if `Y₁ < z`: it is optimal to choose `z = x`. The payment functions of
equilibria of standard auctions satisfy it (`IsIncreasingEq.incentive`). So does the average over
the public signal in an auction with public information. -/
def IsIncentive (M : SymmetricModel k) (v N : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ M.types, ∀ z ∈ closedSupport M.ω,
    winValue M v z x - N z x ≤ winValue M v x x - N x x

theorem IsIncreasingEq.isIncentive {A : Format (Fin (k + 2))} {β : ℝ → ℝ}
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (i : Fin (k + 2)) :
    IsIncentive M v (mimicPay M A β i) := fun _ hx _ hz => h.incentive hv i hx hz

theorem IsIncentive.isLocalMax {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) {x : ℝ} (hx : x ∈ M.types)
    (hxo : x ∈ openSupport M.ω) : IsLocalMax (fun z => winValue M v z x - N z x) x := by
  filter_upwards [(isOpen_openSupport M.ω).mem_nhds hxo] with z hz
  exact h x hx z (openSupport_subset_closedSupport _ hz)

/-- **Equation (7.7)** (Krishna, p. 110): `M₁^A(x, x) = v(x, x) g(x | x)`, the first-order condition
for the expected payments. It follows from the incentive constraints. -/
theorem equation_7_7 {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v) {x : ℝ}
    (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hc : ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (hN : DifferentiableAt ℝ (fun z => N z x) x) :
    deriv (fun z => N z x) x = v x x * M.highestDensity x x := by
  have := (h.isLocalMax hx hxo).hasDerivAt_eq_zero
    ((hasDerivAt_winValue hv hx hxo.1 hc).sub hN.hasDerivAt)
  linarith

/-- **The first-order condition on p. 106** (Krishna), rearranged:
`W₁^A(x, x) = (g(x | x) / G(x | x)) v(x, x) - (g(x | x) / G(x | x)) W^A(x, x)`. -/
theorem winPrice_foc {W : ℝ → ℝ → ℝ} (h : IsIncentive M v fun z x => M.highestCdf x z * W z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x) (hW : DifferentiableAt ℝ (fun z => W z x) x) :
    deriv (fun z => W z x) x = M.highestDensity x x / M.highestCdf x x * v x x -
      M.highestDensity x x / M.highestCdf x x * W x x := by
  have h1 := (hasDerivAt_highestCdf hx hxo.1 hg).mul hW.hasDerivAt
  have h2 := equation_7_7 h hv hx hxo (hvc.mul hg) h1.differentiableAt
  rw [show (fun z => M.highestCdf x z * W z x) = (fun z => M.highestCdf x z) * fun z => W z x from
    rfl, h1.deriv] at h2
  field_simp
  linarith

/-- **Equation (7.1)** (Krishna, p. 106). -/
theorem equation_7_1 {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x) (hWA : DifferentiableAt ℝ (fun z => WA z x) x)
    (hWB : DifferentiableAt ℝ (fun z => WB z x) x) :
    deriv (fun z => WA z x) x - deriv (fun z => WB z x) x =
      -(M.highestDensity x x / M.highestCdf x x) * (WA x x - WB x x) := by
  rw [winPrice_foc hA hv hx hxo hG hg hvc hWA, winPrice_foc hB hv hx hxo hG hg hvc hWB]
  ring

/-- **Equations (7.2) and (7.3)** (Krishna, pp. 106-107): the derivative of
`Δ(x) = W^A(x, x) - W^B(x, x)`. -/
theorem equation_7_3 {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hxo : x ∈ openSupport M.ω)
    (hG : 0 < M.highestCdf x x) (hg : ContinuousAt (M.highestDensity x) x)
    (hvc : ContinuousAt (v x) x)
    (hWA : DifferentiableAt ℝ (fun p : ℝ × ℝ => WA p.1 p.2) (x, x))
    (hWB : DifferentiableAt ℝ (fun p : ℝ × ℝ => WB p.1 p.2) (x, x)) :
    HasDerivAt (fun y => WA y y - WB y y)
      ((deriv (fun z => WA z x) x - deriv (fun z => WB z x) x) +
        (deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)) x ∧
    HasDerivAt (fun y => WA y y - WB y y)
      (-(M.highestDensity x x / M.highestCdf x x) * (WA x x - WB x x) +
        (deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)) x := by
  obtain ⟨a1, a2, a3⟩ := diag_hasDerivAt hWA
  obtain ⟨b1, b2, b3⟩ := diag_hasDerivAt hWB
  have h := a3.sub b3
  refine ⟨h.congr_deriv (by ring), h.congr_deriv ?_⟩
  rw [← equation_7_1 hA hB hv hx hxo hG hg hvc a1.differentiableAt b1.differentiableAt]
  ring

/-! ### The two propositions -/

/-- **The argument for Proposition 7.2** for payment functions: the linkage condition on the
diagonal implies `M^A(x, x) ≥ M^B(x, x)` for all `0 < x < ω`. -/
theorem payments_le_of_linkage {NA NB : ℝ → ℝ → ℝ} (hA : IsIncentive M v NA)
    (hB : IsIncentive M v NB) (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hc : ∀ x ∈ openSupport M.ω, ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (dA : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => NA p.1 p.2) (x, x))
    (dB : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => NB p.1 p.2) (x, x))
    (h1 : ∀ x ∈ openSupport M.ω, deriv (fun y => NB x y) x ≤ deriv (fun y => NA x y) x)
    (h2A : Tendsto (fun x => NA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => NB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, NB x x ≤ NA x x := by
  have key := nonneg_of_linear_ode (ω := M.ω) (D := fun x => NA x x - NB x x) (r := fun _ => 0)
    (e := fun x => deriv (fun y => NA x y) x - deriv (fun y => NB x y) x) (fun x hx => ?_)
    (fun _ _ => le_rfl) (fun x hx => sub_nonneg.2 (h1 x hx)) (by simpa using h2A.sub h2B)
  · exact fun x hx => sub_nonneg.1 (key x hx)
  · obtain ⟨a1, -, a3⟩ := diag_hasDerivAt (dA x hx)
    obtain ⟨b1, -, b3⟩ := diag_hasDerivAt (dB x hx)
    refine (a3.sub b3).congr_deriv ?_
    rw [equation_7_7 hA hv (hty x hx) hx (hc x hx) a1.differentiableAt,
      equation_7_7 hB hv (hty x hx) hx (hc x hx) b1.differentiableAt]
    ring

/-- **The argument for Proposition 7.1** for price functions: the linkage condition on the diagonal
implies `W^A(x, x) ≥ W^B(x, x)` for all `0 < x < ω`. -/
theorem prices_le_of_linkage {WA WB : ℝ → ℝ → ℝ}
    (hA : IsIncentive M v fun z x => M.highestCdf x z * WA z x)
    (hB : IsIncentive M v fun z x => M.highestCdf x z * WB z x)
    (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hg : ∀ x ∈ openSupport M.ω, ContinuousAt (M.highestDensity x) x)
    (hvc : ∀ x ∈ openSupport M.ω, ContinuousAt (v x) x)
    (dA : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => WA p.1 p.2) (x, x))
    (dB : ∀ x ∈ openSupport M.ω, DifferentiableAt ℝ (fun p : ℝ × ℝ => WB p.1 p.2) (x, x))
    (h1 : ∀ x ∈ openSupport M.ω, deriv (fun y => WB x y) x ≤ deriv (fun y => WA x y) x)
    (h2A : Tendsto (fun x => WA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => WB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, WB x x ≤ WA x x := by
  have key := nonneg_of_linear_ode (ω := M.ω) (D := fun x => WA x x - WB x x)
    (r := fun x => M.highestDensity x x / M.highestCdf x x)
    (e := fun x => deriv (fun y => WA x y) x - deriv (fun y => WB x y) x)
    (fun x hx => (equation_7_3 hA hB hv (hty x hx) hx (hG x hx) (hg x hx) (hvc x hx) (dA x hx)
      (dB x hx)).2)
    (fun x hx => div_nonneg (SymmetricModel.highestDensity_nonneg (hty x hx) x) (hG x hx).le)
    (fun x hx => sub_nonneg.2 (h1 x hx)) (by simpa using h2A.sub h2B)
  exact fun x hx => sub_nonneg.1 (key x hx)

/-- **Proposition 7.1, the revenue ranking (linkage) principle** (Krishna, p. 106). Let `A` and `B`
be two auctions in which the highest bidder wins and only he pays, with symmetric and increasing
equilibria. Suppose that (1) `W₂^A(x, x) ≥ W₂^B(x, x)` for all `x`, and (2) `W^A(x, x)` and
`W^B(x, x)` tend to `0` as `x → 0`. Then the expected revenue in `A` is at least the expected
revenue in `B`. Moreover every type of every bidder expects to pay at least as much on winning in
`A` as in `B`.

The regularity that the book uses tacitly: all signals in `(0, ω)` are types with `G(x | x) > 0`,
`g(· | x)` and `v(x, ·)` are continuous at `x`, and `W^A` and `W^B` are differentiable at `(x, x)`.
Affiliation is not used in the proof. -/
theorem proposition_7_1 {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB) (pA : ∀ b i, A.payLose b i = 0)
    (pB : ∀ b i, B.payLose b i = 0) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hg : ∀ x ∈ openSupport M.ω, ContinuousAt (M.highestDensity x) x)
    (hvc : ∀ x ∈ openSupport M.ω, ContinuousAt (v x) x)
    (dA : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice M A βA i p.1 p.2) (x, x))
    (dB : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice M B βB i p.1 p.2) (x, x))
    (h1 : ∀ i, ∀ x ∈ openSupport M.ω,
      deriv (fun y => winPrice M B βB i x y) x ≤ deriv (fun y => winPrice M A βA i x y) x)
    (h2A : ∀ i, Tendsto (fun x => winPrice M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => winPrice M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue B βB ≤ M.expRevenue A βA ∧
      ∀ i, ∀ x ∈ openSupport M.ω, winPrice M B βB i x x ≤ winPrice M A βA i x x := by
  have eA := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pA hA.strict hA.sold hx hz i
  have eB := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pB hB.strict hB.sold hx hz i
  have hW : ∀ i, ∀ x ∈ openSupport M.ω, winPrice M B βB i x x ≤ winPrice M A βA i x x := fun i =>
    prices_le_of_linkage
      (fun x hx z hz => by
        have := hA.incentive hv i hx hz
        rwa [eA i hx hz, eA i hx (M.types_subset hx)] at this)
      (fun x hx z hz => by
        have := hB.incentive hv i hx hz
        rwa [eB i hx hz, eB i hx (M.types_subset hx)] at this)
      hv hty hG hg hvc (dA i) (dB i) (h1 i) (h2A i) (h2B i)
  refine ⟨expRevenue_mono hA hB fun i x hx hxo => ?_, hW⟩
  rw [eA i hx (M.types_subset hx), eB i hx (M.types_subset hx)]
  exact mul_le_mul_of_nonneg_left (hW i x hxo) (hG x hxo).le

/-- **Proposition 7.2, the alternative linkage principle** (Krishna, p. 110). Let `A` and `B` be two
auctions in which the highest bidder wins, with symmetric and increasing equilibria; losers may
pay. Suppose that (1) `M₂^A(x, x) ≥ M₂^B(x, x)` for all `x`, and (2) `M^A(x, x)` and `M^B(x, x)`
tend to `0` as `x → 0`. Then the expected revenue in `A` is at least the expected revenue in `B`,
and every type of every bidder expects to pay at least as much in `A` as in `B`.

The regularity that the book uses tacitly: all signals in `(0, ω)` are types, `v(x, ·) g(· | x)` is
continuous at `x`, and `M^A` and `M^B` are differentiable at `(x, x)`. -/
theorem proposition_7_2 {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hc : ∀ x ∈ openSupport M.ω, ContinuousAt (fun s => v x s * M.highestDensity x s) x)
    (dA : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => mimicPay M A βA i p.1 p.2) (x, x))
    (dB : ∀ i, ∀ x ∈ openSupport M.ω,
      DifferentiableAt ℝ (fun p : ℝ × ℝ => mimicPay M B βB i p.1 p.2) (x, x))
    (h1 : ∀ i, ∀ x ∈ openSupport M.ω,
      deriv (fun y => mimicPay M B βB i x y) x ≤ deriv (fun y => mimicPay M A βA i x y) x)
    (h2A : ∀ i, Tendsto (fun x => mimicPay M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => mimicPay M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue B βB ≤ M.expRevenue A βA ∧
      ∀ i, ∀ x ∈ openSupport M.ω, mimicPay M B βB i x x ≤ mimicPay M A βA i x x := by
  have hN := fun i => payments_le_of_linkage (hA.isIncentive hv i) (hB.isIncentive hv i) hv hty hc
    (dA i) (dB i) (h1 i) (h2A i) (h2B i)
  exact ⟨expRevenue_mono hA hB fun i x _ hxo => hN i x hxo, hN⟩

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The growth of G(z | x) at the diagonal without continuity

The first-order conditions of Krishna, *Auction Theory*, §7.1, use that `G(· | x)` has the
derivative `g(x | x)` at `x`. For a density without continuity this says nothing in general, since
the diagonal is a null set. For affiliated signals half of it is true at almost every point:

* `ae_diag_growth`: for almost every `z` in `(0, ω)` and `x ↓ z`, the increment
  `G(x | z) - G(z | z)` is at least `φ(x) (x - z)`, where `φ(x) → g(z | z)`.

The reason is that affiliation compares `g(· | z)` with `g(· | c)` for one fixed `c < z`, and almost
every `z` is a Lebesgue point of `g(· | c)`. With this lemma the linkage principle holds without
any continuity or differentiability for comparisons with the first-price auction
(`FirstPriceLowest`).
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k}

/-- Exchanging the first two signals: for `s ≤ z` the event `Y₁ = s` given `X₁ = z` is contained in
the event `X₁ = s`, `X₂ = z`, `X₃, ..., X_N ≤ z`. -/
theorem pairE_swap_le {z s : ℝ} (h : s ≤ z) : M.pairE z s ≤ M.pairE s z := by
  have e : ∀ w : Fin k → ℝ, M.fE (Fin.cons z (Fin.cons s w : Fin (k + 1) → ℝ)) =
      M.fE (Fin.cons s (Fin.cons z w : Fin (k + 1) → ℝ)) := fun w => by
    refine congrArg ENNReal.ofReal ?_
    rw [← M.f_symm (Equiv.swap 0 1)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Equiv.swap_apply_left]; rfl
    · change (Fin.cons z (Fin.cons s w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) (Equiv.swap 0 1 1) = _
      rw [Equiv.swap_apply_right]; rfl
    · have h : i.succ.succ ≠ (1 : Fin (k + 2)) :=
        fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
      rfl
  unfold SymmetricModel.pairE
  simp only [e]
  exact lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => h)

theorem pairE_ne_zero_of_posDiag (hd : M.HasPosDiag) {y : ℝ} (hy : y ∈ openSupport M.ω) :
    M.pairE y y ≠ 0 := fun h => by
  have : 0 < M.pairMass y y := hd y hy
  rw [M.pairMass_eq_toReal, h] at this
  simp at this

theorem marg_eq_zero {t : ℝ} (h : ∀ᵐ s, M.pairE t s = 0) : M.marg t = 0 := by
  have h1 := M.lintegral_pairE t
  rw [lintegral_congr_ae h, lintegral_zero, mul_zero] at h1
  have h2 := integral_eq_lintegral_of_nonneg_ae
    (f := fun w : Fin (k + 1) → ℝ => M.f (Fin.cons t w)) (μ := volume)
    (.of_forall fun _ => M.f_nonneg _) (M.measurable_cons_f t).aestronglyMeasurable
  rw [show M.marg t = ∫ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) from rfl, h2]
  change (∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w)).toReal = 0
  rw [← h1]; rfl

/-- For almost every `z` some lower rational signal `q` can occur together with `Y₁ = z`. -/
theorem ae_exists_lower (hR : M.FirstPriceRegular) :
    ∀ᵐ z, z ∈ openSupport M.ω → ∃ q : ℚ, (q : ℝ) ∈ openSupport M.ω ∧ (q : ℝ) < z ∧
      0 < M.pairMass q z := by
  have hd := hR.hasPosDiag
  set Z : Set ℝ := {z | z ∈ openSupport M.ω ∧ ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω → (q : ℝ) < z →
    M.pairE q z = 0} with hZ
  -- no lower signal at all can occur together with `Y₁ = z`, if no rational one can
  have h1 : ∀ z ∈ Z, ∀ c, 0 < c → c < z → M.pairE c z = 0 := fun z hz c hc0 hcz => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcz
    have hqo : (q : ℝ) ∈ openSupport M.ω :=
      ⟨hc0.trans hq1, lt_trans (by exact_mod_cast hq2) hz.1.2⟩
    have h := M.pairE_mul_le c z q q
    rw [sup_eq_right.2 hq1.le, sup_eq_left.2 hq2.le, hz.2 q hqo hq2, zero_mul] at h
    exact (mul_eq_zero.1 (le_antisymm h bot_le)).resolve_right (pairE_ne_zero_of_posDiag hd hqo)
  have h2 : Z.Countable := by
    have hiso : {x ∈ Z | nhdsWithin x (Z ∩ Set.Ioi x) = ⊥}.Countable :=
      countable_setOfPred_isolated_right_within
    refine hiso.mono fun z hz => ?_
    refine And.intro hz ?_
    by_contra hne
    have hnb : (nhdsWithin z (Z ∩ Set.Ioi z)).NeBot := ⟨hne⟩
    refine (show (0 : ℝ) < M.marg z from hR.types z hz.1).ne' (marg_eq_zero ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)] with s hs0 hsz
    have hs0' : s ≠ 0 := hs0
    have hsz' : s ≠ z := hsz
    rcases lt_or_gt_of_ne hs0' with h0 | h0
    · refine (lintegral_congr fun w => ?_).trans lintegral_zero
      refine ENNReal.ofReal_eq_zero.2 (le_of_eq (M.f_zero _ fun h => ?_))
      exact absurd (cons_mem_cube.1 (cons_mem_cube.1 h).2).1.1 (not_le.2 h0)
    rcases lt_or_gt_of_ne hsz' with h | h
    · exact le_antisymm ((pairE_swap_le h.le).trans (h1 z hz s h0 h).le) bot_le
    · obtain ⟨z', hz', hz's⟩ : ∃ z' ∈ Z ∩ Set.Ioi z, z' < s :=
        ((eventually_mem_nhdsWithin (a := z) (s := Z ∩ Set.Ioi z)).and
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))).exists
      have hzz' : z < z' := hz'.2
      have h3 := M.pairE_mul_le z' z' z s
      rw [sup_eq_left.2 hzz'.le, inf_eq_right.2 hzz'.le, inf_eq_left.2 hz's.le,
        h1 z' hz'.1 z hz.1.1 hzz', mul_zero] at h3
      exact (mul_eq_zero.1 (le_antisymm h3 bot_le)).resolve_left
        (pairE_ne_zero_of_posDiag hd hz'.1.1)
  have h3 : ∀ᵐ z, ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω → M.pairE q z ≠ ⊤ := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport M.ω
    · exact (SymmetricModel.ae_pairE_ne_top (hR.types q hq)).mono fun z hz _ => hz
    · exact .of_forall fun z h => absurd h hq
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2.measure_zero volume), h3] with z hz hf hzo
  by_contra hcon
  push Not at hcon
  refine hz ⟨hzo, fun q hq hqz => ?_⟩
  have := hcon q hq hqz
  rw [M.pairMass_eq_toReal] at this
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm this ENNReal.toReal_nonneg)).resolve_right
    (hf q hq)

/-- **The growth of `G(x | z)` above the diagonal.** For almost every `z` in `(0, ω)` there is a
function `φ` with `φ(x) → g(z | z)` as `x ↓ z`, such that `φ(x) (x - z) ≤ G(x | z) - G(z | z)` for
all `x > z`. No continuity is assumed. -/
theorem ae_diag_growth (hR : M.FirstPriceRegular) :
    ∀ᵐ z, z ∈ openSupport M.ω → ∃ φ : ℝ → ℝ,
      Tendsto φ (nhdsWithin z (Set.Ioi z)) (nhds (M.highestDensity z z)) ∧
        ∀ x, z < x → φ x * (x - z) ≤ M.highestCdf z x - M.highestCdf z z := by
  have hL : ∀ᵐ z, ∀ q : ℚ, (q : ℝ) ∈ openSupport M.ω →
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, M.pairMass q s) (M.pairMass q z) z := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport M.ω
    · have := LocallyIntegrable.ae_hasDerivAt_integral
        (SymmetricModel.integrable_pairMass (hR.types q hq)).locallyIntegrable
      exact this.mono fun z hz _ => hz 0
    · exact .of_forall fun z h => absurd h hq
  filter_upwards [ae_exists_lower hR, hL] with z h1 h2 hz
  obtain ⟨q, hq, hqz, hpos⟩ := h1 hz
  have hzt := hR.types z hz
  have hm : 0 < M.marg z := hzt
  have hqi := SymmetricModel.integrable_pairMass (hR.types q hq)
  have hzi := SymmetricModel.integrable_pairMass hzt
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, M.pairMass q s
  refine ⟨fun x => M.highestDensity z z / M.pairMass q z * slope F z x, ?_, fun x hx => ?_⟩
  · have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      (h2 q hq).hasDerivWithinAt
    have h4 := h3.const_mul (M.highestDensity z z / M.pairMass q z)
    rwa [div_mul_cancel₀ _ hpos.ne'] at h4
  · have hxz : 0 < x - z := sub_pos.2 hx
    have e1 : slope F z x * (x - z) = ∫ s in z..x, M.pairMass q s := by
      rw [slope_def_field, div_mul_cancel₀ _ hxz.ne']
      exact intervalIntegral.integral_interval_sub_left hqi.intervalIntegrable
        hqi.intervalIntegrable
    have hgi := SymmetricModel.integrable_highestDensity hzt
    have e2 : M.highestCdf z x - M.highestCdf z z = ∫ s in z..x, M.highestDensity z s := by
      rw [SymmetricModel.highestCdf_eq_interval hzt (hz.1.trans hx).le,
        SymmetricModel.highestCdf_eq_interval hzt hz.1.le]
      exact intervalIntegral.integral_interval_sub_left hgi.intervalIntegrable
        hgi.intervalIntegrable
    rw [mul_assoc, e1, e2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hx.le (hqi.intervalIntegrable.const_mul _)
      hgi.intervalIntegrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (SymmetricModel.ae_pairE_ne_top hzt)] with s hs hf
    have h3 := M.pairE_mul_le z z q s
    rw [sup_eq_left.2 hqz.le, sup_eq_right.2 hs.1, inf_eq_right.2 hqz.le, inf_eq_left.2 hs.1] at h3
    have hqf : M.pairE q z ≠ ⊤ := fun h => by
      rw [M.pairMass_eq_toReal, h] at hpos; simp at hpos
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf hqf) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← M.pairMass_eq_toReal, ← M.pairMass_eq_toReal,
      ← M.pairMass_eq_toReal, ← M.pairMass_eq_toReal] at h4
    simp only [SymmetricModel.highestDensity]
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hm hpos) hm]
    have hk : (0 : ℝ) ≤ (k + 1) * M.marg z := by positivity
    calc _ = (k + 1) * M.marg z * (M.pairMass z z * M.pairMass q s) := by ring
      _ ≤ (k + 1) * M.marg z * (M.pairMass z s * M.pairMass q z) := mul_le_mul_of_nonneg_left h4 hk
      _ = _ := by ring

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linkage without differentiability: the first-price auction is the lowest

Krishna, *Auction Theory*, §7.1 (pp. 107-108), applies Proposition 7.1 to the first-price auction,
whose expected price `W^I(z, x) = β^I(z)` does not depend on the true signal, `W₂^I = 0`. For this
comparison no differentiability is needed, and no condition at the signal `0`.

* `firstPriceBid_le_price`: let `W(z, x) ≥ 0` be the expected price on winning of a type `x` who
  acts like `z`, let choosing `z = x` be optimal, and let `W(z, x)` be nondecreasing in `x`. Then
  `W(x, x) ≥ β^I(x)` for every `0 < x < ω`.
* `firstPrice_revenue_le`: hence every auction in which only the winner pays, and whose expected
  price is nondecreasing in the true signal, has at least the revenue of the first-price auction.
* `integral_le_payment`: the companion for expected payments `M(z, x)` nondecreasing in `x`:
  `M(x, x) ≥ ∫₀ˣ v(y, y) g(y | y) dy`, the payment in the all-pay auction (§7.3).
* `price_growth`, `payment_growth`: what the incentive constraints and the linkage give for two
  signals `z < x`; they replace the first-order conditions.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Two facts about monotone functions -/

/-- A nondecreasing function whose derivative, where it exists, is almost everywhere at least
`e ≥ 0` grows at least by the integral of `e`. -/
theorem integral_le_of_growth {ω : EReal} {n e : ℝ → ℝ} (hn : MonotoneOn n (openSupport ω))
    (he : Measurable e) (he0 : ∀ z ∈ openSupport ω, 0 ≤ e z)
    (hd : ∀ᵐ z, z ∈ openSupport ω → ∀ d, HasDerivAt n d z → e z ≤ d) {a b : ℝ}
    (ha : a ∈ openSupport ω) (hab : a ≤ b) (hb : b ∈ openSupport ω) :
    IntervalIntegrable e volume a b ∧ ∫ z in a..b, e z ≤ n b - n a := by
  have hsub : Set.Icc a b ⊆ openSupport ω := fun z hz =>
    ⟨ha.1.trans_le hz.1, lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2⟩
  have hm : MonotoneOn n (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact hn.mono hsub
  have hi := hm.intervalIntegrable_deriv
  have hle : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)), 0 ≤ e z ∧ e z ≤ deriv n z := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hn.ae_differentiableWithinAt_of_mem, hd] with z h1 h2 hz
    have hzo := hsub hz
    have h3 := (h1 hzo).differentiableAt ((isOpen_openSupport ω).mem_nhds hzo)
    exact ⟨he0 z hzo, h2 hzo _ h3.hasDerivAt⟩
  have hie : IntervalIntegrable e volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hi ⊢
    refine hi.mono' he.aestronglyMeasurable (hle.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  refine ⟨hie, (intervalIntegral.integral_mono_ae_restrict hab hie hi
    (hle.mono fun z hz => hz.2)).trans ?_⟩
  have h4 := hm.intervalIntegral_deriv_mem_uIcc
  rw [Set.uIcc_of_le (sub_nonneg.2 (hn ha hb hab))] at h4
  exact h4.2

/-- **Comparison with the differential equation `β' = r (V - β)`.** Let `V ≥ 0` be nondecreasing.
If `m ≥ 0` is nondecreasing and `m' ≥ r (V - m)` almost everywhere where `m` is differentiable,
then `m` is at least the solution `β(x) = ∫₀ˣ V dL(· | x)`. -/
theorem rateBid_le_of_growth {ω : EReal} {C : Set ℝ} {r V m : ℝ → ℝ} (hr : IsRate C r)
    (hoC : openSupport ω ⊆ C) (hV : MonotoneOn V C) (hV0 : ∀ y ∈ C, 0 ≤ V y)
    (hm : MonotoneOn m (openSupport ω))
    (hm0 : ∀ y ∈ openSupport ω, 0 ≤ m y)
    (hd : ∀ᵐ z, z ∈ openSupport ω → ∀ d, HasDerivAt m d z → r z * (V z - m z) ≤ d) {b : ℝ}
    (hb : b ∈ openSupport ω) : rateBid r V b ≤ m b := by
  have hbC := hoC hb
  -- the measurable version of the density
  have hmono : ∀ {s t : ℝ}, s ∈ openSupport ω → s ≤ t → t ≤ b → t ∈ openSupport ω :=
    fun hs h1 h2 => ⟨hs.1.trans_le h1, lt_of_le_of_lt (by exact_mod_cast h2) hb.2⟩
  have key : ∀ a ∈ Set.Ioo 0 b, rateBid r V b ≤ rateKernel r a b * V b + m b := by
    intro a ha
    have hao : a ∈ openSupport ω := mem_open_of_lt ha.1 ha.2 (openSupport_subset_closedSupport _ hb)
    have haC := hoC hao
    have hsub : Set.uIcc a b ⊆ openSupport ω := by
      rw [Set.uIcc_of_le ha.2.le]; exact fun z hz => hmono hao hz.1 hz.2
    set F : ℝ → ℝ := fun y => rateKernel r y b * m y
    have hFm : MonotoneOn F (Set.uIcc a b) := fun s hs t ht hst => by
      have hs' := hsub hs
      have ht' := hsub ht
      rw [Set.uIcc_of_le ha.2.le] at ht
      exact mul_le_mul (hr.kernel_mono hs'.1 hst ht.2 hbC) (hm hs' ht' hst) (hm0 s hs')
        (rateKernel_pos _ _ _).le
    have hi := hFm.intervalIntegrable_deriv
    have hint : IntervalIntegrable (fun s => V s * (r s * rateKernel r s b)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact (hr.integrableOn_bid hV hV0 (ha.1.trans ha.2) hbC).mono_set
        (Set.Ioc_subset_Ioc_left ha.1.le)
    have hle : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)),
        V z * (r z * rateKernel r z b) ≤ deriv F z := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hm.ae_differentiableWithinAt_of_mem, hd,
        (hr.kernel_ac ha.1 ha.2.le le_rfl hbC).2] with z h1 h2 h3 hz
      rw [← Set.uIcc_of_le ha.2.le] at hz
      have hzo := hsub hz
      have h4 := ((h1 hzo).differentiableAt ((isOpen_openSupport ω).mem_nhds hzo)).hasDerivAt
      have h5 : HasDerivAt F _ z := (h3 hz).mul h4
      rw [h5.deriv]
      have h6 := mul_le_mul_of_nonneg_left (h2 hzo _ h4) (rateKernel_pos r z b).le
      linarith
    have h7 := intervalIntegral.integral_mono_ae_restrict ha.2.le hint hi hle
    have h8 := hFm.intervalIntegral_deriv_mem_uIcc
    rw [Set.uIcc_of_le (sub_nonneg.2 (hFm Set.left_mem_uIcc Set.right_mem_uIcc ha.2.le))] at h8
    have e1 : rateBid r V b = rateKernel r a b * rateBid r V a +
        ∫ s in a..b, V s * (r s * rateKernel r s b) := by
      rw [hr.rateBid_eq hV hV0 ha.1 ha.2.le hbC, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 := (hsub hs).1
      have := hr.kernel_mul hs0 ha.1 (ha.1.trans ha.2) (hoC (hsub hs)) haC hbC
      change rateKernel r a b * (V s * r s * Real.exp (∫ t in a..s, r t)) = _
      rw [← this, show rateKernel r s a = Real.exp (∫ t in a..s, r t) by
        rw [rateKernel, intervalIntegral.integral_symm, neg_neg]]
      ring
    have h9 : rateBid r V a ≤ V b := (hr.rateBid_le hV hV0 haC).trans (hV haC hbC ha.2.le)
    have h10 : F b = m b := by simp only [F, rateKernel_self, one_mul]
    have h11 : 0 ≤ F a := mul_nonneg (rateKernel_pos _ _ _).le (hm0 a hao)
    have h12 := mul_le_mul_of_nonneg_left h9 (rateKernel_pos r a b).le
    rw [e1]
    linarith [h8.2]
  have hlim := ((hr.tendsto_kernel hb.1 hbC).mul_const (V b)).add_const (m b)
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha using key a ha)

/-- The integral over `(a, x]` tends to the integral over `(0, x]` as `a → 0`. -/
theorem tendsto_integral_left {e : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hi : IntegrableOn e (Set.Ioc 0 x))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (nhds 0)) (hm : ∀ j, a j ∈ Set.Icc 0 x) :
    Tendsto (fun j => ∫ z in (a j)..x, e z) atTop (nhds (∫ z in Set.Ioc 0 x, e z)) := by
  rw [← intervalIntegral.integral_of_le hx]
  have hi' : IntegrableOn e (Set.uIcc 0 x) := by
    rwa [Set.uIcc_of_le hx, integrableOn_Icc_iff_integrableOn_Ioc]
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi' 0 Set.left_mem_uIcc
  refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ha, .of_forall fun j => ?_⟩)
  rw [Set.uIcc_of_le hx]
  exact hm j

/-! ### The incentive constraints for two signals -/

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- For `z < x`, the event `z < Y₁ ≤ x` is worth at least `v(z, z)` to the type `z`. -/
theorem winValue_growth (hv : M.IsReducedValue v) {z x : ℝ} (hz : z ∈ M.types)
    (hzx : z ≤ x) :
    v z z * (M.highestCdf z x - M.highestCdf z z) ≤ winValue M v x z - winValue M v z z := by
  have hzc := M.types_subset hz
  have hi := (SymmetricModel.integrable_v hv hz).1
  have e1 : winValue M v x z - winValue M v z z = ∫ s in Set.Ioc z x, v z s ∂(M.highestLaw z) := by
    have h := setIntegral_union (μ := M.highestLaw z) (f := v z) (Set.Ioc_disjoint_Ioc_of_le
      (a := (0 : ℝ)) (d := x) (le_refl z)) measurableSet_Ioc hi.integrableOn hi.integrableOn
    rw [Set.Ioc_union_Ioc_eq_Ioc hzc.1 hzx] at h
    unfold winValue
    linarith
  have := M.isProbabilityMeasure_highestLaw hz
  have e2 : M.highestCdf z x - M.highestCdf z z = (M.highestLaw z).real (Set.Ioc z x) := by
    unfold SymmetricModel.highestCdf
    rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 hzx) measurableSet_Iic]
  rw [e1, e2, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict (integrable_const _).integrableOn hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (M.ae_highestLaw hz)] with s hs hs'
  exact hv.mono z hzc z hzc z hzc s hs'.1 le_rfl hs.1.le

/-- **Growth of the expected payment.** If acting truthfully is optimal and the payment `N(x, ·)` is
nondecreasing in the true signal, then `N(x, x) ≥ N(z, z) + v(z, z) (G(x | z) - G(z | z))` for
`z ≤ x`. -/
theorem payment_growth {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v) {z x : ℝ}
    (hz : z ∈ M.types) (hx : x ∈ closedSupport M.ω) (hzx : z ≤ x) (hN : N x z ≤ N x x) :
    N z z + v z z * (M.highestCdf z x - M.highestCdf z z) ≤ N x x := by
  have h1 := h z hz x hx
  have h2 := winValue_growth hv hz hzx
  linarith

/-- **Growth of the expected price on winning**: for `z ≤ x`, `W(x, x)` is at least the average of
`W(z, z)` and `v(z, z)` with the weights `G(z | z) / G(x | z)` and `1 - G(z | z) / G(x | z)`. -/
theorem price_growth {W : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {z x : ℝ}
    (h1 : winValue M v x z - M.highestCdf z x * W x z ≤
      winValue M v z z - M.highestCdf z z * W z z) (hz : z ∈ M.types)
    (hzx : z ≤ x) (hG : 0 < M.highestCdf z z) (hW : W x z ≤ W x x) :
    W z z + (v z z - W z z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤
      W x x := by
  have h2 := winValue_growth hv hz hzx
  have h3 : 0 < M.highestCdf z x := hG.trans_le (SymmetricModel.highestCdf_mono hz hzx)
  have h4 : W z z + (v z z - W z z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤
      W x z := by
    rw [← sub_nonneg]
    have e : W x z - (W z z + (v z z - W z z) *
        ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x)) =
        (M.highestCdf z x * W x z - M.highestCdf z z * W z z -
          v z z * (M.highestCdf z x - M.highestCdf z z)) / M.highestCdf z x := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) h3.le
  exact h4.trans hW

/-! ### Measurability on the diagonal -/

theorem measurable_marg (M : SymmetricModel k) : Measurable M.marg := by
  have h : Measurable fun a : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons a.1 a.2) :=
    M.f_meas.comp (measurable_fin_cons (k + 1))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurable_pairE_uncurry (M : SymmetricModel k) :
    Measurable fun p : ℝ × ℝ => M.pairE p.1 p.2 := by
  have hc : Measurable fun a : (ℝ × ℝ) × (Fin k → ℝ) =>
      (Fin.cons a.1.1 (Fin.cons a.1.2 a.2 : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hs : MeasurableSet {a : (ℝ × ℝ) × (Fin k → ℝ) | a.2 ≤ fun _ => a.1.2} :=
    measurableSet_le measurable_snd
      (Measurable.of_eval fun _ => measurable_snd.comp measurable_fst)
  have h := ((M.measurable_fE.comp hc).indicator hs).lintegral_prod_right' (ν := volume)
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  rw [SymmetricModel.pairE, ← lintegral_indicator measurableSet_Iic]
  rfl

theorem measurable_density_diag (M : SymmetricModel k) :
    Measurable fun y => M.highestDensity y y := by
  have h : Measurable fun y => M.pairMass y y := by
    simp only [M.pairMass_eq_toReal]
    exact ((measurable_pairE_uncurry M).comp (measurable_id.prodMk measurable_id)).ennreal_toReal
  exact (h.const_mul _).div (measurable_marg M)

/-! ### The linkage principle against the first-price auction -/

/-- `G(x | z) → G(z | z)` as `x → z`. -/
theorem tendsto_highestCdf_diag {z : ℝ} (hz : z ∈ M.types) (hz0 : 0 < z) :
    Tendsto (fun x => M.highestCdf z x) (nhds z) (nhds (M.highestCdf z z)) := by
  have hi := SymmetricModel.integrable_highestDensity hz
  have h : Continuous fun x => ∫ s in (0 : ℝ)..x, M.highestDensity z s :=
    intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0
  have h1 := h.tendsto z
  rw [← SymmetricModel.highestCdf_eq_interval hz hz0.le] at h1
  refine h1.congr' ?_
  filter_upwards [lt_mem_nhds hz0] with x hx using
    (SymmetricModel.highestCdf_eq_interval hz hx.le).symm

/-- **The linkage principle against the first-price auction** (Krishna, pp. 106-108). Let
`W(z, x) ≥ 0` be the expected price, conditional on winning, of a type `x` who acts like `z`. If
acting truthfully is optimal and `W(z, x)` is nondecreasing in the true signal `x` (only
`W(x, z) ≤ W(x, x)` for `z ≤ x` is used), then `W(x, x) ≥ β^I(x)` for all
`0 < x < ω`. No differentiability, no continuity, and no condition at the signal `0` are needed. -/
theorem firstPriceBid_le_price {W : ℝ → ℝ → ℝ}
    (h : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      winValue M v x z - M.highestCdf z x * W x z ≤ winValue M v z z - M.highestCdf z z * W z z)
    (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ W x x)
    (hW : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x → W x z ≤ W x x) :
    ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ W x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hdiag : MonotoneOn (fun y => v y y) (closedSupport M.ω) := hv.monotoneOn_diag
  set m : ℝ → ℝ := fun x => min (W x x) (v x x) with hm
  -- the two-signal inequality for `m`
  have hstep : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      0 ≤ (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x ∧
      m z + (v z z - m z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤ m x := by
    intro z hz x hx hzx
    have hzt := hR.types z hz
    have hG := hR.cdf_pos z hz
    have h1 := SymmetricModel.highestCdf_mono hzt hzx
    have h3 := price_growth hv (h z hz x hx hzx) hzt hzx hG (hW z hz x hx hzx)
    set q := (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 h1) (hG.trans_le h1).le
    have hq1 : q ≤ 1 := (div_le_one (hG.trans_le h1)).2 (by linarith)
    have h4 : m z ≤ W z z := min_le_left _ _
    have h5 : m z ≤ v z z := min_le_right _ _
    refine ⟨hq0, le_min ?_ ?_⟩
    · nlinarith
    · exact le_trans (by nlinarith) (hdiag (hoc hz) (hoc hx) hzx)
  have hmono : MonotoneOn m (openSupport M.ω) := fun z hz x hx hzx => by
    obtain ⟨h1, h2⟩ := hstep z hz x hx hzx
    have h5 : m z ≤ v z z := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 h5) h1]
  have hd : ∀ᵐ z, z ∈ openSupport M.ω → ∀ d, HasDerivAt m d z →
      M.hazard z * (v z z - m z) ≤ d := by
    filter_upwards [ae_diag_growth hR] with z hφ hz d hdz
    obtain ⟨φ, hφ1, hφ2⟩ := hφ hz
    have hzt := hR.types z hz
    have hG := hR.cdf_pos z hz
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      hdz.hasDerivWithinAt
    have h2 := (hφ1.div ((tendsto_highestCdf_diag hzt hz.1).mono_left nhdsWithin_le_nhds)
      hG.ne').mul_const (v z z - m z)
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hz)] with x hx hxo
    have hzx : z < x := hx
    obtain ⟨-, h3⟩ := hstep z hz x hxo hzx.le
    have hGx : 0 < M.highestCdf z x := hG.trans_le (SymmetricModel.highestCdf_mono hzt hzx.le)
    have h4 := hφ2 x hzx
    have h5 : 0 ≤ v z z - m z := sub_nonneg.2 (min_le_right _ _)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hzx)]
    have h6 : φ x / M.highestCdf z x * (x - z) ≤
        (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h4 hGx.le
    have h7 := mul_le_mul_of_nonneg_left h6 h5
    calc _ = (v z z - m z) * (φ x / M.highestCdf z x * (x - z)) := by
          simp only [Pi.div_apply]; ring
      _ ≤ m x - m z := by linarith
  intro x hx
  have hxd := SymmetricModel.mem_bidDomain_of_types hR (hR.types x hx)
  rw [SymmetricModel.firstPriceBid_eq_rateBid hxd]
  refine (rateBid_le_of_growth (ω := M.ω) hR.isRate
    (fun y hy => SymmetricModel.mem_bidDomain_of_types hR (hR.types y hy))
    (hdiag.mono SymmetricModel.bidDomain_subset)
    (fun y hy => hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)) hmono
    (fun y hy => le_min (hW0 y hy) (hv.diag_nonneg y (hoc hy))) hd hx).trans (min_le_left _ _)

/-- **Every auction with nondecreasing linkage is at least as good as the first-price auction**
(Krishna, pp. 107-108): let `A` be an auction in which only the winner pays, `β` a symmetric and
increasing equilibrium of `A`, and let the expected price `W^A(z, x)` be nonnegative and
nondecreasing in `x`. Then the first-price auction yields at most the expected revenue of `A`, and
in `A` every type expects to pay at least the first-price bid on winning. -/
theorem firstPrice_revenue_le {A : Format (Fin (k + 2))} {β : ℝ → ℝ} (hA : IsIncreasingEq M A β)
    (hI : IsIncreasingEq M (firstPrice _ 0) (M.firstPriceBid v)) (pA : ∀ b i, A.payLose b i = 0)
    (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hW0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x)
    (hW : ∀ i, ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      winPrice M A β i x z ≤ winPrice M A β i x x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue A β ∧
      ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x := by
  have e := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pA hA.strict hA.sold hx hz i
  have key : ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x := fun i =>
    firstPriceBid_le_price (fun x hxo z hzo _ => by
      have hx := hR.types x hxo
      have hz := openSupport_subset_closedSupport _ hzo
      have := hA.incentive hv i hx hz
      rwa [e i hx hz, e i hx (M.types_subset hx)] at this) hv hR (hW0 i) (hW i)
  refine ⟨expRevenue_mono hA hI fun i x hx hxo => ?_, key⟩
  have hxc := M.types_subset hx
  have hG := hR.cdf_pos x hxo
  rw [e i hx hxc, mimicPay_eq_mul_winPrice (fun _ _ => rfl) hI.strict hI.sold hx hxc i]
  refine mul_le_mul_of_nonneg_left ?_ hG.le
  have : winPrice M (firstPrice _ 0) (M.firstPriceBid v) i x x = M.firstPriceBid v x := by
    rw [winPrice, winning_probability hx i x]
    simp only [firstPrice, Function.update_self]
    rw [setIntegral_const, winning_probability hx i x, smul_eq_mul, mul_div_cancel_left₀ _ hG.ne']
  rw [this]
  exact key i x hxo

/-- **The companion for expected payments** (Krishna, p. 110): let `N(z, x) ≥ 0` be the expected
payment of a type `x` who acts like `z`. If acting truthfully is optimal and `N(z, x)` is
nondecreasing in the true signal (only `N(x, z) ≤ N(x, x)` for `z ≤ x` is used), then
`N(x, x) ≥ ∫₀ˣ v(y, y) g(y | y) dy`, the bid in the all-pay auction. In particular this
integral is finite. -/
theorem integral_le_payment {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hN0 : ∀ x ∈ openSupport M.ω, 0 ≤ N x x)
    (hN : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x → N x z ≤ N x x)
    {x : ℝ} (hx : x ∈ openSupport M.ω) :
    IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
      ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ N x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hsub : ∀ {a : ℝ}, 0 < a → a ≤ x → a ∈ openSupport M.ω := fun h1 h2 =>
    ⟨h1, lt_of_le_of_lt (by exact_mod_cast h2) hx.2⟩
  set n : ℝ → ℝ := fun y => N y y with hn
  set e : ℝ → ℝ := fun y => (closedSupport M.ω).indicator (fun y => v y y) y *
    M.highestDensity y y with he
  have hem : Measurable e := (measurable_indicator_of_monotoneOn
    hv.monotoneOn_diag).mul (measurable_density_diag M)
  have ee : ∀ y ∈ openSupport M.ω, e y = v y y * M.highestDensity y y := fun y hy => by
    simp only [he, Set.indicator_of_mem (hoc hy)]
  have hg0 : ∀ y ∈ openSupport M.ω, 0 ≤ M.highestDensity y y := fun y hy =>
    SymmetricModel.highestDensity_nonneg (hR.types y hy) y
  have he0 : ∀ y ∈ openSupport M.ω, 0 ≤ e y := fun y hy => by
    rw [ee y hy]; exact mul_nonneg (hv.diag_nonneg y (hoc hy)) (hg0 y hy)
  have hstep : ∀ z ∈ openSupport M.ω, ∀ y ∈ openSupport M.ω, z ≤ y →
      n z + v z z * (M.highestCdf z y - M.highestCdf z z) ≤ n y := fun z hz y hy hzy =>
    payment_growth h hv (hR.types z hz) (hoc hy) hzy (hN z hz y hy hzy)
  have hmono : MonotoneOn n (openSupport M.ω) := fun z hz y hy hzy => by
    have h1 := hstep z hz y hy hzy
    have h2 := SymmetricModel.highestCdf_mono (hR.types z hz) hzy
    nlinarith [mul_nonneg (hv.diag_nonneg z (hoc hz)) (sub_nonneg.2 h2)]
  have hd : ∀ᵐ z, z ∈ openSupport M.ω → ∀ d, HasDerivAt n d z → e z ≤ d := by
    filter_upwards [ae_diag_growth hR] with z hφ hz d hdz
    obtain ⟨φ, hφ1, hφ2⟩ := hφ hz
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      hdz.hasDerivWithinAt
    rw [ee z hz]
    refine le_of_tendsto_of_tendsto (hφ1.const_mul (v z z)) h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hz)] with y hy hyo
    have hzy : z < y := hy
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hzy), mul_assoc]
    have h3 := mul_le_mul_of_nonneg_left (hφ2 y hzy) (hv.diag_nonneg z (hoc hz))
    linarith [hstep z hz y hyo hzy.le]
  -- the bound on `[a, x]`, then `a → 0`
  have key : ∀ a ∈ Set.Ioc 0 x, IntervalIntegrable e volume a x ∧ ∫ z in a..x, e z ≤ n x :=
    fun a ha => by
      have hao := hsub ha.1 ha.2
      obtain ⟨h1, h2⟩ := integral_le_of_growth hmono hem he0 hd hao ha.2 hx
      exact ⟨h1, h2.trans (sub_le_self _ (hN0 a hao))⟩
  have hseq := IsRate.tendsto_div_nat hx.1
  have hmem : ∀ j : ℕ, x / (j + 1) ∈ Set.Ioc 0 x := fun j =>
    ⟨by have := hx.1; positivity, div_le_self hx.1.le (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])⟩
  have hint : IntegrableOn e (Set.Ioc 0 x) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop) (I := n x)
      (a := fun j : ℕ => x / (j + 1)) (fun j => ?_) (tendsto_nhdsWithin_iff.1 hseq).1
      (.of_forall fun j => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmem j).2).1 (key _ (hmem j)).1
    · refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_))
        ((intervalIntegral.integral_of_le (hmem j).2).symm.trans_le (key _ (hmem j)).2)
      exact Real.norm_of_nonneg (he0 z (hsub ((hmem j).1.trans hz.1) hz.2))
  have hcongr : Set.EqOn e (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) := fun y hy =>
    ee y (hsub hy.1 hy.2)
  refine ⟨hint.congr_fun hcongr measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hcongr]
  exact le_of_tendsto (tendsto_integral_left hx.1.le hint (tendsto_nhdsWithin_iff.1 hseq).1
    fun j => ⟨(hmem j).1.le, (hmem j).2⟩) (.of_forall fun j => (key _ (hmem j)).2)

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Which auctions satisfy the hypotheses of the linkage principle

Krishna, *Auction Theory*, §7.1 (pp. 107-108).

* `isIncreasingEq_of_bounds`: a symmetric and increasing equilibrium of any sealed-bid auction in
  which nobody pays more than his bid has finite expected payments; finiteness of the expected
  revenue is a consequence of the incentive constraints.
* `winPrice_linkage`: the linkage `W(z, x)` nondecreasing in `x`, for every auction in which only
  the winner pays and his payment is nondecreasing in the rivals' bids. This uses affiliation.
* `winPrice_tendsto_zero`: condition (2) of Proposition 7.1, as a limit, for every auction in which
  only the winner pays, if `v(x, x) → 0`.
* `winPrice_firstPrice`, `winPrice_secondPrice`: `W^I(z, x) = β^I(z)` and
  `W^II(z, x) = E[β^II(Y₁) | X₁ = x, Y₁ < z]`.
* `claim_7_secondPrice_firstPrice`: Proposition 6.5 again, from the linkage principle.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-! ### Finite expected payments -/

/-- The payments are measurable functions of the signals when the others follow `β`. -/
theorem aestronglyMeasurable_payment (hA : A.IsMeasurable) (hβ : MonotoneOn β (closedSupport M.ω))
    {μ : Measure (Fin (k + 2) → ℝ)} (hμ : ∀ᵐ y ∂μ, y ∈ cube (k + 2) M.ω) (i : Fin (k + 2))
    (b : ℝ) :
    AEStronglyMeasurable (fun y => A.payment (Function.update (fun j => β (y j)) i b) i) μ ∧
      AEStronglyMeasurable (fun y => A.payment (fun j => β (y j)) i) μ := by
  have hB := measurable_indicator_of_monotoneOn hβ
  set B := (closedSupport M.ω).indicator β
  have h1 : Measurable fun y : Fin (k + 2) → ℝ => fun j => B (y j) :=
    Measurable.of_eval fun j => hB.comp (measurable_pi_apply j)
  have h2 : Measurable fun y : Fin (k + 2) → ℝ => Function.update (fun j => B (y j)) i b := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact hB.comp (measurable_pi_apply j)
  have e : ∀ y ∈ cube (k + 2) M.ω, (fun j => B (y j)) = fun j => β (y j) := fun y hy => by
    funext j; exact Set.indicator_of_mem (mem_cube.1 hy j) β
  constructor
  · refine ((hA.payment i).comp h2).aestronglyMeasurable.congr ?_
    filter_upwards [hμ] with y hy
    simp only [Function.comp_apply, e y hy]
  · refine ((hA.payment i).comp h1).aestronglyMeasurable.congr ?_
    filter_upwards [hμ] with y hy
    simp only [Function.comp_apply, e y hy]

theorem integrable_val_law (M : SymmetricModel k) (i : Fin (k + 2)) :
    Integrable (M.val i) M.law :=
  (M.measurePreserving_ownFirst i).integrable_comp_of_integrable SymmetricModel.integrable_u_law

theorem winValue_bounds (hv : M.IsReducedValue v) {x z : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) :
    0 ≤ winValue M v z x ∧ winValue M v z x ≤ ∫ y, M.val i y ∂(M.signals.post i x) := by
  have hxc := M.types_subset hx
  have h0 : ∀ᵐ s ∂(M.highestLaw x), 0 ≤ v x s :=
    (M.ae_highestLaw hx).mono fun s hs => hv.nonneg hxc hs.1
  obtain ⟨hi, he⟩ := SymmetricModel.integrable_v hv hx
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae h0), ?_⟩
  rw [show (∫ y, M.val i y ∂(M.signals.post i x)) = _ from M.integral_post hx i M.u, ← he]
  exact setIntegral_le_integral hi h0

/-- **The hypotheses on expected payments hold in general.** Let `β` be a symmetric equilibrium that
is nonnegative and strictly increasing on `[0, ω]`, of an auction in which every bidder pays
between zero and his own bid. Then the expected payments and the expected revenue are finite. -/
theorem isIncreasingEq_of_bounds (hA : A.IsMeasurable)
    (hp : ∀ b : Fin (k + 2) → ℝ, (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ A.payment b i ∧ A.payment b i ≤ b i)
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s)
    (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s) (hE : M.IsSymmetricEq A β) :
    IsIncreasingEq M A β := by
  have h0c := M.zero_mem_closedSupport
  have hb : ∀ i, ∀ y ∈ cube (k + 2) M.ω, ∀ z ∈ closedSupport M.ω,
      0 ≤ A.payment (Function.update (fun j => β (y j)) i (β z)) i ∧
        A.payment (Function.update (fun j => β (y j)) i (β z)) i ≤ β z := by
    intro i y hy z hz
    have h := hp (Function.update (fun j => β (y j)) i (β z)) (fun j => ?_) i
    · rwa [Function.update_self] at h
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hβ0 z hz
      · rw [Function.update_of_ne hj]; exact hβ0 _ (mem_cube.1 hy j)
  have hpi : ∀ i, ∀ x ∈ M.types, ∀ z ∈ closedSupport M.ω,
      Integrable (fun y => A.payment (Function.update (fun j => β (y j)) i (β z)) i)
        (M.signals.post i x) := by
    intro i x hx z hz
    have := (M.signals.post_spec i).markov
    refine Integrable.of_bound (aestronglyMeasurable_payment hA hβ.monotoneOn
      (M.ae_post_mem_cube hx i) i (β z)).1 (β z) ?_
    filter_upwards [M.ae_post_mem_cube hx i] with y hy
    obtain ⟨h1, h2⟩ := hb i y hy z hz
    rwa [Real.norm_of_nonneg h1]
  refine ⟨hβ, hr, hE, hpi, fun i => ?_⟩
  -- the expected revenue is bounded by the expected value
  have hv := M.isReducedValue_reducedValue
  have hle : ∀ x ∈ M.types, ∫ y, A.payment (fun j => β (y j)) i ∂(M.signals.post i x) ≤
      (∫ y, M.val i y ∂(M.signals.post i x)) + β 0 := by
    intro x hx
    have hxc := M.types_subset hx
    have h1 := hE i x hx (β 0)
    have h2 : (M.auction A).interim (fun _ => β) i x (β 0) ≤
        (M.auction A).interim (fun _ => β) i x (β x) := h1
    rw [interim_eq hv hβ hr hx h0c i (hpi i x hx 0 h0c),
      interim_eq hv hβ hr hx hxc i (hpi i x hx x hxc)] at h2
    have h3 := (winValue_bounds hv (z := 0) hx i).1
    have h4 := (winValue_bounds hv (z := x) hx i).2
    have h5 : mimicPay M A β i 0 x ≤ β 0 := by
      have := (M.signals.post_spec i).markov
      refine (integral_mono_ae (hpi i x hx 0 h0c) (integrable_const (β 0)) ?_).trans_eq (by simp)
      filter_upwards [M.ae_post_mem_cube hx i] with y hy using (hb i y hy 0 h0c).2
    rw [← IsIncreasingEq.mimicPay_self]
    linarith
  have hm := (aestronglyMeasurable_payment hA hβ.monotoneOn M.ae_law_mem_cube i 0).2
  have h0 : ∀ y ∈ cube (k + 2) M.ω, 0 ≤ A.payment (fun j => β (y j)) i := fun y hy =>
    (hp _ (fun j => hβ0 _ (mem_cube.1 hy j)) i).1
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (M.ae_law_mem_cube.mono h0)]
  have spec := M.signals.post_spec i
  have hK := spec.markov
  have hav : (M.law.map fun x => x i).bind (M.signals.post i) = M.law := spec.average
  have hval := spec.integral_eq (h := M.val i) (integrable_val_law M i)
  have hmaj : Integrable (fun x => (∫ y, M.val i y ∂(M.signals.post i x)) + β 0)
      (M.law.map fun x => x i) := by
    have := M.isProbabilityMeasure_law
    have : IsProbabilityMeasure (M.law.map fun x => x i) :=
      (M.law.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
    exact Integrable.add (μ := M.law.map fun x => x i) hval.1 (integrable_const (β 0))
  calc ∫⁻ y, ENNReal.ofReal (A.payment (fun j => β (y j)) i) ∂M.law
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A.payment (fun j => β (y j)) i) ∂(M.signals.post i x)
          ∂(M.law.map fun x => x i) := by
        conv_lhs => rw [← hav]
        refine Measure.lintegral_bind (M.signals.post i).measurable.aemeasurable ?_
        rw [hav]
        exact hm.aemeasurable.ennreal_ofReal
    _ ≤ ∫⁻ x, ENNReal.ofReal ((∫ y, M.val i y ∂(M.signals.post i x)) + β 0)
          ∂(M.law.map fun x => x i) := by
        refine lintegral_mono_ae ?_
        filter_upwards [M.ae_mem_types i] with x hx
        have hxc := M.types_subset hx
        have hi : Integrable (fun y => A.payment (fun j => β (y j)) i) (M.signals.post i x) := by
          refine (hpi i x hx x hxc).congr ?_
          filter_upwards [spec.own x] with y hy
          rw [show Function.update (fun j => β (y j)) i (β x) = fun j => β (y j) by
            rw [← hy]; exact Function.update_eq_self i fun j => β (y j)]
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          ((M.ae_post_mem_cube hx i).mono h0)]
        exact ENNReal.ofReal_le_ofReal (hle x hx)
    _ < ⊤ := hmaj.lintegral_lt_top

/-! ### Linkage of the expected price -/

/-- The profile in which bidder `i` has the signal `t` and the others have the signals `w`. -/
noncomputable def placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ :=
  fun j => (Fin.cons t w : Fin (k + 2) → ℝ) ((ownFirstPerm i).symm j)

theorem ownFirst_placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) :
    ownFirst i (placeOwn i t w) = Fin.cons t w := by
  rw [ownFirst_eq_comp]
  funext j
  simp only [placeOwn, Equiv.symm_apply_apply]

theorem highestRival_placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) :
    highestRival (placeOwn i t w) i = orderStat 1 w := by
  rw [← SymmetricModel.topOther_ownFirst, ownFirst_placeOwn, SymmetricModel.topOther_cons]

/-- The own signal enters the profile only at the place `i`. -/
theorem placeOwn_ne {i j : Fin (k + 2)} (h : j ≠ i) (t t' : ℝ) (w : Fin (k + 1) → ℝ) :
    placeOwn i t w j = placeOwn i t' w j := by
  unfold placeOwn
  have h0 : (ownFirstPerm i).symm j ≠ 0 := fun h' => h (by
    have h1 : j = ownFirstPerm i 0 := by rw [← h', Equiv.apply_symm_apply]
    rw [h1]; rfl)
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h0
  rw [← hl, Fin.cons_succ, Fin.cons_succ]

/-- Integrals over the event `Y₁ < z` given `X_i = x`, through the signals of the others. -/
theorem setIntegral_post {x : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) (z : ℝ)
    (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ y in {y | highestRival y i < z}, h y ∂(M.signals.post i x) =
      ∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < z}, h (placeOwn i x w) ∂(M.belief x) := by
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < z} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  rw [← integral_indicator (measurableSet_rival_lt i z), ← integral_indicator hS,
    M.integral_post' hx i]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change Set.indicator _ h (placeOwn i x w) = _
  simp only [Set.indicator, Set.mem_ofPred_eq, highestRival_placeOwn]

/-- Integrals against the belief over a set, through the joint density. -/
theorem setIntegral_belief {x : ℝ} (hx : x ∈ M.types) {S : Set (Fin (k + 1) → ℝ)}
    (hS : MeasurableSet S) (h : (Fin (k + 1) → ℝ) → ℝ) :
    ∫ w in S, h w ∂(M.belief x) = (∫ w in S, h w * M.f (Fin.cons x w)) / M.marg x := by
  rw [← integral_indicator hS, M.integral_belief hx, ← integral_indicator hS, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Set.indicator]
  split_ifs <;> ring

/-- **Conditional expectations given `X_i = x` and `Y₁ < z` are nondecreasing in `x`** (Krishna,
p. 107, "affiliation implies that `W^II(z, ·)` is nondecreasing"): for a function `h` of the
others' signals that is nondecreasing on `[0, ω]`. -/
theorem conditional_mono {h : (Fin (k + 1) → ℝ) → ℝ} (hm : MonotoneOn h (cube (k + 1) M.ω))
    (hmm : Measurable h) {x x' z : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (hxx : x ≤ x')
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z)
    (hi : IntegrableOn h {w | orderStat 1 w < z} (M.belief x))
    (hi' : IntegrableOn h {w | orderStat 1 w < z} (M.belief x')) :
    (∫ w in {w | orderStat 1 w < z}, h w ∂(M.belief x)) / M.highestCdf x z ≤
      (∫ w in {w | orderStat 1 w < z}, h w ∂(M.belief x')) / M.highestCdf x' z := by
  set S := {w : Fin (k + 1) → ℝ | orderStat 1 w < z} with hSdef
  have hS : MeasurableSet S := measurableSet_lt (measurable_orderStat 1) measurable_const
  have hSl : IsSublattice S := by
    have e : S = Set.univ.pi fun _ => Set.Iio z := by
      ext w
      rw [Set.mem_univ_pi]
      constructor
      · exact fun h j => lt_of_le_of_lt (le_orderStat_one w j) h
      · intro h
        exact (orderStat_one_lt_iff w z).2 h
    rw [e]; exact isSublattice_pi_linearOrder _ _
  have hcdf : ∀ {t : ℝ}, t ∈ M.types → M.highestCdf t z = (∫ w in S, M.f (Fin.cons t w)) /
      M.marg t := fun {t} ht => by
    have e1 : M.highestCdf t z = (M.belief t).real S := by
      rw [← highestLaw_Iio, SymmetricModel.highestLaw,
        map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
      rfl
    have := M.isProbabilityMeasure_belief ht
    rw [e1, ← mul_one ((M.belief t).real S), ← smul_eq_mul, ← setIntegral_const,
      setIntegral_belief ht hS]
    simp only [one_mul]
  have hq : ∀ {t : ℝ}, t ∈ M.types → (∫ w in S, h w ∂(M.belief t)) / M.highestCdf t z =
      condMeanOn (fun p : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons p.1 p.2)) (fun p => h p.2) t S :=
    fun {t} ht => by
      have hmp : 0 < M.marg t := ht
      rw [setIntegral_belief ht hS, hcdf ht, div_div_div_cancel_right₀ hmp.ne']
      rfl
  have hint : ∀ {t : ℝ}, t ∈ M.types → IntegrableOn h S (M.belief t) →
      IntegrableOn (fun w => h w * M.f (Fin.cons t w)) S := fun {t} ht hi => by
    rw [← integrable_indicator_iff hS] at hi ⊢
    refine ((M.integrable_belief_iff ht _).1 hi).congr (.of_forall fun w => ?_)
    simp only [Set.indicator]
    split_ifs <;> simp
  have hpos : ∀ {t : ℝ}, t ∈ M.types → 0 < M.highestCdf t z → 0 < ∫ w in S, M.f (Fin.cons t w) :=
    fun {t} ht h => by
      rw [hcdf ht] at h
      exact (div_pos_iff_of_pos_right ht).1 h
  rw [hq hx, hq hx']
  have hD : IsSublattice ((Set.univ : Set ℝ) ×ˢ cube (k + 1) M.ω) :=
    ⟨fun p hp q hq => ⟨trivial, (isSublattice_cube _ _).supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨trivial, (isSublattice_cube _ _).infClosed hp.2 hq.2⟩⟩
  exact condMeanOn_mono (affiliatedLaw_volume_pi _) M.f_aff.fin_cons
    (M.f_meas.comp (measurable_fin_cons _)) (fun _ => M.f_nonneg _) hD
    (MeasurableSet.univ.prod (measurableSet_cube _ _))
    (fun p hp => M.f_zero _ fun hc => hp ⟨trivial, (cons_mem_cube.1 hc).2⟩)
    (fun p hp q hq hpq => hm hp.2 hq.2 hpq.2) (hmm.comp measurable_snd) hxx hS hS
    (strongSetLE_self_iff.2 hSl) (hint hx hi) (hint hx' hi') (hpos hx hG) (hpos hx' hG')

/-- **The linkage of the expected price** (Krishna, p. 107). Consider an auction in which only the
winner pays, and pays an amount nondecreasing in the bids of the others. Because the signals are
affiliated, the expected price on winning with a given bid `β(z)` is nondecreasing in the true
signal `x`. This holds for first-price, second-price and third-price auctions. -/
theorem winPrice_linkage (hA : A.IsMeasurable) (pA : ∀ b i, A.payLose b i = 0)
    (hmono : ∀ i, ∀ b b' : Fin (k + 2) → ℝ, b ≤ b' → b i = b' i → A.payWin b i ≤ A.payWin b' i)
    (h : IsIncreasingEq M A β) (i : Fin (k + 2)) {x x' z : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (hxx : x ≤ x') (hz : z ∈ closedSupport M.ω)
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z) :
    winPrice M A β i z x ≤ winPrice M A β i z x' := by
  have hβ := h.strict.monotoneOn
  have hB := measurable_indicator_of_monotoneOn hβ
  set B := (closedSupport M.ω).indicator β with hBdef
  have hBe : ∀ s ∈ closedSupport M.ω, B s = β s := fun s hs => Set.indicator_of_mem hs β
  set H : (Fin (k + 1) → ℝ) → ℝ := fun w =>
    A.payWin (Function.update (fun j => B (placeOwn i 0 w j)) i (β z)) i with hH
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < z} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  -- the payment on winning does not depend on the own signal
  have e1 : ∀ t ∈ M.types, ∀ᵐ w ∂(M.belief t),
      A.payWin (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i = H w := by
    intro t ht
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    simp only [hH]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
      have hc : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
        cons_mem_cube.2 ⟨M.types_subset ht, hw⟩
      rw [placeOwn_ne hj 0 t w]
      exact (hBe _ (mem_cube.1 hc _)).symm
  have e2 : ∀ t ∈ M.types, winPrice M A β i z t =
      (∫ w in {w | orderStat 1 w < z}, H w ∂(M.belief t)) / M.highestCdf t z := by
    intro t ht
    rw [winPrice, winning_probability ht i z, setIntegral_post ht i z]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (e1 t ht))
  have e3 : ∀ t ∈ M.types, IntegrableOn H {w | orderStat 1 w < z} (M.belief t) := by
    intro t ht
    have h1 := h.pay_int i t ht z hz
    have h2 := (M.integrable_post_iff ht i fun y =>
      A.payment (Function.update (fun j => β (y ((ownFirstPerm i).symm j))) i (β z)) i).1 (by
        refine h1.congr (.of_forall fun y => ?_)
        simp only [ownFirst_eq_comp, Equiv.apply_symm_apply])
    rw [← integrable_indicator_iff hS]
    refine h2.congr ?_
    have h3 : ∀ᵐ w ∂(M.belief t),
        winProb A.reserve (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i =
          {w : Fin (k + 1) → ℝ | orderStat 1 w < z}.indicator (fun _ => 1) w := by
      have h4 : ∀ᵐ w ∂(M.belief t), orderStat 1 w ≠ z := by
        have := M.highestLaw_absolutelyContinuous t (measure_singleton z)
        rw [SymmetricModel.highestLaw, Measure.map_apply (measurable_orderStat 1)
          (measurableSet_singleton z)] at this
        exact measure_eq_zero_iff_ae_notMem.1 this
      filter_upwards [M.ae_belief_mem_cube t, h4] with w hw hne
      have hc : placeOwn i t w ∈ cube (k + 2) M.ω := (ownFirst_mem_cube i).1 (by
        rw [ownFirst_placeOwn]; exact cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
      by_cases hlt : orderStat 1 w < z
      · rw [Set.indicator_of_mem (show w ∈ {w | orderStat 1 w < z} from hlt)]
        refine winProb_of_forall_lt (by rw [Function.update_self]; exact h.sold z hz) fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne hj]
        refine h.strict (mem_cube.1 hc j) hz ((highestRival_lt_iff _ i z).1 ?_ j hj)
        rwa [highestRival_placeOwn]
      · rw [Set.indicator_of_notMem (show w ∉ {w | orderStat 1 w < z} from hlt)]
        obtain ⟨j, hj, he⟩ := exists_highestRival_eq (placeOwn i t w) i
        rw [highestRival_placeOwn] at he
        refine winProb_of_lt (j := j) ?_
        rw [Function.update_self, Function.update_of_ne hj, ← he]
        exact h.strict hz (he ▸ mem_cube.1 hc j) (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    filter_upwards [e1 t ht, h3] with w h5 h6
    change A.payment (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i = _
    rw [Format.payment, h6, pA, h5]
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [e2 x hx, e2 x' hx']
  have hplace : ∀ j, Measurable fun w : Fin (k + 1) → ℝ => placeOwn i 0 w j := fun j =>
    (measurable_pi_apply ((ownFirstPerm i).symm j)).comp
      ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  refine conditional_mono (fun w hw w' hw' hww => ?_) ((hA.win i).comp ?_) hx hx' hxx hG hG'
    (e3 x hx) (e3 x' hx')
  · refine hmono i _ _ (fun j => ?_) (by simp only [Function.update_self])
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, le_refl]
    · simp only [Function.update_of_ne hj]
      have hc : ∀ w ∈ cube (k + 1) M.ω, placeOwn i 0 w j ∈ closedSupport M.ω := fun w hw =>
        mem_cube.1 (cons_mem_cube.2 ⟨M.zero_mem_closedSupport, hw⟩ :
          (Fin.cons 0 w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω) _
      rw [hBe _ (hc w hw), hBe _ (hc w' hw')]
      refine hβ (hc w hw) (hc w' hw') ?_
      have : (Fin.cons 0 w : Fin (k + 2) → ℝ) ≤ Fin.cons 0 w' :=
        Fin.cons_le_cons.2 ⟨le_rfl, hww⟩
      exact this _
  · refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact hB.comp (hplace j)

/-! ### Condition (2) of Proposition 7.1 -/

/-- In an auction in which only the winner pays, no type expects to pay more than `v(x, x)` on
winning. The type `x` could act like `0`, win with probability zero, and pay nothing. -/
theorem winPrice_le_value (pA : ∀ b i, A.payLose b i = 0) (h : IsIncreasingEq M A β)
    (hv : M.IsReducedValue v) (i : Fin (k + 2)) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) : winPrice M A β i x x ≤ v x x := by
  have hxc := M.types_subset hx
  have h0 := M.zero_mem_closedSupport
  have h1 := h.incentive hv i hx h0
  rw [mimicPay_eq_mul_winPrice pA h.strict h.sold hx h0 i,
    mimicPay_eq_mul_winPrice pA h.strict h.sold hx hxc i,
    SymmetricModel.highestCdf_of_nonpos hx le_rfl, zero_mul, winValue, Set.Ioc_self,
    Measure.restrict_empty, integral_zero_measure] at h1
  have := M.isProbabilityMeasure_highestLaw hx
  have h2 : winValue M v x x ≤ v x x * M.highestCdf x x := by
    have hv0 := hv.nonneg hxc hxc
    calc winValue M v x x ≤ ∫ _ in Set.Ioc 0 x, v x x ∂(M.highestLaw x) := by
          refine setIntegral_mono_ae_restrict (SymmetricModel.integrable_v hv hx).1.integrableOn
            (integrable_const _).integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (M.ae_highestLaw hx)] with s hs hs'
          exact hv.mono x hxc x hxc s hs'.1 x hxc le_rfl hs.2
      _ = (M.highestLaw x).real (Set.Ioc 0 x) * v x x := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ M.highestCdf x x * v x x := by
          refine mul_le_mul_of_nonneg_right (measureReal_mono ?_) hv0
          exact Set.Ioc_subset_Iic_self
      _ = _ := mul_comm _ _
  nlinarith

/-- **Condition (2) of Proposition 7.1** (Krishna, p. 106), `W^A(0, 0) = 0`, holds as a limit in
every auction in which only the winner pays a nonnegative price, if `v(x, x) → 0` as `x → 0`. -/
theorem winPrice_tendsto_zero (pA : ∀ b i, A.payLose b i = 0) (h : IsIncreasingEq M A β)
    (hv : M.IsReducedValue v) (i : Fin (k + 2)) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x)
    (hv0 : Tendsto (fun x => v x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun x => winPrice M A β i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ openSupport M.ω := by
    obtain ⟨c, hc0, hc⟩ := EReal.lt_iff_exists_real_btwn.1 M.ω_pos
    have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
    filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx
    exact ⟨hx.1, lt_trans (by exact_mod_cast hx.2) hc⟩
  refine squeeze_zero' (hev.mono hW0) (hev.mono fun x hx => ?_) hv0
  exact winPrice_le_value pA h hv i (hty x hx) (hG x hx)

/-! ### First-price and second-price auctions -/

theorem firstPrice_bounds (b : Fin (k + 2) → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin (k + 2)) :
    0 ≤ (firstPrice _ 0).payment b i ∧ (firstPrice _ 0).payment b i ≤ b i := by
  have h1 := winProb_nonneg (0 : ℝ) b i
  have h2 := winProb_le_one (0 : ℝ) b i
  have h3 := hb i
  simp only [Format.payment, firstPrice, mul_zero, add_zero]
  exact ⟨mul_nonneg h1 h3, mul_le_of_le_one_left h3 h2⟩

theorem secondPrice_bounds (b : Fin (k + 2) → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin (k + 2)) :
    0 ≤ (secondPrice _ 0).payment b i ∧ (secondPrice _ 0).payment b i ≤ b i := by
  have h1 := winProb_nonneg (0 : ℝ) b i
  have h2 := winProb_le_one (0 : ℝ) b i
  have h3 := hb i
  simp only [Format.payment, secondPrice, mul_zero, add_zero]
  refine ⟨mul_nonneg h1 (le_max_left _ _), ?_⟩
  by_cases h : highestRival b i ≤ b i
  · exact (mul_le_of_le_one_left (le_max_left _ _) h2).trans (max_le h3 h)
  · obtain ⟨j, hj, he⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (by rw [← he]; exact not_le.1 h), zero_mul]
    exact h3

/-- The first-price auction satisfies the hypotheses of the linkage principle. -/
theorem firstPrice_isIncreasingEq (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    IsIncreasingEq M (firstPrice _ 0) (M.firstPriceBid v) := by
  obtain ⟨-, h1, -, h2⟩ := SymmetricModel.firstPriceBid_properties hv hR
  exact isIncreasingEq_of_bounds (firstPrice_isMeasurable 0) firstPrice_bounds (h2 hd).1
    (fun s hs => (h1 s hs).1) (fun s hs => (h1 s hs).1) (SymmetricModel.proposition_6_3 hv hR hd)

/-- The second-price auction satisfies the hypotheses of the linkage principle. -/
theorem secondPrice_isIncreasingEq (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    IsIncreasingEq M (secondPrice _ 0) fun x => v x x :=
  isIncreasingEq_of_bounds (secondPrice_isMeasurable 0) secondPrice_bounds hd
    hv.diag_nonneg hv.diag_nonneg (SymmetricModel.proposition_6_1 hv hd)

/-- **`W^I(z, x) = β^I(z)`** (Krishna, p. 107) for every strategy `β`. Hence `W₂^I = 0`. -/
theorem winPrice_firstPrice (r : ℝ) (β : ℝ → ℝ) (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x z) : winPrice M (firstPrice _ r) β i z x = β z := by
  rw [winPrice, winning_probability hx i z]
  simp only [firstPrice, Function.update_self]
  rw [setIntegral_const, winning_probability hx i z, smul_eq_mul, mul_div_cancel_left₀ _ hG.ne']

/-- **`W^II(z, x) = E[β^II(Y₁) | X₁ = x, Y₁ < z]`** (Krishna, p. 107), for every nondecreasing and
nonnegative strategy `β`. -/
theorem winPrice_secondPrice (hβ : MonotoneOn β (closedSupport M.ω))
    (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) (i : Fin (k + 2)) {x : ℝ} (z : ℝ)
    (hx : x ∈ M.types) : winPrice M (secondPrice _ 0) β i z x =
      (∫ s in Set.Iio z, β s ∂(M.highestLaw x)) / M.highestCdf x z := by
  rw [winPrice, winning_probability hx i z]
  congr 1
  have hm := SymmetricModel.aestronglyMeasurable_highestLaw hβ hx
  rw [← map_highestRival_post hx i] at hm ⊢
  rw [setIntegral_map measurableSet_Iio hm (measurable_highestRival i).aemeasurable]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [M.ae_post_mem_cube hx i] with y hy
  simp only [secondPrice]
  rw [highestRival_update, highestRival_comp hβ hy i]
  exact max_eq_right (hβ0 _ (highestRival_mem hy i))

/-- The linkage in the second-price auction: `W^II(z, ·)` is nondecreasing. -/
theorem secondPrice_linkage (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) (i : Fin (k + 2)) {x x' z : ℝ}
    (hx : x ∈ M.types) (hx' : x' ∈ M.types) (hxx : x ≤ x') (hz : z ∈ closedSupport M.ω)
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z) :
    winPrice M (secondPrice _ 0) (fun x => v x x) i z x ≤
      winPrice M (secondPrice _ 0) (fun x => v x x) i z x' := by
  refine winPrice_linkage (secondPrice_isMeasurable 0) (fun _ _ => rfl) (fun i b b' hb _ => ?_)
    (secondPrice_isIncreasingEq hv hd) i hx hx' hxx hz hG hG'
  refine max_le_max le_rfl ((highestRival_le_iff b i _).2 fun j hj => (hb j).trans ?_)
  exact (highestRival_le_iff b' i _).1 le_rfl j hj

/-- **Every auction in which only the winner pays, and pays a nonnegative amount nondecreasing in
the bids of the others, yields at least the revenue of the first-price auction** (Krishna,
pp. 107-108). This is the linkage principle combined with affiliation, for actual auctions. -/
theorem claim_7_firstPrice_lowest (hA : A.IsMeasurable) (pA : ∀ b i, A.payLose b i = 0)
    (hmono : ∀ i, ∀ b b' : Fin (k + 2) → ℝ, b ≤ b' → b i = b' i → A.payWin b i ≤ A.payWin b' i)
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    (hW0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue A β ∧
      ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x :=
  firstPrice_revenue_le h (firstPrice_isIncreasingEq hv hR hd) pA hv hR hW0
    fun i z hz x hx hzx => winPrice_linkage hA pA hmono h i (hR.types z hz) (hR.types x hx) hzx
      (openSupport_subset_closedSupport _ hx)
      ((hR.cdf_pos z hz).trans_le (SymmetricModel.highestCdf_mono (hR.types z hz) hzx))
      (hR.cdf_pos x hx)

/-- **The first application of the linkage principle** (Krishna, pp. 107-108): the revenue ranking
of the second-price and the first-price auction, Proposition 6.5, from the linkage principle. -/
theorem claim_7_secondPrice_firstPrice (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤
      M.expRevenue (secondPrice _ 0) fun x => v x x := by
  refine (claim_7_firstPrice_lowest (secondPrice_isMeasurable 0) (fun _ _ => rfl)
    (fun i b b' hb _ => ?_) (secondPrice_isIncreasingEq hv hd) hv hR hd fun i x hx => ?_).1
  · refine max_le_max le_rfl ((highestRival_le_iff b i _).2 fun j hj => (hb j).trans ?_)
    exact (highestRival_le_iff b' i _).1 le_rfl j hj
  · exact div_nonneg (integral_nonneg fun y => le_max_left _ _) measureReal_nonneg

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent signals: revenue equivalence with interdependent values

Krishna, *Auction Theory*, §7.1 (p. 107): if the signals are independent, then in any auction the
expected payments and the expected price on winning do not depend on the true signal, so that all
auctions satisfying the hypotheses of the linkage principle have the same expected revenue. Private
values are not needed. The signals have the density `∏ᵢ p(x_i)`.

* `mimicPay_independent`, `winPrice_independent`: `M^A(z, ·)` and `W^A(z, ·)` are constant.
* `claim_7_revenue_equivalence`: any two standard auctions with symmetric and increasing equilibria
  whose expected payments vanish at the signal `0` give every type the same expected payment and
  the seller the same expected revenue. Losers may pay.
* `claim_7_revenue_equivalence_winnerPays`: if only winners pay, the condition at `0` is automatic.

No derivative is used: the incentive constraints of two types `x < z` bound the difference of the
changes of the payments by `(G(z) - G(x)) (v(z, z) - v(x, x))`, and `G` is continuous.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- If the increments of `D` are bounded by the products of the increments of `G` and `d`, both
nondecreasing and `G` continuous, then `D` is constant. -/
theorem eq_of_product_bound {D G d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : Continuous G)
    (hd : MonotoneOn d (Set.Icc a b))
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      |D y - D x| ≤ (G y - G x) * (d y - d x)) : D a = D b := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab
  have hd0 : 0 ≤ d b - d a := sub_nonneg.2 (hd ha hb hab)
  -- it is enough to bound the difference by any positive multiple of `d b - d a`
  have key : ∀ ε > 0, |D b - D a| ≤ ε * (d b - d a) := by
    intro ε hε
    have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hG.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
    set t : ℕ → ℝ := fun j => a + j * ((b - a) / n) with ht
    have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
    have htm : ∀ j ≤ n, t j ∈ Set.Icc a b := fun j hj => by
      have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      have h2 : (j : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) :=
        mul_le_mul_of_nonneg_right h1 hstep
      rw [mul_div_cancel₀ _ hn0.ne'] at h2
      simp only [ht]; linarith
    have hts : ∀ j, t (j + 1) - t j = (b - a) / n := fun j => by simp only [ht]; push_cast; ring
    have hind : ∀ j ≤ n, |D (t j) - D a| ≤ ε * (d (t j) - d a) := by
      intro j
      induction j with
      | zero => intro _; simp [ht]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have hm := htm j (by omega)
        have hm' := htm (j + 1) hj
        have hle : t j ≤ t (j + 1) := by linarith [hts j]
        have h2 := h _ hm _ hm' hle
        have h3 : |G (t (j + 1)) - G (t j)| < ε := by
          refine hδ' _ hm' _ hm ?_
          rw [Real.dist_eq, hts j, abs_of_nonneg hstep, div_lt_iff₀ hn0]
          rw [div_lt_iff₀ hδ] at hn
          linarith
        have h4 : 0 ≤ d (t (j + 1)) - d (t j) := sub_nonneg.2 (hd hm hm' hle)
        have h5 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3.le) h4
        have h6 : |D (t (j + 1)) - D a| ≤ |D (t (j + 1)) - D (t j)| + |D (t j) - D a| :=
          abs_sub_le _ _ _
        linarith
    have h7 := hind n le_rfl
    have h8 : t n = b := by simp only [ht]; field_simp; ring
    rwa [h8] at h7
  by_contra hne
  have hpos : 0 < |D b - D a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have h1 := key (|D b - D a| / (2 * (d b - d a + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
  {p : ℝ → ℝ}

/-- With independent signals the belief about the others does not depend on the own signal. -/
theorem belief_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) : M.belief x = M.belief x' := by
  have hm : ∀ t, M.marg t = p t * ∫ w : Fin (k + 1) → ℝ, ∏ i, p (w i) := fun t => by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change M.f (Fin.cons t w) = _
    rw [hf, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hq : ∀ t ∈ M.types, ∀ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) / M.marg t =
      (∏ i, p (w i)) / ∫ w : Fin (k + 1) → ℝ, ∏ i, p (w i) := fun t ht w => by
    have h0 : M.marg t ≠ 0 := ne_of_gt ht
    rw [hm t] at h0 ⊢
    rw [hf, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul h0)
  unfold SymmetricModel.belief
  congr 1
  funext w
  rw [hq x hx, hq x' hx']

/-- **`M^A(z, x)` does not depend on `x`** if the signals are independent. -/
theorem mimicPay_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) (A : Format (Fin (k + 2)))
    (β : ℝ → ℝ) (i : Fin (k + 2)) (z : ℝ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) :
    mimicPay M A β i z x = mimicPay M A β i z x' := by
  unfold mimicPay
  rw [M.integral_post' hx i, M.integral_post' hx' i, belief_independent hf hx hx']
  refine integral_congr_ae (.of_forall fun w => ?_)
  change A.payment (Function.update (fun j => β (placeOwn i x w j)) i (β z)) i =
    A.payment (Function.update (fun j => β (placeOwn i x' w j)) i (β z)) i
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, placeOwn_ne hj x x' w]

theorem highestLaw_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) : M.highestLaw x = M.highestLaw x' := by
  unfold SymmetricModel.highestLaw
  rw [belief_independent hf hx hx']

/-- **`W^A(z, x)` does not depend on `x`** (Krishna, p. 107) if the signals are independent. -/
theorem winPrice_independent (hf : ∀ x, M.f x = ∏ i, p (x i)) (A : Format (Fin (k + 2)))
    (β : ℝ → ℝ) (i : Fin (k + 2)) (z : ℝ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) :
    winPrice M A β i z x = winPrice M A β i z x' := by
  unfold winPrice
  rw [winning_probability hx i z, winning_probability hx' i z, setIntegral_post hx i z,
    setIntegral_post hx' i z, belief_independent hf hx hx', SymmetricModel.highestCdf,
    SymmetricModel.highestCdf, highestLaw_independent hf hx hx']
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  change A.payWin (Function.update (fun j => β (placeOwn i x w j)) i (β z)) i =
    A.payWin (Function.update (fun j => β (placeOwn i x' w j)) i (β z)) i
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, placeOwn_ne hj x x' w]

/-- For `x ≤ z` the value of the event `x < Y₁ ≤ z` is at least `v(x, x)` times its probability for
the type `x` (`winValue_growth`), and at most `v(z, z)` times its probability for the type `z`. -/
theorem winValue_growth_le (hv : M.IsReducedValue v) {z x : ℝ} (hz : z ∈ M.types) (hx : 0 ≤ x)
    (hxz : x ≤ z) :
    winValue M v z z - winValue M v x z ≤ v z z * (M.highestCdf z z - M.highestCdf z x) := by
  have hzc := M.types_subset hz
  have hi := (SymmetricModel.integrable_v hv hz).1
  have e1 : winValue M v z z - winValue M v x z = ∫ s in Set.Ioc x z, v z s ∂(M.highestLaw z) := by
    have h := setIntegral_union (μ := M.highestLaw z) (f := v z) (Set.Ioc_disjoint_Ioc_of_le
      (a := (0 : ℝ)) (d := z) (le_refl x)) measurableSet_Ioc hi.integrableOn hi.integrableOn
    rw [Set.Ioc_union_Ioc_eq_Ioc hx hxz] at h
    unfold winValue
    linarith
  have := M.isProbabilityMeasure_highestLaw hz
  have e2 : M.highestCdf z z - M.highestCdf z x = (M.highestLaw z).real (Set.Ioc x z) := by
    unfold SymmetricModel.highestCdf
    rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 hxz) measurableSet_Iic]
  rw [e1, e2, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict hi.integrableOn (integrable_const _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (M.ae_highestLaw hz)] with s hs hs'
  exact hv.mono z hzc z hzc s hs'.1 z hzc le_rfl hs.2

/-- **Payoff equivalence for payment functions** when the payments and the beliefs do not depend on
the true signal: two incentive compatible payment functions that vanish at `0` agree. -/
theorem payments_eq_of_independent {NA NB : ℝ → ℝ → ℝ} (hA : IsIncentive M v NA)
    (hB : IsIncentive M v NB) (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hL : ∀ x ∈ M.types, ∀ x' ∈ M.types, M.highestLaw x = M.highestLaw x')
    (iA : ∀ z, ∀ x ∈ M.types, ∀ x' ∈ M.types, NA z x = NA z x')
    (iB : ∀ z, ∀ x ∈ M.types, ∀ x' ∈ M.types, NB z x = NB z x')
    (h2A : Tendsto (fun x => NA x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : Tendsto (fun x => NB x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ x ∈ openSupport M.ω, NA x x = NB x x := by
  intro b hb
  have hoc := openSupport_subset_closedSupport M.ω
  have hbt := hty b hb
  have hGc : Continuous fun y => ∫ s in (0 : ℝ)..y, M.highestDensity b s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (SymmetricModel.integrable_highestDensity hbt).intervalIntegrable) 0
  have hsub : ∀ {a : ℝ}, 0 < a → a ≤ b → a ∈ openSupport M.ω := fun h1 h2 =>
    ⟨h1, lt_of_le_of_lt (by exact_mod_cast h2) hb.2⟩
  have hG : ∀ x ∈ M.types, ∀ y, M.highestCdf x y = M.highestCdf b y := fun x hx y => by
    unfold SymmetricModel.highestCdf; rw [hL x hx b hbt]
  have hconst : ∀ a ∈ Set.Ioc 0 b, NA a a - NB a a = NA b b - NB b b := by
    intro a ha
    refine eq_of_product_bound (D := fun x => NA x x - NB x x) (d := fun x => v x x) ha.2 hGc
      (hv.monotoneOn_diag.mono fun y hy => hoc (hsub (ha.1.trans_le hy.1) hy.2)) ?_
    intro x hx y hy hxy
    have hx0 := ha.1.trans_le hx.1
    have hxo := hsub hx0 hx.2
    have hyo := hsub (hx0.trans_le hxy) hy.2
    have hxt := hty x hxo
    have hyt := hty y hyo
    have g1 := winValue_growth hv hxt hxy
    have g2 := winValue_growth_le hv hyt hx0.le hxy
    have a1 := hA x hxt y (hoc hyo)
    have a2 := hA y hyt x (hoc hxo)
    have b1 := hB x hxt y (hoc hyo)
    have b2 := hB y hyt x (hoc hxo)
    rw [iA y x hxt y hyt] at a1
    rw [iA x y hyt x hxt] at a2
    rw [iB y x hxt y hyt] at b1
    rw [iB x y hyt x hxt] at b2
    rw [hG x hxt, hG x hxt] at g1
    rw [hG y hyt, hG y hyt] at g2
    simp only [← SymmetricModel.highestCdf_eq_interval hbt hx0.le,
      ← SymmetricModel.highestCdf_eq_interval hbt (hx0.trans_le hxy).le]
    rw [abs_le]
    constructor <;> linarith
  have hlim := h2A.sub h2B
  rw [sub_zero] at hlim
  have h0 := tendsto_nhds_unique (hlim.congr' (f₂ := fun _ => NA b b - NB b b) (by
    filter_upwards [Ioc_mem_nhdsGT hb.1] with a ha using hconst a ha)) tendsto_const_nhds
  linarith

/-- **Revenue equivalence with interdependent values and independent signals** (Krishna, p. 107).
Any two standard auctions with symmetric and increasing equilibria whose expected payments vanish
at the signal `0` yield the same expected payment of every type and the same expected revenue. -/
theorem claim_7_revenue_equivalence {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hf : ∀ x, M.f x = ∏ i, p (x i)) (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB)
    (hv : M.IsReducedValue v) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (h2A : ∀ i, Tendsto (fun x => mimicPay M A βA i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h2B : ∀ i, Tendsto (fun x => mimicPay M B βB i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    M.expRevenue A βA = M.expRevenue B βB ∧
      ∀ i, ∀ x ∈ openSupport M.ω, mimicPay M A βA i x x = mimicPay M B βB i x x := by
  have key := fun i => payments_eq_of_independent (hA.isIncentive hv i) (hB.isIncentive hv i) hv hty
    (fun x hx x' hx' => highestLaw_independent hf hx hx')
    (fun z x hx x' hx' => mimicPay_independent hf A βA i z hx hx')
    (fun z x hx x' hx' => mimicPay_independent hf B βB i z hx hx') (h2A i) (h2B i)
  exact ⟨le_antisymm (expRevenue_mono hB hA fun i x _ hx => (key i x hx).le)
    (expRevenue_mono hA hB fun i x _ hx => (key i x hx).ge), key⟩

/-- With independent signals the expected payment of the winner vanishes at the signal `0`. -/
theorem mimicPay_tendsto_zero (hf : ∀ x, M.f x = ∏ i, p (x i)) (pA : ∀ b i, A.payLose b i = 0)
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (i : Fin (k + 2))
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x) :
    Tendsto (fun x => mimicPay M A β i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hoc := openSupport_subset_closedSupport M.ω
  obtain ⟨c, hc0, hc⟩ := EReal.lt_iff_exists_real_btwn.1 M.ω_pos
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hco : c ∈ openSupport M.ω := ⟨hc0', hc⟩
  have hct := hty c hco
  have hmem : ∀ x ∈ Set.Ioo 0 c, x ∈ openSupport M.ω := fun x hx =>
    ⟨hx.1, lt_trans (by exact_mod_cast hx.2) hc⟩
  have hGc : Continuous fun y => ∫ s in (0 : ℝ)..y, M.highestDensity c s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (SymmetricModel.integrable_highestDensity hct).intervalIntegrable) 0
  have hlim : Tendsto (fun y => (∫ s in (0 : ℝ)..y, M.highestDensity c s) * v c c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := ((hGc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const (v c c)
    simpa using this
  have hbd : ∀ x ∈ Set.Ioo 0 c, 0 ≤ mimicPay M A β i x x ∧ mimicPay M A β i x x ≤
      (∫ s in (0 : ℝ)..x, M.highestDensity c s) * v c c := by
    intro x hx
    have hxo := hmem x hx
    have hxt := hty x hxo
    have hxc := hoc hxo
    rw [mimicPay_eq_mul_winPrice pA h.strict h.sold hxt hxc i,
      ← SymmetricModel.highestCdf_eq_interval hct hx.1.le,
      show M.highestCdf c x = M.highestCdf x x by
        unfold SymmetricModel.highestCdf; rw [highestLaw_independent hf hct hxt]]
    refine ⟨mul_nonneg (hG x hxo).le (hW0 x hxo), mul_le_mul_of_nonneg_left ?_ (hG x hxo).le⟩
    exact (winPrice_le_value pA h hv i hxt (hG x hxo)).trans
      (hv.monotoneOn_diag hxc (hoc hco) hx.2.le)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx using (hbd x hx).1
  · filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx using (hbd x hx).2

/-- **Revenue equivalence for auctions in which only the winner pays** (Krishna, p. 107), with
interdependent values and independent signals: the expected prices on winning agree for every type,
and so do the expected revenues. The condition at the signal `0` holds automatically. -/
theorem claim_7_revenue_equivalence_winnerPays {A B : Format (Fin (k + 2))} {βA βB : ℝ → ℝ}
    (hf : ∀ x, M.f x = ∏ i, p (x i)) (hA : IsIncreasingEq M A βA) (hB : IsIncreasingEq M B βB)
    (pA : ∀ b i, A.payLose b i = 0) (pB : ∀ b i, B.payLose b i = 0) (hv : M.IsReducedValue v)
    (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hA0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A βA i x x)
    (hB0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M B βB i x x) :
    M.expRevenue A βA = M.expRevenue B βB ∧
      ∀ i, ∀ x ∈ openSupport M.ω, winPrice M A βA i x x = winPrice M B βB i x x := by
  obtain ⟨h1, h2⟩ := claim_7_revenue_equivalence hf hA hB hv hty
    (fun i => mimicPay_tendsto_zero hf pA hA hv i hty hG (hA0 i))
    (fun i => mimicPay_tendsto_zero hf pB hB hv i hty hG (hB0 i))
  refine ⟨h1, fun i x hx => ?_⟩
  have h3 := h2 i x hx
  have hxc := openSupport_subset_closedSupport _ hx
  rw [mimicPay_eq_mul_winPrice pA hA.strict hA.sold (hty x hx) hxc i,
    mimicPay_eq_mul_winPrice pB hB.strict hB.sold (hty x hx) hxc i] at h3
  exact mul_left_cancel₀ (hG x hx).ne' h3

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The all-pay auction with interdependent values

Krishna, *Auction Theory*, §7.3 (pp. 110-111).

* `allPay`: every bidder pays his own bid and the highest bidder wins.
* `mimicPay_allPay`, `mimicPay_firstPrice`: `M^AP(z, x) = β^AP(z)` and
  `M^I(z, x) = G(z | x) β^I(z)`.
* `highestCdf_antitone`, `claim_7_payment_linkage_firstPrice`: affiliation makes `G(z | ·)`
  nonincreasing, so `M^I(z, ·)` is nonincreasing and `M₂^I(x, x) ≤ 0`.
* `claim_7_allPay_firstPrice`: an all-pay auction with a symmetric and increasing equilibrium has at
  least the expected revenue of the first-price auction; strictly more if `G(z | ·)` is strictly
  decreasing (`claim_7_allPay_firstPrice_strict`).
* `claim_7_allPay_equilibrium`: if `v(·, y) g(y | ·)` is nondecreasing, then
  `β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy` is a symmetric and increasing equilibrium, against all bids.
* `claim_7_allPay_lower_bound`: every symmetric and increasing equilibrium bids at least `β^AP`.

The book's strict inequalities `M₂^I < 0` and "greater" fail for independent signals: see the module
`LinkageExamples`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-- **The sealed-bid all-pay auction** (Krishna, p. 110): the highest bidder wins and every bidder
pays his own bid. A negative bid is the decision not to take part: it loses and costs nothing. -/
def allPay (ι : Type*) : Format ι where
  reserve := 0
  payWin b i := max (b i) 0
  payLose b i := max (b i) 0

theorem allPay_payment (b : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    (allPay _).payment b i = max (b i) 0 := by
  simp only [Format.payment, allPay]; ring

theorem allPay_isMeasurable : (allPay (Fin (k + 2))).IsMeasurable :=
  ⟨fun i => (measurable_pi_apply i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

/-- **`M^AP(z, x) = β^AP(z)`** (Krishna, p. 110). Hence `M₂^AP = 0`. -/
theorem mimicPay_allPay (i : Fin (k + 2)) {z x : ℝ} (hβ : 0 ≤ β z) :
    mimicPay M (allPay _) β i z x = β z := by
  have := (M.signals.post_spec i).markov
  simp only [mimicPay, allPay_payment, Function.update_self, max_eq_left hβ, integral_const,
    probReal_univ, one_smul]

/-- **`M^I(z, x) = G(z | x) β^I(z)`** (Krishna, pp. 110-111). -/
theorem mimicPay_firstPrice (h : IsIncreasingEq M (firstPrice _ 0) β) (i : Fin (k + 2)) {z x : ℝ}
    (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) :
    mimicPay M (firstPrice _ 0) β i z x = M.highestCdf x z * β z := by
  rw [mimicPay_eq_mul_winPrice (fun _ _ => rfl) h.strict h.sold hx hz i]
  rcases (SymmetricModel.highestCdf_nonneg x z).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [winPrice_firstPrice 0 β i hx h0]

/-- **Affiliation implies that `G(z | ·)` is nonincreasing** (Krishna, p. 111). -/
theorem highestCdf_antitone {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x')
    (z : ℝ) : M.highestCdf x' z ≤ M.highestCdf x z := by
  have p1 := M.isProbabilityMeasure_highestLaw hx
  have p2 := M.isProbabilityMeasure_highestLaw hx'
  have hm : Monotone ((Set.Ioi z).indicator fun _ => (1 : ℝ)) := fun a b hab => by
    by_cases ha : a ∈ Set.Ioi z
    · have hb : b ∈ Set.Ioi z := lt_of_lt_of_le ha hab
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem ha]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) b
  have hi : ∀ t ∈ M.types, Integrable ((Set.Ioi z).indicator fun _ => (1 : ℝ)) (M.highestLaw t) :=
    fun t ht => by
      have := M.isProbabilityMeasure_highestLaw ht
      exact (integrable_const _).indicator measurableSet_Ioi
  have key := SymmetricModel.equation_6_2 hm hx hx' h (hi x hx) (hi x' hx')
  rw [integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at key
  unfold SymmetricModel.highestCdf
  linarith

/-- **The payment linkage in the first-price auction** (Krishna, p. 111): `M^I(z, ·)` is
nonincreasing, and so `M₂^I(x, x) ≤ 0`. The book prints `< 0`. -/
theorem claim_7_payment_linkage_firstPrice (h : IsIncreasingEq M (firstPrice _ 0) β)
    (i : Fin (k + 2)) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types) :
    (∀ z ∈ closedSupport M.ω, ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' →
      mimicPay M (firstPrice _ 0) β i z x' ≤ mimicPay M (firstPrice _ 0) β i z x) ∧
    ∀ x ∈ openSupport M.ω, deriv (fun y => mimicPay M (firstPrice _ 0) β i x y) x ≤ 0 := by
  have key : ∀ z ∈ closedSupport M.ω, ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' →
      mimicPay M (firstPrice _ 0) β i z x' ≤ mimicPay M (firstPrice _ 0) β i z x := by
    intro z hz x hx x' hx' hxx
    rw [mimicPay_firstPrice h i hx hz, mimicPay_firstPrice h i hx' hz]
    exact mul_le_mul_of_nonneg_right (highestCdf_antitone hx hx' hxx z) (h.sold z hz)
  refine ⟨key, fun x hx => ?_⟩
  have hoc := openSupport_subset_closedSupport M.ω
  by_cases hd : DifferentiableAt ℝ (fun y => mimicPay M (firstPrice _ 0) β i x y) x
  · have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi x) (fun h => lt_irrefl x h)).1
      hd.hasDerivAt.hasDerivWithinAt
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hx)] with y hy hyo
    have hxy : x < y := hy
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (key x (hoc hx) x (hty x hx) y (hty y hyo) hxy.le)) (sub_pos.2 hxy).le
  · rw [deriv_zero_of_not_differentiableAt hd]

/-! ### The first-price payment is below the diagonal integral -/

/-- `G(x | x) L(y | x) ≤ G(y | y)` for `0 < y ≤ x`: `G(x | x) ≤ G(x | y)`, and the reverse hazard
rate `g(t | y) / G(t | y)` is at most `g(t | t) / G(t | t)` for `t ≥ y`. -/
theorem highestCdf_mul_kernel_le (hR : M.FirstPriceRegular) {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ M.types) (hy : y ∈ openSupport M.ω) :
    M.highestCdf y x * rateKernel M.hazard y x ≤ M.highestCdf y y := by
  have hyt := hR.types y hy
  have hxc := M.types_subset hx
  have hx0 := hy0.trans_le hyx
  have hrI := hR.isRate.int y x hy0 hyx (SymmetricModel.mem_bidDomain_of_types hR hx)
  have iG : IntervalIntegrable (M.highestDensity y) volume 0 x :=
    (SymmetricModel.integrable_highestDensity hyt).intervalIntegrable
  have hsub : Set.uIcc y x ⊆ Set.uIcc 0 x := by
    rw [Set.uIcc_of_le hyx, Set.uIcc_of_le hx0.le]; exact Set.Icc_subset_Icc_left hy0.le
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
    hsub
  have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := y) Set.left_mem_uIcc
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, M.highestDensity y s) *
    Real.exp (-∫ t in y..z, M.hazard t)
  have hF := aG.mul (ac_exp aP.neg)
  have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F ((M.highestDensity y z -
      M.hazard z * M.highestCdf y z) * Real.exp (-∫ t in y..z, M.hazard t)) z := by
    filter_upwards [iG.ae_hasDerivAt_integral, hrI.ae_hasDerivAt_integral] with z h1 h2 hz
    have hz0 : 0 < z := by rw [Set.uIcc_of_le hyx] at hz; exact hy0.trans_le hz.1
    refine ((h1 (hsub hz) 0 Set.left_mem_uIcc).mul
      (h2 hz y Set.left_mem_uIcc).neg.exp).congr_deriv ?_
    rw [SymmetricModel.highestCdf_eq_interval hyt hz0.le]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨-, h2⟩ := ac_integral_eq_sub (F := F) hF hd
  have hnp : F x - F y ≤ 0 := by
    rw [← h2, intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun z hz => ?_
    have hzo := mem_open_of_lt (hy0.trans hz.1) hz.2 hxc
    have e1 := SymmetricModel.equation_6_1_le hyt (hR.types z hzo) (hR.finite z hzo) hz.1.le
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (Real.exp_pos _).le
    rw [SymmetricModel.hazard, div_mul_eq_mul_div, le_div_iff₀ (hR.cdf_pos z hzo)]
    exact e1
  have e1 : F y = M.highestCdf y y := by
    simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact (SymmetricModel.highestCdf_eq_interval hyt hy0.le).symm
  have e2 : F x = M.highestCdf y x * rateKernel M.hazard y x := by
    simp only [F, rateKernel, SymmetricModel.highestCdf_eq_interval hyt hx0.le]
  linarith

/-- **The payment of the first-price auction is at most the all-pay bid**:
`G(x | x) β^I(x) ≤ ∫₀ˣ v(y, y) g(y | y) dy`. -/
theorem firstPrice_payment_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ openSupport M.ω)
    (hi : IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x)) :
    M.highestCdf x x * M.firstPriceBid v x ≤ ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ∧
      ((∀ y ∈ Set.Ioo 0 x, 0 < v y y) → (∀ y ∈ Set.Ioo 0 x, M.highestCdf x x < M.highestCdf y x) →
        M.highestCdf x x * M.firstPriceBid v x <
          ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y) := by
  have hxt := hR.types x hx
  have hxd := SymmetricModel.mem_bidDomain_of_types hR hxt
  have hoc := openSupport_subset_closedSupport M.ω
  have hr := hR.isRate
  have hV := hv.monotoneOn_diag.mono (SymmetricModel.bidDomain_subset (M := M))
  have hV0 : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy =>
    hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)
  have hsub : ∀ {y : ℝ}, y ∈ Set.Ioc 0 x → y ∈ openSupport M.ω := fun hy =>
    ⟨hy.1, lt_of_le_of_lt (by exact_mod_cast hy.2) hx.2⟩
  have hib := (hr.integrableOn_bid hV hV0 hx.1 hxd).const_mul (M.highestCdf x x)
  have e1 : M.highestCdf x x * M.firstPriceBid v x = ∫ y in Set.Ioc 0 x,
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) := by
    rw [SymmetricModel.firstPriceBid_eq_rateBid hxd, rateBid, hr.integral_rateLaw hx.1 hxd,
      integral_const_mul]
  have e2 : ∀ y ∈ Set.Ioc 0 x, v y y * M.highestDensity y y -
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) =
        v y y * M.hazard y * (M.highestCdf y y - M.highestCdf x x * rateKernel M.hazard y x) :=
    fun y hy => by
      have hG := hR.cdf_pos y (hsub hy)
      rw [show M.highestDensity y y = M.hazard y * M.highestCdf y y by
        rw [SymmetricModel.hazard, div_mul_cancel₀ _ hG.ne']]
      ring
  have h3 : ∀ y ∈ Set.Ioc 0 x, M.highestCdf x x * rateKernel M.hazard y x ≤ M.highestCdf y y :=
    fun y hy => (mul_le_mul_of_nonneg_right (highestCdf_antitone (hR.types y (hsub hy)) hxt hy.2 x)
      (rateKernel_pos _ _ _).le).trans (highestCdf_mul_kernel_le hR hy.1 hy.2 hxt (hsub hy))
  have h4 : ∀ y ∈ Set.Ioc 0 x, 0 ≤ v y y * M.highestDensity y y -
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) := fun y hy => by
    rw [e2 y hy]
    exact mul_nonneg (mul_nonneg (hv.diag_nonneg y (hoc (hsub hy)))
      (hR.hazard_pos (hsub hy)).le) (sub_nonneg.2 (h3 y hy))
  constructor
  · rw [e1]
    exact setIntegral_mono_on hib hi measurableSet_Ioc fun y hy => sub_nonneg.1 (h4 y hy)
  · intro hvp hGs
    rw [e1, ← sub_pos, ← integral_sub hi hib]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h4)) (hi.sub hib)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo 0 x) fun y hy => ?_)
    · rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 hx.1
    · have hy' := Set.Ioo_subset_Ioc_self hy
      refine ⟨ne_of_gt ?_, hy'⟩
      change 0 < v y y * M.highestDensity y y -
        M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x))
      rw [e2 y hy']
      refine mul_pos (mul_pos (hvp y hy) (hR.hazard_pos (hsub hy'))) (sub_pos.2 ?_)
      exact (mul_lt_mul_of_pos_right (hGs y hy) (rateKernel_pos _ _ _)).trans_le
        (highestCdf_mul_kernel_le hR hy.1 hy.2.le hxt (hsub hy'))

/-! ### The ranking -/

/-- **The all-pay auction yields at least the revenue of the first-price auction** (Krishna, p. 111)
if it has a symmetric and increasing equilibrium `β`. No differentiability is needed, and no
condition at the signal `0`. Moreover every type pays more on average in the all-pay auction, and
bids at least `∫₀ˣ v(y, y) g(y | y) dy`. The book claims a strict ranking; see
`claim_7_allPay_firstPrice_strict` and `claim_7_allPay_strict_printed_false`. -/
theorem claim_7_allPay_firstPrice (h : IsIncreasingEq M (allPay _) β) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue (allPay _) β ∧
      ∀ x ∈ openSupport M.ω, M.highestCdf x x * M.firstPriceBid v x ≤ β x ∧
        IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
        ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ β x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := h.sold
  have hI := firstPrice_isIncreasingEq hv hR hd
  have h1 : ∀ x ∈ openSupport M.ω,
      IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
        ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ β x := by
    intro x hx
    have := integral_le_payment (h.isIncentive hv 0) hv hR
      (fun y hy => by rw [mimicPay_allPay 0 (hβ0 y (hoc hy))]; exact hβ0 y (hoc hy))
      (fun z _ y hy _ => by
        rw [mimicPay_allPay 0 (hβ0 y (hoc hy)), mimicPay_allPay 0 (hβ0 y (hoc hy))]) hx
    rwa [mimicPay_allPay 0 (hβ0 x (hoc hx))] at this
  have h2 : ∀ x ∈ openSupport M.ω, M.highestCdf x x * M.firstPriceBid v x ≤ β x := fun x hx =>
    (firstPrice_payment_le hv hR hx (h1 x hx).1).1.trans (h1 x hx).2
  refine ⟨expRevenue_mono h hI fun i x hx hxo => ?_, fun x hx => ⟨h2 x hx, h1 x hx⟩⟩
  rw [mimicPay_firstPrice hI i hx (hoc hxo), mimicPay_allPay i (hβ0 x (hoc hxo))]
  exact h2 x hxo

/-- **The strict ranking** (Krishna, p. 111): if `G(z | ·)` is strictly decreasing, the all-pay
auction yields strictly more expected revenue than the first-price auction. -/
theorem claim_7_allPay_firstPrice_strict (h : IsIncreasingEq M (allPay _) β)
    (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    (hG : ∀ x ∈ openSupport M.ω, ∀ y ∈ Set.Ioo 0 x, M.highestCdf x x < M.highestCdf y x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) < M.expRevenue (allPay _) β := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := h.sold
  have hI := firstPrice_isIncreasingEq hv hR hd
  obtain ⟨iA, eA⟩ := h.expRevenue_eq
  obtain ⟨iB, eB⟩ := hI.expRevenue_eq
  have h1 := (claim_7_allPay_firstPrice h hv hR hd).2
  have h2 : ∀ i : Fin (k + 2), ∀ x ∈ M.types, x ∈ openSupport M.ω →
      mimicPay M (firstPrice _ 0) (M.firstPriceBid v) i x x < mimicPay M (allPay _) β i x x := by
    intro i x hx hxo
    rw [mimicPay_firstPrice hI i hx (hoc hxo), mimicPay_allPay i (hβ0 x (hoc hxo))]
    obtain ⟨-, h3, h4⟩ := h1 x hxo
    refine ((firstPrice_payment_le hv hR hxo h3).2 (fun y hy => ?_) (hG x hxo)).trans_le h4
    have hyc := mem_closed_of_le hy.1.le hy.2.le (hoc hxo)
    have := hd M.zero_mem_closedSupport hyc hy.1
    simpa only [hv.zero] using this
  rw [eA, eB]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have hP := M.isProbabilityMeasure_law
  have hQ : IsProbabilityMeasure (M.law.map fun x => x i) :=
    (M.law.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hae : ∀ᵐ x ∂(M.law.map fun x => x i),
      mimicPay M (firstPrice _ 0) (M.firstPriceBid v) i x x < mimicPay M (allPay _) β i x x :=
    (ae_signal_open M i).mono fun x hx => h2 i x hx.1 hx.2
  rw [← sub_pos, ← integral_sub (iA i) (iB i),
    integral_pos_iff_support_of_nonneg_ae (hae.mono fun x hx => (sub_pos.2 hx).le)
      ((iA i).sub (iB i))]
  refine pos_iff_ne_zero.2 fun h0 => hQ.ne_zero _ ?_
  refine ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 ?_)
  filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with x h3 h4
  exact h4 (sub_pos.2 h3).ne'

/-! ### The equilibrium of the all-pay auction -/

/-- **`β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy`** (Krishna, p. 111). -/
noncomputable def allPayBid (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y

/-- **The hypothesis for the all-pay auction** (Krishna, p. 111): `v(·, y) g(y | ·)` is
nondecreasing. All signals in `(0, ω)` are types, and `g(y | y) > 0` there. -/
structure AllPayRegular (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : Prop where
  types : ∀ t ∈ openSupport M.ω, t ∈ M.types
  posDiag : M.HasPosDiag
  mono : ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' → ∀ y ∈ openSupport M.ω,
    v x y * M.highestDensity x y ≤ v x' y * M.highestDensity x' y

theorem AllPayRegular.density_pos (hR : AllPayRegular M v) {y : ℝ} (hy : y ∈ openSupport M.ω) :
    0 < M.highestDensity y y := by
  have h1 : 0 < M.pairMass y y := hR.posDiag y hy
  have h2 : 0 < M.marg y := hR.types y hy
  unfold SymmetricModel.highestDensity
  positivity

/-- The integral defining `β^AP` is finite. -/
theorem integrableOn_allPay (hv : M.IsReducedValue v) (hR : AllPayRegular M v) {c : ℝ}
    (hc : c ∈ closedSupport M.ω) :
    IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 c) := by
  have hoc := openSupport_subset_closedSupport M.ω
  rcases hc.1.eq_or_lt with h0 | hc0
  · rw [← h0, Set.Ioc_self]; exact integrableOn_empty
  set e : ℝ → ℝ := fun y => (closedSupport M.ω).indicator (fun y => v y y) y *
    M.highestDensity y y with he
  have hem : Measurable e := (measurable_indicator_of_monotoneOn
    hv.monotoneOn_diag).mul (measurable_density_diag M)
  have ee : ∀ y ∈ openSupport M.ω, e y = v y y * M.highestDensity y y := fun y hy => by
    simp only [he, Set.indicator_of_mem (hoc hy)]
  -- the integral over `(0, z]` is at most `v(c, c)` for `z < c`
  have key : ∀ z ∈ Set.Ioo 0 c, IntegrableOn e (Set.Ioc 0 z) ∧
      ∫ y in Set.Ioc 0 z, ‖e y‖ ≤ v c c := by
    intro z hz
    have hzo := mem_open_of_lt hz.1 hz.2 hc
    have hzt := hR.types z hzo
    have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ openSupport M.ω := fun y hy =>
      ⟨hy.1, lt_of_le_of_lt (by exact_mod_cast hy.2) hzo.2⟩
    have hgi := (SymmetricModel.integrable_highestDensity hzt).const_mul (v c c)
    have hle : ∀ y ∈ Set.Ioc 0 z, ‖e y‖ ≤ v c c * M.highestDensity z y := by
      intro y hy
      have hyo := hsub y hy
      have hyt := hR.types y hyo
      have hg0 := SymmetricModel.highestDensity_nonneg hzt y
      rw [ee y hyo, Real.norm_of_nonneg (mul_nonneg (hv.diag_nonneg y (hoc hyo))
        (hR.density_pos hyo).le)]
      refine (hR.mono y hyt z hzt hy.2 y hyo).trans (mul_le_mul_of_nonneg_right ?_ hg0)
      exact hv.mono z (hoc hzo) c hc y (hoc hyo) c hc hz.2.le (hy.2.trans hz.2.le)
    have hi : IntegrableOn e (Set.Ioc 0 z) := hgi.integrableOn.mono' hem.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hle))
    refine ⟨hi, (setIntegral_mono_on hi.norm hgi.integrableOn measurableSet_Ioc hle).trans ?_⟩
    have := M.isProbabilityMeasure_highestLaw hzt
    have h1 : ∫ y in Set.Ioc 0 z, M.highestDensity z y = M.highestCdf z z := by
      rw [SymmetricModel.highestCdf_eq_interval hzt hz.1.le,
        intervalIntegral.integral_of_le hz.1.le]
    rw [integral_const_mul, h1]
    exact mul_le_of_le_one_right (hv.nonneg hc hc) measureReal_le_one
  have hseq : Tendsto (fun j : ℕ => c - c / ((j + 1 : ℕ) + 1)) atTop (nhds c) := by
    have h1 := (tendsto_nhdsWithin_iff.1 (IsRate.tendsto_div_nat hc0)).1
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_sub c
    rw [sub_zero] at h2
    exact h2
  have hmem : ∀ j : ℕ, c - c / ((j + 1 : ℕ) + 1) ∈ Set.Ioo 0 c := fun j => by
    have h1 : (1 : ℝ) < ((j + 1 : ℕ) + 1 : ℝ) := by
      push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    exact ⟨sub_pos.2 (div_lt_self hc0 h1), sub_lt_self _ (by positivity)⟩
  have hint : IntegrableOn e (Set.Ioc 0 c) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := v c c)
      (fun j => (key _ (hmem j)).1) hseq (.of_forall fun j => (key _ (hmem j)).2)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint ⊢
  exact hint.congr_fun (fun y hy => ee y (mem_open_of_lt hy.1 hy.2 hc)) measurableSet_Ioo

/-- `β^AP` is nonnegative and strictly increasing on `[0, ω]`, with `β^AP(0) = 0`. -/
theorem allPayBid_properties (hv : M.IsReducedValue v) (hR : AllPayRegular M v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    allPayBid M v 0 = 0 ∧ StrictMonoOn (allPayBid M v) (closedSupport M.ω) ∧
      (∀ x ∈ closedSupport M.ω, 0 ≤ allPayBid M v x) ∧
      ∀ c ∈ closedSupport M.ω, ContinuousOn (allPayBid M v) (Set.Icc 0 c) := by
  have h0 : allPayBid M v 0 = 0 := by
    rw [allPayBid, Set.Ioc_self, setIntegral_empty]
  have h1 : StrictMonoOn (allPayBid M v) (closedSupport M.ω) := by
    intro a ha b hb hab
    have hi := integrableOn_allPay hv hR hb
    have hsplit : allPayBid M v b = allPayBid M v a +
        ∫ y in Set.Ioc a b, v y y * M.highestDensity y y := by
      unfold allPayBid
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (Set.Ioc_subset_Ioc_right hab.le))
        (hi.mono_set (Set.Ioc_subset_Ioc_left ha.1)), Set.Ioc_union_Ioc_eq_Ioc ha.1 hab.le]
    have hpos : ∀ y ∈ Set.Ioo a b, 0 < v y y * M.highestDensity y y := fun y hy => by
      have hyo := mem_open_of_lt (ha.1.trans_lt hy.1) hy.2 hb
      have h2 := hd M.zero_mem_closedSupport (openSupport_subset_closedSupport _ hyo) hyo.1
      simp only [hv.zero] at h2
      exact mul_pos h2 (hR.density_pos hyo)
    rw [hsplit, integral_Ioc_eq_integral_Ioo]
    refine lt_add_of_pos_right _ ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy => (hpos y hy).le))
      (hi.mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left ha.1)))]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo a b) fun y hy => ⟨(hpos y hy).ne', hy⟩)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  refine ⟨h0, h1, fun x hx => ?_, fun c hc => ?_⟩
  · rw [← h0]; exact h1.monotoneOn M.zero_mem_closedSupport hx hx.1
  · have hi := integrableOn_allPay hv hR hc
    have h2 : IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Icc 0 c) := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.continuousOn_primitive h2

/-- The profit of a type `x` who bids `β^AP(z)` is largest at `z = x`. -/
theorem allPay_mimic_le (hv : M.IsReducedValue v) (hR : AllPayRegular M v) {x z : ℝ}
    (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) :
    winValue M v z x - allPayBid M v z ≤ winValue M v x x - allPayBid M v x := by
  have hxc := M.types_subset hx
  have hoc := openSupport_subset_closedSupport M.ω
  set D : ℝ → ℝ := fun y => v x y * M.highestDensity x y - v y y * M.highestDensity y y
  have hU : ∀ c ∈ closedSupport M.ω, IntegrableOn D (Set.Ioc 0 c) ∧
      winValue M v c x - allPayBid M v c = ∫ y in Set.Ioc 0 c, D y := fun c hc => by
    have i1 := (integrable_v_density hv hx).integrableOn (s := Set.Ioc 0 c)
    have i2 := integrableOn_allPay hv hR hc
    refine ⟨i1.sub i2, ?_⟩
    rw [winValue, SymmetricModel.setIntegral_highestLaw hx measurableSet_Ioc, allPayBid]
    exact (integral_sub i1 i2).symm
  rw [(hU z hz).2, (hU x hxc).2]
  rcases le_total z x with h | h
  · have hi := (hU x hxc).1
    rw [← Set.Ioc_union_Ioc_eq_Ioc hz.1 h, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right h))
      (hi.mono_set (Set.Ioc_subset_Ioc_left hz.1))]
    refine le_add_of_nonneg_right ?_
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy => sub_nonneg.2 ?_
    have hyo := mem_open_of_lt (hz.1.trans_lt hy.1) hy.2 hxc
    exact hR.mono y (hR.types y hyo) x hx hy.2.le y hyo
  · have hi := (hU z hz).1
    rw [← Set.Ioc_union_Ioc_eq_Ioc hxc.1 h, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right h))
      (hi.mono_set (Set.Ioc_subset_Ioc_left hxc.1))]
    refine add_le_of_nonpos_right ?_
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun y hy => sub_nonpos.2 ?_
    have hyo := mem_open_of_lt (hxc.1.trans_lt hy.1) hy.2 hz
    exact hR.mono x hx y (hR.types y hyo) hy.1.le y hyo

/-- **The equilibrium of the all-pay auction** (Krishna, p. 111): if `v(·, y) g(y | ·)` is
nondecreasing, then `β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy` is a symmetric and increasing equilibrium.
It is optimal against all bids, not only against bids in the range of `β^AP`. -/
theorem claim_7_allPay_equilibrium (hv : M.IsReducedValue v) (hR : AllPayRegular M v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (allPay _) (allPayBid M v) ∧
      IsIncreasingEq M (allPay _) (allPayBid M v) := by
  obtain ⟨h0, hβ, hβ0, hβc⟩ := allPayBid_properties hv hR hd
  have h0c := M.zero_mem_closedSupport
  have hbd : ∀ b : Fin (k + 2) → ℝ, (∀ j, 0 ≤ b j) → ∀ i,
      0 ≤ (allPay _).payment b i ∧ (allPay _).payment b i ≤ b i := fun b hb i => by
    rw [allPay_payment, max_eq_left (hb i)]; exact ⟨hb i, le_rfl⟩
  suffices hE : M.IsSymmetricEq (allPay _) (allPayBid M v) from
    ⟨hE, isIncreasingEq_of_bounds allPay_isMeasurable hbd hβ hβ0 hβ0 hE⟩
  intro i x hx b
  have hP := (M.signals.post_spec i).markov
  have hxc := M.types_subset hx
  set β := allPayBid M v with hβdef
  -- the profit from the bid `β(z)`
  have hU : ∀ z ∈ closedSupport M.ω, (M.auction (allPay _)).interim (fun _ => β) i x (β z) =
      winValue M v z x - β z := fun z hz => by
    rw [interim_eq hv hβ hβ0 hx hz i, mimicPay_allPay i (hβ0 z hz)]
    simp only [allPay_payment, Function.update_self]
    exact integrable_const _
  have hU0 : 0 ≤ winValue M v x x - β x := by
    have := allPay_mimic_le hv hR hx h0c
    rwa [winValue, Set.Ioc_self, setIntegral_empty, ← hβdef, h0, sub_zero] at this
  change (M.auction (allPay _)).interim (fun _ => β) i x b ≤
    (M.auction (allPay _)).interim (fun _ => β) i x (β x)
  rw [hU x hxc]
  have hpay : ∀ y : Fin (k + 2) → ℝ, (M.auction (allPay _)).devPayoff (fun _ => β) i b y =
      winProb 0 (Function.update (fun j => β (y j)) i b) i * M.val i y - max b 0 := fun y => by
    refine ((allPay _).payoff_eq _ i (M.val i y)).trans ?_
    rw [allPay_payment]
    change winProb 0 (Function.update (fun j => β (y j)) i b) i * M.val i y -
      max (Function.update (fun j => β (y j)) i b i) 0 = _
    rw [Function.update_self]
  -- negative bids lose and cost nothing
  rcases lt_or_ge b 0 with hb | hb
  · refine le_trans (le_of_eq ?_) hU0
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    rw [hpay y, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul,
      max_eq_right hb.le, sub_zero]
    rfl
  by_cases hex : ∃ c ∈ closedSupport M.ω, b ≤ β c
  · -- the bid is in the range of `β`
    obtain ⟨c, hc, hbc⟩ := hex
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hc.1 (hβc c hc)
      (show b ∈ Set.Icc (β 0) (β c) from ⟨by rw [h0]; exact hb, hbc⟩)
    have hzc := mem_closed_of_le hz.1 hz.2 hc
    rw [← hzb, hU z hzc]
    exact allPay_mimic_le hv hR hx hzc
  · -- the bid is above the range of `β`
    push Not at hex
    obtain ⟨hvi, hve⟩ := SymmetricModel.integrable_v hv hx
    have hvali := integrable_val_post hx i
    have hvale : ∫ y, M.val i y ∂(M.signals.post i x) = ∫ s, v x s ∂(M.highestLaw x) :=
      (M.integral_post hx i M.u).trans hve.symm
    have h1 : (M.auction (allPay _)).interim (fun _ => β) i x b ≤
        max (∫ s, v x s ∂(M.highestLaw x) - b) 0 := by
      by_cases hi : Integrable (fun y => (M.auction (allPay _)).devPayoff (fun _ => β) i b y)
          (M.signals.post i x)
      · refine le_max_of_le_left ?_
        rw [← hvale]
        have h2 : (∫ y, M.val i y ∂(M.signals.post i x)) - b =
            ∫ y, (M.val i y - b) ∂(M.signals.post i x) := by
          rw [integral_sub hvali (integrable_const b), integral_const, probReal_univ, one_smul]
        rw [h2]
        refine integral_mono_ae hi (hvali.sub (integrable_const b)) ?_
        filter_upwards [M.ae_post_mem_cube hx i] with y hy
        rw [hpay y, max_eq_left hb]
        have h3 : 0 ≤ M.val i y := M.u_nonneg ((ownFirst_mem_cube i).2 hy)
        exact sub_le_sub_right (mul_le_of_le_one_left h3 (winProb_le_one _ _ _)) b
      · exact le_max_of_le_right (le_of_eq (integral_undef hi))
    refine h1.trans (max_le ?_ hU0)
    obtain ⟨z, m, hzS, hz⟩ := SymmetricModel.exists_seq_cofinal ⟨0, h0c⟩
    have hlim : Tendsto (fun n => winValue M v (z n) x) atTop
        (nhds (∫ s, v x s ∂(M.highestLaw x))) := by
      unfold winValue
      simp only [← integral_indicator measurableSet_Ioc]
      refine tendsto_integral_of_dominated_convergence (fun s => |v x s|)
        (fun n => hvi.aestronglyMeasurable.indicator measurableSet_Ioc) hvi.abs
        (fun n => .of_forall fun s => ?_) ?_
      · rw [Real.norm_eq_abs]
        simp only [Set.indicator]
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      · filter_upwards [M.ae_highestLaw hx, measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton m)),
          measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton (0 : ℝ)))] with s hs hm hs0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz s hs.1 hm] with n hn
        exact (Set.indicator_of_mem (show s ∈ Set.Ioc 0 (z n) from
          ⟨lt_of_le_of_ne hs.1.1 fun h => hs0 h.symm, hn⟩) (v x)).symm
    refine le_of_tendsto (hlim.sub_const b) (.of_forall fun n => ?_)
    have h4 := allPay_mimic_le hv hR hx (hzS n)
    have h5 := hex (z n) (hzS n)
    linarith

/-- Every symmetric and increasing equilibrium of the all-pay auction bids at least
`∫₀ˣ v(y, y) g(y | y) dy`, without any further hypothesis. -/
theorem claim_7_allPay_lower_bound (h : IsIncreasingEq M (allPay _) β) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    ∀ x ∈ openSupport M.ω, allPayBid M v x ≤ β x := fun x hx =>
  ((claim_7_allPay_firstPrice h hv hR hd).2 x hx).2.2

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The symmetric model with a public signal

Krishna, *Auction Theory*, §7.2 (p. 108). The seller observes a random variable `S`. The value of
bidder `i` is `u(S, X_i, X_{-i})`, and `(S, X₁, ..., X_N)` are affiliated with a joint density that
is symmetric in the signals of the bidders. The public signal is not exchangeable with them.

* `PublicModel k`: the model with `N = k + 2` bidders. `S` is real valued with values in `[0, ω_S]`.
* `PublicModel.states`: the realizations `s` with a positive density and finite expected values.
* `PublicModel.given s`: the symmetric model of Chapter 6 that the bidders face if `S = s` has
  been made public. All results of Chapter 6 apply to it, in particular its equilibria are
  equilibria of the auction with the public signal `s`.
* `PublicModel.IsHidden M`: `M` is the symmetric model without the public signal, where `S` has
  been integrated out.
* `equation_7_4`, `equation_7_5`, `equation_7_6`: `v(x, y)` and `v̂(s, x, y)`.
* `claim_7_publicValue_mono`, `claim_7_publicValue_zero`: `v̂` is nondecreasing in all three
  arguments, and `v̂(0, 0, 0) = 0`.

The value at the profile `x = 0` is a null event. In the model given `s` it is set to zero, so that
the normalization `v̂(s, 0, 0) = 0` of Chapter 6 holds; `v̂(s, x, y)` at positive signals is not
affected. The book has `v_i(0) = 0` only if the public signal is zero as well. It is important
that `v̂(s, x, x)` need not tend to `0` as `x → 0`; then condition (2) of Proposition 7.1 fails,
and the proofs in the next modules do not use it.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- **The symmetric model with a public signal** (Krishna, p. 108): the joint density `f(s, x)` of
`(S, X₁, ..., X_N)`, affiliated in all `N + 1` arguments and symmetric in `x`, and the values
`v_i = u(s, x_i, x_{-i})`, nondecreasing in all arguments and symmetric in `x_{-i}`. Expected values
are finite, before anything is known, given `S = s` and the own signal, and given the own signal. -/
structure PublicModel (k : ℕ) where
  ωS : EReal
  ω : EReal
  f : ℝ → (Fin (k + 2) → ℝ) → ℝ
  u : ℝ → (Fin (k + 2) → ℝ) → ℝ
  ω_pos : 0 < ω
  f_meas : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => f p.1 p.2
  f_nonneg : ∀ s x, 0 ≤ f s x
  f_one : ∫ p : ℝ × (Fin (k + 2) → ℝ), f p.1 p.2 = 1
  f_symm : ∀ s, SymmetricDensity (f s)
  f_aff : Affiliated fun p : ℝ × (Fin (k + 2) → ℝ) => f p.1 p.2
  f_zero : ∀ s x, ¬ (s ∈ closedSupport ωS ∧ x ∈ cube (k + 2) ω) → f s x = 0
  u_meas : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => u p.1 p.2
  u_symm : ∀ s, ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
    u s (Fin.cons x (y ∘ σ)) = u s (Fin.cons x y)
  u_mono : ∀ s ∈ closedSupport ωS, ∀ s' ∈ closedSupport ωS, ∀ x ∈ cube (k + 2) ω,
    ∀ x' ∈ cube (k + 2) ω, s ≤ s' → x ≤ x' → u s x ≤ u s' x'
  u_zero : u 0 (fun _ => 0) = 0
  u_int : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => u p.1 p.2 * f p.1 p.2
  u_int_slice : ∀ s t, 0 < (∫ w : Fin (k + 1) → ℝ, f s (Fin.cons t w)) →
    Integrable fun w : Fin (k + 1) → ℝ => u s (Fin.cons t w) * f s (Fin.cons t w)

namespace PublicModel

variable {k : ℕ} (P : PublicModel k)

/-- The marginal density of the public signal. -/
noncomputable def stateDensity (s : ℝ) : ℝ := ∫ x, P.f s x

/-- The realizations of the public signal with positive density and finite expected values. Almost
every realization belongs to this set (`ae_states`). -/
def states : Set ℝ := {s | 0 < P.stateDensity s ∧ Integrable fun x => P.u s x * P.f s x}

variable {P}

theorem f_int {s : ℝ} (hs : s ∈ P.states) : Integrable (P.f s) := by
  by_contra h
  exact absurd (integral_undef h) (ne_of_gt hs.1)

theorem states_subset : P.states ⊆ closedSupport P.ωS := fun s hs => by
  by_contra h
  refine absurd hs.1 (not_lt.2 (le_of_eq ?_))
  exact integral_eq_zero_of_ae (.of_forall fun x => P.f_zero s x fun h' => h h'.1)

theorem u_nonneg {s : ℝ} (hs : s ∈ closedSupport P.ωS) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) P.ω) : 0 ≤ P.u s x := by
  have h0 : (0 : ℝ) ∈ closedSupport P.ω := ⟨le_rfl, by exact_mod_cast P.ω_pos.le⟩
  have h1 : (0 : ℝ) ∈ closedSupport P.ωS := mem_closed_of_le le_rfl hs.1 hs
  rw [← P.u_zero]
  exact P.u_mono 0 h1 s hs _ (mem_cube.2 fun _ => h0) x hx hs.1 fun i => (mem_cube.1 hx i).1

theorem uf_nonneg (s : ℝ) (x : Fin (k + 2) → ℝ) : 0 ≤ P.u s x * P.f s x := by
  by_cases h : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  · exact mul_nonneg (u_nonneg h.1 h.2) (P.f_nonneg s x)
  · rw [P.f_zero s x h, mul_zero]

theorem integrable_f : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => P.f p.1 p.2 := by
  by_contra h
  have := P.f_one
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- Outside of `states` the density of the public signal and the bidders' signals is zero, up to a
null set. -/
theorem ae_states : ∀ᵐ s, s ∉ P.states → ∀ᵐ x, P.f s x = 0 := by
  have h1 := (integrable_f (P := P)).prod_right_ae
  have h2 := P.u_int.prod_right_ae
  filter_upwards [h1, h2] with s h1 h2 hs
  have h3 : ¬ 0 < P.stateDensity s := fun h => hs ⟨h, h2⟩
  have h4 : P.stateDensity s = 0 :=
    le_antisymm (not_lt.1 h3) (integral_nonneg fun x => P.f_nonneg s x)
  exact (integral_eq_zero_iff_of_nonneg (fun x => P.f_nonneg s x) h1).1 h4

theorem measurable_stateDensity : Measurable P.stateDensity :=
  (P.f_meas.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurableSet_states : MeasurableSet P.states := by
  have hm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.u p.1 p.2 * P.f p.1 p.2 :=
    P.u_meas.mul P.f_meas
  exact (measurableSet_lt measurable_const measurable_stateDensity).inter
    (measurableSet_integrable hm.stronglyMeasurable)

/-- The value of the first bidder given the public signal, set to zero at the profile `0`. -/
noncomputable def givenValue (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  ({fun _ => 0}ᶜ : Set (Fin (k + 2) → ℝ)).indicator (P.u s) x

theorem givenValue_of_ne {s : ℝ} {x : Fin (k + 2) → ℝ} (h : x ≠ fun _ => 0) :
    P.givenValue s x = P.u s x := Set.indicator_of_mem h _

theorem givenValue_zero (s : ℝ) : P.givenValue s (fun _ => 0) = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton _)) _

theorem cons_ne_zero_ae (t : ℝ) :
    ∀ᵐ w : Fin (k + 1) → ℝ, (Fin.cons t w : Fin (k + 2) → ℝ) ≠ fun _ => 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (measure_singleton (μ := volume) (fun _ : Fin (k + 1) => (0 : ℝ)))] with w hw h
  exact hw (funext fun j => by simpa using congrFun h j.succ)

/-- **The model given `S = s`** (Krishna, p. 108): the bidders know the public signal `s`, and their
signals have the conditional density `f(s, ·) / f_S(s)`. -/
noncomputable def given (P : PublicModel k) (s : ℝ) (hs : s ∈ P.states) : SymmetricModel k where
  ω := P.ω
  f x := P.f s x / P.stateDensity s
  u := P.givenValue s
  ω_pos := P.ω_pos
  f_meas := (P.f_meas.comp measurable_prodMk_left).div_const _
  f_nonneg x := div_nonneg (P.f_nonneg s x) hs.1.le
  f_one := by rw [integral_div]; exact div_self hs.1.ne'
  f_symm σ x := congrArg (· / P.stateDensity s) (P.f_symm s σ x)
  f_aff x y := by
    have h := P.f_aff (s, x) (s, y)
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right h (mul_self_nonneg _)
  f_zero x hx := by rw [P.f_zero s x fun h => hx h.2, zero_div]
  u_meas := (P.u_meas.comp measurable_prodMk_left).indicator (measurableSet_singleton _).compl
  u_symm σ x y := by
    by_cases h : (Fin.cons x y : Fin (k + 2) → ℝ) = fun _ => 0
    · have h0 : x = 0 := by simpa using congrFun h 0
      have hy : y = fun _ => 0 := funext fun j => by simpa using congrFun h j.succ
      subst h0; subst hy; rfl
    · have h' : (Fin.cons x (y ∘ σ) : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun h' => h (by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using congrFun h' 0
        · simpa using congrFun h' (σ.symm j).succ)
      rw [givenValue_of_ne h, givenValue_of_ne h', P.u_symm]
  u_mono x hx y hy hxy := by
    have hsc := states_subset hs
    by_cases h : x = fun _ => 0
    · rw [h, givenValue_zero]
      by_cases h' : y = fun _ => 0
      · rw [h', givenValue_zero]
      · rw [givenValue_of_ne h']; exact u_nonneg hsc hy
    · have h' : y ≠ fun _ => 0 := fun h' => h (funext fun j =>
        le_antisymm ((hxy j).trans_eq (congrFun h' j)) (mem_cube.1 hx j).1)
      rw [givenValue_of_ne h, givenValue_of_ne h']
      exact P.u_mono s hsc s hsc x hx y hy le_rfl hxy
  u_zero := givenValue_zero s
  u_int := by
    refine (hs.2.div_const (P.stateDensity s)).congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (fun _ : Fin (k + 2) => (0 : ℝ)))] with x hx
    rw [givenValue_of_ne hx, mul_div_assoc]
  u_int_slice t ht := by
    rw [integral_div] at ht
    have h := P.u_int_slice s t ((div_pos_iff_of_pos_right hs.1).1 ht)
    refine (h.div_const (P.stateDensity s)).congr ?_
    filter_upwards [cons_ne_zero_ae t] with w hw
    rw [givenValue_of_ne hw, mul_div_assoc]

/-- **The model without public information** (Krishna, p. 108, before (7.4)): `M` is the symmetric
model in which the public signal has been integrated out. The signals of the bidders have the
marginal density `f̄(x) = ∫ f(s, x) ds`, and the value of the first bidder given all signals is
`E[u(S, x) | X = x]`. As in `given`, nothing is required at the null profile `x = 0`. The field
`off` chooses the version of the joint density that is zero at impossible public signals; by
`ae_states` it is no restriction on the joint law. -/
structure IsHidden (P : PublicModel k) (M : SymmetricModel k) : Prop where
  ω_eq : M.ω = P.ω
  int : ∀ x, Integrable fun s => P.f s x
  int_u : ∀ x, x ≠ (fun _ => 0) → Integrable fun s => P.u s x * P.f s x
  off : ∀ᵐ s, s ∉ P.states → ∀ x, P.f s x = 0
  density : ∀ x, M.f x = ∫ s, P.f s x
  value : ∀ x, x ≠ (fun _ => 0) → M.u x * M.f x = ∫ s, P.u s x * P.f s x

/-! ### The value functions `v` and `v̂` -/

/-- The profile with `X₁ = x`, `Y₁ = y` and the remaining signals `z`. -/
def profile (x y : ℝ) (z : Fin k → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)

theorem measurable_profile : Measurable fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
    profile q.1.1 q.1.2 q.2 :=
  (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_profile_slice (x y : ℝ) : Measurable fun z : Fin k → ℝ => profile x y z :=
  (measurable_profile (k := k)).comp (measurable_prodMk_left (x := ((x, y) : ℝ × ℝ)))

theorem profile_mono {x x' y y' : ℝ} {z z' : Fin k → ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (hz : z ≤ z') : profile x y z ≤ profile x' y' z' :=
  SymmetricModel.cons_cons_mono hx hy hz

theorem profile_ne_zero {x y : ℝ} (h : ¬ (x = 0 ∧ y = 0)) (z : Fin k → ℝ) :
    profile x y z ≠ fun _ => 0 := fun h' =>
  h ⟨by simpa [profile] using congrFun h' 0, by simpa [profile] using congrFun h' 1⟩

/-- The joint density of `(S, X₁, Y₁)` at `(s, x, y)`, up to the factor `N - 1`. -/
noncomputable def publicMass (P : PublicModel k) (s x y : ℝ) : ℝ :=
  ∫ z in Set.Iic (fun _ : Fin k => y), P.f s (profile x y z)

/-- **`v̂(s, x, y) = E[V₁ | S = s, X₁ = x, Y₁ = y]`** (Krishna, equation (7.5), p. 108), through the
joint density. -/
noncomputable def publicValue (P : PublicModel k) (s x y : ℝ) : ℝ :=
  (∫ z in Set.Iic (fun _ : Fin k => y), P.u s (profile x y z) * P.f s (profile x y z)) /
    P.publicMass s x y

theorem publicMass_nonneg (s x y : ℝ) : 0 ≤ P.publicMass s x y :=
  integral_nonneg fun _ => P.f_nonneg _ _

theorem pairMass_given {s : ℝ} (hs : s ∈ P.states) (x y : ℝ) :
    (P.given s hs).pairMass x y = P.publicMass s x y / P.stateDensity s := by
  rw [publicMass, ← integral_div]; rfl

theorem mem_pairs_given {s : ℝ} (hs : s ∈ P.states) {x y : ℝ} :
    (x, y) ∈ (P.given s hs).pairs ↔ 0 < P.publicMass s x y := by
  change 0 < (P.given s hs).pairMass x y ↔ _
  rw [pairMass_given hs, div_pos_iff_of_pos_right hs.1]

/-- **Equation (7.5)** (Krishna, p. 108): `v̂(s, ·, ·)` is the function `v` of Chapter 6 for the
model given `S = s`, at all pairs of signals that are possible given `s`, except `(0, 0)`. -/
theorem equation_7_5 {s : ℝ} (hs : s ∈ P.states) {v : ℝ → ℝ → ℝ}
    (hv : (P.given s hs).IsReducedValue v) {x y : ℝ} (h : 0 < P.publicMass s x y)
    (h0 : ¬ (x = 0 ∧ y = 0)) : v x y = P.publicValue s x y := by
  rw [hv.eq_condVal x y ((mem_pairs_given hs).2 h), SymmetricModel.condVal, pairMass_given hs,
    publicValue]
  have e : ∫ z in Set.Iic (fun _ : Fin k => y),
      (P.given s hs).u (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) *
        (P.given s hs).f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) =
      (∫ z in Set.Iic (fun _ : Fin k => y), P.u s (profile x y z) * P.f s (profile x y z)) /
        P.stateDensity s := by
    rw [← integral_div]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change P.givenValue s (profile x y z) * (P.f s (profile x y z) / P.stateDensity s) = _
    rw [givenValue_of_ne (profile_ne_zero h0 z)]
    exact (mul_div_assoc _ _ _).symm
  rw [e, div_div_div_cancel_right₀ hs.1.ne']

theorem profile_mem_cube {x y : ℝ} {z : Fin k → ℝ} : profile x y z ∈ cube (k + 2) P.ω ↔
    x ∈ closedSupport P.ω ∧ y ∈ closedSupport P.ω ∧ z ∈ cube k P.ω := by
  rw [profile, cons_mem_cube, cons_mem_cube]

theorem integrableOn_of_mass {s x y : ℝ} (h : 0 < P.publicMass s x y) :
    IntegrableOn (fun z : Fin k → ℝ => P.f s (profile x y z)) (Set.Iic fun _ => y) := by
  by_contra hi
  exact absurd (integral_undef hi) (ne_of_gt h)

theorem integrableOn_value {s x y : ℝ} (h : 0 < P.publicMass s x y) :
    IntegrableOn (fun z : Fin k → ℝ => P.u s (profile x y z) * P.f s (profile x y z))
      (Set.Iic fun _ => y) := by
  have hm : Measurable fun z : Fin k → ℝ => (s, profile x y z) :=
    measurable_const.prodMk (measurable_profile_slice x y)
  refine ((integrableOn_of_mass h).const_mul (P.u s (profile x y fun _ => y))).mono'
    ((P.u_meas.comp hm).mul (P.f_meas.comp hm)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (uf_nonneg _ _)]
  by_cases hc : s ∈ closedSupport P.ωS ∧ profile x y z ∈ cube (k + 2) P.ω
  · obtain ⟨h1, h2, h3⟩ := profile_mem_cube.1 hc.2
    refine mul_le_mul_of_nonneg_right ?_ (P.f_nonneg _ _)
    exact P.u_mono s hc.1 s hc.1 _ hc.2 _
      (profile_mem_cube.2 ⟨h1, h2, mem_cube.2 fun _ => h2⟩) le_rfl
      (profile_mono le_rfl le_rfl hz)
  · simp only [P.f_zero _ _ hc, mul_zero, le_refl]

/-- **"Because of affiliation, `v̂` is an increasing function of its arguments"** (Krishna, p. 108):
`v̂` is nondecreasing in all three arguments jointly, at the points where the joint density of
`(S, X₁, Y₁)` is positive. -/
theorem claim_7_publicValue_mono {s s' x x' y y' : ℝ} (h : 0 < P.publicMass s x y)
    (h' : 0 < P.publicMass s' x' y') (hs : s ≤ s') (hx : x ≤ x') (hy : y ≤ y') :
    P.publicValue s x y ≤ P.publicValue s' x' y' := by
  set c : (ℝ × ℝ × ℝ) × (Fin k → ℝ) → ℝ × (Fin (k + 2) → ℝ) :=
    fun q => (q.1.1, profile q.1.2.1 q.1.2.2 q.2) with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_fst).prodMk
    (measurable_profile.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hS : IsSublattice (closedSupport P.ωS ×ˢ cube (k + 2) P.ω) :=
    ⟨fun p hp q hq => ⟨LinearOrder.supClosed _ hp.1 hq.1,
        (isSublattice_cube _ _).supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨LinearOrder.infClosed _ hp.1 hq.1,
        (isSublattice_cube _ _).infClosed hp.2 hq.2⟩⟩
  have hD : IsSublattice (c ⁻¹' (closedSupport P.ωS ×ˢ cube (k + 2) P.ω)) :=
    ⟨fun p hp q hq => by
      rw [Set.mem_preimage, hsup]; exact hS.supClosed hp hq,
    fun p hp q hq => by
      rw [Set.mem_preimage, hinf]; exact hS.infClosed hp hq⟩
  exact condMeanOn_mono (f := fun q => P.f (c q).1 (c q).2) (γ := fun q => P.u (c q).1 (c q).2)
    (affiliatedLaw_volume_pi (Fin k)) (P.f_aff.comp hsup hinf) (P.f_meas.comp hc)
    (fun _ => P.f_nonneg _ _) hD
    (hc ((measurableSet_closedSupport _).prod (measurableSet_cube _ _)))
    (fun p hp => P.f_zero _ _ hp)
    (fun p hp q hq hpq => P.u_mono _ hp.1 _ hq.1 _ hp.2 _ hq.2 hpq.1.1
      (profile_mono hpq.1.2.1 hpq.1.2.2 hpq.2))
    (P.u_meas.comp hc) (show ((s, x, y) : ℝ × ℝ × ℝ) ≤ (s', x', y') from ⟨hs, hx, hy⟩)
    measurableSet_Iic measurableSet_Iic (strongSetLE_Iic fun _ => hy) (integrableOn_value h)
    (integrableOn_value h') h h'

/-- **`v̂(0, 0, 0) = 0`** (Krishna, p. 108). -/
theorem claim_7_publicValue_zero : P.publicValue 0 0 0 = 0 := by
  have : ∫ z in Set.Iic (fun _ : Fin k => (0 : ℝ)),
      P.u 0 (profile 0 0 z) * P.f 0 (profile 0 0 z) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    by_cases hc : (0 : ℝ) ∈ closedSupport P.ωS ∧ profile 0 0 z ∈ cube (k + 2) P.ω
    · have hz0 : z = fun _ => 0 := funext fun j =>
        le_antisymm (hz j) (mem_cube.1 (profile_mem_cube.1 hc.2).2.2 j).1
      have : profile 0 0 z = fun _ => 0 := by
        rw [hz0]; funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [profile]
      rw [this, P.u_zero, zero_mul]
    · rw [P.f_zero _ _ hc, mul_zero]
  rw [publicValue, this, zero_div]

namespace IsHidden

variable {M : SymmetricModel k}

/-- The joint density of the public signal and the lower signals, given `X₁ = x` and `Y₁ = y`, is
integrable at the possible pairs. -/
theorem integrable_joint (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    Integrable (fun p : ℝ × (Fin k → ℝ) => P.f p.1 (profile x y p.2))
      (volume.prod (volume.restrict (Set.Iic fun _ => y))) ∧
    (¬ (x = 0 ∧ y = 0) →
      Integrable (fun p : ℝ × (Fin k → ℝ) => P.u p.1 (profile x y p.2) * P.f p.1 (profile x y p.2))
        (volume.prod (volume.restrict (Set.Iic fun _ => y)))) := by
  have hm : Measurable fun p : ℝ × (Fin k → ℝ) => (p.1, profile x y p.2) :=
    measurable_fst.prodMk ((measurable_profile_slice x y).comp measurable_snd)
  constructor
  · refine (integrable_prod_iff' (P.f_meas.comp hm).aestronglyMeasurable).2
      ⟨.of_forall fun z => h.int (profile x y z), ?_⟩
    refine (SymmetricModel.finiteAt_of_mem_pairs hp).congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply, Real.norm_of_nonneg (P.f_nonneg _ _)]
    exact h.density _
  · intro h0
    refine (integrable_prod_iff' ((P.u_meas.mul P.f_meas).comp hm).aestronglyMeasurable).2
      ⟨.of_forall fun z => h.int_u _ (profile_ne_zero h0 z), ?_⟩
    refine (M.isValueLike_u.integrableOn hp).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply, Function.comp_apply, Real.norm_of_nonneg (uf_nonneg _ _)]
    exact h.value _ (profile_ne_zero h0 z)

/-- The joint density of `(X₁, Y₁)` is the integral over the public signal. -/
theorem pairMass_eq (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    M.pairMass x y = ∫ s, P.publicMass s x y := by
  unfold SymmetricModel.pairMass publicMass
  rw [integral_integral_swap (h.integrable_joint hp).1]
  exact integral_congr_ae (.of_forall fun z => h.density _)

/-- **Equation (7.4)** (Krishna, p. 108): `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` is the ratio of
integrals over the public signal and the remaining signals: the public information has been
integrated out. -/
theorem equation_7_4 (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {x y : ℝ}
    (hp : (x, y) ∈ M.pairs) (h0 : ¬ (x = 0 ∧ y = 0)) :
    v x y = (∫ s, ∫ z in Set.Iic (fun _ : Fin k => y),
      P.u s (profile x y z) * P.f s (profile x y z)) / ∫ s, P.publicMass s x y := by
  rw [hv.eq_condVal x y hp, SymmetricModel.condVal, h.pairMass_eq hp,
    integral_integral_swap ((h.integrable_joint hp).2 h0)]
  congr 1
  exact integral_congr_ae (.of_forall fun z => h.value _ (profile_ne_zero h0 z))

/-- `v̂(s, x, y)` times the density of `(S, X₁, Y₁)` is the integral of the values. -/
theorem publicValue_mul (h : P.IsHidden M) {x y : ℝ} (hp : (x, y) ∈ M.pairs) :
    ∀ᵐ s, P.publicValue s x y * P.publicMass s x y = ∫ z in Set.Iic (fun _ : Fin k => y),
      P.u s (profile x y z) * P.f s (profile x y z) := by
  filter_upwards [(h.integrable_joint hp).1.prod_right_ae] with s hs
  rcases (publicMass_nonneg (P := P) s x y).eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun z => P.f_nonneg _ _) hs).1 h1.symm
    refine (integral_eq_zero_of_ae (h2.mono fun z hz => ?_)).symm
    have hz' : P.f s (profile x y z) = 0 := hz
    simp only [hz', mul_zero, Pi.zero_apply]
  · rw [publicValue, div_mul_cancel₀ _ h1.ne']

/-- **Equation (7.6)** (Krishna, p. 108): `v(x, y) = E[v̂(S, X₁, Y₁) | X₁ = x, Y₁ = y]`. -/
theorem equation_7_6 (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {x y : ℝ}
    (hp : (x, y) ∈ M.pairs) (h0 : ¬ (x = 0 ∧ y = 0)) :
    v x y = (∫ s, P.publicValue s x y * P.publicMass s x y) / ∫ s, P.publicMass s x y := by
  rw [h.equation_7_4 hv hp h0, integral_congr_ae (h.publicValue_mul hp)]

end IsHidden

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Public information in second-price and English auctions

Krishna, *Auction Theory*, §7.2 (pp. 108-110). The book states that the release of public
information also raises the revenue in second-price and English auctions, and omits the proofs.

* `PublicModel.publicRevenue R`: the expected revenue `E[R(S)]` if the revenue is `R(s)` given the
  public signal `s`.
* `publicRevenue_eq_joint`: for sealed-bid auctions this is the expectation, under the joint law of
  `(S, X₁, ..., X_N)`, of the sum of the actual payments.
* `revenue_le_public`: a comparison of expected payments type by type gives the ranking.
* `claim_7_public_secondPrice`: the second-price auction. The payment `v(Y₁, Y₁)` of the winner is
  replaced by `v̂(S, Y₁, Y₁)`, and `E[v̂(S, y, y) | X₁ = x, Y₁ = y] ≥ v(y, y)` for `y ≤ x`.
* `claim_7_public_english`: the English auction. The payment `ū(Y₁, Y₁, Y₂, ..., Y_{N-1})` is
  replaced by `u(S, Y₁, Y₁, Y₂, ..., Y_{N-1})`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- Integration over the first signal and over the others. -/
theorem lintegral_fin_cons {n : ℕ} {K : (Fin (n + 1) → ℝ) → ENNReal} (hK : Measurable K) :
    ∫⁻ x, K x = ∫⁻ t, ∫⁻ w, K (Fin.cons t w) := by
  have mp : MeasurePreserving (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin n → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons n)
  have e := mp.lintegral_comp hKc
  simp only [Fin.cons_self_tail] at e
  rw [e, Measure.volume_eq_prod, lintegral_prod _ hKc.aemeasurable]

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k}

/-- **The expected revenue when the public signal is always revealed** (Krishna, p. 108):
`E[R(S)]`, where `R(s)` is the expected revenue given `S = s`. -/
noncomputable def publicRevenue (P : PublicModel k) (R : ∀ s, s ∈ P.states → ℝ) : ℝ := by
  classical
  exact ∫ s, if hs : s ∈ P.states then R s hs * P.stateDensity s else 0

/-- For a sealed-bid auction and strategies `β(s, x)`, the expected revenue is the expectation of
the sum of the payments under the joint law of the public signal and the signals. -/
theorem publicRevenue_eq_joint (A : Format (Fin (k + 2))) (β : ℝ → ℝ → ℝ)
    (hi : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) =>
      A.revenueAt (fun j => β p.1 (p.2 j)) * P.f p.1 p.2) :
    P.publicRevenue (fun s hs => (P.given s hs).expRevenue A (β s)) =
      ∫ p : ℝ × (Fin (k + 2) → ℝ), A.revenueAt (fun j => β p.1 (p.2 j)) * P.f p.1 p.2 := by
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hi)]
  refine integral_congr_ae ?_
  filter_upwards [ae_states (P := P)] with s h0
  by_cases hs : s ∈ P.states
  · simp only [hs, ↓reduceDIte]
    unfold SymmetricModel.expRevenue SymmetricModel.law
    rw [integral_withDensity_ofReal_eq (P.given s hs).f_meas (P.given s hs).f_nonneg,
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change A.revenueAt (fun j => β s (x j)) * (P.f s x / P.stateDensity s) * P.stateDensity s = _
    rw [mul_assoc, div_mul_cancel₀ _ hs.1.ne']
  · simp only [hs, ↓reduceDIte]
    refine (integral_eq_zero_of_ae ((h0 hs).mono fun x hx => ?_)).symm
    simp only [hx, mul_zero, Pi.zero_apply]

/-- **From payments type by type to the value of public information.** Suppose that the expected
revenue without public information is `N ∫ g_M` and the revenue given `s` is `N ∫ g(s, ·)` divided
by the density of `s`, that the payments `g(s, ·)` are at most the values on average, and that for
almost every type `t` the expected payment is higher with public information. Then the expected
revenue with public information is finite and at least the revenue without. -/
theorem revenue_le_public {R : ∀ s, s ∈ P.states → ℝ} {RM : ℝ} {gM : (Fin (k + 2) → ℝ) → ℝ}
    {g : ℝ → (Fin (k + 2) → ℝ) → ℝ}
    (hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2) (hg0 : ∀ s x, 0 ≤ g s x)
    (hoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0)
    (hgu : ∀ s, ∫⁻ x, ENNReal.ofReal (g s x) ≤ ∫⁻ x, ENNReal.ofReal (P.u s x * P.f s x))
    (hR : ∀ s hs, R s hs * P.stateDensity s = (k + 2) * ∫ x, g s x) (hgM : Measurable gM)
    (hgM0 : ∀ x, 0 ≤ gM x) (hRM : RM = (k + 2) * ∫ x, gM x)
    (key : ∀ᵐ t, ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (gM (Fin.cons t w)) ≤
      ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w))) :
    (Integrable fun s => ∫ x, g s x) ∧ P.publicRevenue R = (k + 2) * ∫ s, ∫ x, g s x ∧
      RM ≤ P.publicRevenue R := by
  have hgE : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => ENNReal.ofReal (g p.1 p.2) :=
    hg.ennreal_ofReal
  have hufm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.u p.1 p.2 * P.f p.1 p.2 :=
    P.u_meas.mul P.f_meas
  -- the total payment is finite
  have hT : ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), ENNReal.ofReal (g p.1 p.2) < ⊤ := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hgE.aemeasurable]
    refine (lintegral_mono fun s => hgu s).trans_lt ?_
    have h1 := P.u_int.lintegral_lt_top
    rwa [Measure.volume_eq_prod, lintegral_prod _ hufm.ennreal_ofReal.aemeasurable] at h1
  have hgi : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun p => hg0 _ _)).2 hT⟩
  have hgi' : Integrable (fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2) (volume.prod volume) := by
    rwa [Measure.volume_eq_prod] at hgi
  have e1 : P.publicRevenue R = (k + 2) * ∫ s, ∫ x, g s x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ P.states
    · simp only [hs, ↓reduceDIte]; exact hR s hs
    · simp only [hs, ↓reduceDIte]
      simp only [hoff s hs, integral_zero, mul_zero]
  refine ⟨hgi'.integral_prod_left, e1, ?_⟩
  rw [e1, hRM]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_prod _ hgi', ← Measure.volume_eq_prod,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hgM0) hgM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => hg0 _ _) hg.aestronglyMeasurable]
  refine ENNReal.toReal_mono hT.ne ?_
  rw [lintegral_fin_cons hgM.ennreal_ofReal]
  refine (lintegral_mono_ae key).trans (le_of_eq ?_)
  have hsw : ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), ENNReal.ofReal (g p.1 p.2) =
      ∫⁻ x, ∫⁻ s, ENNReal.ofReal (g s x) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hgE.aemeasurable]
  rw [hsw, lintegral_fin_cons (K := fun x => ∫⁻ s, ENNReal.ofReal (g s x))
    (hgE.comp measurable_swap).lintegral_prod_right']

/-- For almost every profile the joint density vanishes at almost all public signals outside of
`states`. -/
theorem ae_states_swap : ∀ᵐ t, ∀ᵐ w : Fin (k + 1) → ℝ, ∀ᵐ s, s ∉ P.states →
    P.f s (Fin.cons t w) = 0 := by
  set K : ℝ × (Fin (k + 2) → ℝ) → ENNReal := fun p =>
    P.statesᶜ.indicator (fun s => ENNReal.ofReal (P.f s p.2)) p.1 with hK
  have hKm : Measurable K :=
    P.f_meas.ennreal_ofReal.indicator (measurable_fst measurableSet_states.compl)
  have hKoff : ∀ s, s ∉ P.states → ∀ x, K (s, x) = ENNReal.ofReal (P.f s x) := fun s hs x =>
    Set.indicator_of_mem (show s ∈ P.statesᶜ from hs) fun s => ENNReal.ofReal (P.f s x)
  have h0 : ∫⁻ s, ∫⁻ x, K (s, x) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_states (P := P)] with s hs
    by_cases h : s ∈ P.states
    · refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) _
    · refine (lintegral_congr_ae ((hs h).mono fun x hx => ?_)).trans lintegral_zero
      simp only [hKoff s h x, hx, ENNReal.ofReal_zero]
  rw [lintegral_lintegral_swap hKm.aemeasurable,
    lintegral_fin_cons (K := fun x => ∫⁻ s, K (s, x))
      (hKm.comp measurable_swap).lintegral_prod_right'] at h0
  have hc : Measurable fun a : (ℝ × (Fin (k + 1) → ℝ)) × ℝ =>
      (a.2, (Fin.cons a.1.1 a.1.2 : Fin (k + 2) → ℝ)) :=
    measurable_snd.prodMk ((measurable_fin_cons (k + 1)).comp measurable_fst)
  have m2 : Measurable fun a : ℝ × (Fin (k + 1) → ℝ) => ∫⁻ s, K (s, Fin.cons a.1 a.2) :=
    (hKm.comp hc).lintegral_prod_right'
  rw [lintegral_eq_zero_iff m2.lintegral_prod_right'] at h0
  filter_upwards [h0] with t ht
  have ht' : ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, K (s, Fin.cons t w) = 0 := ht
  have m3 : Measurable fun w : Fin (k + 1) → ℝ => ∫⁻ s, K (s, Fin.cons t w) :=
    m2.comp measurable_prodMk_left
  rw [lintegral_eq_zero_iff m3] at ht'
  filter_upwards [ht'] with w hw
  have hw' : ∫⁻ s, K (s, Fin.cons t w) = 0 := hw
  have m4 : Measurable fun s => K (s, Fin.cons t w) :=
    hKm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_eq_zero_iff m4] at hw'
  filter_upwards [hw'] with s hs hsS
  have hs' : K (s, Fin.cons t w) = 0 := hs
  rw [hKoff s hsS] at hs'
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 hs') (P.f_nonneg _ _)

/-! ### The English auction -/

/-- The integral under the law of the signals given `S = s`, through the joint density. -/
theorem integral_law_given {s : ℝ} (hs : s ∈ P.states) (h : (Fin (k + 2) → ℝ) → ℝ) :
    (∫ x, h x ∂(P.given s hs).law) * P.stateDensity s = ∫ x, h x * P.f s x := by
  unfold SymmetricModel.law
  rw [integral_withDensity_ofReal_eq (P.given s hs).f_meas (P.given s hs).f_nonneg,
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change h x * (P.f s x / P.stateDensity s) * P.stateDensity s = _
  rw [mul_assoc, div_mul_cancel₀ _ hs.1.ne']

theorem integral_law_model (M : SymmetricModel k) (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ x, h x ∂M.law = ∫ x, h x * M.f x := by
  unfold SymmetricModel.law
  exact integral_withDensity_ofReal_eq M.f_meas M.f_nonneg _

/-- Almost no profile has a zero signal. -/
theorem ae_ne_zero (n : ℕ) (j : Fin n) : ∀ᵐ x : Fin n → ℝ, x j ≠ 0 := by
  have h := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure ℝ)) j).preimage_null (measure_singleton (0 : ℝ))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using hx

/-- The payment of the first bidder in the English auction with the public signal `s`:
`u(s, Y₁, Y₁, Y₂, ..., Y_{N-1})` if he wins. -/
noncomputable def englishAmount (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  if SymmetricModel.topOther x < x 0 then
    P.u s (Fin.cons (SymmetricModel.topOther x) (Fin.tail x)) else 0

theorem measurable_englishAmount :
    Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.englishAmount p.1 p.2 := by
  refine Measurable.ite (measurableSet_lt (SymmetricModel.measurable_topOther.comp measurable_snd)
    ((measurable_pi_apply 0).comp measurable_snd)) ?_ measurable_const
  exact P.u_meas.comp (measurable_fst.prodMk
    (SymmetricModel.measurable_consTop.comp measurable_snd))

theorem consTop_mem {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) :
    (Fin.cons (SymmetricModel.topOther x) (Fin.tail x) : Fin (k + 2) → ℝ) ∈ cube (k + 2) ω := by
  refine cons_mem_cube.2 ⟨?_, mem_cube.2 fun j => mem_cube.1 hx _⟩
  have : SymmetricModel.topOther x = highestRival x 0 := by
    rw [← SymmetricModel.topOther_ownFirst, ownFirst_first]
  rw [this]
  exact highestRival_mem hx 0

/-- The payment in the English auction is nonnegative and at most the value of the winner. -/
theorem englishAmount_bounds (s : ℝ) (x : Fin (k + 2) → ℝ) :
    0 ≤ P.englishAmount s x * P.f s x ∧ P.englishAmount s x * P.f s x ≤ P.u s x * P.f s x := by
  by_cases h : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  · unfold englishAmount
    split_ifs with hx
    · refine ⟨mul_nonneg (u_nonneg h.1 (consTop_mem h.2)) (P.f_nonneg _ _),
        mul_le_mul_of_nonneg_right ?_ (P.f_nonneg _ _)⟩
      refine P.u_mono s h.1 s h.1 _ (consTop_mem h.2) _ h.2 le_rfl fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hx.le
      · exact le_rfl
    · rw [zero_mul]; exact ⟨le_rfl, uf_nonneg s x⟩
  · simp only [P.f_zero s x h, mul_zero, le_refl, and_self]

/-- **`E[u(S, y₁, w) | X = (t, w)] ≥ ū(y₁, w)`** for `y₁ = max w < t`: a higher signal of the winner
is good news about the public signal. Here `ū` is the value without public information. -/
theorem IsHidden.english_step (h : P.IsHidden M)
    (hpos : ∀ y ∈ openSupport M.ω, 0 < M.f fun _ => y) {t m : ℝ} {w : Fin (k + 1) → ℝ}
    (hmo : 0 < m) (hw : ∀ j, w j ≤ m) (hmt : m < t) :
    M.u (Fin.cons m w) * M.f (Fin.cons t w) ≤
      ∫ s, P.u s (Fin.cons m w) * P.f s (Fin.cons t w) ∧
    Integrable fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w) := by
  have hne : ∀ {a : ℝ}, 0 < a → (Fin.cons a w : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun ha h' => by
    have := congrFun h' 0
    simp only [Fin.cons_zero] at this
    exact ha.ne' this
  have hXY : (Fin.cons m w : Fin (k + 2) → ℝ) ≤ Fin.cons t w :=
    Fin.cons_le_cons.2 ⟨hmt.le, le_rfl⟩
  rcases (M.f_nonneg (Fin.cons t w)).eq_or_lt with h0 | h0
  · -- the event has density zero for almost every public signal
    have h1 : ∀ᵐ s, P.f s (Fin.cons t w) = 0 := by
      have := h.density (Fin.cons t w)
      rw [← h0] at this
      exact (integral_eq_zero_iff_of_nonneg (fun s => P.f_nonneg s _) (h.int _)).1 this.symm
    have h2 : (fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w)) =ᵐ[volume] fun _ => 0 :=
      h1.mono fun s hs => by simp only [hs, mul_zero]
    rw [← h0, mul_zero, integral_congr_ae h2, integral_zero]
    exact ⟨le_rfl, (integrable_zero _ _ _).congr h2.symm⟩
  have hY : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := by
    by_contra hc; rw [M.f_zero _ hc] at h0; exact lt_irrefl _ h0
  have htc := (cons_mem_cube.1 hY).1
  have hmO := mem_open_of_lt hmo hmt htc
  have hX : (Fin.cons m w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨openSupport_subset_closedSupport _ hmO, (cons_mem_cube.1 hY).2⟩
  -- the profile `(m, w)` has positive density as well
  have hX0 : 0 < M.f (Fin.cons m w) := by
    have h1 := M.f_aff (Fin.cons t w) fun _ => m
    have h2 : (Fin.cons t w : Fin (k + 2) → ℝ) ⊓ (fun _ => m) = Fin.cons m w := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hmt.le]
      · simp [hw j]
    rw [h2] at h1
    have h3 := (mul_pos h0 (hpos m hmO)).trans_le h1
    exact (pos_iff_pos_of_mul_pos h3).1 (lt_of_le_of_ne (M.f_nonneg _) fun h4 => by
      rw [← h4, zero_mul] at h3; exact lt_irrefl _ h3)
  rw [h.ω_eq] at hX hY
  have hmeas : Measurable fun q : ℝ × ℝ => (q.2, (Fin.cons q.1 w : Fin (k + 2) → ℝ)) :=
    measurable_snd.prodMk ((measurable_fin_cons (k + 1)).comp
      (measurable_fst.prodMk measurable_const))
  have hum : Measurable fun s => P.u s (Fin.cons m w) :=
    P.u_meas.comp (measurable_id.prodMk measurable_const)
  have hfm : ∀ x, Measurable fun s => P.f s x := fun x =>
    P.f_meas.comp (measurable_id.prodMk measurable_const)
  have i2 : Integrable fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w) := by
    refine (h.int_u _ (hne (hmo.trans hmt))).mono' (hum.mul (hfm _)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    by_cases hs : s ∈ closedSupport P.ωS
    · rw [Real.norm_of_nonneg (mul_nonneg (u_nonneg hs hX) (P.f_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (P.u_mono s hs s hs _ hX _ hY le_rfl hXY)
        (P.f_nonneg _ _)
    · simp only [P.f_zero s _ fun hc => hs hc.1, mul_zero, norm_zero, le_refl]
  refine ⟨?_, i2⟩
  have hD : IsSublattice ((Set.univ : Set ℝ) ×ˢ closedSupport P.ωS) :=
    ⟨fun p hp q hq => ⟨trivial, LinearOrder.supClosed _ hp.2 hq.2⟩,
      fun p hp q hq => ⟨trivial, LinearOrder.infClosed _ hp.2 hq.2⟩⟩
  have key := condMeanOn_mono (α := ℝ) (β := ℝ)
    (f := fun q => P.f q.2 (Fin.cons q.1 w : Fin (k + 2) → ℝ))
    (γ := fun q => P.u q.2 (Fin.cons m w : Fin (k + 2) → ℝ)) (D := Set.univ ×ˢ closedSupport P.ωS)
    (affiliatedLaw_of_linearOrder volume)
    (P.f_aff.comp (φ := fun q : ℝ × ℝ => (q.2, (Fin.cons q.1 w : Fin (k + 2) → ℝ)))
      (fun p q => by
        refine Prod.ext rfl ?_
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp)
      (fun p q => by
        refine Prod.ext rfl ?_
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp))
    (P.f_meas.comp hmeas) (fun _ => P.f_nonneg _ _) hD
    (MeasurableSet.univ.prod (measurableSet_closedSupport _))
    (fun p hp => P.f_zero _ _ fun hc => hp ⟨trivial, hc.1⟩)
    (fun p hp q hq hpq => P.u_mono _ hp.2 _ hq.2 _ hX _ hX hpq.2 le_rfl)
    (P.u_meas.comp (measurable_snd.prodMk measurable_const)) hmt.le MeasurableSet.univ
    MeasurableSet.univ (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩)
    (h.int_u _ (hne hmo)).integrableOn i2.integrableOn
    (by rw [setIntegral_univ]; exact hX0.trans_eq (h.density _))
    (by rw [setIntegral_univ]; exact h0.trans_eq (h.density _))
  unfold condMeanOn at key
  simp only [setIntegral_univ] at key
  rw [← h.density, ← h.density, ← h.value _ (hne hmo), mul_div_cancel_right₀ _ hX0.ne',
    le_div_iff₀ h0] at key
  exact key

/-- **Public information raises the revenue of the English auction** (Krishna, p. 110; the proof is
omitted in the book). The revenues are those of the equilibria of Proposition 6.2, without public
information and given each public signal. The hypothesis is that the density of the signals is
positive on the diagonal. -/
theorem claim_7_public_english (h : P.IsHidden M) (hu : M.StrictTogether)
    (huS : ∀ s hs, (P.given s hs).StrictTogether)
    (hpos : ∀ y ∈ openSupport M.ω, 0 < M.f fun _ => y) :
    M.englishRevenue ≤ P.publicRevenue fun s hs => (P.given s hs).englishRevenue := by
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => P.englishAmount s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = P.englishAmount s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 := by
    have h1 := (measurable_englishAmount (P := P)).mul P.f_meas
    exact h1.indicator (measurable_fst measurableSet_states)
  have hbd : ∀ s x, 0 ≤ g s x ∧ g s x ≤ P.u s x * P.f s x := fun s x => by
    by_cases hs : s ∈ P.states
    · rw [hgon s hs x]; exact englishAmount_bounds s x
    · rw [hgoff s hs x]; exact ⟨le_rfl, uf_nonneg s x⟩
  have hbM : ∀ x, 0 ≤ M.englishPay x * M.f x := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (SymmetricModel.englishPay_le hx).1 (M.f_nonneg x)
    · rw [M.f_zero x hx, mul_zero]
  refine (revenue_le_public (gM := fun x => M.englishPay x * M.f x) hg (fun s x => (hbd s x).1)
    hgoff (fun s => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbd s x).2) (fun s hs => ?_)
    (SymmetricModel.measurable_englishPay.mul M.f_meas) hbM ?_ ?_).2.2
  · rw [SymmetricModel.englishRevenue_eq (huS s hs), mul_assoc, integral_law_given]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero (k + 2) 1] with x hx
    rw [hgon s hs]
    congr 1
    unfold SymmetricModel.englishPay englishAmount
    split_ifs with h1
    · refine givenValue_of_ne fun h' => hx ?_
      exact congrFun h' 1
    · rfl
  · rw [SymmetricModel.englishRevenue_eq hu, integral_law_model]
  · filter_upwards [ae_states_swap (P := P)] with t hst
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_zero (k + 1) 0, hst] with w hw0 hws
    by_cases hc : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω
    swap
    · rw [M.f_zero _ hc, mul_zero, ENNReal.ofReal_zero]; exact bot_le
    by_cases hlt : orderStat 1 w < t
    swap
    · have : M.englishPay (Fin.cons t w) = 0 := by
        unfold SymmetricModel.englishPay
        simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte]
      rw [this, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    have hwc := (cons_mem_cube.1 hc).2
    have hm0 : 0 < orderStat 1 w := lt_of_lt_of_le
      (lt_of_le_of_ne (mem_cube.1 hwc 0).1 (Ne.symm hw0)) (le_orderStat_one w 0)
    obtain ⟨h1, h2⟩ := h.english_step hpos hm0 (le_orderStat_one w) hlt
    have e1 : M.englishPay (Fin.cons t w) = M.u (Fin.cons (orderStat 1 w) w) := by
      unfold SymmetricModel.englishPay
      simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte, Fin.tail_cons]
    have e2 : ∀ s, P.englishAmount s (Fin.cons t w) = P.u s (Fin.cons (orderStat 1 w) w) :=
      fun s => by
        unfold englishAmount
        simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte, Fin.tail_cons]
    have h3 : ∀ s, 0 ≤ P.u s (Fin.cons (orderStat 1 w) w) * P.f s (Fin.cons t w) := fun s => by
      rw [← e2]; exact (englishAmount_bounds s _).1
    rw [e1]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall h3)]
    refine lintegral_mono_ae ?_
    filter_upwards [hws] with s hs
    by_cases hsS : s ∈ P.states
    · rw [hgon s hsS, e2]
    · rw [hs hsS, mul_zero, ENNReal.ofReal_zero]; exact bot_le

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Public information in second-price auctions

Krishna, *Auction Theory*, §7.2 (p. 110). With the public signal `s` the bidders bid
`v̂(s, x, x)`, the equilibrium of Proposition 6.1 for the model given `s`.

* `measurable_publicValue`: `v̂(s, x, y)` is a measurable function of all three arguments.
* `IsHidden.secondPrice_step`: `v(y, y) ≤ E[v̂(S, y, y) | X₁ = t, Y₁ = y]` for `y ≤ t`, multiplied
  by the density of `(X₁, Y₁)` at `(t, y)`: a high signal of the winner is good news about `S`.
* `claim_7_public_secondPrice`: the equilibrium given every public signal, and the revenue ranking.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k}

theorem measurable_block {H : ℝ × (Fin (k + 2) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable fun p : ℝ × ℝ × ℝ => ∫ z in Set.Iic (fun _ : Fin k => p.2.2),
      H (p.1, profile p.2.1 p.2.2 z) := by
  have hc : Measurable fun a : (ℝ × ℝ × ℝ) × (Fin k → ℝ) =>
      (a.1.1, profile a.1.2.1 a.1.2.2 a.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_profile.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hs : MeasurableSet {a : (ℝ × ℝ × ℝ) × (Fin k → ℝ) | a.2 ≤ fun _ => a.1.2.2} :=
    measurableSet_le measurable_snd
      (Measurable.of_eval fun _ => (measurable_snd.comp measurable_snd).comp measurable_fst)
  have h := (((hH.comp hc).indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  rw [← integral_indicator measurableSet_Iic]
  rfl

theorem measurable_publicMass : Measurable fun p : ℝ × ℝ × ℝ => P.publicMass p.1 p.2.1 p.2.2 :=
  measurable_block (H := fun p => P.f p.1 p.2) P.f_meas

/-- `v̂` is measurable in all three arguments jointly. -/
theorem measurable_publicValue :
    Measurable fun p : ℝ × ℝ × ℝ => P.publicValue p.1 p.2.1 p.2.2 :=
  (measurable_block (H := fun p => P.u p.1 p.2 * P.f p.1 p.2) (P.u_meas.mul P.f_meas)).div
    measurable_publicMass

theorem IsHidden.mass_off (h : P.IsHidden M) (x y : ℝ) :
    ∀ᵐ s, s ∉ P.states → P.publicMass s x y = 0 := by
  filter_upwards [h.off] with s hs hsS
  unfold publicMass
  simp only [hs hsS, integral_zero]

theorem publicValue_nonneg (s x y : ℝ) : 0 ≤ P.publicValue s x y :=
  div_nonneg (integral_nonneg fun _ => uf_nonneg _ _) (publicMass_nonneg _ _ _)

theorem measurable_publicValue_state (x y : ℝ) : Measurable fun s => P.publicValue s x y :=
  (measurable_publicValue (P := P)).comp
    (measurable_id.prodMk (measurable_const (a := ((x, y) : ℝ × ℝ))))

/-- `v̂(s, y, y)` as a function on the pairs of the public signal and the lower signals, weighted
with the density at `X₁ = t`, `Y₁ = y`, is integrable for `y ≤ t`. -/
theorem IsHidden.integrable_diag (h : P.IsHidden M) {t y : ℝ} (hy0 : 0 < y) (hyt : y ≤ t)
    (hp : (t, y) ∈ M.pairs) (hd : ∀ s ∈ P.states, 0 < P.publicMass s y y) :
    Integrable (fun p : ℝ × (Fin k → ℝ) => P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1)
      (volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
  have h0 : ¬ (t = 0 ∧ y = 0) := fun h' => hy0.ne' h'.2
  have hm : Measurable fun p : ℝ × (Fin k → ℝ) => (p.1, profile t y p.2) :=
    measurable_fst.prodMk ((measurable_profile_slice t y).comp measurable_snd)
  have hV : Measurable fun s => P.publicValue s y y :=
    measurable_publicValue_state y y
  have hfm : Measurable fun p : ℝ × (Fin k → ℝ) => P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1 :=
    (hV.comp measurable_fst).mul
      ((P.f_meas.comp hm).indicator (measurable_fst measurableSet_states))
  have hnn : ∀ s z, 0 ≤ P.publicValue s y y *
      P.states.indicator (fun s => P.f s (profile t y z)) s := fun s z =>
    mul_nonneg (publicValue_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) _)
  obtain ⟨j1, j2⟩ := h.integrable_joint hp
  refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [j1.prod_right_ae] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS]; exact hs.const_mul _
    · simp only [Set.indicator_of_notMem hsS, mul_zero]; exact integrable_zero _ _ _
  · refine (j2 h0).integral_prod_left.mono'
      hfm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [h.publicValue_mul hp] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (hnn _ _)]
    rw [← hs]
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS]
      rw [integral_const_mul]
      change P.publicValue s y y * P.publicMass s t y ≤ _
      rcases (publicMass_nonneg (P := P) s t y).eq_or_lt with h1 | h1
      · rw [← h1, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          (claim_7_publicValue_mono (hd s hsS) h1 le_rfl hyt le_rfl) h1.le
    · simp only [Set.indicator_of_notMem hsS, mul_zero, integral_zero]
      exact mul_nonneg (publicValue_nonneg _ _ _) (publicMass_nonneg _ _ _)

/-- **`v(y, y) ≤ E[v̂(S, y, y) | X₁ = t, Y₁ = y]` for `0 < y ≤ t`**, multiplied by the density of
`(X₁, Y₁)` at `(t, y)`. At `t = y` there is equality, by (7.6); the right side is nondecreasing in
`t` because `S` and `X₁` are affiliated. -/
theorem IsHidden.secondPrice_step (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {t y : ℝ} (hy0 : 0 < y) (hyt : y ≤ t) (hp : (t, y) ∈ M.pairs) (hpy : (y, y) ∈ M.pairs)
    (hd : ∀ s ∈ P.states, 0 < P.publicMass s y y) :
    v y y * M.pairMass t y ≤ ∫ p : ℝ × (Fin k → ℝ), P.publicValue p.1 y y *
      P.states.indicator (fun s => P.f s (profile t y p.2)) p.1
      ∂(volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
  have h0 : ¬ (y = 0 ∧ y = 0) := fun h' => hy0.ne' h'.1
  set c : ℝ × (ℝ × (Fin k → ℝ)) → ℝ × (Fin (k + 2) → ℝ) := fun q => (q.2.1, profile q.1 y q.2.2)
    with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_snd).prodMk
    (measurable_profile.comp ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.comp measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c, profile]
  set D : Set (ℝ × (ℝ × (Fin k → ℝ))) := {q | q.2.1 ∈ P.states} with hDdef
  have hD : IsSublattice D :=
    ⟨fun p hp q hq => LinearOrder.supClosed P.states hp hq,
      fun p hp q hq => LinearOrder.infClosed P.states hp hq⟩
  have hDm : MeasurableSet D := (measurable_fst.comp measurable_snd) measurableSet_states
  set F : ℝ × (ℝ × (Fin k → ℝ)) → ℝ := D.indicator fun q => P.f (c q).1 (c q).2 with hFdef
  have hF : ∀ (t s : ℝ) (z : Fin k → ℝ), F (t, (s, z)) =
      P.states.indicator (fun s => P.f s (profile t y z)) s := fun t s z => rfl
  have hFa : Affiliated F := ((P.f_aff.comp hsup hinf).affiliatedOn D).indicator hD
    fun _ _ => P.f_nonneg _ _
  have hvol : (volume : Measure (ℝ × (Fin k → ℝ))).restrict
      (Set.univ ×ˢ Set.Iic fun _ => y) =
        volume.prod (volume.restrict (Set.Iic fun _ => y)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the total mass
  have hmass : ∀ x, (x, y) ∈ M.pairs → ∫ q in Set.univ ×ˢ Set.Iic (fun _ : Fin k => y), F (x, q) =
      M.pairMass x y := fun x hx => by
    rw [hvol, h.pairMass_eq hx]
    have hj := (h.integrable_joint hx).1
    have hFi : Integrable (fun q : ℝ × (Fin k → ℝ) => F (x, q))
        (volume.prod (volume.restrict (Set.Iic fun _ => y))) := by
      exact hj.indicator (measurable_fst (P.measurableSet_states))
    rw [integral_prod _ hFi]
    refine integral_congr_ae ?_
    filter_upwards [h.mass_off x y] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [hF, Set.indicator_of_mem hsS]; rfl
    · simp only [hF, Set.indicator_of_notMem hsS, integral_zero]; exact (hs hsS).symm
  have hDmono : MonotoneOn (fun q : ℝ × (ℝ × (Fin k → ℝ)) => P.publicValue q.2.1 y y) D :=
    fun p hp q hq hpq => claim_7_publicValue_mono (hd _ hp) (hd _ hq) hpq.2.1 le_rfl le_rfl
  have hVm : Measurable fun q : ℝ × (ℝ × (Fin k → ℝ)) => P.publicValue q.2.1 y y :=
    (measurable_publicValue_state y y).comp (measurable_fst.comp measurable_snd)
  have hSl : IsSublattice ((Set.univ : Set ℝ) ×ˢ Set.Iic fun _ : Fin k => y) :=
    ⟨fun p hp q hq => ⟨trivial, show p.2 ⊔ q.2 ≤ fun _ => y from sup_le hp.2 hq.2⟩, fun p hp q hq =>
      ⟨trivial, show p.2 ⊓ q.2 ≤ fun _ => y from le_trans inf_le_left hp.2⟩⟩
  have hint : ∀ x, y ≤ x → (x, y) ∈ M.pairs →
      IntegrableOn (fun q : ℝ × (Fin k → ℝ) => P.publicValue q.1 y y * F (x, q))
        (Set.univ ×ˢ Set.Iic fun _ => y) := fun x hx hxp => by
    rw [IntegrableOn, hvol]; exact h.integrable_diag hy0 hx hxp hd
  have key := condMeanOn_mono (α := ℝ) (β := ℝ × (Fin k → ℝ)) (f := F)
    (γ := fun q => P.publicValue q.2.1 y y)
    ((affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_volume_pi (Fin k))) hFa
    ((P.f_meas.comp hc).indicator hDm) (fun q => Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) q)
    hD hDm (fun q hq => Set.indicator_of_notMem hq _) hDmono hVm hyt
    (MeasurableSet.univ.prod measurableSet_Iic) (MeasurableSet.univ.prod measurableSet_Iic)
    (strongSetLE_self_iff.2 hSl) (hint y le_rfl hpy) (hint t hyt hp)
    (by rw [hmass y hpy]; exact hpy) (by rw [hmass t hp]; exact hp)
  unfold condMeanOn at key
  rw [hmass y hpy, hmass t hp, hvol] at key
  have hpt : 0 < M.pairMass t y := hp
  have hpp : 0 < M.pairMass y y := hpy
  -- at `t = y` the mean is `v(y, y)`
  have e1 : ∫ q : ℝ × (Fin k → ℝ), P.publicValue q.1 y y * F (y, q)
      ∂(volume.prod (volume.restrict (Set.Iic fun _ => y))) = v y y * M.pairMass y y := by
    have hi := h.integrable_diag hy0 le_rfl hpy hd
    refine (integral_prod _ hi).trans ?_
    rw [h.equation_7_6 hv hpy h0,
      ← h.pairMass_eq hpy, div_mul_cancel₀ _ hpp.ne']
    refine integral_congr_ae ?_
    filter_upwards [h.mass_off y y] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [Set.indicator_of_mem hsS, integral_const_mul]; rfl
    · simp only [Set.indicator_of_notMem hsS, mul_zero, integral_zero, hs hsS]
  rw [e1, mul_div_cancel_right₀ _ hpp.ne', le_div_iff₀ hpt] at key
  exact key

/-! ### The revenue -/

/-- The payment of the first bidder in the second-price auction with the public signal `s`:
`v̂(s, Y₁, Y₁)` if he wins. -/
noncomputable def secondAmount (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  if SymmetricModel.topOther x < x 0 then
    P.publicValue s (SymmetricModel.topOther x) (SymmetricModel.topOther x) else 0

theorem measurable_secondAmount :
    Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.secondAmount p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => SymmetricModel.topOther p.2 :=
    SymmetricModel.measurable_topOther.comp measurable_snd
  refine Measurable.ite (measurableSet_lt h1 ((measurable_pi_apply 0).comp measurable_snd)) ?_
    measurable_const
  exact measurable_publicValue.comp (measurable_fst.prodMk (h1.prodMk h1))

theorem secondAmount_nonneg (s : ℝ) (x : Fin (k + 2) → ℝ) : 0 ≤ P.secondAmount s x := by
  unfold secondAmount
  split_ifs
  exacts [publicValue_nonneg _ _ _, le_rfl]

/-- The highest signal of the others is positive and below the own signal of the winner. -/
theorem top_mem_open {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) (h1 : x 1 ≠ 0)
    (hlt : SymmetricModel.topOther x < x 0) : SymmetricModel.topOther x ∈ openSupport ω := by
  have h2 : x 1 ≤ SymmetricModel.topOther x := by
    have e : SymmetricModel.topOther x = highestRival x 0 := by
      rw [← SymmetricModel.topOther_ownFirst, ownFirst_first]
    rw [e]
    exact (highestRival_le_iff x 0 _).1 le_rfl 1 (by simp)
  have h3 := mem_cube.1 hx 1
  exact mem_open_of_lt ((lt_of_le_of_ne h3.1 h1.symm).trans_le h2) hlt (mem_cube.1 hx 0)

/-- Given `s`, the payment is the payment in the equilibrium of Proposition 6.1. -/
theorem secondAmount_eq {s : ℝ} (hs : s ∈ P.states) {V : ℝ → ℝ → ℝ}
    (hV : (P.given s hs).IsReducedValue V) (hd : (P.given s hs).HasPosDiag) :
    ∀ᵐ x, SymmetricModel.payIf ((P.given s hs).secondPay V) x * P.f s x =
      P.secondAmount s x * P.f s x := by
  filter_upwards [ae_ne_zero (k + 2) 1] with x hx
  by_cases hc : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  swap
  · rw [P.f_zero s x hc, mul_zero, mul_zero]
  congr 1
  unfold SymmetricModel.payIf secondAmount
  split_ifs with hlt
  · have hm := top_mem_open hc.2 hx hlt
    rw [SymmetricModel.secondPay_eq hV _ (openSupport_subset_closedSupport _ hm)]
    exact equation_7_5 hs hV ((mem_pairs_given hs).1 (hd _ hm)) fun h => hm.1.ne' h.1
  · rfl

/-- Payments that are on average at most those of the second-price auction given `s` are on average
at most the value of the object to the first bidder. -/
theorem lintegral_payment_le {s : ℝ} (hs : s ∈ P.states) {V : ℝ → ℝ → ℝ}
    (hV : (P.given s hs).IsReducedValue V) (hd : (P.given s hs).HasPosDiag)
    {a : (Fin (k + 2) → ℝ) → ℝ} (ha : ∀ x, 0 ≤ a x) {q : ℝ → ℝ → ℝ}
    (hq : Integrable (SymmetricModel.payIf q) (P.given s hs).law)
    (hle : ∫ y, SymmetricModel.payIf q y ∂(P.given s hs).law ≤
      ∫ y, SymmetricModel.payIf ((P.given s hs).secondPay V) y ∂(P.given s hs).law)
    (hae : ∀ᵐ x, SymmetricModel.payIf q x * P.f s x = a x) :
    ∫⁻ x, ENNReal.ofReal (a x) ≤ ∫⁻ x, ENNReal.ofReal (P.u s x * P.f s x) := by
  have i3 := (integrable_withDensity_ofReal_iff (P.given s hs).f_meas (P.given s hs).f_nonneg
    _).1 hq
  have hgi : Integrable a := by
    refine (i3.mul_const (P.stateDensity s)).congr ?_
    filter_upwards [hae] with x hx
    rw [← hx, mul_assoc]
    change _ * (P.f s x / P.stateDensity s * P.stateDensity s) = _
    rw [div_mul_cancel₀ _ hs.1.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall ha),
    ← ofReal_integral_eq_lintegral_ofReal hs.2 (.of_forall fun x => uf_nonneg s x)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∫ x, a x = (∫ y, SymmetricModel.payIf q y ∂(P.given s hs).law) * P.stateDensity s := by
    rw [integral_law_given]
    exact integral_congr_ae (hae.mono fun x hx => hx.symm)
  rw [e1]
  have i2 := hle.trans (SymmetricModel.secondPay_le_englishPay hV hd).2
  refine (mul_le_mul_of_nonneg_right i2 hs.1.le).trans ?_
  have i4 : ∫ y, (P.given s hs).englishPay y ∂(P.given s hs).law ≤
      ∫ y, (P.given s hs).u y ∂(P.given s hs).law := by
    refine integral_mono_ae SymmetricModel.integrable_englishPay
      SymmetricModel.integrable_u_law ?_
    filter_upwards [(P.given s hs).ae_law_mem_cube] with x hx
    exact (SymmetricModel.englishPay_le hx).2
  refine (mul_le_mul_of_nonneg_right i4 hs.1.le).trans (le_of_eq ?_)
  rw [integral_law_given]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero (k + 2) 1] with x hx
  exact congrArg (· * P.f s x) (givenValue_of_ne fun h' => hx (congrFun h' 1))

/-- **Public information raises the revenue of the second-price auction** (Krishna, p. 110; the
proof is omitted in the book). Given every public signal `s`, bidding `v̂(s, x, x)` is a symmetric
equilibrium, optimal against all bids; and the expected revenue is at least that of the
second-price auction without public information. Here `V s` is the function `v̂(s, ·, ·)`. -/
theorem claim_7_public_secondPrice (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hd : M.HasPosDiag) (hst : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    {V : ℝ → ℝ → ℝ → ℝ} (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hdS : ∀ s hs, (P.given s hs).HasPosDiag)
    (hstS : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    (∀ s hs, (P.given s hs).IsSymmetricEq (secondPrice _ 0) fun x => V s x x) ∧
      M.secondPriceRevenue v ≤
        P.publicRevenue fun s hs => (P.given s hs).secondPriceRevenue (V s) := by
  refine ⟨fun s hs => SymmetricModel.proposition_6_1 (hV s hs) (hstS s hs), ?_⟩
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => P.secondAmount s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = P.secondAmount s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    ((measurable_secondAmount (P := P)).mul P.f_meas).indicator
      (measurable_fst (P.measurableSet_states))
  have hg0 : ∀ s x, 0 ≤ g s x := fun s x => Set.indicator_nonneg
    (fun s _ => mul_nonneg (secondAmount_nonneg s x) (P.f_nonneg s x)) s
  have hq := SymmetricModel.measurable_secondPay hv
  have hbM : ∀ x : Fin (k + 2) → ℝ, 0 ≤ SymmetricModel.payIf (M.secondPay v) x := fun x =>
    SymmetricModel.payIf_nonneg SymmetricModel.secondPay_nonneg x
  refine (revenue_le_public (gM := fun x => SymmetricModel.payIf (M.secondPay v) x * M.f x) hg hg0
    hgoff (fun s => ?_) (fun s hs => ?_)
    ((SymmetricModel.measurable_payIf hq).mul M.f_meas)
    (fun x => mul_nonneg (hbM x) (M.f_nonneg x)) ?_ ?_).2.2
  · -- the payment is at most the value on average
    by_cases hs : s ∈ P.states
    swap
    · simp only [hgoff s hs, ENNReal.ofReal_zero, lintegral_zero]; exact bot_le
    refine lintegral_payment_le hs (hV s hs) (hdS s hs) (hg0 s)
      (SymmetricModel.secondPay_le_englishPay (hV s hs) (hdS s hs)).1 le_rfl ?_
    filter_upwards [secondAmount_eq hs (hV s hs) (hdS s hs)] with x hx
    rw [hgon s hs, ← hx]
  · rw [SymmetricModel.secondPriceRevenue_eq (hV s hs) (hdS s hs) (hstS s hs), mul_assoc,
      integral_law_given]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [secondAmount_eq hs (hV s hs) (hdS s hs)] with x hx
    rw [hgon s hs, ← hx]
  · rw [SymmetricModel.secondPriceRevenue_eq hv hd hst, integral_law_model]
  · -- type by type
    have hfin : ∀ᵐ t, ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) ≠ ⊤ := by
      have h1 : ∫⁻ x, M.fE x ≠ ⊤ := by
        have : Integrable M.f := by
          by_contra hi
          have := M.f_one
          rw [integral_undef hi] at this
          exact zero_ne_one this
        exact this.lintegral_lt_top.ne
      rw [lintegral_fin_cons M.measurable_fE] at h1
      exact (ae_lt_top (M.measurable_fE.comp
        (measurable_fin_cons (k + 1))).lintegral_prod_right' h1).mono fun t ht => ht.ne
    filter_upwards [hfin] with t ht
    have hpt : ∀ᵐ y, M.pairE t y ≠ ⊤ := by
      rw [← M.lintegral_pairE t] at ht
      have h2 : ∫⁻ s, M.pairE t s ≠ ⊤ := fun h' => ht (by
        rw [h']; exact ENNReal.mul_top (by positivity))
      exact (ae_lt_top (M.measurable_pairE t) h2).mono fun y hy => hy.ne
    have hcons : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    have hgE : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => ENNReal.ofReal (g p.1 p.2) :=
      hg.ennreal_ofReal
    have hord : ∀ (σ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ℝ),
        orderStat 1 (w ∘ σ) = orderStat 1 w := fun σ w => orderStat_comp_equiv σ 1 w
    rw [lintegral_fold_first (K := fun w => ENNReal.ofReal (SymmetricModel.payIf (M.secondPay v)
          (Fin.cons t w) * M.f (Fin.cons t w)))
        (((SymmetricModel.measurable_payIf hq).mul M.f_meas).comp hcons).ennreal_ofReal
        (fun σ w => by
          simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hord,
            M.f_symm.fin_cons]),
      lintegral_fold_first (K := fun w => ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w)))
        ((hgE.comp measurable_swap).lintegral_prod_right'.comp hcons)
        (fun σ w => by
          simp only [hgdef, secondAmount, SymmetricModel.topOther_cons, Fin.cons_zero, hord,
            (P.f_symm _).fin_cons])]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [hpt, measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (0 : ℝ))] with y hy hy0
    have hz : ∀ z ∈ Set.Iic (fun _ : Fin k => y), SymmetricModel.topOther
        (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) = y := fun z hz => by
      rw [SymmetricModel.topOther_cons, orderStat_one_cons hz]
    by_cases hyt : y < t
    swap
    · refine (setLIntegral_eq_zero measurableSet_Iic fun z hzz => ?_).trans_le bot_le
      simp only [SymmetricModel.payIf, hz z hzz, Fin.cons_zero, hyt, ↓reduceIte, zero_mul,
        ENNReal.ofReal_zero, Pi.zero_apply]
    by_cases hp : (t, y) ∈ M.pairs
    swap
    · -- the pair is impossible
      have h0 : M.pairE t y = 0 := by
        have h1 : M.pairMass t y = 0 := le_antisymm (not_lt.1 hp) (M.pairMass_nonneg _ _)
        rw [M.pairMass_eq_toReal] at h1
        exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right hy
      have hmz : Measurable fun z : Fin k → ℝ =>
          M.fE (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) :=
        M.measurable_fE.comp (measurable_profile_slice t y)
      have h1 := (lintegral_eq_zero_iff hmz).1 h0
      refine (le_of_eq ?_).trans bot_le
      refine (lintegral_congr_ae (h1.mono fun z hzz => ?_)).trans lintegral_zero
      have h2 : M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 hzz) (M.f_nonneg _)
      simp only [h2, mul_zero, ENNReal.ofReal_zero]
    obtain ⟨htc, hyc⟩ := SymmetricModel.mem_closedSupport_of_mem_pairs hp
    have hy0' : 0 < y := lt_of_le_of_ne hyc.1 fun h' => hy0 h'.symm
    have hyo := mem_open_of_lt hy0' hyt htc
    have hyP : y ∈ openSupport P.ω := by rw [← h.ω_eq]; exact hyo
    have hmS : ∀ s ∈ P.states, 0 < P.publicMass s y y := fun s hs =>
      (mem_pairs_given hs).1 (hdS s hs y hyP)
    have step := h.secondPrice_step hv hy0' hyt.le hp (hd y hyo) hmS
    have hi := h.integrable_diag hy0' hyt.le hp hmS
    have hnn : ∀ p : ℝ × (Fin k → ℝ), 0 ≤ P.publicValue p.1 y y *
        P.states.indicator (fun s => P.f s (profile t y p.2)) p.1 := fun p =>
      mul_nonneg (publicValue_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) _)
    have eL : ∫⁻ z in Set.Iic (fun _ : Fin k => y), ENNReal.ofReal
        (SymmetricModel.payIf (M.secondPay v) (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ))) =
        ENNReal.ofReal (v y y * M.pairMass t y) := by
      rw [SymmetricModel.pairMass, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal
          ((SymmetricModel.finiteAt_of_mem_pairs hp).const_mul (v y y))
          (.of_forall fun z => mul_nonneg (hv.nonneg hyc hyc) (M.f_nonneg _))]
      refine setLIntegral_congr_fun measurableSet_Iic fun z hzz => ?_
      simp only [SymmetricModel.payIf, hz z hzz, Fin.cons_zero, hyt, ↓reduceIte,
        SymmetricModel.secondPay_eq hv t hyc]
    have eR : ∫⁻ z in Set.Iic (fun _ : Fin k => y), ∫⁻ s, ENNReal.ofReal
        (g s (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ))) =
        ENNReal.ofReal (∫ p : ℝ × (Fin k → ℝ), P.publicValue p.1 y y *
          P.states.indicator (fun s => P.f s (profile t y p.2)) p.1
          ∂(volume.prod (volume.restrict (Set.Iic fun _ => y)))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn),
        lintegral_prod_symm _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Iic fun z hzz => ?_
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ P.states
      · simp only [hgon s hs, Set.indicator_of_mem hs, secondAmount, hz z hzz, Fin.cons_zero, hyt,
          ↓reduceIte]
        rfl
      · simp only [hgoff s hs, Set.indicator_of_notMem hs, mul_zero]
    rw [eL, eR]
    exact ENNReal.ofReal_le_ofReal step

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# First-price bids in two models ordered by likelihood ratio

Krishna, *Auction Theory*, §7.2 (p. 109) uses that the equilibrium bid `β̂^I(s, x)` with the public
signal `s` increases in `s`. The argument compares two symmetric models `M` and `M'` (here the
models given `s` and given `s' ≥ s`) with
`f(x) f'(x') ≤ f'(x ∨ x') f(x ∧ x')`.

* `hazard_le_of_likelihood`: then `g(t | t) / G(t | t) ≤ g'(t | t) / G'(t | t)`.
* `firstPriceBid_le_of_likelihood`: if also `v(y, y) ≤ v'(y, y)`, then the first-price bids in `M`
  are at most those in `M'`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M M' : SymmetricModel k}

/-- The likelihood-ratio order of the densities of `(X₁, Y₁)` in the two models. -/
theorem pairE_mul_le_of_likelihood (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x'))
    {t y : ℝ} (hy : y ≤ t) :
    M.pairE t t * M'.pairE t y ≤ M'.pairE t t * M.pairE t y := by
  have hm : ∀ (N : SymmetricModel k) (s : ℝ), Measurable
      ((Set.Iic fun _ : Fin k => s).indicator fun z : Fin k → ℝ =>
        N.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) := fun N s =>
    (N.measurable_fE.comp (SymmetricModel.measurable_cons_cons t s)).indicator measurableSet_Iic
  simp only [SymmetricModel.pairE, ← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  refine affiliatedLaw_volume_pi (Fin k) _ _ _ _ (hm M t) (hm M' y) (hm _ _) (hm _ _)
    fun z z' => ?_
  by_cases hz : z ∈ Set.Iic fun _ : Fin k => t
  · by_cases hz' : z' ∈ Set.Iic fun _ : Fin k => y
    · have h1 : z ⊔ z' ∈ Set.Iic fun _ : Fin k => t :=
        show z ⊔ z' ≤ fun _ => t from sup_le hz (le_trans hz' fun _ => hy)
      have h2 : z ⊓ z' ∈ Set.Iic fun _ : Fin k => y :=
        show z ⊓ z' ≤ fun _ => y from le_trans inf_le_right hz'
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', Set.indicator_of_mem h1,
        Set.indicator_of_mem h2]
      unfold SymmetricModel.fE
      rw [← ENNReal.ofReal_mul (M.f_nonneg _), ← ENNReal.ofReal_mul (M'.f_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((h _ _).trans (le_of_eq ?_))
      congr 2 <;> funext i <;> refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
        simp [hy]
    · simp [Set.indicator_of_notMem hz']
  · simp [Set.indicator_of_notMem hz]

/-- **The hazard rate `g(t | t) / G(t | t)` increases in the likelihood-ratio order.** -/
theorem hazard_le_of_likelihood (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x'))
    {t : ℝ} (ht : t ∈ M.types) (ht' : t ∈ M'.types) (hf' : M'.FiniteAt t t)
    (hG : 0 < M.highestCdf t t) (hG' : 0 < M'.highestCdf t t) : M.hazard t ≤ M'.hazard t := by
  have h1 : M.pairE t t * M'.cumE t t ≤ M'.pairE t t * M.cumE t t := by
    unfold SymmetricModel.cumE
    rw [← lintegral_const_mul _ (M'.measurable_pairE t),
      ← lintegral_const_mul _ (M.measurable_pairE t)]
    exact setLIntegral_mono ((M.measurable_pairE t).const_mul _) fun y hy =>
      pairE_mul_le_of_likelihood h hy
  have h2 : M.pairMass t t * (M'.cumE t t).toReal ≤ M'.pairMass t t * (M.cumE t t).toReal := by
    rw [M.pairMass_eq_toReal, M'.pairMass_eq_toReal, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (M'.finiteAt_iff.1 hf')
      (SymmetricModel.cumE_ne_top ht t)) h1
  have hm : 0 < M.marg t := ht
  have hm' : 0 < M'.marg t := ht'
  unfold SymmetricModel.hazard
  rw [div_le_div_iff₀ hG hG', SymmetricModel.highestCdf_eq ht, SymmetricModel.highestCdf_eq ht',
    SymmetricModel.highestDensity, SymmetricModel.highestDensity]
  have e1 : (k + 1) * M.pairMass t t / M.marg t * ((k + 1) * (M'.cumE t t).toReal / M'.marg t) =
      (k + 1) ^ 2 / (M.marg t * M'.marg t) * (M.pairMass t t * (M'.cumE t t).toReal) := by
    field_simp
  have e2 : (k + 1) * M'.pairMass t t / M'.marg t * ((k + 1) * (M.cumE t t).toReal / M.marg t) =
      (k + 1) ^ 2 / (M.marg t * M'.marg t) * (M'.pairMass t t * (M.cumE t t).toReal) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The first-price bid satisfies the differential equation (6.6) at almost every type. -/
theorem firstPriceBid_ae_hasDerivAt {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) : ∀ᵐ x, x ∈ openSupport M.ω →
      HasDerivAt (M.firstPriceBid v) ((v x x - M.firstPriceBid v x) * M.hazard x) x := by
  have h1 : ∀ᵐ x, ∀ q : ℚ × ℚ, 0 < (q.1 : ℝ) → (q.1 : ℝ) < q.2 → (q.2 : ℝ) ∈ M.bidDomain →
      x ∈ Set.uIcc (q.1 : ℝ) q.2 →
        HasDerivAt (M.firstPriceBid v) ((v x x - M.firstPriceBid v x) * M.hazard x) x := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) ∈ M.bidDomain
    · filter_upwards [((SymmetricModel.equation_6_6 hv hR).1 _ _ hq.1 hq.2.1 hq.2.2).2] with x hx
        _ _ _ hxI using hx hxI
    · exact .of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
  filter_upwards [h1] with x hx hxo
  obtain ⟨a, ha0, hax⟩ := exists_rat_btwn hxo.1
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hxo.2
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hc1)
  have hbo : (b : ℝ) ∈ openSupport M.ω :=
    ⟨hxo.1.trans hb1, (EReal.coe_lt_coe_iff.2 hb2).trans hc2⟩
  exact hx (a, b) ha0 (hax.trans hb1) (SymmetricModel.mem_bidDomain_of_types hR (hR.types _ hbo))
    (by rw [Set.uIcc_of_le (hax.trans hb1).le]; exact ⟨hax.le, hb1.le⟩)

/-- **First-price bids increase in the likelihood-ratio order of the models** (used in Krishna,
p. 109, for the models given two public signals). If `M'` has a higher likelihood ratio than `M` and
higher values `v(y, y)`, then every type bids at least as much in `M'` as in `M`. -/
theorem firstPriceBid_le_of_likelihood {v v' : ℝ → ℝ → ℝ} (hω : M.ω = M'.ω)
    (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x')) (hv : M.IsReducedValue v)
    (hv' : M'.IsReducedValue v') (hR : M.FirstPriceRegular) (hR' : M'.FirstPriceRegular)
    (hvv : ∀ y ∈ openSupport M.ω, v y y ≤ v' y y) {x : ℝ} (hx : x ∈ openSupport M.ω) :
    M.firstPriceBid v x ≤ M'.firstPriceBid v' x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hP := SymmetricModel.firstPriceBid_properties hv' hR'
  rw [← hω] at hP
  have hop : ∀ y ∈ openSupport M.ω, y ∈ M.bidDomain := fun y hy =>
    SymmetricModel.mem_bidDomain_of_types hR (hR.types y hy)
  rw [SymmetricModel.firstPriceBid_eq_rateBid (hop x hx)]
  refine rateBid_le_of_growth (ω := M.ω) hR.isRate hop
    (hv.monotoneOn_diag.mono SymmetricModel.bidDomain_subset)
    (fun y hy => hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)) (hP.2.2.1.mono hoc)
    (fun y hy => (hP.2.1 y (hoc hy)).1) ?_ hx
  have hd := firstPriceBid_ae_hasDerivAt hv' hR'
  rw [← hω] at hd
  filter_upwards [hd] with z hz hzo d hdz
  rw [hdz.unique (hz hzo)]
  have hzo' : z ∈ openSupport M'.ω := hω ▸ hzo
  have h1 := hazard_le_of_likelihood h (hR.types z hzo) (hR'.types z hzo') (hR'.finite z hzo')
    (hR.cdf_pos z hzo) (hR'.cdf_pos z hzo')
  have h2 : 0 ≤ M.hazard z := div_nonneg (SymmetricModel.highestDensity_nonneg (hR.types z hzo) z)
    (hR.cdf_pos z hzo).le
  have h3 := hvv z hzo
  have h4 := (hP.2.1 z (hoc hzo)).2
  calc _ ≤ M.hazard z * (v' z z - M'.firstPriceBid v' z) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
    _ ≤ M'.hazard z * (v' z z - M'.firstPriceBid v' z) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = _ := mul_comm _ _

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Public information in first-price auctions: the equilibrium and its linkage

Krishna, *Auction Theory*, §7.2 (pp. 108-109). Given the public signal `s` the bidders use the
equilibrium `β̂^I(s, x)` of Proposition 6.3 for the model given `S = s`.

* `publicBid V s x`: the bid `β̂^I(s, x)`; `V s` is the function `v̂(s, ·, ·)`.
* `claim_7_publicBid`: it is an equilibrium for every public signal, increasing in the own signal
  and nondecreasing in the public signal.
* `claim_7_publicBid_formula`: the formula for `β̂^I(s, x)`.
* `publicPrice M V z x`: `Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x, Y₁ < z]`, the expected price on winning
  before the public signal is known. The book conditions on `X₁ = x` only.
* `average_mono`: the average of a function of `S`, given `X₁ = x` and `Y₁ < z`, is nondecreasing
  in `x`, finiteness included; `claim_7_publicPrice_mono`: `Ŵ^I(z, ·)` is nondecreasing.
* `claim_7_publicPrice_ge`: `β^I(x) ≤ Ŵ^I(x, x)`: without public information the winner pays less.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- A function that is nondecreasing on a measurable set of reals, set to zero elsewhere, is
measurable. -/
theorem measurable_indicator_of_monotoneOn_set {D : Set ℝ} (hD : MeasurableSet D) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ D) : Measurable (D.indicator γ) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {s | s ∈ D ∧ γ s ≤ c} := by
    have e : {s | s ∈ D ∧ γ s ≤ c} = D ∩ {s | ∃ s' ∈ D, γ s' ≤ c ∧ s ≤ s'} := by
      ext s
      constructor
      · exact fun h => ⟨h.1, s, h.1, h.2, le_rfl⟩
      · rintro ⟨h, s', hs', h1, h2⟩
        exact ⟨h, (hγ h hs' h2).trans h1⟩
    rw [e]
    refine hD.inter (Set.OrdConnected.measurableSet ⟨fun x _ y hy z hz => ?_⟩)
    obtain ⟨s', h1, h2, h3⟩ := hy
    exact ⟨s', h1, h2, hz.2.trans h3⟩
  by_cases hc : 0 ≤ c
  · have e : D.indicator γ ⁻¹' Set.Iic c = {s | s ∈ D ∧ γ s ≤ c} ∪ Dᶜ := by
      ext s
      by_cases hs : s ∈ D <;> simp [hs, hc]
    rw [e]; exact h1.union hD.compl
  · have e : D.indicator γ ⁻¹' Set.Iic c = {s | s ∈ D ∧ γ s ≤ c} := by
      ext s
      by_cases hs : s ∈ D
      · simp [hs]
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hs, Set.mem_Iic, hc,
          Set.mem_ofPred_eq, hs, false_and]
    rw [e]; exact h1

/-! ### Winning as an event in the signals of the others -/

/-- The event `Y₁ < z` in terms of the signals of the others. -/
def rivalsBelow (k : ℕ) (z : ℝ) : Set (Fin (k + 1) → ℝ) := {w | orderStat 1 w < z}

theorem measurableSet_rivalsBelow (k : ℕ) (z : ℝ) : MeasurableSet (rivalsBelow k z) :=
  measurableSet_lt (measurable_orderStat 1) measurable_const

theorem isSublattice_rivalsBelow (k : ℕ) (z : ℝ) : IsSublattice (rivalsBelow k z) := by
  have e : rivalsBelow k z = Set.univ.pi fun _ => Set.Iio z := by
    ext w
    rw [Set.mem_univ_pi]
    exact ⟨fun h j => lt_of_le_of_lt (le_orderStat_one w j) h,
      fun h => (orderStat_one_lt_iff w z).2 h⟩
  rw [e]; exact isSublattice_pi_linearOrder _ _

/-- `G(z | x)` times the density of `X₁` is the mass of `Y₁ < z`. -/
theorem highestCdf_mul_marg {k : ℕ} {M : SymmetricModel k} {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    M.highestCdf x z * M.marg x = ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
  have hm : 0 < M.marg x := hx
  have e1 : M.highestCdf x z = (M.belief x).real (rivalsBelow k z) := by
    rw [← highestLaw_Iio, SymmetricModel.highestLaw,
      map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
    rfl
  have := M.isProbabilityMeasure_belief hx
  have e2 := setIntegral_belief hx (measurableSet_rivalsBelow k z) fun _ => 1
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at e2
  rw [e1, e2, div_mul_cancel₀ _ hm.ne']

/-- The expected value of winning, before the signals of the others are averaged to `Y₁`. -/
theorem winValue_mul_marg {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    winValue M v z x * M.marg x =
      ∫ w in rivalsBelow k z, M.u (Fin.cons x w) * M.f (Fin.cons x w) := by
  have hm : 0 < M.marg x := hx
  have h1 := (M.integral_mul_highest hx M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief hx) (φ := (Set.Iio z).indicator fun _ => (1 : ℝ))
    (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable).1
  have e1 : ∫ w, (Set.Iio z).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * M.u (Fin.cons x w)
      ∂(M.belief x) = ∫ w in rivalsBelow k z, M.u (Fin.cons x w) ∂(M.belief x) := by
    rw [← integral_indicator (measurableSet_rivalsBelow k z)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases h : orderStat 1 w < z <;> simp [rivalsBelow, h]
  have e2 : ∫ s, (Set.Iio z).indicator (fun _ => (1 : ℝ)) s * M.condVal M.u x s
      ∂(M.highestLaw x) = winValue M v z x := by
    rw [winValue, ← setIntegral_congr_set (SymmetricModel.closed_ae_eq_Ioc hz x),
      ← integral_indicator (s := {s | s ∈ closedSupport M.ω ∧ s < z})
        ((measurableSet_closedSupport _).inter measurableSet_Iio)]
    refine integral_congr_ae ((M.ae_highestLaw hx).mono fun s hs => ?_)
    by_cases h : s < z
    · simp [h, hs.1, hv.eq_condVal x s hs.2]
    · simp [h]
  rw [← e2, ← h1, e1, setIntegral_belief hx (measurableSet_rivalsBelow k z),
    div_mul_cancel₀ _ hm.ne']

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k} {V : ℝ → ℝ → ℝ → ℝ}

/-! ### The equilibrium given the public signal -/

/-- **The first-price bid `β̂^I(s, x)` with the public signal `s`** (Krishna, p. 109): the
equilibrium bid of Proposition 6.3 in the model given `S = s`. -/
noncomputable def publicBid (P : PublicModel k) (V : ℝ → ℝ → ℝ → ℝ) (s x : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ P.states then (P.given s hs).firstPriceBid (V s) x else 0

theorem publicBid_of_mem {s : ℝ} (hs : s ∈ P.states) (x : ℝ) :
    P.publicBid V s x = (P.given s hs).firstPriceBid (V s) x := by
  unfold publicBid; simp only [hs, ↓reduceDIte]

theorem publicBid_of_notMem {s : ℝ} (hs : s ∉ P.states) (x : ℝ) : P.publicBid V s x = 0 := by
  unfold publicBid; simp only [hs, ↓reduceDIte]

/-- Two public signals `s ≤ s'` order the models given `s` and `s'` by likelihood ratio. -/
theorem likelihood_given {s s' : ℝ} (hs : s ∈ P.states) (hs' : s' ∈ P.states) (hss : s ≤ s')
    (x x' : Fin (k + 2) → ℝ) : (P.given s hs).f x * (P.given s' hs').f x' ≤
      (P.given s' hs').f (x ⊔ x') * (P.given s hs).f (x ⊓ x') := by
  have h := P.f_aff (s, x) (s', x')
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hss, inf_eq_left.2 hss] at h
  change P.f s x / P.stateDensity s * (P.f s' x' / P.stateDensity s') ≤
    P.f s' (x ⊔ x') / P.stateDensity s' * (P.f s (x ⊓ x') / P.stateDensity s)
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (P.stateDensity s') (P.stateDensity s)]
  exact div_le_div_of_nonneg_right h (mul_pos hs.1 hs'.1).le

/-- **The equilibrium with public information** (Krishna, p. 109): given every public signal `s`,
bidding `β̂^I(s, x)` is a symmetric equilibrium, optimal against all bids; it is increasing in the
own signal `x` and nondecreasing in the public signal `s`. -/
theorem claim_7_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    (∀ s hs, (P.given s hs).IsSymmetricEq (firstPrice _ 0) (P.publicBid V s)) ∧
    (∀ s ∈ P.states, StrictMonoOn (P.publicBid V s) (closedSupport P.ω)) ∧
    ∀ x ∈ openSupport P.ω, MonotoneOn (fun s => P.publicBid V s x) P.states := by
  have e : ∀ s hs, P.publicBid V s = (P.given s hs).firstPriceBid (V s) := fun s hs =>
    funext (publicBid_of_mem hs)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun x hx s hs s' hs' hss => ?_⟩
  · rw [e s hs]; exact SymmetricModel.proposition_6_3 (hV s hs) (hR s hs) (hst s hs)
  · rw [e s hs]
    exact ((SymmetricModel.firstPriceBid_properties (hV s hs) (hR s hs)).2.2.2 (hst s hs)).1
  · change P.publicBid V s x ≤ P.publicBid V s' x
    rw [e s hs, e s' hs']
    refine firstPriceBid_le_of_likelihood (M := P.given s hs) (M' := P.given s' hs') rfl
      (likelihood_given hs hs' hss) (hV s hs) (hV s' hs') (hR s hs) (hR s' hs') (fun y hy => ?_) hx
    have h1 := (mem_pairs_given hs).1 ((hR s hs).hasPosDiag y hy)
    have h2 := (mem_pairs_given hs').1 ((hR s' hs').hasPosDiag y hy)
    have h0 : ¬ (y = 0 ∧ y = 0) := fun h => hy.1.ne' h.1
    rw [equation_7_5 hs (hV s hs) h1 h0, equation_7_5 hs' (hV s' hs') h2 h0]
    exact claim_7_publicValue_mono h1 h2 hss le_rfl le_rfl

/-- **The formula for the equilibrium** (Krishna, p. 109):
`β̂^I(s, x) = ∫₀ˣ v̂(s, y, y) dL̂(y | s, x)` where
`L̂(y | s, x) = exp (-∫_y^x ĝ(t | s, t) / Ĝ(t | s, t) dt)`; `ĝ` and `Ĝ` are the conditional density
and distribution function of `Y₁` given `X₁` and `S = s`. -/
theorem claim_7_publicBid_formula (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) {s : ℝ} (hs : s ∈ P.states) {x : ℝ}
    (hx : x ∈ openSupport P.ω) :
    P.publicBid V s x = ∫ y, P.publicValue s y y ∂((P.given s hs).lossLaw x) ∧
      ∀ y, 0 < y → y ≤ x → ((P.given s hs).lossLaw x).real (Set.Iic y) = Real.exp
        (-∫ t in y..x, (P.given s hs).highestDensity t t / (P.given s hs).highestCdf t t) := by
  have hxd := SymmetricModel.mem_bidDomain_of_types (hR s hs) ((hR s hs).types x hx)
  obtain ⟨-, h2, h3, -⟩ := SymmetricModel.lossCdf_isDistribution (hR s hs) hx.1 hxd
  refine ⟨?_, fun y hy hyx => by rw [h3, SymmetricModel.equation_6_7 hy hyx]⟩
  rw [publicBid_of_mem hs, SymmetricModel.firstPriceBid_eq hxd]
  refine integral_congr_ae (h2.mono fun y hy => ?_)
  have hyo : y ∈ openSupport P.ω := ⟨hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans_lt hx.2⟩
  exact equation_7_5 hs (hV s hs) ((mem_pairs_given hs).1 ((hR s hs).hasPosDiag y hyo))
    fun h => hy.1.ne' h.1

theorem publicBid_nonneg (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) (s : ℝ) {x : ℝ} (hx : x ∈ closedSupport P.ω) :
    0 ≤ P.publicBid V s x := by
  by_cases hs : s ∈ P.states
  · rw [publicBid_of_mem hs]
    exact ((SymmetricModel.firstPriceBid_properties (hV s hs) (hR s hs)).2.1 x hx).1
  · rw [publicBid_of_notMem hs]

theorem measurable_publicBid_state (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {x : ℝ}
    (hx : x ∈ openSupport P.ω) : Measurable fun s => P.publicBid V s x := by
  have h := measurable_indicator_of_monotoneOn_set (P.measurableSet_states)
    ((claim_7_publicBid hV hR hst).2.2 x hx)
  refine (congrArg Measurable (funext fun s => ?_)).mp h
  by_cases hs : s ∈ P.states
  · exact Set.indicator_of_mem hs _
  · rw [Set.indicator_of_notMem hs, publicBid_of_notMem hs]

/-! ### Masses and values of winning for each public signal -/

/-- The density of `S = s`, `X₁ = x` and the event `Y₁ < z`. -/
noncomputable def wonMass (P : PublicModel k) (s z x : ℝ) : ℝ :=
  ∫ w in rivalsBelow k z, P.f s (Fin.cons x w)

/-- The expected value of the object on the event `Y₁ < z`, for `S = s` and `X₁ = x`. -/
noncomputable def wonValue (P : PublicModel k) (s z x : ℝ) : ℝ :=
  ∫ w in rivalsBelow k z, P.u s (Fin.cons x w) * P.f s (Fin.cons x w)

theorem wonMass_nonneg (s z x : ℝ) : 0 ≤ P.wonMass s z x :=
  integral_nonneg fun _ => P.f_nonneg _ _

theorem measurable_state_cons (x : ℝ) : Measurable fun q : ℝ × (Fin (k + 1) → ℝ) =>
    (q.1, (Fin.cons x q.2 : Fin (k + 2) → ℝ)) :=
  measurable_fst.prodMk ((measurable_fin_cons (k + 1)).comp
    (measurable_const.prodMk measurable_snd))

/-- **The incentive constraints given the public signal**, multiplied by the density of `(S, X₁)`:
the type `x` does not gain by acting like `z`. -/
theorem won_incentive (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {s : ℝ}
    (hs : s ∈ P.states) {x : ℝ} (hx : x ∈ openSupport P.ω) {z : ℝ}
    (hz : z ∈ closedSupport P.ω) :
    P.wonValue s z x - P.publicBid V s z * P.wonMass s z x ≤
      P.wonValue s x x - P.publicBid V s x * P.wonMass s x x := by
  have hxc := openSupport_subset_closedSupport _ hx
  have hxt := (hR s hs).types x hx
  have hm : 0 < (P.given s hs).marg x := hxt
  have hI := firstPrice_isIncreasingEq (hV s hs) (hR s hs) (hst s hs)
  have h1 := hI.isIncentive (hV s hs) 0 x hxt z hz
  have eG : ∀ y, (P.given s hs).highestCdf x y * (P.given s hs).marg x * P.stateDensity s =
      P.wonMass s y x := fun y => by
    rw [highestCdf_mul_marg hxt, wonMass, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w => ?_)
    exact div_mul_cancel₀ _ hs.1.ne'
  have eV : ∀ y ∈ closedSupport P.ω, winValue (P.given s hs) (V s) y x *
      (P.given s hs).marg x * P.stateDensity s = P.wonValue s y x := fun y hy => by
    rw [winValue_mul_marg (hV s hs) hxt hy, wonValue, ← integral_mul_const]
    refine integral_congr_ae (ae_restrict_of_ae ((cons_ne_zero_ae x).mono fun w hw => ?_))
    change P.givenValue s (Fin.cons x w) * (P.f s (Fin.cons x w) / P.stateDensity s) *
      P.stateDensity s = _
    rw [givenValue_of_ne hw, mul_assoc, div_mul_cancel₀ _ hs.1.ne']
  rw [mimicPay_firstPrice hI 0 hxt hz, mimicPay_firstPrice hI 0 hxt hxc] at h1
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hm.le) hs.1.le
  rw [publicBid_of_mem hs, publicBid_of_mem hs, ← eG, ← eG, ← eV z hz, ← eV x hxc]
  linarith

/-- The winner does not pay more than the value on average. -/
theorem won_nonneg (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {s : ℝ}
    (hs : s ∈ P.states) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    P.publicBid V s x * P.wonMass s x x ≤ P.wonValue s x x := by
  have h0 : ∀ᵐ w : Fin (k + 1) → ℝ, w ∈ rivalsBelow k 0 → P.f s (Fin.cons x w) = 0 := by
    refine .of_forall fun w hw => P.f_zero _ _ fun hc => ?_
    exact absurd ((mem_cube.1 (cons_mem_cube.1 hc.2).2 0).1.trans (le_orderStat_one w 0))
      (not_le.2 hw)
  have h1 := won_incentive hV hR hst hs hx (P.given s hs).zero_mem_closedSupport
  have e1 : P.wonMass s 0 x = 0 := by
    refine integral_eq_zero_of_ae ?_
    exact (ae_restrict_iff' (measurableSet_rivalsBelow k 0)).2 h0
  have e2 : P.wonValue s 0 x = 0 := by
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' (measurableSet_rivalsBelow k 0)).2 (h0.mono fun w hw hh => ?_)
    simp only [hw hh, mul_zero, Pi.zero_apply]
  rw [e1, e2, mul_zero, sub_zero] at h1
  linarith

/-! ### Averages over the public signal -/

/-- The joint density of `(S, X₋₁)` at a type `X₁ = x` is integrable, and so is the value. -/
theorem IsHidden.integrable_slice (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) :
    Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.f q.1 (Fin.cons x q.2))
      (volume.prod volume) ∧
    Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.u q.1 (Fin.cons x q.2) *
      P.f q.1 (Fin.cons x q.2)) (volume.prod volume) := by
  constructor
  · refine (integrable_prod_iff' (P.f_meas.comp (measurable_state_cons x)).aestronglyMeasurable).2
      ⟨.of_forall fun w => h.int (Fin.cons x w), ?_⟩
    refine (M.integrable_cons_f hx).congr (.of_forall fun w => ?_)
    simp only [Function.comp_apply, Real.norm_of_nonneg (P.f_nonneg _ _)]
    exact h.density _
  · refine (integrable_prod_iff'
      ((P.u_meas.mul P.f_meas).comp (measurable_state_cons x)).aestronglyMeasurable).2
      ⟨(cons_ne_zero_ae x).mono fun w hw => h.int_u (Fin.cons x w) hw, ?_⟩
    refine (M.u_int_slice x hx).congr ((cons_ne_zero_ae x).mono fun w hw => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, Real.norm_of_nonneg (uf_nonneg _ _)]
    exact h.value _ hw

theorem IsHidden.average_mass (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    Integrable (fun s => P.wonMass s z x) ∧
      ∫ s, P.wonMass s z x = ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
  have h1 := (h.integrable_slice hx).1
  have h2 : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.f q.1 (Fin.cons x q.2))
      (volume.prod (volume.restrict (rivalsBelow k z))) :=
    h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨h2.integral_prod_left, ?_⟩
  unfold wonMass
  rw [integral_integral_swap h2]
  exact integral_congr_ae (.of_forall fun w => (h.density _).symm)

theorem IsHidden.average_value (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    Integrable (fun s => P.wonValue s z x) ∧ ∫ s, P.wonValue s z x =
      ∫ w in rivalsBelow k z, M.u (Fin.cons x w) * M.f (Fin.cons x w) := by
  have h1 := (h.integrable_slice hx).2
  have h2 : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.u q.1 (Fin.cons x q.2) *
      P.f q.1 (Fin.cons x q.2)) (volume.prod (volume.restrict (rivalsBelow k z))) :=
    h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨h2.integral_prod_left, ?_⟩
  unfold wonValue
  rw [integral_integral_swap h2]
  exact integral_congr_ae (ae_restrict_of_ae
    ((cons_ne_zero_ae x).mono fun w hw => (h.value _ hw).symm))

theorem IsHidden.won_off (h : P.IsHidden M) : ∀ᵐ s, s ∉ P.states →
    ∀ z x, P.wonMass s z x = 0 ∧ P.wonValue s z x = 0 := by
  filter_upwards [h.off] with s hs hsS z x
  unfold wonMass wonValue
  simp only [hs hsS, mul_zero, integral_zero, and_self]

/-- Averages of bounded functions of `S` given `X₁ = x` and `Y₁ < z` are nondecreasing in `x`. -/
theorem IsHidden.average_mono_bounded (h : P.IsHidden M) {γ : ℝ → ℝ} (hγ : MonotoneOn γ P.states)
    (hγm : Measurable γ) {C : ℝ} (hC : ∀ s, |γ s| ≤ C) {x x' z : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (hxx : x ≤ x') (hG : 0 < M.highestCdf x z)
    (hG' : 0 < M.highestCdf x' z) :
    (∫ s, γ s * P.wonMass s z x) / (∫ w in rivalsBelow k z, M.f (Fin.cons x w)) ≤
      (∫ s, γ s * P.wonMass s z x') / ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
  set c : ℝ × (ℝ × (Fin (k + 1) → ℝ)) → ℝ × (Fin (k + 2) → ℝ) :=
    fun q => (q.2.1, Fin.cons q.1 q.2.2) with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fin_cons (k + 1)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [c]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [c]
  set D : Set (ℝ × (ℝ × (Fin (k + 1) → ℝ))) := {q | q.2.1 ∈ P.states} with hDdef
  have hD : IsSublattice D :=
    ⟨fun p hp q hq => LinearOrder.supClosed P.states hp hq,
      fun p hp q hq => LinearOrder.infClosed P.states hp hq⟩
  have hDm : MeasurableSet D := (measurable_fst.comp measurable_snd) P.measurableSet_states
  set F : ℝ × (ℝ × (Fin (k + 1) → ℝ)) → ℝ := D.indicator fun q => P.f (c q).1 (c q).2 with hFdef
  have hF : ∀ (t s : ℝ) (w : Fin (k + 1) → ℝ), F (t, (s, w)) =
      P.states.indicator (fun s => P.f s (Fin.cons t w)) s := fun t s w => rfl
  have hFa : Affiliated F := ((P.f_aff.comp hsup hinf).affiliatedOn D).indicator hD
    fun _ _ => P.f_nonneg _ _
  have hvol : (volume : Measure (ℝ × (Fin (k + 1) → ℝ))).restrict
      (Set.univ ×ˢ rivalsBelow k z) = volume.prod (volume.restrict (rivalsBelow k z)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hFi : ∀ t ∈ M.types, Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => F (t, q))
      (volume.prod (volume.restrict (rivalsBelow k z))) := fun t ht =>
    ((h.integrable_slice ht).1.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).indicator
      (measurable_fst (P.measurableSet_states))
  have hgF : ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ s, |g s| ≤ C) → ∀ t ∈ M.types,
      Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => g q.1 * F (t, q))
        (volume.prod (volume.restrict (rivalsBelow k z))) ∧
      ∫ q : ℝ × (Fin (k + 1) → ℝ), g q.1 * F (t, q)
        ∂(volume.prod (volume.restrict (rivalsBelow k z))) = ∫ s, g s * P.wonMass s z t := by
    rintro g hg ⟨C, hC⟩ t ht
    have hi : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => g q.1 * F (t, q))
        (volume.prod (volume.restrict (rivalsBelow k z))) :=
      (hFi t ht).bdd_mul (c := C) (hg.comp measurable_fst).aestronglyMeasurable
        (.of_forall fun q => hC q.1)
    refine ⟨hi, (integral_prod _ hi).trans ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [h.won_off] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [hF, Set.indicator_of_mem hsS, integral_const_mul]; rfl
    · simp only [hF, Set.indicator_of_notMem hsS, mul_zero, integral_zero, (hs hsS z t).1]
  have hone : ∀ t ∈ M.types, ∫ q in Set.univ ×ˢ rivalsBelow k z, F (t, q) =
      ∫ w in rivalsBelow k z, M.f (Fin.cons t w) := fun t ht => by
    have h1 := (hgF (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ t ht).2
    simp only [one_mul] at h1
    rw [hvol, h1, (h.average_mass ht z).2]
  have hpos : ∀ t ∈ M.types, 0 < M.highestCdf t z →
      0 < ∫ w in rivalsBelow k z, M.f (Fin.cons t w) := fun t ht hG => by
    rw [← highestCdf_mul_marg ht]; exact mul_pos hG ht
  have hSl : IsSublattice ((Set.univ : Set ℝ) ×ˢ rivalsBelow k z) :=
    isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ (isSublattice_rivalsBelow k z)
  have hSm : MeasurableSet ((Set.univ : Set ℝ) ×ˢ rivalsBelow k z) :=
    MeasurableSet.univ.prod (measurableSet_rivalsBelow k z)
  have key := condMeanOn_mono (α := ℝ) (β := ℝ × (Fin (k + 1) → ℝ)) (f := F)
    (γ := fun q => γ q.2.1)
    ((affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_volume_pi (Fin (k + 1)))) hFa
    ((P.f_meas.comp hc).indicator hDm) (fun q => Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) q)
    hD hDm (fun q hq => Set.indicator_of_notMem hq _) (fun p hp q hq hpq => hγ hp hq hpq.2.1)
    (hγm.comp (measurable_fst.comp measurable_snd)) hxx hSm hSm (strongSetLE_self_iff.2 hSl)
    (by rw [IntegrableOn, hvol]; exact (hgF γ hγm ⟨C, hC⟩ x hx).1)
    (by rw [IntegrableOn, hvol]; exact (hgF γ hγm ⟨C, hC⟩ x' hx').1)
    (by rw [hone x hx]; exact hpos x hx hG) (by rw [hone x' hx']; exact hpos x' hx' hG')
  unfold condMeanOn at key
  rw [hone x hx, hone x' hx', hvol] at key
  rw [← (hgF γ hγm ⟨C, hC⟩ x hx).2, ← (hgF γ hγm ⟨C, hC⟩ x' hx').2]
  exact key

/-- **Averages of functions of the public signal are nondecreasing in the own signal** (Krishna,
p. 109, "since `S` and `X₁` are affiliated"): for a nonnegative `γ` that is nondecreasing on the
possible public signals, `E[γ(S) | X₁ = x, Y₁ < z]` is nondecreasing in `x`; and if it is finite for
`x'`, it is finite for all lower types. -/
theorem IsHidden.average_mono (h : P.IsHidden M) {γ : ℝ → ℝ} (hγ : MonotoneOn γ P.states)
    (hγm : Measurable γ) (hγ0 : ∀ s, 0 ≤ γ s) {x x' z : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types)
    (hxx : x ≤ x') (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z)
    (hi : Integrable fun s => γ s * P.wonMass s z x') :
    (Integrable fun s => γ s * P.wonMass s z x) ∧
      (∫ s, γ s * P.wonMass s z x) / (∫ w in rivalsBelow k z, M.f (Fin.cons x w)) ≤
        (∫ s, γ s * P.wonMass s z x') / ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
  have hm : 0 < ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
    rw [← highestCdf_mul_marg hx]; exact mul_pos hG hx
  have hm' : 0 < ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
    rw [← highestCdf_mul_marg hx']; exact mul_pos hG' hx'
  set m := ∫ w in rivalsBelow k z, M.f (Fin.cons x w)
  set m' := ∫ w in rivalsBelow k z, M.f (Fin.cons x' w)
  set I' := ∫ s, γ s * P.wonMass s z x'
  have hw := (h.average_mass hx z).1
  have hw' := (h.average_mass hx' z).1
  have hγn : ∀ n : ℕ, Measurable fun s => min (γ s) n := fun n => hγm.min measurable_const
  have hbd : ∀ n : ℕ, ∀ s, |min (γ s) (n : ℝ)| ≤ n := fun n s => by
    rw [abs_of_nonneg (le_min (hγ0 s) n.cast_nonneg)]; exact min_le_right _ _
  -- the bound for the truncated functions
  have hstep : ∀ n : ℕ, ∫⁻ s, ENNReal.ofReal (min (γ s) n * P.wonMass s z x) ≤
      ENNReal.ofReal (I' / m' * m) := fun n => by
    have hin : ∀ y ∈ M.types, Integrable fun s => min (γ s) n * P.wonMass s z y := fun y hy =>
      (h.average_mass hy z).1.bdd_mul (c := n) (hγn n).aestronglyMeasurable
        (.of_forall (hbd n))
    rw [← ofReal_integral_eq_lintegral_ofReal (hin x hx) (.of_forall fun s =>
      mul_nonneg (le_min (hγ0 s) n.cast_nonneg) (wonMass_nonneg _ _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h.average_mono_bounded (γ := fun s => min (γ s) n)
      (fun s hs s' hs' hss => min_le_min_right _ (hγ hs hs' hss)) (hγn n) (hbd n) hx hx' hxx hG hG'
    rw [div_le_iff₀ hm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm'.le) hm.le)
    exact integral_mono (hin x' hx') hi fun s =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (wonMass_nonneg _ _ _)
  have hlim : Tendsto (fun n : ℕ => ∫⁻ s, ENNReal.ofReal (min (γ s) n * P.wonMass s z x)) atTop
      (nhds (∫⁻ s, ENNReal.ofReal (γ s * P.wonMass s z x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ((hγn n).aemeasurable.mul hw.1.aemeasurable).ennreal_ofReal)
      (.of_forall fun s a b hab => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (Nat.cast_le.2 hab)) (wonMass_nonneg _ _ _)))
      (.of_forall fun s => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (γ s)
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [min_eq_left (hn.trans (Nat.cast_le.2 hj))]
  have hle := le_of_tendsto' hlim hstep
  have hnn : ∀ s, 0 ≤ γ s * P.wonMass s z x := fun s => mul_nonneg (hγ0 s) (wonMass_nonneg _ _ _)
  have hI : Integrable fun s => γ s * P.wonMass s z x :=
    ⟨hγm.aestronglyMeasurable.mul hw.1, (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  rw [div_le_iff₀ hm]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall hnn)] at hle
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (integral_nonneg fun s =>
    mul_nonneg (hγ0 s) (wonMass_nonneg _ _ _)) hm'.le) hm.le)).1 hle

/-! ### The expected price before the public signal is known -/

/-- **`Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x, Y₁ < z]`** (Krishna, p. 109): the expected price of a
bidder with signal `x` who acts like `z` and wins, before the public signal is known. -/
noncomputable def publicPrice (P : PublicModel k) (M : SymmetricModel k) (V : ℝ → ℝ → ℝ → ℝ)
    (z x : ℝ) : ℝ :=
  (∫ s, P.publicBid V s z * P.wonMass s z x) / ∫ w in rivalsBelow k z, M.f (Fin.cons x w)

/-- The expected price is finite for all types up to the type whose bid is used. -/
theorem IsHidden.integrable_publicBid (h : P.IsHidden M)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    Integrable fun s => P.publicBid V s x * P.wonMass s x x := by
  have hxM : x ∈ M.types := hRM.types x (h.ω_eq ▸ hx)
  have hxc := openSupport_subset_closedSupport _ hx
  refine (h.average_value hxM x).1.mono' ((measurable_publicBid_state hV hR hst
    hx).aestronglyMeasurable.mul (h.average_mass hxM x).1.1) ?_
  filter_upwards [h.won_off] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (publicBid_nonneg hV hR s hxc) (wonMass_nonneg _ _ _))]
  by_cases hsS : s ∈ P.states
  · exact won_nonneg hV hR hst hsS hx
  · rw [(hs hsS x x).1, (hs hsS x x).2, mul_zero]

/-- **`Ŵ^I(z, ·)` is nondecreasing** (Krishna, p. 109), for types `x ≤ x' ≤ z`; for higher types the
expected price need not be finite, unless the bids are bounded. -/
theorem claim_7_publicPrice_mono (h : P.IsHidden M)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x x' z : ℝ} (hx : x ∈ openSupport P.ω)
    (hx' : x' ∈ openSupport P.ω) (hz : z ∈ openSupport P.ω) (hxx : x ≤ x') (hxz : x' ≤ z) :
    P.publicPrice M V z x ≤ P.publicPrice M V z x' := by
  have ht : ∀ {y : ℝ}, y ∈ openSupport P.ω → y ∈ M.types := fun hy => hRM.types _ (h.ω_eq ▸ hy)
  have hG : ∀ {y : ℝ}, y ∈ openSupport P.ω → y ≤ z → 0 < M.highestCdf y z := fun hy hyz =>
    (hRM.cdf_pos _ (h.ω_eq ▸ hy)).trans_le (SymmetricModel.highestCdf_mono (ht hy) hyz)
  have hmono := (claim_7_publicBid hV hR hst).2.2 z hz
  have hm := measurable_publicBid_state hV hR hst hz
  have h0 := fun s => publicBid_nonneg hV hR s (openSupport_subset_closedSupport _ hz)
  have h1 := (h.average_mono hmono hm h0 (ht hx') (ht hz) hxz (hG hx' hxz) (hG hz le_rfl)
    (h.integrable_publicBid hV hR hst hRM hz)).1
  exact (h.average_mono hmono hm h0 (ht hx) (ht hx') hxx (hG hx (hxx.trans hxz)) (hG hx' hxz) h1).2

/-- **Without public information the winner pays less** (Krishna, p. 109): `β^I(x) ≤ Ŵ^I(x, x)`,
type by type. -/
theorem claim_7_publicPrice_ge (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    M.firstPriceBid v x ≤ P.publicPrice M V x x := by
  have hω := h.ω_eq
  have hoc := openSupport_subset_closedSupport P.ω
  refine firstPriceBid_le_price (W := P.publicPrice M V) (fun z hz y hy hzy => ?_) hv hRM
    (fun y hy => ?_) (fun z hz y hy hzy => ?_) x (hω ▸ hx)
  · rw [hω] at hz hy
    have hzt : z ∈ M.types := hRM.types z (hω ▸ hz)
    have hm : 0 < M.marg z := hzt
    have hGz : 0 < M.highestCdf z z := hRM.cdf_pos z (hω ▸ hz)
    have hGy := hGz.trans_le (SymmetricModel.highestCdf_mono hzt hzy)
    have hyt : y ∈ M.types := hRM.types y (hω ▸ hy)
    have i1 := (h.average_mono ((claim_7_publicBid hV hR hst).2.2 y hy)
      (measurable_publicBid_state hV hR hst hy) (fun s => publicBid_nonneg hV hR s (hoc hy)) hzt
      hyt hzy hGy (hRM.cdf_pos y (hω ▸ hy)) (h.integrable_publicBid hV hR hst hRM hy)).1
    have i2 := h.integrable_publicBid hV hR hst hRM hz
    have e : ∀ c ∈ closedSupport P.ω, 0 < M.highestCdf z c → Integrable
        (fun s => P.publicBid V s c * P.wonMass s c z) →
        ∫ s, (P.wonValue s c z - P.publicBid V s c * P.wonMass s c z) =
          (winValue M v c z - M.highestCdf z c * P.publicPrice M V c z) * M.marg z := by
      intro c hc hG hi
      have hm' : 0 < ∫ w in rivalsBelow k c, M.f (Fin.cons z w) := by
        rw [← highestCdf_mul_marg hzt]; exact mul_pos hG hm
      rw [integral_sub (h.average_value hzt c).1 hi, (h.average_value hzt c).2,
        ← winValue_mul_marg hv hzt (hω ▸ hc), sub_mul, mul_right_comm, highestCdf_mul_marg hzt,
        publicPrice, mul_div_cancel₀ _ hm'.ne']
    refine le_of_mul_le_mul_right ?_ hm
    rw [← e y (hoc hy) hGy i1, ← e z (hoc hz) hGz i2]
    refine integral_mono_ae ((h.average_value hzt y).1.sub i1)
      ((h.average_value hzt z).1.sub i2) ?_
    filter_upwards [h.won_off] with s hs
    by_cases hsS : s ∈ P.states
    · exact won_incentive hV hR hst hsS hz (hoc hy)
    · simp only [(hs hsS _ _).1, (hs hsS _ _).2, mul_zero, sub_zero, le_refl]
  · rw [hω] at hy
    exact div_nonneg (integral_nonneg fun s =>
      mul_nonneg (publicBid_nonneg hV hR s (hoc hy)) (wonMass_nonneg _ _ _))
      (integral_nonneg fun _ => M.f_nonneg _)
  · rw [hω] at hz hy
    exact claim_7_publicPrice_mono h hV hR hst hRM hz hy hy hzy le_rfl

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Public information in first-price auctions: the revenue

Krishna, *Auction Theory*, §7.2 (pp. 108-109): "the revelation of public information raises revenue
in a first-price auction."

* `exists_measurable_publicBid`: the bids `β̂^I(s, x)` are jointly measurable in `(s, x)`.
* `claim_7_public_firstPrice`: the expected revenue with public information is at least the revenue
  without, and type by type the expected price on winning is at least `β^I(x)`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k} {V : ℝ → ℝ → ℝ → ℝ}

theorem continuousAt_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) {s : ℝ} (hs : s ∈ P.states) {x : ℝ}
    (hx : x ∈ openSupport P.ω) : ContinuousAt (P.publicBid V s) x := by
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hx.2
  have hxc := EReal.coe_lt_coe_iff.1 hc1
  have hco : c ∈ openSupport P.ω := ⟨hx.1.trans hxc, hc2⟩
  have h1 := ((SymmetricModel.equation_6_6 (hV s hs) (hR s hs)).1 (x / 2) c (half_pos hx.1)
    ((half_lt_self hx.1).trans hxc)
    (SymmetricModel.mem_bidDomain_of_types (hR s hs) ((hR s hs).types c hco))).1.continuousOn
  have h2 := h1.continuousAt (x := x) (by
    rw [Set.uIcc_of_le ((half_lt_self hx.1).trans hxc).le]
    exact Icc_mem_nhds (half_lt_self hx.1) hxc)
  exact h2.congr (.of_forall fun y => (publicBid_of_mem hs y).symm)

/-- The bids `β̂^I(s, x)` with public information are measurable in the public signal and the own
signal jointly: they are nondecreasing and continuous in `x`, and measurable in `s`. -/
theorem exists_measurable_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    ∃ B : ℝ × ℝ → ℝ, Measurable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ s ∈ P.states, ∀ x ∈ openSupport P.ω, B (s, x) = P.publicBid V s x := by
  classical
  have hoc := openSupport_subset_closedSupport P.ω
  set E : ℝ × ℝ → ENNReal := fun p => ⨆ q : ℚ,
    if (q : ℝ) ∈ openSupport P.ω ∧ (q : ℝ) < p.2 then ENNReal.ofReal (P.publicBid V p.1 q) else 0
    with hE
  have hEm : Measurable E := by
    refine Measurable.iSup fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport P.ω
    · simp only [hq, true_and]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        ((measurable_publicBid_state hV hR hst hq).comp measurable_fst).ennreal_ofReal
        measurable_const
    · simp only [hq, false_and, ↓reduceIte]; exact measurable_const
  refine ⟨fun p => (E p).toReal, hEm.ennreal_toReal, fun p => ENNReal.toReal_nonneg,
    fun s hs x hx => ?_⟩
  have hmono := ((claim_7_publicBid hV hR hst).2.1 s hs).monotoneOn
  suffices E (s, x) = ENNReal.ofReal (P.publicBid V s x) by
    simp only [this, ENNReal.toReal_ofReal (publicBid_nonneg hV hR s (hoc hx))]
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · exact ENNReal.ofReal_le_ofReal (hmono (hoc hq.1) (hoc hx) hq.2.le)
    · exact bot_le
  · refine le_of_forall_lt fun c hc => ?_
    have hcont : ContinuousAt (fun y => ENNReal.ofReal (P.publicBid V s y)) x :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_publicBid hV hR hs hx)
    obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds (hcont (lt_mem_nhds hc)) ⟨0, hx.1⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hl hx.1)
    have hqo : (q : ℝ) ∈ openSupport P.ω :=
      ⟨(le_max_right _ _).trans_lt hq1, (EReal.coe_lt_coe_iff.2 hq2).trans hx.2⟩
    have h1 : c < ENNReal.ofReal (P.publicBid V s q) :=
      hl2 ⟨(le_max_left _ _).trans_lt hq1, hq2.le⟩
    refine h1.trans_le (le_trans (le_of_eq ?_) (le_iSup _ q))
    simp only [hqo, hq2, and_self, ↓reduceIte]

/-- **Public information raises the revenue of the first-price auction** (Krishna, pp. 108-109).
With `β̂^I(s, x)` the equilibrium bids given the public signal (`claim_7_publicBid`), the expected
revenue `E[R(S)]` is at least the expected revenue of the first-price auction without public
information; and for each type `x` the expected price on winning is at least `β^I(x)`. -/
theorem claim_7_public_firstPrice (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hstM : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) (hRM : M.FirstPriceRegular)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    M.firstPriceRevenue v ≤
        P.publicRevenue (fun s hs => (P.given s hs).firstPriceRevenue (V s)) ∧
      ∀ x ∈ openSupport P.ω, M.firstPriceBid v x ≤ P.publicPrice M V x x := by
  refine ⟨?_, fun x hx => claim_7_publicPrice_ge h hv hV hR hst hRM hx⟩
  have hoc := openSupport_subset_closedSupport P.ω
  obtain ⟨B, hBm, hB0, hB⟩ := exists_measurable_publicBid hV hR hst
  set a : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    if SymmetricModel.topOther x < x 0 then B (s, x 0) else 0 with ha
  have ham : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => a p.1 p.2 := by
    have h0 : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    exact Measurable.ite (measurableSet_lt
      (SymmetricModel.measurable_topOther.comp measurable_snd) h0)
      (hBm.comp (measurable_fst.prodMk h0)) measurable_const
  have ha0 : ∀ s x, 0 ≤ a s x := fun s x => by
    simp only [ha]; split_ifs
    exacts [hB0 _, le_rfl]
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => a s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = a s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    (ham.mul P.f_meas).indicator (measurable_fst (P.measurableSet_states))
  have hg0 : ∀ s x, 0 ≤ g s x := fun s x => Set.indicator_nonneg
    (fun s _ => mul_nonneg (ha0 s x) (P.f_nonneg s x)) s
  -- a type `ω` has probability zero
  have htop : ∀ᵐ t : ℝ, t ∈ closedSupport P.ω → t ∈ openSupport P.ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) P.ω.toReal)] with t h0 h1 ht
    refine ⟨lt_of_le_of_ne ht.1 fun h' => h0 h'.symm, lt_of_le_of_ne ht.2 fun h' => h1 ?_⟩
    rw [Set.mem_singleton_iff, ← h', EReal.toReal_coe]
  have htop' : ∀ᵐ x : Fin (k + 2) → ℝ, x 0 ∈ closedSupport P.ω → x 0 ∈ openSupport P.ω :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (k + 2) => (volume : Measure ℝ)) 0).ae htop
  have hae : ∀ s hs, ∀ᵐ x, SymmetricModel.payIf ((P.given s hs).firstPay (V s)) x * P.f s x =
      g s x := fun s hs => by
    filter_upwards [htop'] with x hx
    rw [hgon s hs]
    by_cases hc : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
    swap
    · rw [P.f_zero s x hc, mul_zero, mul_zero]
    congr 1
    simp only [ha, SymmetricModel.payIf]
    split_ifs with hlt
    · have hxc := mem_cube.1 hc.2 0
      rw [hB s hs _ (hx hxc), publicBid_of_mem hs]
      exact Set.indicator_of_mem (show x 0 ∈ closedSupport (P.given s hs).ω from hxc) _
    · rfl
  have hq := SymmetricModel.measurable_firstPay hv hRM
  have hbM : ∀ x : Fin (k + 2) → ℝ, 0 ≤ SymmetricModel.payIf (M.firstPay v) x := fun x =>
    SymmetricModel.payIf_nonneg (SymmetricModel.firstPay_nonneg hv hRM) x
  refine (revenue_le_public (gM := fun x => SymmetricModel.payIf (M.firstPay v) x * M.f x) hg hg0
    hgoff (fun s => ?_) (fun s hs => ?_)
    ((SymmetricModel.measurable_payIf hq).mul M.f_meas)
    (fun x => mul_nonneg (hbM x) (M.f_nonneg x)) ?_ ?_).2.2
  · by_cases hs : s ∈ P.states
    swap
    · simp only [hgoff s hs, ENNReal.ofReal_zero, lintegral_zero]; exact bot_le
    obtain ⟨i1, i2⟩ := SymmetricModel.firstPay_le_secondPay (hV s hs) (hR s hs)
    exact lintegral_payment_le hs (hV s hs) (hR s hs).hasPosDiag (hg0 s) i1 i2 (hae s hs)
  · rw [SymmetricModel.firstPriceRevenue_eq (hV s hs) (hR s hs) (hst s hs), mul_assoc,
      integral_law_given]
    congr 1
    exact integral_congr_ae (hae s hs)
  · rw [SymmetricModel.firstPriceRevenue_eq hv hRM hstM, integral_law_model]
  · filter_upwards [htop] with t ht
    by_cases htc : t ∈ closedSupport P.ω
    swap
    · have : ∀ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) = 0 := fun w =>
        M.f_zero _ fun hc => htc (h.ω_eq ▸ (cons_mem_cube.1 hc).1)
      simp only [this, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
    have hto := ht htc
    have hoM : t ∈ openSupport M.ω := h.ω_eq ▸ hto
    have htM := hRM.types t hoM
    have hS := measurableSet_rivalsBelow k t
    have hm' : 0 < ∫ w in rivalsBelow k t, M.f (Fin.cons t w) := by
      rw [← highestCdf_mul_marg htM]; exact mul_pos (hRM.cdf_pos t hoM) htM
    have hb0 : 0 ≤ M.firstPriceBid v t :=
      ((SymmetricModel.firstPriceBid_properties hv hRM).2.1 t (h.ω_eq ▸ htc)).1
    -- the left side is the bid times the mass of winning
    have eL : ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (SymmetricModel.payIf (M.firstPay v)
        (Fin.cons t w) * M.f (Fin.cons t w)) =
        ENNReal.ofReal (M.firstPriceBid v t * ∫ w in rivalsBelow k t, M.f (Fin.cons t w)) := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((M.integrable_cons_f htM).integrableOn.const_mul _)
        (.of_forall fun w => mul_nonneg hb0 (M.f_nonneg _)), ← lintegral_indicator hS]
      refine lintegral_congr fun w => ?_
      by_cases hw : orderStat 1 w < t
      · rw [Set.indicator_of_mem (show w ∈ rivalsBelow k t from hw)]
        simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hw,
          ↓reduceIte, SymmetricModel.firstPay, Set.indicator_of_mem
            (show t ∈ closedSupport M.ω from h.ω_eq ▸ htc)]
      · rw [Set.indicator_of_notMem (show w ∉ rivalsBelow k t from hw)]
        simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hw,
          ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
    have hi := h.integrable_publicBid hV hR hst hRM hto
    have eR : ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w)) =
        ENNReal.ofReal (∫ s, P.publicBid V s t * P.wonMass s t t) := by
      have hgt : Measurable fun q : (Fin (k + 1) → ℝ) × ℝ =>
          ENNReal.ofReal (g q.2 (Fin.cons t q.1)) :=
        (hg.comp ((measurable_state_cons t).comp measurable_swap)).ennreal_ofReal
      rw [lintegral_lintegral_swap hgt.aemeasurable,
        ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s =>
          mul_nonneg (publicBid_nonneg hV hR s htc) (wonMass_nonneg _ _ _))]
      refine lintegral_congr_ae ?_
      filter_upwards [(h.integrable_slice htM).1.prod_right_ae] with s hs
      by_cases hsS : s ∈ P.states
      · rw [wonMass, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          (hs.integrableOn.const_mul _) (.of_forall fun w =>
            mul_nonneg (publicBid_nonneg hV hR s htc) (P.f_nonneg _ _)), ← lintegral_indicator hS]
        refine lintegral_congr fun w => ?_
        rw [hgon s hsS]
        by_cases hw : orderStat 1 w < t
        · rw [Set.indicator_of_mem (show w ∈ rivalsBelow k t from hw)]
          simp only [ha, SymmetricModel.topOther_cons, Fin.cons_zero, hw, ↓reduceIte,
            hB s hsS t hto]
        · rw [Set.indicator_of_notMem (show w ∉ rivalsBelow k t from hw)]
          simp only [ha, SymmetricModel.topOther_cons, Fin.cons_zero, hw, ↓reduceIte, zero_mul,
            ENNReal.ofReal_zero]
      · simp only [hgoff s hsS, publicBid_of_notMem hsS, zero_mul, ENNReal.ofReal_zero,
          lintegral_zero]
    rw [eL, eR]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := claim_7_publicPrice_ge h hv hV hR hst hRM hto
    rwa [publicPrice, le_div_iff₀ hm'] at key

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The auction without the public signal as a symmetric model

Krishna, *Auction Theory*, §7.2 (p. 108): if the public signal is not revealed, the bidders are in
the symmetric model of Chapter 6 with the marginal density of the signals and the value
`E[u(S, X) | X = x]`. The predicate `PublicModel.IsHidden P M` says that `M` is this model.

* `PublicModel.HasHidden P`: integrability, and a positive marginal density at all profiles other
  than `0`.
* `PublicModel.hidden`: the model without public information; `isHidden_hidden`.
* `mean_mono_profile`: `E[γ(S, x) | X = x]` is nondecreasing in the profile `x`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k}

/-- Conditions under which the public signal can be integrated out: finite expectations, and a
positive marginal density of the signals at all profiles in `[0, ω]^N` other than `0`. -/
structure HasHidden (P : PublicModel k) : Prop where
  int : ∀ x, Integrable fun s => P.f s x
  int_u : ∀ x, x ≠ (fun _ => 0) → Integrable fun s => P.u s x * P.f s x
  off : ∀ᵐ s, s ∉ P.states → ∀ x, P.f s x = 0
  pos : ∀ x ∈ cube (k + 2) P.ω, x ≠ (fun _ => 0) → 0 < ∫ s, P.f s x
  int_slice : ∀ t, 0 < (∫ w : Fin (k + 1) → ℝ, ∫ s, P.f s (Fin.cons t w)) →
    Integrable fun w : Fin (k + 1) → ℝ => ∫ s, P.u s (Fin.cons t w) * P.f s (Fin.cons t w)

/-- **`E[γ(S, x) | X = x]` is nondecreasing in `x`** for every nondecreasing `γ`, because the public
signal and the signals of the bidders are affiliated. -/
theorem mean_mono_profile {γ : ℝ → (Fin (k + 2) → ℝ) → ℝ}
    (hγ : ∀ s ∈ closedSupport P.ωS, ∀ s' ∈ closedSupport P.ωS, ∀ x ∈ cube (k + 2) P.ω,
      ∀ x' ∈ cube (k + 2) P.ω, s ≤ s' → x ≤ x' → γ s x ≤ γ s' x')
    (hγm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => γ p.1 p.2) {x x' : Fin (k + 2) → ℝ}
    (hxx : x ≤ x') (hi : Integrable fun s => γ s x * P.f s x)
    (hi' : Integrable fun s => γ s x' * P.f s x') (hp : 0 < ∫ s, P.f s x)
    (hp' : 0 < ∫ s, P.f s x') :
    (∫ s, γ s x * P.f s x) / (∫ s, P.f s x) ≤ (∫ s, γ s x' * P.f s x') / ∫ s, P.f s x' := by
  have hD : IsSublattice (cube (k + 2) P.ω ×ˢ closedSupport P.ωS) :=
    isSublattice_prod_set (isSublattice_cube _ _)
      ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have key := condMeanOn_mono (α := Fin (k + 2) → ℝ) (β := ℝ) (f := fun q => P.f q.2 q.1)
    (γ := fun q => γ q.2 q.1) (D := cube (k + 2) P.ω ×ˢ closedSupport P.ωS)
    (affiliatedLaw_of_linearOrder volume)
    (P.f_aff.comp (φ := fun q : (Fin (k + 2) → ℝ) × ℝ => (q.2, q.1)) (fun _ _ => rfl)
      fun _ _ => rfl)
    (P.f_meas.comp measurable_swap) (fun _ => P.f_nonneg _ _) hD
    ((measurableSet_cube _ _).prod (measurableSet_closedSupport _))
    (fun p hp => P.f_zero _ _ fun hc => hp ⟨hc.2, hc.1⟩)
    (fun p hp q hq hpq => hγ _ hp.2 _ hq.2 _ hp.1 _ hq.1 hpq.2 hpq.1)
    (hγm.comp measurable_swap) hxx MeasurableSet.univ MeasurableSet.univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) hi.integrableOn hi'.integrableOn
    (by rw [setIntegral_univ]; exact hp) (by rw [setIntegral_univ]; exact hp')
  unfold condMeanOn at key
  simpa only [setIntegral_univ] using key

/-- The value of the first bidder without public information: `E[u(S, x) | X = x]`, and `0` at the
null profile. -/
noncomputable def hiddenValue (P : PublicModel k) (x : Fin (k + 2) → ℝ) : ℝ :=
  ({fun _ => 0}ᶜ : Set (Fin (k + 2) → ℝ)).indicator
    (fun x => (∫ s, P.u s x * P.f s x) / ∫ s, P.f s x) x

theorem hiddenValue_of_ne {x : Fin (k + 2) → ℝ} (h : x ≠ fun _ => 0) :
    P.hiddenValue x = (∫ s, P.u s x * P.f s x) / ∫ s, P.f s x := Set.indicator_of_mem h _

theorem hiddenValue_zero : P.hiddenValue (fun _ => 0) = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton _)) _

theorem hiddenValue_nonneg (x : Fin (k + 2) → ℝ) : 0 ≤ P.hiddenValue x :=
  Set.indicator_nonneg (fun _ _ => div_nonneg (integral_nonneg fun _ => uf_nonneg _ _)
    (integral_nonneg fun _ => P.f_nonneg _ _)) x

theorem HasHidden.value_mul (h : P.HasHidden) {x : Fin (k + 2) → ℝ} (hx : x ≠ fun _ => 0) :
    P.hiddenValue x * ∫ s, P.f s x = ∫ s, P.u s x * P.f s x := by
  rw [hiddenValue_of_ne hx]
  by_cases hc : x ∈ cube (k + 2) P.ω
  · exact div_mul_cancel₀ _ (h.pos x hc hx).ne'
  · have : ∀ s, P.f s x = 0 := fun s => P.f_zero s x fun h' => hc h'.2
    simp only [this, mul_zero, integral_zero]

/-- **The model without public information** (Krishna, p. 108). -/
noncomputable def hidden (P : PublicModel k) (h : P.HasHidden) : SymmetricModel k where
  ω := P.ω
  f x := ∫ s, P.f s x
  u := P.hiddenValue
  ω_pos := P.ω_pos
  f_meas := (P.f_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  f_nonneg x := integral_nonneg fun _ => P.f_nonneg _ _
  f_one := by
    have hi := integrable_f (P := P)
    have h1 := P.f_one
    rw [Measure.volume_eq_prod] at hi h1
    rw [← h1, integral_prod_symm _ hi]
  f_symm σ x := integral_congr_ae (.of_forall fun s => P.f_symm s σ x)
  f_aff := Affiliated.integral_left (affiliatedLaw_of_linearOrder volume) P.f_aff P.f_meas
    (fun _ => P.f_nonneg _ _) h.int
  f_zero x hx := by
    have : ∀ s, P.f s x = 0 := fun s => P.f_zero s x fun h' => hx h'.2
    simp only [this, integral_zero]
  u_meas := by
    refine Measurable.indicator (Measurable.div ?_ ?_) (measurableSet_singleton _).compl
    · exact ((P.u_meas.mul P.f_meas).comp
        measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    · exact (P.f_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  u_symm σ x y := by
    by_cases h0 : (Fin.cons x y : Fin (k + 2) → ℝ) = fun _ => 0
    · have hx : x = 0 := by simpa using congrFun h0 0
      have hy : y = fun _ => 0 := funext fun j => by simpa using congrFun h0 j.succ
      subst hx; subst hy; rfl
    · have h0' : (Fin.cons x (y ∘ σ) : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun h' => h0 (by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using congrFun h' 0
        · simpa using congrFun h' (σ.symm j).succ)
      rw [hiddenValue_of_ne h0, hiddenValue_of_ne h0']
      simp only [P.u_symm, (P.f_symm _).fin_cons]
  u_mono x hx y hy hxy := by
    by_cases h0 : x = fun _ => 0
    · rw [h0, hiddenValue_zero]; exact hiddenValue_nonneg y
    · have h0' : y ≠ fun _ => 0 := fun h' => h0 (funext fun j =>
        le_antisymm ((hxy j).trans_eq (congrFun h' j)) (mem_cube.1 hx j).1)
      rw [hiddenValue_of_ne h0, hiddenValue_of_ne h0']
      exact mean_mono_profile P.u_mono P.u_meas hxy (h.int_u x h0) (h.int_u y h0') (h.pos x hx h0)
        (h.pos y hy h0')
  u_zero := hiddenValue_zero
  u_int := by
    have h1 := P.u_int
    rw [Measure.volume_eq_prod] at h1
    refine h1.integral_prod_right.congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := volume) (fun _ : Fin (k + 2) => (0 : ℝ)))] with x hx
    exact (h.value_mul hx).symm
  u_int_slice t ht := (h.int_slice t ht).congr
    ((cons_ne_zero_ae t).mono fun w hw => (h.value_mul hw).symm)

/-- `hidden` is the model without public information in the sense of `IsHidden`. -/
theorem isHidden_hidden (h : P.HasHidden) : P.IsHidden (P.hidden h) where
  ω_eq := rfl
  int := h.int
  int_u := h.int_u
  off := h.off
  density _ := rfl
  value _ hx := h.value_mul hx

end PublicModel

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two bidders with a bilinear density of the signals

A family of examples for Chapter 7 of Krishna, *Auction Theory*: two bidders with signals
in `[0, 1]` and joint density `c₀ + c₁ (x + y) + c₂ x y`, with nonnegative coefficients,
`c₁² ≤ c₀ c₂` and `c₀ + c₁ + c₂ / 4 = 1`. The signals are affiliated, and
they are independent if `c₁² = c₀ c₂`.

* `bilinearModel h`: the symmetric model with private values `u(x, y) = x`.
* `bilinear_regular`: the conditions for the first-price auction; `bilinear_highestCdf`,
  `bilinear_highestDensity`: `G(z | x)` and `g(z | x)`.
* `bilinear_allPayRegular`: the condition for the all-pay auction, that `v(·, y) g(y | ·)` is
  nondecreasing (p. 111), holds for every member of the family.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The coefficients of a bilinear density on `[0, 1]²`. -/
structure IsBilinear (c₀ c₁ c₂ : ℝ) : Prop where
  nonneg₀ : 0 ≤ c₀
  nonneg₁ : 0 ≤ c₁
  nonneg₂ : 0 ≤ c₂
  det : c₁ ^ 2 ≤ c₀ * c₂
  total : c₀ + c₁ + c₂ / 4 = 1

/-- The bilinear density `c₀ + c₁ (x + y) + c₂ x y` on `[0, 1]²`. -/
noncomputable def bilinear (c₀ c₁ c₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ)).indicator
    (fun p => c₀ + c₁ * (p.1 + p.2) + c₂ * (p.1 * p.2)) p

/-- `∫₀ᶻ (c₀ + c₁ (t + s) + c₂ t s) ds`. -/
noncomputable def bilinearMass (c₀ c₁ c₂ t z : ℝ) : ℝ :=
  c₀ * z + c₁ * (t * z + z ^ 2 / 2) + c₂ * (t * (z ^ 2 / 2))

variable {c₀ c₁ c₂ : ℝ}

theorem bilinear_of_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    bilinear c₀ c₁ c₂ (a, b) = c₀ + c₁ * (a + b) + c₂ * (a * b) :=
  Set.indicator_of_mem (s := Set.Icc 0 1 ×ˢ Set.Icc 0 1) ⟨ha, hb⟩ _

theorem bilinear_of_notMem {a b : ℝ} (h : a ∉ Set.Icc (0 : ℝ) 1 ∨ b ∉ Set.Icc (0 : ℝ) 1) :
    bilinear c₀ c₁ c₂ (a, b) = 0 :=
  Set.indicator_of_notMem (fun h' => h.elim (fun h => h h'.1) fun h => h h'.2) _

theorem measurable_bilinear : Measurable (bilinear c₀ c₁ c₂) :=
  Measurable.indicator (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)

/-- Integrals of the density over `(-∞, z]`. -/
theorem setIntegral_bilinear {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ → ℝ} : ∫ s in Set.Iic z, h s * bilinear c₀ c₁ c₂ (t, s) =
      ∫ s in (0 : ℝ)..z, h s * (c₀ + c₁ * (t + s) + c₂ * (t * s)) := by
  rw [intervalIntegral.integral_of_le hz.1, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc 0 z
  · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Set.Iic z from hs.2),
      bilinear_of_mem ht (⟨hs.1, hs.2.trans hz.2⟩ : s ∈ Set.Icc (0 : ℝ) 1)]
  · rw [Set.indicator_of_notMem hs]
    by_cases h1 : s ∈ Set.Iic z
    · rw [Set.indicator_of_mem h1, bilinear_of_notMem (Or.inr fun h2 => hs ⟨h2.1, h1⟩), mul_zero]
    · rw [Set.indicator_of_notMem h1]

theorem integral_bilinear {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in Set.Iic z, bilinear c₀ c₁ c₂ (t, s) = bilinearMass c₀ c₁ c₂ t z := by
  have h := setIntegral_bilinear (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) ht hz (h := fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have hd : ∀ s ∈ Set.uIcc 0 z, HasDerivAt (fun z => bilinearMass c₀ c₁ c₂ t z)
      (c₀ + c₁ * (t + s) + c₂ * (t * s)) s := fun s _ => by
    unfold bilinearMass
    have h1 := hasDerivAt_id' s
    have h2 := (hasDerivAt_pow 2 s).div_const 2
    refine (((h1.const_mul c₀).add (((h1.const_mul t).add h2).const_mul c₁)).add
      ((h2.const_mul t).const_mul c₂)).congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [bilinearMass]

theorem integral_bilinear_total {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s, bilinear c₀ c₁ c₂ (t, s) = bilinearMass c₀ c₁ c₂ t 1 := by
  rw [← integral_bilinear ht ⟨zero_le_one, le_rfl⟩]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
  exact bilinear_of_notMem (Or.inr fun h => hs h.2)

namespace IsBilinear

theorem nonneg (h : IsBilinear c₀ c₁ c₂) (p : ℝ × ℝ) : 0 ≤ bilinear c₀ c₁ c₂ p := by
  refine Set.indicator_nonneg (fun p hp => ?_) p
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  have h4 : 0 ≤ p.1 := hp.1.1
  have h5 : 0 ≤ p.2 := hp.2.1
  positivity

theorem le_bound (h : IsBilinear c₀ c₁ c₂) (p : ℝ × ℝ) :
    bilinear c₀ c₁ c₂ p ≤ c₀ + c₁ * 2 + c₂ := by
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  by_cases hp : p ∈ (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ))
  · rw [bilinear, Set.indicator_of_mem hp]
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hp
    have h8 : p.1 * p.2 ≤ 1 := by nlinarith [mul_le_mul h5 h7 h6 zero_le_one]
    nlinarith [mul_le_mul_of_nonneg_left h8 h3, mul_le_mul_of_nonneg_left (add_le_add h5 h7) h2]
  · rw [bilinear, Set.indicator_of_notMem hp]; positivity

/-- The signals are affiliated. -/
theorem affiliated (h : IsBilinear c₀ c₁ c₂) : Affiliated (bilinear c₀ c₁ c₂) := by
  refine AffiliatedOn.indicator (fun p hp q hq => ?_) (isSublattice_prod_set
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩) fun p hp => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have hd := sub_nonneg.2 h.det
    rcases le_total a a' with h1 | h1 <;> rcases le_total b b' with h2 | h2
    · simp only [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]
      linarith
    · simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
    · simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
    · simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]
      linarith
  · have h1 := h.nonneg p
    rwa [bilinear, Set.indicator_of_mem hp] at h1

theorem integrable_slice (h : IsBilinear c₀ c₁ c₂) (t : ℝ) :
    Integrable fun s => bilinear c₀ c₁ c₂ (t, s) := by
  have h1 : IntegrableOn (fun s => bilinear c₀ c₁ c₂ (t, s)) (Set.Icc 0 1) :=
    Integrable.of_bound (measurable_bilinear.comp measurable_prodMk_left).aestronglyMeasurable
      (c₀ + c₁ * 2 + c₂) (.of_forall fun s => by
        rw [Real.norm_of_nonneg (h.nonneg _)]; exact h.le_bound _)
  refine (integrable_indicator_iff measurableSet_Icc).2 h1 |>.congr (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact Set.indicator_of_mem hs _
  · exact (Set.indicator_of_notMem hs _).trans (bilinear_of_notMem (Or.inr hs)).symm

theorem integral_eq_one (h : IsBilinear c₀ c₁ c₂) : ∫ p, bilinear c₀ c₁ c₂ p = 1 := by
  have hi : Integrable (bilinear c₀ c₁ c₂) (volume.prod volume) := by
    have h1 : IntegrableOn (bilinear c₀ c₁ c₂) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
        (volume.prod volume) := by
      refine IntegrableOn.of_bound ?_ measurable_bilinear.aestronglyMeasurable (c₀ + c₁ * 2 + c₂)
        (.of_forall fun s => by rw [Real.norm_of_nonneg (h.nonneg _)]; exact h.le_bound _)
      rw [Measure.prod_prod]; simp
    refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 h1 |>.congr
      (.of_forall fun p => ?_)
    by_cases hp : p ∈ (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ))
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, bilinear, Set.indicator_of_notMem hp]
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have e1 : ∀ t, ∫ s, bilinear c₀ c₁ c₂ (t, s) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t => bilinearMass c₀ c₁ c₂ t 1) t := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, integral_bilinear_total ht]
    · rw [Set.indicator_of_notMem ht]
      simp only [bilinear_of_notMem (Or.inl ht), integral_zero]
  simp only [e1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => c₀ * t + c₁ * (t ^ 2 / 2 + t / 2) + c₂ / 2 * (t ^ 2 / 2))
      (bilinearMass c₀ c₁ c₂ t 1) t := fun t _ => by
    have h1 := hasDerivAt_id' t
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    refine (((h1.const_mul c₀).add ((h2.add (h1.div_const 2)).const_mul c₁)).add
      (h2.const_mul (c₂ / 2))).congr_deriv ?_
    unfold bilinearMass
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold bilinearMass; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := h.total
  norm_num
  linarith

theorem pairData (h : IsBilinear c₀ c₁ c₂) :
    PairData 1 (bilinear c₀ c₁ c₂) fun p => p.1 where
  pos := one_pos
  meas := measurable_bilinear
  nonneg := h.nonneg
  one := h.integral_eq_one
  symm a b := by
    by_cases ha : a ∈ Set.Icc (0 : ℝ) 1
    · by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
      · rw [bilinear_of_mem ha hb, bilinear_of_mem hb ha]; ring
      · rw [bilinear_of_notMem (Or.inr hb), bilinear_of_notMem (Or.inl hb)]
    · rw [bilinear_of_notMem (Or.inl ha), bilinear_of_notMem (Or.inr ha)]
  aff := h.affiliated
  zero _ _ := bilinear_of_notMem
  q_meas := measurable_fst
  q_mono _ _ _ _ _ haa _ _ _ _ := haa
  q_zero := rfl

theorem mass_pos (h : IsBilinear c₀ c₁ c₂) {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hz : 0 < z)
    (hz1 : z ≤ 1) : 0 < bilinearMass c₀ c₁ c₂ t z := by
  have h1 := h.nonneg₀
  have h2 := h.nonneg₁
  have h3 := h.nonneg₂
  have h4 : t * z ^ 2 * (c₀ + c₁ + c₂ / 4) ≤ bilinearMass c₀ c₁ c₂ t z := by
    have h5 : t * z ^ 2 ≤ z := by nlinarith [mul_pos hz hz]
    have h6 : t * z ^ 2 ≤ t * z + z ^ 2 / 2 := by nlinarith [mul_pos ht hz, sq_nonneg z]
    have h7 : t * z ^ 2 / 4 ≤ t * (z ^ 2 / 2) := by nlinarith [mul_pos ht (pow_pos hz 2)]
    unfold bilinearMass
    nlinarith [mul_le_mul_of_nonneg_left h5 h1, mul_le_mul_of_nonneg_left h6 h2,
      mul_le_mul_of_nonneg_left h7 h3]
  rw [h.total, mul_one] at h4
  exact (mul_pos ht (pow_pos hz 2)).trans_le h4

end IsBilinear

/-! ### The model -/

/-- Two bidders with a bilinear density of the signals and private values. -/
noncomputable def bilinearModel (h : IsBilinear c₀ c₁ c₂) : SymmetricModel 0 := pairModel h.pairData

variable (h : IsBilinear c₀ c₁ c₂)

theorem bilinear_open {x : ℝ} : x ∈ openSupport (bilinearModel h).ω ↔ 0 < x ∧ x < 1 :=
  pairModel_open h.pairData

theorem bilinear_closed {x : ℝ} : x ∈ closedSupport (bilinearModel h).ω ↔ 0 ≤ x ∧ x ≤ 1 :=
  pairModel_closed h.pairData

theorem bilinear_value : (bilinearModel h).IsReducedValue fun x _ => x :=
  pairModel_value h.pairData

theorem bilinear_value_strict :
    StrictMonoOn (fun x : ℝ => x) (closedSupport (bilinearModel h).ω) := fun _ _ _ _ h => h

theorem bilinear_marg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (bilinearModel h).marg t = bilinearMass c₀ c₁ c₂ t 1 :=
  (pairModel_marg h.pairData t).trans (integral_bilinear_total ht)

/-- All types in `(0, 1]` occur. -/
theorem bilinear_types {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t ∈ (bilinearModel h).types := by
  change 0 < (bilinearModel h).marg t
  rw [bilinear_marg h ⟨ht.le, ht1⟩]
  exact h.mass_pos ht ht1 one_pos le_rfl

/-- `g(z | x) = (c₀ + c₁ (x + z) + c₂ x z) / f₁(x)`. -/
theorem bilinear_highestDensity {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : (bilinearModel h).highestDensity t z =
      (c₀ + c₁ * (t + z) + c₂ * (t * z)) / bilinearMass c₀ c₁ c₂ t 1 := by
  refine (pairModel_highestDensity h.pairData t z).trans ?_
  rw [integral_bilinear_total ht, bilinear_of_mem ht hz]

/-- `G(z | x)`. -/
theorem bilinear_highestCdf {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (bilinearModel h).highestCdf t z =
      bilinearMass c₀ c₁ c₂ t z / bilinearMass c₀ c₁ c₂ t 1 := by
  refine (pairModel_highestCdf h.pairData (bilinear_types h ht ht1) z).trans ?_
  rw [integral_bilinear ⟨ht.le, ht1⟩ hz, integral_bilinear_total ⟨ht.le, ht1⟩]

/-- `g(t | t) / G(t | t)`. -/
noncomputable def bilinearRate (c₀ c₁ c₂ t : ℝ) : ℝ :=
  (c₀ + c₁ * (t + t) + c₂ * (t * t)) / bilinearMass c₀ c₁ c₂ t t

include h in
theorem continuousOn_bilinearRate :
    ContinuousOn (bilinearRate c₀ c₁ c₂) (Set.Ioc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by unfold bilinearMass; fun_prop) fun t ht => ?_
  exact (h.mass_pos ht.1 ht.2 ht.1 ht.2).ne'

/-- **The regularity conditions for the first-price auction hold.** -/
theorem bilinear_regular : (bilinearModel h).FirstPriceRegular ∧
    ∀ t, 0 < t → t < 1 → (bilinearModel h).hazard t = bilinearRate c₀ c₁ c₂ t := by
  have hm : ∀ t, 0 < t → t < 1 → ∫ s in Set.Iic t, bilinear c₀ c₁ c₂ (t, s) =
      bilinearMass c₀ c₁ c₂ t t := fun t h0 h1 =>
    integral_bilinear ⟨h0.le, h1.le⟩ ⟨h0.le, h1.le⟩
  have key := pairModel_regular h.pairData (r := bilinearRate c₀ c₁ c₂) h.integrable_slice
    (fun t h0 h1 => by rw [hm t h0 h1]; exact h.mass_pos h0 h1.le h0 h1.le)
    (fun t h0 h1 => by
      rw [hm t h0 h1, bilinear_of_mem ⟨h0.le, h1.le⟩ ⟨h0.le, h1.le⟩, bilinearRate,
        div_mul_cancel₀ _ (h.mass_pos h0 h1.le h0 h1.le).ne'])
    (fun a b ha hab hb _ => by
      refine ((continuousOn_bilinearRate h).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun x hx => ⟨ha.trans_le hx.1, hx.2.trans hb⟩)
  exact ⟨key.1, fun t h0 h1 => (key.2 t h0 h1).2⟩

/-- **The condition of p. 111 for the all-pay auction holds**: `v(·, y) g(y | ·)` is nondecreasing,
also if the signals are not independent. -/
theorem bilinear_allPayRegular : AllPayRegular (bilinearModel h) fun x _ => x where
  types := (bilinear_regular h).1.types
  posDiag := (bilinear_regular h).1.hasPosDiag
  mono x hx x' hx' hxx y hy := by
    obtain ⟨hx0, hx1⟩ := (bilinear_closed h).1 ((bilinearModel h).types_subset hx)
    obtain ⟨hx0', hx1'⟩ := (bilinear_closed h).1 ((bilinearModel h).types_subset hx')
    obtain ⟨hy0, hy1⟩ := (bilinear_open h).1 hy
    have h1 : 0 < bilinearMass c₀ c₁ c₂ x 1 := by
      rw [← bilinear_marg h ⟨hx0, hx1⟩]; exact hx
    have h1' : 0 < bilinearMass c₀ c₁ c₂ x' 1 := by
      rw [← bilinear_marg h ⟨hx0', hx1'⟩]; exact hx'
    rw [bilinear_highestDensity h ⟨hx0, hx1⟩ ⟨hy0.le, hy1.le⟩,
      bilinear_highestDensity h ⟨hx0', hx1'⟩ ⟨hy0.le, hy1.le⟩, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ h1 h1']
    have n0 := h.nonneg₀
    have n1 := h.nonneg₁
    have n2 := h.nonneg₂
    -- `x f₁(x')  ≤ x' f₁(x)` and the density is nondecreasing in `x`
    have h2 : x * bilinearMass c₀ c₁ c₂ x' 1 ≤ x' * bilinearMass c₀ c₁ c₂ x 1 := by
      unfold bilinearMass
      nlinarith [mul_nonneg n0 (sub_nonneg.2 hxx), mul_nonneg n1 (sub_nonneg.2 hxx)]
    have h3 : c₀ + c₁ * (x + y) + c₂ * (x * y) ≤ c₀ + c₁ * (x' + y) + c₂ * (x' * y) := by
      nlinarith [mul_nonneg n1 (sub_nonneg.2 hxx),
        mul_nonneg n2 (mul_nonneg hy0.le (sub_nonneg.2 hxx))]
    have h4 : 0 ≤ c₀ + c₁ * (x + y) + c₂ * (x * y) := by positivity
    calc x * (c₀ + c₁ * (x + y) + c₂ * (x * y)) * bilinearMass c₀ c₁ c₂ x' 1
        = x * bilinearMass c₀ c₁ c₂ x' 1 * (c₀ + c₁ * (x + y) + c₂ * (x * y)) := by ring
      _ ≤ x' * bilinearMass c₀ c₁ c₂ x 1 * (c₀ + c₁ * (x' + y) + c₂ * (x' * y)) :=
          mul_le_mul h2 h3 h4 (mul_nonneg hx0' h1.le)
      _ = _ := by ring

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples for the linkage principle

Two bidders with the bilinear densities of `BilinearSignals` show that the hypotheses of the results
of Chapter 7 of Krishna, *Auction Theory*, can be satisfied, and that a strict inequality printed on
p. 111 is false if the signals are independent.

* `proposition_7_1_example`: the hypotheses of Proposition 7.1 hold for the second-price and the
  first-price auction, for every member of the family.
* `proposition_7_2_example`: the hypotheses of Proposition 7.2 hold for the all-pay and the
  first-price auction, for every member of the family.
* `claim_7_allPay_strict_example`: signals that are not independent, for which `β^AP` is an
  equilibrium of the all-pay auction, and its revenue is higher than that of the first-price
  auction.
* `claim_7_allPay_strict_printed_false`: with independent signals `M₂^I(x, x) = 0` and the two
  revenues are equal.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {c₀ c₁ c₂ : ℝ} (h : IsBilinear c₀ c₁ c₂)

omit h in
theorem bilinear_near {x : ℝ} (hx : 0 < x ∧ x < 1) :
    ∀ᶠ p : ℝ × ℝ in nhds (x, x), (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 := by
  have h1 : ∀ᶠ y : ℝ in nhds x, 0 < y ∧ y < 1 :=
    (lt_mem_nhds hx.1).and (gt_mem_nhds hx.2)
  exact h1.prod_nhds h1

theorem differentiable_bilinearMass :
    Differentiable ℝ fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 p.1 := by
  unfold bilinearMass; fun_prop

theorem differentiable_bilinearMass_one :
    Differentiable ℝ fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1 := by
  unfold bilinearMass; fun_prop

/-- `G(z | x)` is differentiable in `(z, x)`. -/
theorem bilinear_cdf_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => (bilinearModel h).highestCdf p.2 p.1) (x, x) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
      bilinearMass c₀ c₁ c₂ p.2 p.1 / bilinearMass c₀ c₁ c₂ p.2 1) (x, x) := by
    have hn : (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) ≠ 0 :=
      (h.mass_pos hx.1 hx.2.le one_pos le_rfl).ne'
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 p.1) (x, x) :=
      differentiable_bilinearMass _
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) :=
      differentiable_bilinearMass_one _
    simp only [div_eq_mul_inv]
    exact h2.mul (h3.fun_inv hn)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [bilinear_near hx] with p hp
  exact bilinear_highestCdf h hp.2.1 hp.2.2.le ⟨hp.1.1.le, hp.1.2.le⟩

theorem bilinear_density_continuousAt {x : ℝ} (hx : 0 < x ∧ x < 1) :
    ContinuousAt ((bilinearModel h).highestDensity x) x := by
  have h1 : ContinuousAt (fun s => (c₀ + c₁ * (x + s) + c₂ * (x * s)) /
      bilinearMass c₀ c₁ c₂ x 1) x := by fun_prop
  refine h1.congr ?_
  filter_upwards [lt_mem_nhds hx.1, gt_mem_nhds hx.2] with s h2 h3
  exact (bilinear_highestDensity h ⟨hx.1.le, hx.2.le⟩ ⟨h2.le, h3.le⟩).symm

/-- `β^I` is differentiable. -/
theorem bilinear_bid_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ ((bilinearModel h).firstPriceBid fun x _ => x) x := by
  obtain ⟨hR, hr⟩ := bilinear_regular h
  refine ((SymmetricModel.equation_6_6 (bilinear_value h) hR).2 ?_ continuousOn_id x
    ((bilinear_open h).2 hx)).differentiableAt
  refine ((continuousOn_bilinearRate h).mono fun y hy => ?_).congr fun y hy => ?_
  · obtain ⟨h1, h2⟩ := (bilinear_open h).1 hy
    exact ⟨h1, h2.le⟩
  · obtain ⟨h1, h2⟩ := (bilinear_open h).1 hy
    exact hr y h1 h2

theorem bilinear_cdf_pos {t z : ℝ} (ht : 0 < t ∧ t < 1) (hz : 0 < z ∧ z < 1) :
    0 < (bilinearModel h).highestCdf t z := by
  rw [bilinear_highestCdf h ht.1 ht.2.le ⟨hz.1.le, hz.2.le⟩]
  exact div_pos (h.mass_pos ht.1 ht.2.le hz.1 hz.2.le) (h.mass_pos ht.1 ht.2.le one_pos le_rfl)

/-- **The expected price `W^II(z, x)` of the second-price auction** in a bilinear example. -/
theorem bilinear_secondPrice_eq (i : Fin 2) {z x : ℝ} (hz : 0 < z ∧ z < 1) (hx : 0 < x ∧ x < 1) :
    winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i z x =
      ((c₀ + c₁ * x) * (z ^ 2 / 2) + (c₁ + c₂ * x) * (z ^ 3 / 3)) / bilinearMass c₀ c₁ c₂ x 1 /
        (bilinearModel h).highestCdf x z := by
  have ht := bilinear_types h hx.1 hx.2.le
  rw [winPrice_secondPrice (fun _ _ _ _ h => h) (fun s hs => ((bilinear_closed h).1 hs).1) i z ht]
  congr 1
  rw [setIntegral_congr_set (Iio_ae_eq_Iic'
    ((bilinearModel h).highestLaw_absolutelyContinuous x (measure_singleton z))),
    SymmetricModel.setIntegral_highestLaw ht measurableSet_Iic]
  have e1 : ∀ s, s * (bilinearModel h).highestDensity x s =
      s * bilinear c₀ c₁ c₂ (x, s) / bilinearMass c₀ c₁ c₂ x 1 := fun s => by
    rw [← integral_bilinear_total ⟨hx.1.le, hx.2.le⟩, mul_div_assoc]
    exact congrArg (s * ·) (pairModel_highestDensity h.pairData x s)
  simp only [e1]
  rw [integral_div, setIntegral_bilinear ⟨hx.1.le, hx.2.le⟩ ⟨hz.1.le, hz.2.le⟩]
  congr 1
  have hd : ∀ s ∈ Set.uIcc 0 z, HasDerivAt (fun z => (c₀ + c₁ * x) * (z ^ 2 / 2) +
      (c₁ + c₂ * x) * (z ^ 3 / 3)) (s * (c₀ + c₁ * (x + s) + c₂ * (x * s))) s :=
    fun s _ => by
      refine ((((hasDerivAt_pow 2 s).div_const 2).const_mul (c₀ + c₁ * x)).add
        (((hasDerivAt_pow 3 s).div_const 3).const_mul (c₁ + c₂ * x))).congr_deriv ?_
      norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem bilinear_secondPrice_nonneg (i : Fin 2) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    0 ≤ winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i x x := by
  have n0 := h.nonneg₀
  have n1 := h.nonneg₁
  have n2 := h.nonneg₂
  have hx0 := hx.1
  rw [bilinear_secondPrice_eq h i hx hx]
  exact div_nonneg (div_nonneg (by positivity) (h.mass_pos hx.1 hx.2.le one_pos le_rfl).le)
    (bilinear_cdf_pos h hx hx).le

/-- `W^II(z, x)` is differentiable in `(z, x)`. -/
theorem bilinear_secondPrice_differentiable (i : Fin 2) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => winPrice (bilinearModel h) (secondPrice _ 0)
      (fun x => x) i p.1 p.2) (x, x) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((c₀ + c₁ * p.2) * (p.1 ^ 2 / 2) +
      (c₁ + c₂ * p.2) * (p.1 ^ 3 / 3)) / bilinearMass c₀ c₁ c₂ p.2 1 /
        (bilinearModel h).highestCdf p.2 p.1) (x, x) := by
    have h0 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (c₀ + c₁ * p.2) * (p.1 ^ 2 / 2) +
        (c₁ + c₂ * p.2) * (p.1 ^ 3 / 3)) (x, x) := by fun_prop
    have hn : (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) ≠ 0 :=
      (h.mass_pos hx.1 hx.2.le one_pos le_rfl).ne'
    have hG : (fun p : ℝ × ℝ => (bilinearModel h).highestCdf p.2 p.1) (x, x) ≠ 0 :=
      (bilinear_cdf_pos h hx hx).ne'
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => bilinearMass c₀ c₁ c₂ p.2 1) (x, x) :=
      differentiable_bilinearMass_one _
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at h0
    exact (h0.mul (h3.fun_inv hn)).mul ((bilinear_cdf_differentiable h hx).fun_inv hG)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [bilinear_near hx] with p hp
  exact bilinear_secondPrice_eq h i hp.1 hp.2

/-- A function that is nondecreasing near `x` has a nonnegative derivative. -/
theorem deriv_nonneg_of_local_mono {g : ℝ → ℝ} {x a b : ℝ} (hx : x ∈ Set.Ioo a b)
    (hg : MonotoneOn g (Set.Ioo a b)) : 0 ≤ deriv g x := by
  rw [← derivWithin_of_isOpen isOpen_Ioo hx]
  exact hg.derivWithin_nonneg

/-- **The hypotheses of Proposition 7.1 hold for the second-price and the first-price auction** in
all bilinear examples, including signals that are not independent; the proposition gives
Proposition 6.5 again (Krishna, p. 107). -/
theorem proposition_7_1_example : (bilinearModel h).expRevenue (firstPrice _ 0)
      ((bilinearModel h).firstPriceBid fun x _ => x) ≤
        (bilinearModel h).expRevenue (secondPrice _ 0) (fun x => x) ∧
    ∀ i, ∀ x ∈ openSupport (bilinearModel h).ω,
      winPrice (bilinearModel h) (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x)
          i x x ≤ winPrice (bilinearModel h) (secondPrice _ 0) (fun x => x) i x x := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := secondPrice_isIncreasingEq hv hd
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have hv0 : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine proposition_7_1 hA hB (fun _ _ => rfl) (fun _ _ => rfl) hv hR.types hR.cdf_pos
    (fun x hx => bilinear_density_continuousAt h ((bilinear_open h).1 hx))
    (fun _ _ => continuousAt_const)
    (fun i x hx => bilinear_secondPrice_differentiable h i ((bilinear_open h).1 hx))
    (fun i x hx => ?_) (fun i x hx => ?_)
    (fun i => winPrice_tendsto_zero (fun _ _ => rfl) hA hv i hR.types hR.cdf_pos
      (fun x hx => ?_) hv0)
    (fun i => winPrice_tendsto_zero (fun _ _ => rfl) hB hv i hR.types hR.cdf_pos
      (fun x hx => ?_) hv0)
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        (bilinearModel h).firstPriceBid (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := (bilinearModel h).firstPriceBid fun x _ => x)
        (bilinear_bid_differentiable h hx') differentiableAt_fst
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact winPrice_firstPrice 0 _ i (bilinear_types h hp.2.1 hp.2.2.le)
      (bilinear_cdf_pos h hp.2 hp.1)
  · have hx' := (bilinear_open h).1 hx
    have e1 : (fun y => winPrice (bilinearModel h) (firstPrice _ 0)
        ((bilinearModel h).firstPriceBid fun x _ => x) i x y) =ᶠ[nhds x]
        fun _ => (bilinearModel h).firstPriceBid (fun x _ => x) x := by
      filter_upwards [lt_mem_nhds hx'.1, gt_mem_nhds hx'.2] with y h2 h3
      exact winPrice_firstPrice 0 _ i (bilinear_types h h2 h3.le)
        (bilinear_cdf_pos h ⟨h2, h3⟩ hx')
    rw [e1.deriv_eq, deriv_const]
    refine deriv_nonneg_of_local_mono (a := 0) (b := 1) hx' fun y hy y' hy' hyy => ?_
    exact secondPrice_linkage hv hd i (bilinear_types h hy.1 hy.2.le)
      (bilinear_types h hy'.1 hy'.2.le) hyy (hoc hx) (bilinear_cdf_pos h hy hx')
      (bilinear_cdf_pos h hy' hx')
  · exact bilinear_secondPrice_nonneg h i ((bilinear_open h).1 hx)
  · rw [winPrice_firstPrice 0 _ i (hR.types x hx) (hR.cdf_pos x hx)]
    exact (hP.2.1 x (hoc hx)).1

/-- `β^AP` is differentiable. -/
theorem bilinear_allPay_differentiable {x : ℝ} (hx : 0 < x ∧ x < 1) :
    DifferentiableAt ℝ (allPayBid (bilinearModel h) fun x _ => x) x := by
  set e : ℝ → ℝ := fun y => y * ((c₀ + c₁ * (y + y) + c₂ * (y * y)) /
    bilinearMass c₀ c₁ c₂ y 1) with he
  have hec : ContinuousOn e (Set.Ioo 0 1) := by
    refine continuousOn_id.mul (ContinuousOn.div (by fun_prop) (by unfold bilinearMass; fun_prop)
      fun y hy => (h.mass_pos hy.1 hy.2.le one_pos le_rfl).ne')
  have hee : ∀ y ∈ Set.Ioo (0 : ℝ) 1, y * (bilinearModel h).highestDensity y y = e y :=
    fun y hy => by
      rw [bilinear_highestDensity h ⟨hy.1.le, hy.2.le⟩ ⟨hy.1.le, hy.2.le⟩]
  have hi := integrableOn_allPay (bilinear_value h) (bilinear_allPayRegular h)
    ((bilinear_closed h).2 ⟨hx.1.le, hx.2.le⟩)
  have hii : IntervalIntegrable (fun y => y * (bilinearModel h).highestDensity y y) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2 hi
  have hc : ContinuousAt (fun y => y * (bilinearModel h).highestDensity y y) x := by
    refine (hec.continuousAt (Ioo_mem_nhds hx.1 hx.2)).congr ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hee y hy).symm
  have hsm : StronglyMeasurableAtFilter (fun y => y * (bilinearModel h).highestDensity y y)
      (nhds x) := (measurable_id.mul (measurable_density_diag _)).stronglyMeasurable
        |>.stronglyMeasurableAtFilter
  have h1 := intervalIntegral.integral_hasDerivAt_right hii hsm hc
  refine h1.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx.1] with y hy
  rw [allPayBid, intervalIntegral.integral_of_le hy.le]

theorem allPay_example_tendsto : Tendsto (allPayBid (bilinearModel h) fun x _ => x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨h0, -, -, hc⟩ := allPayBid_properties (bilinear_value h) (bilinear_allPayRegular h)
    (bilinear_value_strict h)
  have h1 := hc 1 ((bilinear_closed h).2 ⟨zero_le_one, le_rfl⟩) 0 ⟨le_rfl, zero_le_one⟩
  rw [ContinuousWithinAt, h0] at h1
  refine h1.mono_left ?_
  rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one' ℝ)]
  exact nhdsWithin_mono _ Set.Ioc_subset_Icc_self

theorem firstPrice_example_tendsto (i : Fin 2) : Tendsto (fun x => mimicPay (bilinearModel h)
    (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x) i x x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hB := firstPrice_isIncreasingEq hv hR (bilinear_value_strict h)
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x ∧ x < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using hx
  refine squeeze_zero' (g := fun x : ℝ => x) ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  all_goals
    filter_upwards [hev] with x hx
    have hxt := bilinear_types h hx.1 hx.2.le
    have hxc := (bilinearModel h).types_subset hxt
    have hb := hP.2.1 x hxc
    rw [mimicPay_firstPrice hB i hxt hxc]
  · exact mul_nonneg (SymmetricModel.highestCdf_nonneg _ _) hb.1
  · have := (bilinearModel h).isProbabilityMeasure_highestLaw hxt
    exact (mul_le_of_le_one_left hb.1 measureReal_le_one).trans hb.2

/-- **The hypotheses of Proposition 7.2 hold for the all-pay and the first-price auction** in all
bilinear examples (Krishna, pp. 110-111). -/
theorem proposition_7_2_example : (bilinearModel h).expRevenue (firstPrice _ 0)
      ((bilinearModel h).firstPriceBid fun x _ => x) ≤
        (bilinearModel h).expRevenue (allPay _) (allPayBid (bilinearModel h) fun x _ => x) ∧
    ∀ i, ∀ x ∈ openSupport (bilinearModel h).ω,
      mimicPay (bilinearModel h) (firstPrice _ 0) ((bilinearModel h).firstPriceBid fun x _ => x)
          i x x ≤
        mimicPay (bilinearModel h) (allPay _) (allPayBid (bilinearModel h) fun x _ => x) i x x := by
  have hR := (bilinear_regular h).1
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := (claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd).2
  have hAP := allPayBid_properties hv (bilinear_allPayRegular h) hd
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  refine proposition_7_2 hA hB hv hR.types
    (fun x hx => continuousAt_const.mul
      (bilinear_density_continuousAt h ((bilinear_open h).1 hx)))
    (fun i x hx => ?_) (fun i x hx => ?_) (fun i x hx => ?_) (fun i => ?_)
    (fun i => firstPrice_example_tendsto h i)
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        allPayBid (bilinearModel h) (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := allPayBid (bilinearModel h) fun x _ => x)
        (bilinear_allPay_differentiable h hx') differentiableAt_fst
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact mimicPay_allPay i (hAP.2.2.1 _ (hoc ((bilinear_open h).2 hp.1)))
  · have hx' := (bilinear_open h).1 hx
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ =>
        (bilinearModel h).firstPriceBid (fun x _ => x) p.1) (x, x) :=
      DifferentiableAt.comp (x, x) (g := (bilinearModel h).firstPriceBid fun x _ => x)
        (bilinear_bid_differentiable h hx') differentiableAt_fst
    refine ((bilinear_cdf_differentiable h hx').mul h1).congr_of_eventuallyEq ?_
    filter_upwards [bilinear_near hx'] with p hp
    exact mimicPay_firstPrice hB i (bilinear_types h hp.2.1 hp.2.2.le)
      (hoc ((bilinear_open h).2 hp.1))
  · have e1 : (fun y => mimicPay (bilinearModel h) (allPay _)
        (allPayBid (bilinearModel h) fun x _ => x) i x y) =
        fun _ => allPayBid (bilinearModel h) (fun x _ => x) x :=
      funext fun y => mimicPay_allPay i (hAP.2.2.1 _ (hoc hx))
    rw [e1, deriv_const]
    exact (claim_7_payment_linkage_firstPrice hB i hR.types).2 x hx
  · refine (allPay_example_tendsto h).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (mimicPay_allPay i (hAP.2.2.1 _ (hoc ((bilinear_open h).2 hx)))).symm

/-! ### The strict ranking of the all-pay and the first-price auction -/

/-- The density `(1 + x + y + 4 x y) / 3`. The signals are independent and have the density
`1 - s + 2 s x` given a third variable `S = s`, which is uniform on `[0, 1]`. -/
theorem isBilinear_mixed : IsBilinear (1 / 3) (1 / 3) (4 / 3) := by constructor <;> norm_num

/-- The uniform density: independent signals. -/
theorem isBilinear_uniform : IsBilinear 1 0 0 := by constructor <;> norm_num

/-- **Signals that are not independent with an equilibrium of the all-pay auction** (Krishna,
p. 111). For the density `(1 + x + y + 4 x y) / 3` the function `v(·, y) g(y | ·)` is nondecreasing,
`β^AP` is an equilibrium, `G(z | ·)` is decreasing, and the expected revenue of the all-pay auction
is higher than that of the first-price auction. -/
theorem claim_7_allPay_strict_example :
    (bilinearModel isBilinear_mixed).IsSymmetricEq (allPay _)
      (allPayBid (bilinearModel isBilinear_mixed) fun x _ => x) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, StrictAntiOn
      (fun x => (bilinearModel isBilinear_mixed).highestCdf x z) (Set.Ioo 0 1)) ∧
    (bilinearModel isBilinear_mixed).expRevenue (firstPrice _ 0)
        ((bilinearModel isBilinear_mixed).firstPriceBid fun x _ => x) <
      (bilinearModel isBilinear_mixed).expRevenue (allPay _)
        (allPayBid (bilinearModel isBilinear_mixed) fun x _ => x) := by
  set h := isBilinear_mixed
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  obtain ⟨h1, h2⟩ := claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd
  have hG : ∀ z ∈ Set.Ioo (0 : ℝ) 1, StrictAntiOn
      (fun x => (bilinearModel h).highestCdf x z) (Set.Ioo 0 1) := by
    intro z hz x hx y hy hxy
    change (bilinearModel h).highestCdf y z < (bilinearModel h).highestCdf x z
    rw [bilinear_highestCdf h hx.1 hx.2.le ⟨hz.1.le, hz.2.le⟩,
      bilinear_highestCdf h hy.1 hy.2.le ⟨hz.1.le, hz.2.le⟩,
      div_lt_div_iff₀ (h.mass_pos hy.1 hy.2.le one_pos le_rfl)
        (h.mass_pos hx.1 hx.2.le one_pos le_rfl)]
    unfold bilinearMass
    nlinarith [mul_pos (mul_pos hz.1 (sub_pos.2 hz.2)) (sub_pos.2 hxy)]
  refine ⟨h1, hG, claim_7_allPay_firstPrice_strict h2 hv (bilinear_regular h).1 hd
    fun x hx y hy => ?_⟩
  obtain ⟨hx0, hx1⟩ := (bilinear_open h).1 hx
  exact hG x ⟨hx0, hx1⟩ ⟨hy.1, hy.2.trans hx1⟩ ⟨hx0, hx1⟩ hy.2

/-- **The strict inequalities `M₂^AP(x, x) > M₂^I(x, x)` and "the expected revenue of an all-pay
auction is greater" are false for independent signals** (Krishna, p. 111, printed for affiliated
signals, which include independent ones). For two bidders with independent uniform signals and
private values the hypotheses hold, `M₂^I(x, x) = M₂^AP(x, x) = 0`, and the revenues are equal. The
weak inequalities are `claim_7_payment_linkage_firstPrice` and `claim_7_allPay_firstPrice`; the
strict one holds if `G(x | ·)` is decreasing (`claim_7_allPay_firstPrice_strict`). -/
theorem claim_7_allPay_strict_printed_false :
    AllPayRegular (bilinearModel isBilinear_uniform) (fun x _ => x) ∧
    IsIncreasingEq (bilinearModel isBilinear_uniform) (allPay _)
      (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) ∧
    IsIncreasingEq (bilinearModel isBilinear_uniform) (firstPrice _ 0)
      ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) ∧
    (∀ i, ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun y => mimicPay (bilinearModel isBilinear_uniform)
      (firstPrice _ 0) ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) i x y) x =
        0 ∧ deriv (fun y => mimicPay (bilinearModel isBilinear_uniform) (allPay _)
          (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) i x y) x = 0) ∧
    (bilinearModel isBilinear_uniform).expRevenue (firstPrice _ 0)
        ((bilinearModel isBilinear_uniform).firstPriceBid fun x _ => x) =
      (bilinearModel isBilinear_uniform).expRevenue (allPay _)
        (allPayBid (bilinearModel isBilinear_uniform) fun x _ => x) := by
  set h := isBilinear_uniform
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hR := (bilinear_regular h).1
  have hA := (claim_7_allPay_equilibrium hv (bilinear_allPayRegular h) hd).2
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have hf : ∀ x, (bilinearModel h).f x =
      ∏ i, (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x i) := fun x => by
    change bilinear 1 0 0 (x 0, x 1) = _
    rw [Fin.prod_univ_two]
    by_cases h0 : x 0 ∈ Set.Icc (0 : ℝ) 1
    · by_cases h1 : x 1 ∈ Set.Icc (0 : ℝ) 1
      · rw [bilinear_of_mem h0 h1, Set.indicator_of_mem h0, Set.indicator_of_mem h1]; ring
      · rw [bilinear_of_notMem (Or.inr h1), Set.indicator_of_notMem h1, mul_zero]
    · rw [bilinear_of_notMem (Or.inl h0), Set.indicator_of_notMem h0, zero_mul]
  refine ⟨bilinear_allPayRegular h, hA, hB, fun i x hx => ?_, ?_⟩
  · have key : ∀ (A : Format (Fin 2)) (β : ℝ → ℝ),
        deriv (fun y => mimicPay (bilinearModel h) A β i x y) x = 0 := fun A β => by
      have e : (fun y => mimicPay (bilinearModel h) A β i x y) =ᶠ[nhds x]
          fun _ => mimicPay (bilinearModel h) A β i x x := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact mimicPay_independent hf A β i x (bilinear_types h hy.1 hy.2.le)
          (bilinear_types h hx.1 hx.2.le)
      rw [e.deriv_eq, deriv_const]
    exact ⟨key _ _, key _ _⟩
  · refine (claim_7_revenue_equivalence hf hB hA hv hR.types
      (fun i => firstPrice_example_tendsto h i) fun i => ?_).1
    refine (allPay_example_tendsto h).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact (mimicPay_allPay i (hA.sold _ (hoc ((bilinear_open h).2 hx)))).symm

end Krishna.LinkagePrinciple

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An example with public information

Two bidders. The public signal `S` is uniform on `[0, 1]`, and given `S = s` the signals `X₁`, `X₂`
are independent with the density `1 - s + 2 s x` on `[0, 1]`. The value of a bidder with signal `x`
whose rival has the signal `y` is `x + α (y + s)` with `α ≥ 0`. Not conditional on `S` the signals
have the density `(1 + x + y + 4 x y) / 3` and are not independent.

* `publicExample α`: the model of §7.2 of Krishna, *Auction Theory*.
* `claim_7_public_example`: it satisfies all hypotheses of the results on public information, for
  the first-price, second-price and English auctions.
* `claim_7_publicPrice_printed_false`: for `α = 0` the expression `E[β̂^I(S, z) | X₁ = x]` printed
  for `Ŵ^I(z, x)` on p. 109 is larger than the expected price conditional on winning.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The density `1 - s + 2 s x` on `[0, 1]` of a signal given `S = s`, for `s` in `[0, 1]`. -/
noncomputable def stateKernel (p : ℝ × ℝ) : ℝ :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ × ℝ)).indicator (fun p => 1 - p.1 + 2 * p.1 * p.2) p

theorem stateKernel_of_mem {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stateKernel (s, x) = 1 - s + 2 * s * x :=
  Set.indicator_of_mem (s := Set.Icc 0 1 ×ˢ Set.Icc 0 1) ⟨hs, hx⟩ _

theorem stateKernel_of_notMem {s x : ℝ} (h : s ∉ Set.Icc (0 : ℝ) 1 ∨ x ∉ Set.Icc (0 : ℝ) 1) :
    stateKernel (s, x) = 0 :=
  Set.indicator_of_notMem (fun h' => h.elim (fun h => h h'.1) fun h => h h'.2) _

theorem measurable_stateKernel : Measurable stateKernel :=
  Measurable.indicator (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)

theorem stateKernel_bounds (p : ℝ × ℝ) : 0 ≤ stateKernel p ∧ stateKernel p ≤ 2 := by
  obtain ⟨s, x⟩ := p
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [stateKernel_of_mem hs hx]
      constructor
      · nlinarith [mul_nonneg hs.1 hx.1, hs.2]
      · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hx.2), hs.2]
    · rw [stateKernel_of_notMem (Or.inr hx)]; norm_num
  · rw [stateKernel_of_notMem (Or.inl hs)]; norm_num

/-- The public signal and a signal are affiliated. -/
theorem affiliated_stateKernel : Affiliated stateKernel := by
  refine AffiliatedOn.indicator (fun p hp q hq => ?_) (isSublattice_prod_set
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩) fun p hp => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total a a' with h1 | h1 <;> rcases le_total b b' with h2 | h2
    · simp only [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]
      linarith
    · simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]
      linarith
  · have h1 := (stateKernel_bounds p).1
    rwa [stateKernel, Set.indicator_of_mem hp] at h1

/-- The joint density of the public signal and the two signals. -/
noncomputable def stateSignals (s : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  stateKernel (s, x 0) * stateKernel (s, x 1)

theorem measurable_stateSignals :
    Measurable fun p : ℝ × (Fin 2 → ℝ) => stateSignals p.1 p.2 :=
  (measurable_stateKernel.comp (measurable_fst.prodMk
    ((measurable_pi_apply 0).comp measurable_snd))).mul (measurable_stateKernel.comp
      (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))

theorem stateSignals_nonneg (s : ℝ) (x : Fin 2 → ℝ) : 0 ≤ stateSignals s x :=
  mul_nonneg (stateKernel_bounds _).1 (stateKernel_bounds _).1

theorem stateSignals_le (s : ℝ) (x : Fin 2 → ℝ) : stateSignals s x ≤ 4 := by
  have h1 := stateKernel_bounds (s, x 0)
  have h2 := stateKernel_bounds (s, x 1)
  unfold stateSignals
  nlinarith

/-- Given `S = s` the density of the signals is a bilinear density. -/
theorem isBilinear_state {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsBilinear ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) where
  nonneg₀ := sq_nonneg _
  nonneg₁ := mul_nonneg (mul_nonneg zero_le_two hs.1) (sub_nonneg.2 hs.2)
  nonneg₂ := by positivity
  det := by apply le_of_eq; ring
  total := by ring

theorem stateSignals_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    stateSignals s x = bilinear ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (x 0, x 1) := by
  unfold stateSignals
  by_cases h0 : x 0 ∈ Set.Icc (0 : ℝ) 1
  · by_cases h1 : x 1 ∈ Set.Icc (0 : ℝ) 1
    · rw [stateKernel_of_mem hs h0, stateKernel_of_mem hs h1, bilinear_of_mem h0 h1]; ring
    · rw [stateKernel_of_notMem (Or.inr h1), bilinear_of_notMem (Or.inr h1), mul_zero]
  · rw [stateKernel_of_notMem (Or.inr h0), bilinear_of_notMem (Or.inl h0), zero_mul]

theorem stateSignals_off {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    stateSignals s x = 0 := by
  unfold stateSignals; rw [stateKernel_of_notMem (Or.inl hs), zero_mul]

theorem stateSignals_zero {s : ℝ} {x : Fin 2 → ℝ}
    (h : ¬ (s ∈ closedSupport 1 ∧ x ∈ cube 2 1)) : stateSignals s x = 0 := by
  have e : ∀ y : ℝ, y ∈ closedSupport 1 ↔ y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    have := closedSupport_coe (1 : ℝ)
    rw [EReal.coe_one] at this
    rw [this]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have h1 : ¬ (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) := fun h2 =>
      h ⟨(e s).2 hs, mem_cube.2 fun i => (e _).2 (by fin_cases i <;> [exact h2.1; exact h2.2])⟩
    rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
  · exact stateSignals_off hs x

theorem integral_stateSignals {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (stateSignals s) ∧ ∫ x, stateSignals s x = 1 := by
  have h1 : ∫ x, stateSignals s x = 1 := by
    simp only [stateSignals_eq hs]; exact (bilinearModel (isBilinear_state hs)).f_one
  exact ⟨not_imp_comm.1 integral_undef (by rw [h1]; exact one_ne_zero), h1⟩

/-- The marginal density of the signals is `(1 + x + y + 4 x y) / 3`. -/
theorem integral_state (x : Fin 2 → ℝ) : (Integrable fun s => stateSignals s x) ∧
    ∫ s, stateSignals s x = bilinear (1 / 3) (1 / 3) (4 / 3) (x 0, x 1) := by
  have hm : Measurable fun s => stateSignals s x :=
    measurable_stateSignals.comp measurable_prodMk_right
  have hi : Integrable fun s => stateSignals s x := by
    have h1 : IntegrableOn (fun s => stateSignals s x) (Set.Icc 0 1) :=
      Integrable.of_bound hm.aestronglyMeasurable 4 (.of_forall fun s => by
        rw [Real.norm_of_nonneg (stateSignals_nonneg _ _)]; exact stateSignals_le _ _)
    refine ((integrable_indicator_iff measurableSet_Icc).2 h1).congr (.of_forall fun s => ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact Set.indicator_of_mem hs _
    · exact (Set.indicator_of_notMem hs _).trans (stateSignals_off hs x).symm
  refine ⟨hi, ?_⟩
  by_cases hx : x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  swap
  · have h1 : ∀ s, stateSignals s x = 0 := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
      · exact stateSignals_off hs x
    simp only [h1, integral_zero]
    rw [bilinear_of_notMem (by tauto)]
  rw [bilinear_of_mem hx.1 hx.2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (0 : ℝ) 1) fun s hs => stateSignals_off hs x, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∫ s in (0 : ℝ)..1, stateSignals s x =
      ∫ s in (0 : ℝ)..1, (1 - s + 2 * s * x 0) * (1 - s + 2 * s * x 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [stateSignals, stateKernel_of_mem hs hx.1, stateKernel_of_mem hs hx.2]
  rw [h1]
  set a := 2 * x 0 - 1 with ha
  set b := 2 * x 1 - 1 with hb
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => s + (a + b) * (s ^ 2 / 2) + a * b * (s ^ 3 / 3))
      ((1 - s + 2 * s * x 0) * (1 - s + 2 * s * x 1)) s := fun s _ => by
    refine (((hasDerivAt_id' s).add (((hasDerivAt_pow 2 s).div_const 2).const_mul (a + b))).add
      (((hasDerivAt_pow 3 s).div_const 3).const_mul (a * b))).congr_deriv ?_
    rw [ha, hb]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), ha, hb]
  norm_num
  ring

/-- The value `x + α (y + s)`. -/
def stateValue (α s : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 + α * (x 1 + s)

theorem stateValue_bound {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (x : Fin 2 → ℝ) :
    ‖stateValue α s x * stateSignals s x‖ ≤ (1 + 2 * α) * stateSignals s x := by
  by_cases h : s ∈ Set.Icc (0 : ℝ) 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  · obtain ⟨hs, h0, h1⟩ := h
    have h2 : 0 ≤ stateValue α s x :=
      add_nonneg h0.1 (mul_nonneg hα (add_nonneg h1.1 hs.1))
    rw [Real.norm_of_nonneg (mul_nonneg h2 (stateSignals_nonneg _ _))]
    refine mul_le_mul_of_nonneg_right ?_ (stateSignals_nonneg _ _)
    unfold stateValue
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1.2 hs.2) hα, h0.2]
  · have h3 : stateSignals s x = 0 := by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [stateSignals_eq hs, bilinear_of_notMem (by tauto)]
      · exact stateSignals_off hs x
    rw [h3, mul_zero, mul_zero, norm_zero]

theorem measurable_stateValue (α : ℝ) :
    Measurable fun p : ℝ × (Fin 2 → ℝ) => stateValue α p.1 p.2 := by
  unfold stateValue; fun_prop

theorem integrable_stateSignals :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => stateSignals p.1 p.2) (volume.prod volume) := by
  refine (integrable_prod_iff measurable_stateSignals.aestronglyMeasurable).2
    ⟨.of_forall fun s => ?_, ?_⟩
  · by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact (integral_stateSignals hs).1
    · simp only [stateSignals_off hs]; exact integrable_zero _ _ _
  · have h1 : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    refine h1.congr (.of_forall fun s => ?_)
    simp only [Real.norm_of_nonneg (stateSignals_nonneg _ _)]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs, (integral_stateSignals hs).2]
    · simp only [Set.indicator_of_notMem hs, stateSignals_off hs, integral_zero]

/-- **An example of the model with a public signal**: `S` is uniform on `[0, 1]`, the signals are
independent given `S = s` with the density `1 - s + 2 s x`, and the values are `x + α (y + s)`. -/
noncomputable def publicExample (α : ℝ) (hα : 0 ≤ α) : PublicModel 0 where
  ωS := 1
  ω := 1
  f := stateSignals
  u := stateValue α
  ω_pos := zero_lt_one
  f_meas := measurable_stateSignals
  f_nonneg := stateSignals_nonneg
  f_one := by
    rw [Measure.volume_eq_prod, integral_prod _ integrable_stateSignals]
    have h1 : ∀ s, ∫ x, stateSignals s x = (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s :=
      fun s => by
        by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs, (integral_stateSignals hs).2]
        · simp only [Set.indicator_of_notMem hs, stateSignals_off hs, integral_zero]
    simp only [h1]
    rw [integral_indicator measurableSet_Icc]
    simp
  f_symm s := symmetricDensity_pair (φ := fun p => stateKernel (s, p.1) * stateKernel (s, p.2))
    fun _ _ => mul_comm _ _
  f_aff := (affiliated_stateKernel.comp (φ := fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 0))
    (fun _ _ => rfl) fun _ _ => rfl).mul (affiliated_stateKernel.comp
      (φ := fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 1)) (fun _ _ => rfl) fun _ _ => rfl)
      (fun _ => (stateKernel_bounds _).1) fun _ => (stateKernel_bounds _).1
  f_zero _ _ h := stateSignals_zero h
  u_meas := measurable_stateValue α
  u_symm s σ x y := by
    have h1 : y ∘ σ = y := funext fun j => congrArg y (Subsingleton.elim (α := Fin 1) _ _)
    rw [h1]
  u_mono s _ s' _ x _ x' _ hs hx :=
    add_le_add (hx 0) (mul_le_mul_of_nonneg_left (add_le_add (hx 1) hs) hα)
  u_zero := by simp [stateValue]
  u_int := by
    rw [Measure.volume_eq_prod]
    exact (integrable_stateSignals.const_mul (1 + 2 * α)).mono'
      ((measurable_stateValue α).mul measurable_stateSignals).aestronglyMeasurable
      (.of_forall fun p => stateValue_bound hα _ _)
  u_int_slice s t ht := by
    have h1 : Integrable fun w : Fin 1 → ℝ => stateSignals s (Fin.cons t w) :=
      not_imp_comm.1 integral_undef ht.ne'
    have hm : Measurable fun w : Fin 1 → ℝ => (s, (Fin.cons t w : Fin 2 → ℝ)) :=
      measurable_const.prodMk ((measurable_fin_cons 1).comp measurable_prodMk_left)
    exact (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul measurable_stateSignals).comp hm).aestronglyMeasurable
      (.of_forall fun w => stateValue_bound hα _ _)

/-! ### The hypotheses of the results on public information -/

/-- Regularity depends only on the density and the interval of the signals. -/
theorem firstPriceRegular_congr {k : ℕ} {M M' : SymmetricModel k} (hω : M.ω = M'.ω)
    (hf : M.f = M'.f) (h : M'.FirstPriceRegular) : M.FirstPriceRegular := by
  cases M; cases M'
  simp only at hω hf
  subst hω; subst hf
  exact ⟨h.types, h.cdf_pos, h.finite, h.hazard_int⟩

/-- The first-price bids depend only on the density, the interval of the signals and `v`. -/
theorem firstPriceBid_congr {k : ℕ} {M M' : SymmetricModel k} (hω : M.ω = M'.ω)
    (hf : M.f = M'.f) (v : ℝ → ℝ → ℝ) : M.firstPriceBid v = M'.firstPriceBid v := by
  cases M; cases M'
  simp only at hω hf
  subst hω; subst hf
  rfl

variable {α : ℝ} (hα : 0 ≤ α)

theorem closedSupport_one {y : ℝ} : y ∈ closedSupport 1 ↔ y ∈ Set.Icc (0 : ℝ) 1 := by
  have := closedSupport_coe (1 : ℝ)
  rw [EReal.coe_one] at this
  rw [this]

/-- All public signals in `[0, 1]` are possible. -/
theorem publicExample_states {s : ℝ} :
    s ∈ (publicExample α hα).states ↔ s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h => closedSupport_one.1 ((publicExample α hα).states_subset h), fun h => ?_⟩
  obtain ⟨h1, h2⟩ := integral_stateSignals h
  refine ⟨?_, ?_⟩
  · change 0 < ∫ x, stateSignals s x
    rw [h2]; exact one_pos
  · have hm : Measurable fun x : Fin 2 → ℝ => (s, x) := measurable_prodMk_left
    exact (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul measurable_stateSignals).comp hm).aestronglyMeasurable
      (.of_forall fun w => stateValue_bound hα _ _)

theorem publicExample_given_f {s : ℝ} (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).f =
      (bilinearModel (isBilinear_state ((publicExample_states hα).1 hs))).f := by
  have hs' := (publicExample_states hα).1 hs
  funext x
  change stateSignals s x / (∫ x, stateSignals s x) = bilinear _ _ _ (x 0, x 1)
  rw [(integral_stateSignals hs').2, div_one, stateSignals_eq hs']

theorem publicExample_given_ω {s : ℝ} (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).ω =
      (bilinearModel (isBilinear_state ((publicExample_states hα).1 hs))).ω := EReal.coe_one.symm

theorem cons_ne_zero_of_pos {θ : ℝ} (h : 0 < θ) (w : Fin 1 → ℝ) :
    (Fin.cons θ w : Fin 2 → ℝ) ≠ fun _ => 0 := fun h' => h.ne' (by simpa using congrFun h' 0)

theorem publicExample_hasHidden : (publicExample α hα).HasHidden where
  int x := (integral_state x).1
  int_u x _ := ((integral_state x).1.const_mul (1 + 2 * α)).mono'
    (((measurable_stateValue α).mul measurable_stateSignals).comp
      measurable_prodMk_right).aestronglyMeasurable (.of_forall fun s => stateValue_bound hα _ _)
  off := .of_forall fun s hs x => stateSignals_off (fun h => hs ((publicExample_states hα).2 h)) x
  pos x hx _ := by
    change 0 < ∫ s, stateSignals s x
    have h0 := closedSupport_one.1 (mem_cube.1 hx 0)
    have h1 := closedSupport_one.1 (mem_cube.1 hx 1)
    rw [(integral_state x).2, bilinear_of_mem h0 h1]
    have := h0.1
    have := h1.1
    positivity
  int_slice t _ := by
    have h1 : Integrable fun w : Fin 1 → ℝ => ∫ s, stateSignals s (Fin.cons t w) := by
      simp only [(integral_state _).2]
      have h2 := isBilinear_mixed.integrable_slice t
      exact (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable h2
    have hm : Measurable fun p : (Fin 1 → ℝ) × ℝ => (p.2, (Fin.cons t p.1 : Fin 2 → ℝ)) :=
      measurable_snd.prodMk ((measurable_fin_cons 1).comp (measurable_const.prodMk measurable_fst))
    refine (h1.const_mul (1 + 2 * α)).mono'
      (((measurable_stateValue α).mul
        measurable_stateSignals).comp
          hm).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun w => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((integral_state _).1.const_mul _) (.of_forall fun s => stateValue_bound hα _ _)

/-- The model without public information in the example. -/
noncomputable def hiddenExample : SymmetricModel 0 :=
  (publicExample α hα).hidden (publicExample_hasHidden hα)

theorem hiddenExample_f : (hiddenExample hα).f = (bilinearModel isBilinear_mixed).f :=
  funext fun x => (integral_state x).2

theorem hiddenExample_ω : (hiddenExample hα).ω = (bilinearModel isBilinear_mixed).ω :=
  EReal.coe_one.symm

theorem hiddenExample_regular : (hiddenExample hα).FirstPriceRegular :=
  firstPriceRegular_congr (hiddenExample_ω hα) (hiddenExample_f hα)
    (bilinear_regular isBilinear_mixed).1

theorem publicExample_regular (s : ℝ) (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).FirstPriceRegular :=
  firstPriceRegular_congr (publicExample_given_ω hα hs) (publicExample_given_f hα hs)
    (bilinear_regular _).1

theorem publicExample_strict (s : ℝ) (hs : s ∈ (publicExample α hα).states) :
    ((publicExample α hα).given s hs).StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have h0 := (closedSupport_one.1 hθ).1
  have hs0 := ((publicExample_states hα).1 hs).1
  have hw0 := (closedSupport_one.1 (mem_cube.1 hw 0)).1
  have hθ0 := h0.trans_lt h
  change (publicExample α hα).givenValue s _ < (publicExample α hα).givenValue s _
  rw [PublicModel.givenValue_of_ne (cons_ne_zero_of_pos hθ0 _)]
  rcases h0.eq_or_lt with h1 | h1
  · have h2 : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) = fun _ => 0 := by
      funext j
      refine Fin.cases h1.symm (fun l => ?_) j
      simp only [Fin.cons_succ, ← h1]
      exact min_eq_right (closedSupport_one.1 (mem_cube.1 hw l)).1
    rw [h2, PublicModel.givenValue_zero]
    exact add_pos_of_pos_of_nonneg hθ0
      (mul_nonneg hα (add_nonneg (le_min hw0 hθ0.le) hs0))
  · rw [PublicModel.givenValue_of_ne (cons_ne_zero_of_pos h1 _)]
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
      (add_le_add (min_le_min_left _ h.le) le_rfl) hα)

theorem hiddenExample_strict : (hiddenExample hα).StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have hH := publicExample_hasHidden hα
  have h0 := (closedSupport_one.1 hθ).1
  have hθ0 := h0.trans_lt h
  have hcube : ∀ y ∈ closedSupport (hiddenExample hα).ω,
      (Fin.cons y fun l => min (w l) y : Fin 2 → ℝ) ∈ cube 2 (publicExample α hα).ω :=
    fun y hy => cons_mem_cube.2 ⟨hy, mem_cube.2 fun l =>
      SymmetricModel.min_mem_closedSupport (M := hiddenExample hα) (mem_cube.1 hw l) hy⟩
  -- the value is the own signal plus a mean that is nondecreasing in the profile
  have hsplit : ∀ y, 0 < y → y ∈ closedSupport (hiddenExample hα).ω →
      0 < (∫ s, stateSignals s (Fin.cons y fun l => min (w l) y)) ∧
      Integrable (fun s => α * (min (w 0) y + s) *
        stateSignals s (Fin.cons y fun l => min (w l) y)) ∧
      (hiddenExample hα).u (Fin.cons y fun l => min (w l) y) =
        y + (∫ s, α * (min (w 0) y + s) * stateSignals s (Fin.cons y fun l => min (w l) y)) /
          ∫ s, stateSignals s (Fin.cons y fun l => min (w l) y) := by
    intro y hy hyc
    set x : Fin 2 → ℝ := Fin.cons y fun l => min (w l) y
    have hx := cons_ne_zero_of_pos hy fun l => min (w l) y
    have hp : 0 < ∫ s, stateSignals s x := hH.pos x (hcube y hyc) hx
    have hi := (integral_state x).1
    have hi2 : Integrable fun s => stateValue α s x * stateSignals s x := hH.int_u x hx
    have e : ∀ s, α * (min (w 0) y + s) * stateSignals s x =
        stateValue α s x * stateSignals s x - y * stateSignals s x := fun s => by
      simp only [stateValue, x, Fin.cons_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
        Fin.cons_succ]
      ring
    have hi3 : Integrable fun s => α * (min (w 0) y + s) * stateSignals s x := by
      simp only [e]; exact hi2.sub (hi.const_mul y)
    refine ⟨hp, hi3, (PublicModel.hiddenValue_of_ne hx).trans ?_⟩
    simp only [e]
    rw [integral_sub hi2 (hi.const_mul y), integral_const_mul, sub_div,
      mul_div_cancel_right₀ _ hp.ne', add_sub_cancel]
    rfl
  have hnn : ∀ y, 0 ≤ y → 0 ≤ ∫ s, α * (min (w 0) y + s) *
      stateSignals s (Fin.cons y fun l => min (w l) y) := fun y hy => integral_nonneg fun s => by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact mul_nonneg (mul_nonneg hα (add_nonneg (le_min
        (closedSupport_one.1 (mem_cube.1 hw 0)).1 hy) hs.1)) (stateSignals_nonneg _ _)
    · rw [stateSignals_off hs, mul_zero]; exact le_rfl
  obtain ⟨p1, i1, e1⟩ := hsplit θ' hθ0 hθ'
  change (hiddenExample hα).u _ < (hiddenExample hα).u _
  rw [e1]
  rcases h0.eq_or_lt with h1 | h1
  · have h2 : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) = fun _ => 0 := by
      funext j
      refine Fin.cases h1.symm (fun l => ?_) j
      simp only [Fin.cons_succ, ← h1]
      exact min_eq_right (closedSupport_one.1 (mem_cube.1 hw l)).1
    have h3 : (hiddenExample hα).u (fun _ => 0) = 0 := (hiddenExample hα).u_zero
    rw [h2, h3]
    exact add_pos_of_pos_of_nonneg hθ0 (div_nonneg (hnn _ hθ0.le) p1.le)
  · obtain ⟨p2, i2, e2⟩ := hsplit θ h1 hθ
    rw [e2]
    refine add_lt_add_of_lt_of_le h ?_
    have hle : (Fin.cons θ fun l => min (w l) θ : Fin 2 → ℝ) ≤ Fin.cons θ' fun l => min (w l) θ' :=
      Fin.cons_le_cons.2 ⟨h.le, fun l => min_le_min_left _ h.le⟩
    exact PublicModel.mean_mono_profile (P := publicExample α hα)
      (γ := fun s x => α * (x 1 + s))
      (fun s _ s' _ x _ x' _ h1 h2 => mul_le_mul_of_nonneg_left (add_le_add (h2 1) h1) hα)
      (by fun_prop) hle i2 i1 p2 p1

/-- **The results on public information apply to the example** (Krishna, §7.2), for every `α ≥ 0`:
revealing `S` raises the expected revenue of the first-price, second-price and English auctions.
Here `v` and `v̂(s, ·, ·)` are the value functions `reducedValue` of Chapter 6. -/
theorem claim_7_public_example : (publicExample α hα).IsHidden (hiddenExample hα) ∧
    (hiddenExample hα).firstPriceRevenue (hiddenExample hα).reducedValue ≤
      (publicExample α hα).publicRevenue (fun s hs => ((publicExample α hα).given s
        hs).firstPriceRevenue ((publicExample α hα).given s hs).reducedValue) ∧
    (hiddenExample hα).secondPriceRevenue (hiddenExample hα).reducedValue ≤
      (publicExample α hα).publicRevenue (fun s hs => ((publicExample α hα).given s
        hs).secondPriceRevenue ((publicExample α hα).given s hs).reducedValue) ∧
    (hiddenExample hα).englishRevenue ≤
      (publicExample α hα).publicRevenue (fun s hs =>
        ((publicExample α hα).given s hs).englishRevenue) := by
  classical
  have hI : (publicExample α hα).IsHidden (hiddenExample hα) := PublicModel.isHidden_hidden _
  have hRM := hiddenExample_regular hα
  have hR := publicExample_regular hα
  have huM := hiddenExample_strict hα
  have hu := publicExample_strict hα
  have hv := SymmetricModel.isReducedValue_reducedValue (M := hiddenExample hα)
  set V : ℝ → ℝ → ℝ → ℝ := fun s => if hs : s ∈ (publicExample α hα).states then
    ((publicExample α hα).given s hs).reducedValue else fun _ _ => 0 with hVdef
  have eV : ∀ s hs, V s = ((publicExample α hα).given s hs).reducedValue := fun s hs => by
    simp only [hVdef, hs, ↓reduceDIte]
  have hV : ∀ s hs, ((publicExample α hα).given s hs).IsReducedValue (V s) := fun s hs => by
    rw [eV s hs]; exact SymmetricModel.isReducedValue_reducedValue
  have hst : ∀ s ∈ (publicExample α hα).states,
      StrictMonoOn (fun x => V s x x) (closedSupport (publicExample α hα).ω) := fun s hs =>
    (hV s hs).strictMonoOn_diag (hu s hs) (hR s hs).hasPosDiag
  have hstM := hv.strictMonoOn_diag huM hRM.hasPosDiag
  refine ⟨hI, ?_, ?_, PublicModel.claim_7_public_english hI huM hu fun y hy => ?_⟩
  · have h1 := (PublicModel.claim_7_public_firstPrice hI hv hstM hRM hV hR hst).1
    have e : (fun s hs => ((publicExample α hα).given s hs).firstPriceRevenue (V s)) =
        fun s hs => ((publicExample α hα).given s hs).firstPriceRevenue
          ((publicExample α hα).given s hs).reducedValue := funext₂ fun s hs => by rw [eV s hs]
    rwa [e] at h1
  · have h1 := (PublicModel.claim_7_public_secondPrice hI hv hRM.hasPosDiag hstM hV
      (fun s hs => (hR s hs).hasPosDiag) hst).2
    have e : (fun s hs => ((publicExample α hα).given s hs).secondPriceRevenue (V s)) =
        fun s hs => ((publicExample α hα).given s hs).secondPriceRevenue
          ((publicExample α hα).given s hs).reducedValue := funext₂ fun s hs => by rw [eV s hs]
    rwa [e] at h1
  · have hy1 := closedSupport_one.1 (openSupport_subset_closedSupport _ hy)
    rw [hiddenExample_f]
    change 0 < bilinear _ _ _ (y, y)
    rw [bilinear_of_mem hy1 hy1]
    have := hy1.1
    positivity

/-! ### The expected price conditional on winning -/

/-- With private values `v̂(s, x, y) = x` in the example. -/
theorem publicExample_private (s : ℝ) (hs : s ∈ (publicExample 0 le_rfl).states) :
    ((publicExample 0 le_rfl).given s hs).IsReducedValue fun x _ => x := by
  have h := SymmetricModel.isReducedValue_two ((publicExample 0 le_rfl).given s hs)
  have e : (fun x y : ℝ => ((publicExample 0 le_rfl).given s hs).u (Fin.cons x fun _ => y)) =
      fun x _ => x := by
    funext x y
    change (publicExample 0 le_rfl).givenValue s _ = x
    by_cases h0 : (Fin.cons x fun _ => y : Fin 2 → ℝ) = fun _ => 0
    · have hx : x = 0 := by simpa using congrFun h0 0
      rw [h0, PublicModel.givenValue_zero, hx]
    · rw [PublicModel.givenValue_of_ne h0]
      change x + 0 * _ = x
      rw [zero_mul, add_zero]
  rwa [e] at h

/-- The mass of winning in a bilinear example. -/
theorem bilinear_wonMass {c₀ c₁ c₂ : ℝ} (h : IsBilinear c₀ c₁ c₂) {x z : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ w in rivalsBelow 0 z, (bilinearModel h).f (Fin.cons x w) = bilinearMass c₀ c₁ c₂ x z := by
  rw [← highestCdf_mul_marg (bilinear_types h hx hx1), bilinear_highestCdf h hx hx1 hz,
    bilinear_marg h ⟨hx.le, hx1⟩, div_mul_cancel₀ _ (h.mass_pos hx hx1 one_pos le_rfl).ne']

/-- The first-price bid of the type `1/2` given `S = s`: `(3 - s) / (6 (2 - s))`. -/
theorem publicExample_bid {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) = (3 - s) / (6 * (2 - s)) := by
  have hs' := (publicExample_states le_rfl).2 hs
  set h := isBilinear_state hs
  have h2s : 0 < 2 - s := by linarith [hs.2]
  have hv := bilinear_value h
  have hd := bilinear_value_strict h
  have hR := (bilinear_regular h).1
  have ho : (1 / 2 : ℝ) ∈ openSupport (bilinearModel h).ω :=
    (bilinear_open h).2 (by constructor <;> norm_num)
  have ht := hR.types _ ho
  have hf : ∀ x, (bilinearModel h).f x = ∏ i, stateKernel (s, x i) := fun x => by
    rw [Fin.prod_univ_two]; exact (stateSignals_eq hs x).symm
  have hB := firstPrice_isIncreasingEq hv hR hd
  have hA := secondPrice_isIncreasingEq hv hd
  have hP := SymmetricModel.firstPriceBid_properties hv hR
  have hoc := openSupport_subset_closedSupport (bilinearModel h).ω
  have key := (claim_7_revenue_equivalence_winnerPays (p := fun y => stateKernel (s, y)) hf hB hA
    (fun _ _ => rfl) (fun _ _ => rfl) hv
    hR.types hR.cdf_pos
    (fun i x hx => by
      rw [winPrice_firstPrice 0 _ i (hR.types x hx) (hR.cdf_pos x hx)]
      exact (hP.2.1 x (hoc hx)).1)
    (fun i x hx => bilinear_secondPrice_nonneg h i ((bilinear_open h).1 hx))).2 0 _ ho
  rw [winPrice_firstPrice 0 _ 0 ht (hR.cdf_pos _ ho), bilinear_secondPrice_eq h 0
    (by constructor <;> norm_num) (by constructor <;> norm_num)] at key
  rw [PublicModel.publicBid_of_mem hs', firstPriceBid_congr (publicExample_given_ω le_rfl hs')
    (publicExample_given_f le_rfl hs')]
  refine key.trans ?_
  rw [bilinear_highestCdf h (by norm_num) (by norm_num) (by constructor <;> norm_num)]
  have e1 : bilinearMass ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (1 / 2) 1 = 1 := by
    unfold bilinearMass; ring
  have e2 : bilinearMass ((1 - s) ^ 2) (2 * s * (1 - s)) (4 * s ^ 2) (1 / 2) (1 / 2) =
      (2 - s) / 4 := by
    unfold bilinearMass; ring
  rw [e1, e2, div_one, div_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The formula `Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x]` is false** (Krishna, p. 109, as printed): the
expected price conditional on winning also conditions on `Y₁ < z`, which is bad news about `S`. In
the example with private values and `z = x = 1/2`, the expected price conditional on winning is
`5/18`, and the printed expression is `(1 + log 2) / 6 > 5/18`. The corrected `Ŵ^I` is
`PublicModel.publicPrice`, for which `claim_7_publicPrice_mono` and `claim_7_publicPrice_ge`
hold. -/
theorem claim_7_publicPrice_printed_false :
    (publicExample 0 le_rfl).publicPrice (hiddenExample le_rfl) (fun _ x _ => x) (1 / 2) (1 / 2) =
      5 / 18 ∧
    (∫ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
      ∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w)) /
        (∫ w : Fin 1 → ℝ, (hiddenExample le_rfl).f (Fin.cons (1 / 2) w)) =
      (1 + Real.log 2) / 6 ∧
    (5 / 18 : ℝ) < (1 + Real.log 2) / 6 := by
  have hz : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hlog := Real.log_two_gt_d9
  refine ⟨?_, ?_, by linarith⟩
  · have e1 : ∀ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
        (publicExample 0 le_rfl).wonMass s (1 / 2) (1 / 2) =
          (Set.Icc (0 : ℝ) 1).indicator (fun s => (3 - s) / 24) s := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · have h2 : 2 - s ≠ 0 := by linarith [hs.2]
        have h3 : (publicExample 0 le_rfl).wonMass s (1 / 2) (1 / 2) = (2 - s) / 4 := by
          refine (integral_congr_ae (.of_forall fun w => stateSignals_eq hs _)).trans ?_
          refine (bilinear_wonMass (isBilinear_state hs) (by norm_num) (by norm_num) hz).trans ?_
          unfold bilinearMass; ring
        rw [Set.indicator_of_mem hs, publicExample_bid hs, h3]
        field_simp
        ring
      · rw [Set.indicator_of_notMem hs, PublicModel.publicBid_of_notMem
          fun h => hs ((publicExample_states le_rfl).1 h), zero_mul]
    have e2 : ∫ w in rivalsBelow 0 (1 / 2 : ℝ), (hiddenExample le_rfl).f
        (Fin.cons (1 / 2) w) = 3 / 8 := by
      rw [hiddenExample_f, bilinear_wonMass isBilinear_mixed (by norm_num) (by norm_num) hz]
      unfold bilinearMass; norm_num
    rw [PublicModel.publicPrice, e2]
    simp only [e1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · have e1 : ∀ s, (publicExample 0 le_rfl).publicBid (fun _ x _ => x) s (1 / 2) *
        (∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun s => (1 + (2 - s)⁻¹) / 6) s := fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · have h2 : 2 - s ≠ 0 := by linarith [hs.2]
        have h3 : ∫ w : Fin 1 → ℝ, (publicExample 0 le_rfl).f s (Fin.cons (1 / 2) w) = 1 := by
          refine (integral_congr_ae (.of_forall fun w => stateSignals_eq hs _)).trans ?_
          refine (bilinear_marg (isBilinear_state hs) hz).trans ?_
          unfold bilinearMass; ring
        rw [Set.indicator_of_mem hs, publicExample_bid hs, h3]
        field_simp
        ring
      · rw [Set.indicator_of_notMem hs, PublicModel.publicBid_of_notMem
          fun h => hs ((publicExample_states le_rfl).1 h), zero_mul]
    have e2 : ∫ w : Fin 1 → ℝ, (hiddenExample le_rfl).f (Fin.cons (1 / 2) w) = 1 := by
      rw [hiddenExample_f]
      refine (bilinear_marg isBilinear_mixed hz).trans ?_
      unfold bilinearMass; norm_num
    rw [e2, div_one]
    simp only [e1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => s - Real.log (2 - s))
        (1 + (2 - s)⁻¹) s := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h2 : 2 - s ≠ 0 := by linarith [hs.2]
      refine ((hasDerivAt_id' s).sub (((hasDerivAt_id' s).const_sub 2).log h2)).congr_deriv ?_
      field_simp
      ring
    have hc : ContinuousOn (fun s : ℝ => 1 + (2 - s)⁻¹) (Set.uIcc 0 1) := by
      refine continuousOn_const.add (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hs
      linarith [hs.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num

end Krishna.LinkagePrinciple

set_option linter.style.longLine false
#print axioms Krishna.LinkagePrinciple.mimicPay
#print axioms Krishna.LinkagePrinciple.winPrice
#print axioms Krishna.LinkagePrinciple.winValue
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.mk
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.strict
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.sold
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.eq
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.pay_int
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.revenue_int
#print axioms Krishna.LinkagePrinciple.measurableSet_rival_lt
#print axioms Krishna.LinkagePrinciple.map_highestRival_post
#print axioms Krishna.LinkagePrinciple.highestLaw_Iio
#print axioms Krishna.LinkagePrinciple.winning_probability
#print axioms Krishna.LinkagePrinciple.ae_winProb
#print axioms Krishna.LinkagePrinciple.integrable_val_post
#print axioms Krishna.LinkagePrinciple.interim_eq
#print axioms Krishna.LinkagePrinciple.mimicPay_eq_mul_winPrice
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.incentive
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.mimicPay_self
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.expRevenue_eq
#print axioms Krishna.LinkagePrinciple.signalLaw_absolutelyContinuous
#print axioms Krishna.LinkagePrinciple.ae_signal_open
#print axioms Krishna.LinkagePrinciple.expRevenue_mono
#print axioms Krishna.LinkagePrinciple.nonneg_of_linear_ode
#print axioms Krishna.LinkagePrinciple.diag_hasDerivAt
#print axioms Krishna.LinkagePrinciple.winValue_eq
#print axioms Krishna.LinkagePrinciple.integrable_v_density
#print axioms Krishna.LinkagePrinciple.hasDerivAt_winValue
#print axioms Krishna.LinkagePrinciple.hasDerivAt_highestCdf
#print axioms Krishna.LinkagePrinciple.IsIncentive
#print axioms Krishna.LinkagePrinciple.IsIncreasingEq.isIncentive
#print axioms Krishna.LinkagePrinciple.IsIncentive.isLocalMax
#print axioms Krishna.LinkagePrinciple.equation_7_7
#print axioms Krishna.LinkagePrinciple.winPrice_foc
#print axioms Krishna.LinkagePrinciple.equation_7_1
#print axioms Krishna.LinkagePrinciple.equation_7_3
#print axioms Krishna.LinkagePrinciple.payments_le_of_linkage
#print axioms Krishna.LinkagePrinciple.prices_le_of_linkage
#print axioms Krishna.LinkagePrinciple.proposition_7_1
#print axioms Krishna.LinkagePrinciple.proposition_7_2
#print axioms Krishna.LinkagePrinciple.pairE_swap_le
#print axioms Krishna.LinkagePrinciple.pairE_ne_zero_of_posDiag
#print axioms Krishna.LinkagePrinciple.marg_eq_zero
#print axioms Krishna.LinkagePrinciple.ae_exists_lower
#print axioms Krishna.LinkagePrinciple.ae_diag_growth
#print axioms Krishna.LinkagePrinciple.integral_le_of_growth
#print axioms Krishna.LinkagePrinciple.rateBid_le_of_growth
#print axioms Krishna.LinkagePrinciple.tendsto_integral_left
#print axioms Krishna.LinkagePrinciple.winValue_growth
#print axioms Krishna.LinkagePrinciple.payment_growth
#print axioms Krishna.LinkagePrinciple.price_growth
#print axioms Krishna.LinkagePrinciple.measurable_marg
#print axioms Krishna.LinkagePrinciple.measurable_pairE_uncurry
#print axioms Krishna.LinkagePrinciple.measurable_density_diag
#print axioms Krishna.LinkagePrinciple.tendsto_highestCdf_diag
#print axioms Krishna.LinkagePrinciple.firstPriceBid_le_price
#print axioms Krishna.LinkagePrinciple.firstPrice_revenue_le
#print axioms Krishna.LinkagePrinciple.integral_le_payment
#print axioms Krishna.LinkagePrinciple.aestronglyMeasurable_payment
#print axioms Krishna.LinkagePrinciple.integrable_val_law
#print axioms Krishna.LinkagePrinciple.winValue_bounds
#print axioms Krishna.LinkagePrinciple.isIncreasingEq_of_bounds
#print axioms Krishna.LinkagePrinciple.placeOwn
#print axioms Krishna.LinkagePrinciple.ownFirst_placeOwn
#print axioms Krishna.LinkagePrinciple.highestRival_placeOwn
#print axioms Krishna.LinkagePrinciple.placeOwn_ne
#print axioms Krishna.LinkagePrinciple.setIntegral_post
#print axioms Krishna.LinkagePrinciple.setIntegral_belief
#print axioms Krishna.LinkagePrinciple.conditional_mono
#print axioms Krishna.LinkagePrinciple.winPrice_linkage
#print axioms Krishna.LinkagePrinciple.winPrice_le_value
#print axioms Krishna.LinkagePrinciple.winPrice_tendsto_zero
#print axioms Krishna.LinkagePrinciple.firstPrice_bounds
#print axioms Krishna.LinkagePrinciple.secondPrice_bounds
#print axioms Krishna.LinkagePrinciple.firstPrice_isIncreasingEq
#print axioms Krishna.LinkagePrinciple.secondPrice_isIncreasingEq
#print axioms Krishna.LinkagePrinciple.winPrice_firstPrice
#print axioms Krishna.LinkagePrinciple.winPrice_secondPrice
#print axioms Krishna.LinkagePrinciple.secondPrice_linkage
#print axioms Krishna.LinkagePrinciple.claim_7_firstPrice_lowest
#print axioms Krishna.LinkagePrinciple.claim_7_secondPrice_firstPrice
#print axioms Krishna.LinkagePrinciple.eq_of_product_bound
#print axioms Krishna.LinkagePrinciple.belief_independent
#print axioms Krishna.LinkagePrinciple.mimicPay_independent
#print axioms Krishna.LinkagePrinciple.highestLaw_independent
#print axioms Krishna.LinkagePrinciple.winPrice_independent
#print axioms Krishna.LinkagePrinciple.winValue_growth_le
#print axioms Krishna.LinkagePrinciple.payments_eq_of_independent
#print axioms Krishna.LinkagePrinciple.claim_7_revenue_equivalence
#print axioms Krishna.LinkagePrinciple.mimicPay_tendsto_zero
#print axioms Krishna.LinkagePrinciple.claim_7_revenue_equivalence_winnerPays
#print axioms Krishna.LinkagePrinciple.allPay
#print axioms Krishna.LinkagePrinciple.allPay_payment
#print axioms Krishna.LinkagePrinciple.allPay_isMeasurable
#print axioms Krishna.LinkagePrinciple.mimicPay_allPay
#print axioms Krishna.LinkagePrinciple.mimicPay_firstPrice
#print axioms Krishna.LinkagePrinciple.highestCdf_antitone
#print axioms Krishna.LinkagePrinciple.claim_7_payment_linkage_firstPrice
#print axioms Krishna.LinkagePrinciple.highestCdf_mul_kernel_le
#print axioms Krishna.LinkagePrinciple.firstPrice_payment_le
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_firstPrice
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_firstPrice_strict
#print axioms Krishna.LinkagePrinciple.allPayBid
#print axioms Krishna.LinkagePrinciple.AllPayRegular
#print axioms Krishna.LinkagePrinciple.AllPayRegular.mk
#print axioms Krishna.LinkagePrinciple.AllPayRegular.types
#print axioms Krishna.LinkagePrinciple.AllPayRegular.posDiag
#print axioms Krishna.LinkagePrinciple.AllPayRegular.mono
#print axioms Krishna.LinkagePrinciple.AllPayRegular.density_pos
#print axioms Krishna.LinkagePrinciple.integrableOn_allPay
#print axioms Krishna.LinkagePrinciple.allPayBid_properties
#print axioms Krishna.LinkagePrinciple.allPay_mimic_le
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_equilibrium
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_lower_bound
#print axioms Krishna.LinkagePrinciple.PublicModel
#print axioms Krishna.LinkagePrinciple.PublicModel.mk
#print axioms Krishna.LinkagePrinciple.PublicModel.ωS
#print axioms Krishna.LinkagePrinciple.PublicModel.ω
#print axioms Krishna.LinkagePrinciple.PublicModel.f
#print axioms Krishna.LinkagePrinciple.PublicModel.u
#print axioms Krishna.LinkagePrinciple.PublicModel.ω_pos
#print axioms Krishna.LinkagePrinciple.PublicModel.f_meas
#print axioms Krishna.LinkagePrinciple.PublicModel.f_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.f_one
#print axioms Krishna.LinkagePrinciple.PublicModel.f_symm
#print axioms Krishna.LinkagePrinciple.PublicModel.f_aff
#print axioms Krishna.LinkagePrinciple.PublicModel.f_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.u_meas
#print axioms Krishna.LinkagePrinciple.PublicModel.u_symm
#print axioms Krishna.LinkagePrinciple.PublicModel.u_mono
#print axioms Krishna.LinkagePrinciple.PublicModel.u_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.u_int
#print axioms Krishna.LinkagePrinciple.PublicModel.u_int_slice
#print axioms Krishna.LinkagePrinciple.PublicModel.stateDensity
#print axioms Krishna.LinkagePrinciple.PublicModel.states
#print axioms Krishna.LinkagePrinciple.PublicModel.f_int
#print axioms Krishna.LinkagePrinciple.PublicModel.states_subset
#print axioms Krishna.LinkagePrinciple.PublicModel.u_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.uf_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.integrable_f
#print axioms Krishna.LinkagePrinciple.PublicModel.ae_states
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_stateDensity
#print axioms Krishna.LinkagePrinciple.PublicModel.measurableSet_states
#print axioms Krishna.LinkagePrinciple.PublicModel.givenValue
#print axioms Krishna.LinkagePrinciple.PublicModel.givenValue_of_ne
#print axioms Krishna.LinkagePrinciple.PublicModel.givenValue_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.cons_ne_zero_ae
#print axioms Krishna.LinkagePrinciple.PublicModel.given
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.mk
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.ω_eq
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.int
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.int_u
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.off
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.density
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.value
#print axioms Krishna.LinkagePrinciple.PublicModel.profile
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_profile
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_profile_slice
#print axioms Krishna.LinkagePrinciple.PublicModel.profile_mono
#print axioms Krishna.LinkagePrinciple.PublicModel.profile_ne_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.publicMass
#print axioms Krishna.LinkagePrinciple.PublicModel.publicValue
#print axioms Krishna.LinkagePrinciple.PublicModel.publicMass_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.pairMass_given
#print axioms Krishna.LinkagePrinciple.PublicModel.mem_pairs_given
#print axioms Krishna.LinkagePrinciple.PublicModel.equation_7_5
#print axioms Krishna.LinkagePrinciple.PublicModel.profile_mem_cube
#print axioms Krishna.LinkagePrinciple.PublicModel.integrableOn_of_mass
#print axioms Krishna.LinkagePrinciple.PublicModel.integrableOn_value
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicValue_mono
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicValue_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.integrable_joint
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.pairMass_eq
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.equation_7_4
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.publicValue_mul
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.equation_7_6
#print axioms Krishna.LinkagePrinciple.lintegral_fin_cons
#print axioms Krishna.LinkagePrinciple.PublicModel.publicRevenue
#print axioms Krishna.LinkagePrinciple.PublicModel.publicRevenue_eq_joint
#print axioms Krishna.LinkagePrinciple.PublicModel.revenue_le_public
#print axioms Krishna.LinkagePrinciple.PublicModel.ae_states_swap
#print axioms Krishna.LinkagePrinciple.PublicModel.integral_law_given
#print axioms Krishna.LinkagePrinciple.PublicModel.integral_law_model
#print axioms Krishna.LinkagePrinciple.PublicModel.ae_ne_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.englishAmount
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_englishAmount
#print axioms Krishna.LinkagePrinciple.PublicModel.consTop_mem
#print axioms Krishna.LinkagePrinciple.PublicModel.englishAmount_bounds
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.english_step
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_public_english
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_block
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_publicMass
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_publicValue
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.mass_off
#print axioms Krishna.LinkagePrinciple.PublicModel.publicValue_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_publicValue_state
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.integrable_diag
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.secondPrice_step
#print axioms Krishna.LinkagePrinciple.PublicModel.secondAmount
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_secondAmount
#print axioms Krishna.LinkagePrinciple.PublicModel.secondAmount_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.top_mem_open
#print axioms Krishna.LinkagePrinciple.PublicModel.secondAmount_eq
#print axioms Krishna.LinkagePrinciple.PublicModel.lintegral_payment_le
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_public_secondPrice
#print axioms Krishna.LinkagePrinciple.pairE_mul_le_of_likelihood
#print axioms Krishna.LinkagePrinciple.hazard_le_of_likelihood
#print axioms Krishna.LinkagePrinciple.firstPriceBid_ae_hasDerivAt
#print axioms Krishna.LinkagePrinciple.firstPriceBid_le_of_likelihood
#print axioms Krishna.LinkagePrinciple.measurable_indicator_of_monotoneOn_set
#print axioms Krishna.LinkagePrinciple.rivalsBelow
#print axioms Krishna.LinkagePrinciple.measurableSet_rivalsBelow
#print axioms Krishna.LinkagePrinciple.isSublattice_rivalsBelow
#print axioms Krishna.LinkagePrinciple.highestCdf_mul_marg
#print axioms Krishna.LinkagePrinciple.winValue_mul_marg
#print axioms Krishna.LinkagePrinciple.PublicModel.publicBid
#print axioms Krishna.LinkagePrinciple.PublicModel.publicBid_of_mem
#print axioms Krishna.LinkagePrinciple.PublicModel.publicBid_of_notMem
#print axioms Krishna.LinkagePrinciple.PublicModel.likelihood_given
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicBid
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicBid_formula
#print axioms Krishna.LinkagePrinciple.PublicModel.publicBid_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_publicBid_state
#print axioms Krishna.LinkagePrinciple.PublicModel.wonMass
#print axioms Krishna.LinkagePrinciple.PublicModel.wonValue
#print axioms Krishna.LinkagePrinciple.PublicModel.wonMass_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.measurable_state_cons
#print axioms Krishna.LinkagePrinciple.PublicModel.won_incentive
#print axioms Krishna.LinkagePrinciple.PublicModel.won_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.integrable_slice
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.average_mass
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.average_value
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.won_off
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.average_mono_bounded
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.average_mono
#print axioms Krishna.LinkagePrinciple.PublicModel.publicPrice
#print axioms Krishna.LinkagePrinciple.PublicModel.IsHidden.integrable_publicBid
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicPrice_mono
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_publicPrice_ge
#print axioms Krishna.LinkagePrinciple.PublicModel.continuousAt_publicBid
#print axioms Krishna.LinkagePrinciple.PublicModel.exists_measurable_publicBid
#print axioms Krishna.LinkagePrinciple.PublicModel.claim_7_public_firstPrice
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.mk
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.int
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.int_u
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.off
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.pos
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.int_slice
#print axioms Krishna.LinkagePrinciple.PublicModel.mean_mono_profile
#print axioms Krishna.LinkagePrinciple.PublicModel.hiddenValue
#print axioms Krishna.LinkagePrinciple.PublicModel.hiddenValue_of_ne
#print axioms Krishna.LinkagePrinciple.PublicModel.hiddenValue_zero
#print axioms Krishna.LinkagePrinciple.PublicModel.hiddenValue_nonneg
#print axioms Krishna.LinkagePrinciple.PublicModel.HasHidden.value_mul
#print axioms Krishna.LinkagePrinciple.PublicModel.hidden
#print axioms Krishna.LinkagePrinciple.PublicModel.isHidden_hidden
#print axioms Krishna.LinkagePrinciple.IsBilinear
#print axioms Krishna.LinkagePrinciple.IsBilinear.mk
#print axioms Krishna.LinkagePrinciple.IsBilinear.nonneg₀
#print axioms Krishna.LinkagePrinciple.IsBilinear.nonneg₁
#print axioms Krishna.LinkagePrinciple.IsBilinear.nonneg₂
#print axioms Krishna.LinkagePrinciple.IsBilinear.det
#print axioms Krishna.LinkagePrinciple.IsBilinear.total
#print axioms Krishna.LinkagePrinciple.bilinear
#print axioms Krishna.LinkagePrinciple.bilinearMass
#print axioms Krishna.LinkagePrinciple.bilinear_of_mem
#print axioms Krishna.LinkagePrinciple.bilinear_of_notMem
#print axioms Krishna.LinkagePrinciple.measurable_bilinear
#print axioms Krishna.LinkagePrinciple.setIntegral_bilinear
#print axioms Krishna.LinkagePrinciple.integral_bilinear
#print axioms Krishna.LinkagePrinciple.integral_bilinear_total
#print axioms Krishna.LinkagePrinciple.IsBilinear.nonneg
#print axioms Krishna.LinkagePrinciple.IsBilinear.le_bound
#print axioms Krishna.LinkagePrinciple.IsBilinear.affiliated
#print axioms Krishna.LinkagePrinciple.IsBilinear.integrable_slice
#print axioms Krishna.LinkagePrinciple.IsBilinear.integral_eq_one
#print axioms Krishna.LinkagePrinciple.IsBilinear.pairData
#print axioms Krishna.LinkagePrinciple.IsBilinear.mass_pos
#print axioms Krishna.LinkagePrinciple.bilinearModel
#print axioms Krishna.LinkagePrinciple.bilinear_open
#print axioms Krishna.LinkagePrinciple.bilinear_closed
#print axioms Krishna.LinkagePrinciple.bilinear_value
#print axioms Krishna.LinkagePrinciple.bilinear_value_strict
#print axioms Krishna.LinkagePrinciple.bilinear_marg
#print axioms Krishna.LinkagePrinciple.bilinear_types
#print axioms Krishna.LinkagePrinciple.bilinear_highestDensity
#print axioms Krishna.LinkagePrinciple.bilinear_highestCdf
#print axioms Krishna.LinkagePrinciple.bilinearRate
#print axioms Krishna.LinkagePrinciple.continuousOn_bilinearRate
#print axioms Krishna.LinkagePrinciple.bilinear_regular
#print axioms Krishna.LinkagePrinciple.bilinear_allPayRegular
#print axioms Krishna.LinkagePrinciple.bilinear_near
#print axioms Krishna.LinkagePrinciple.differentiable_bilinearMass
#print axioms Krishna.LinkagePrinciple.differentiable_bilinearMass_one
#print axioms Krishna.LinkagePrinciple.bilinear_cdf_differentiable
#print axioms Krishna.LinkagePrinciple.bilinear_density_continuousAt
#print axioms Krishna.LinkagePrinciple.bilinear_bid_differentiable
#print axioms Krishna.LinkagePrinciple.bilinear_cdf_pos
#print axioms Krishna.LinkagePrinciple.bilinear_secondPrice_eq
#print axioms Krishna.LinkagePrinciple.bilinear_secondPrice_nonneg
#print axioms Krishna.LinkagePrinciple.bilinear_secondPrice_differentiable
#print axioms Krishna.LinkagePrinciple.deriv_nonneg_of_local_mono
#print axioms Krishna.LinkagePrinciple.proposition_7_1_example
#print axioms Krishna.LinkagePrinciple.bilinear_allPay_differentiable
#print axioms Krishna.LinkagePrinciple.allPay_example_tendsto
#print axioms Krishna.LinkagePrinciple.firstPrice_example_tendsto
#print axioms Krishna.LinkagePrinciple.proposition_7_2_example
#print axioms Krishna.LinkagePrinciple.isBilinear_mixed
#print axioms Krishna.LinkagePrinciple.isBilinear_uniform
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_strict_example
#print axioms Krishna.LinkagePrinciple.claim_7_allPay_strict_printed_false
#print axioms Krishna.LinkagePrinciple.stateKernel
#print axioms Krishna.LinkagePrinciple.stateKernel_of_mem
#print axioms Krishna.LinkagePrinciple.stateKernel_of_notMem
#print axioms Krishna.LinkagePrinciple.measurable_stateKernel
#print axioms Krishna.LinkagePrinciple.stateKernel_bounds
#print axioms Krishna.LinkagePrinciple.affiliated_stateKernel
#print axioms Krishna.LinkagePrinciple.stateSignals
#print axioms Krishna.LinkagePrinciple.measurable_stateSignals
#print axioms Krishna.LinkagePrinciple.stateSignals_nonneg
#print axioms Krishna.LinkagePrinciple.stateSignals_le
#print axioms Krishna.LinkagePrinciple.isBilinear_state
#print axioms Krishna.LinkagePrinciple.stateSignals_eq
#print axioms Krishna.LinkagePrinciple.stateSignals_off
#print axioms Krishna.LinkagePrinciple.stateSignals_zero
#print axioms Krishna.LinkagePrinciple.integral_stateSignals
#print axioms Krishna.LinkagePrinciple.integral_state
#print axioms Krishna.LinkagePrinciple.stateValue
#print axioms Krishna.LinkagePrinciple.stateValue_bound
#print axioms Krishna.LinkagePrinciple.measurable_stateValue
#print axioms Krishna.LinkagePrinciple.integrable_stateSignals
#print axioms Krishna.LinkagePrinciple.publicExample
#print axioms Krishna.LinkagePrinciple.firstPriceRegular_congr
#print axioms Krishna.LinkagePrinciple.firstPriceBid_congr
#print axioms Krishna.LinkagePrinciple.closedSupport_one
#print axioms Krishna.LinkagePrinciple.publicExample_states
#print axioms Krishna.LinkagePrinciple.publicExample_given_f
#print axioms Krishna.LinkagePrinciple.publicExample_given_ω
#print axioms Krishna.LinkagePrinciple.cons_ne_zero_of_pos
#print axioms Krishna.LinkagePrinciple.publicExample_hasHidden
#print axioms Krishna.LinkagePrinciple.hiddenExample
#print axioms Krishna.LinkagePrinciple.hiddenExample_f
#print axioms Krishna.LinkagePrinciple.hiddenExample_ω
#print axioms Krishna.LinkagePrinciple.hiddenExample_regular
#print axioms Krishna.LinkagePrinciple.publicExample_regular
#print axioms Krishna.LinkagePrinciple.publicExample_strict
#print axioms Krishna.LinkagePrinciple.hiddenExample_strict
#print axioms Krishna.LinkagePrinciple.claim_7_public_example
#print axioms Krishna.LinkagePrinciple.publicExample_private
#print axioms Krishna.LinkagePrinciple.bilinear_wonMass
#print axioms Krishna.LinkagePrinciple.publicExample_bid
#print axioms Krishna.LinkagePrinciple.claim_7_publicPrice_printed_false
