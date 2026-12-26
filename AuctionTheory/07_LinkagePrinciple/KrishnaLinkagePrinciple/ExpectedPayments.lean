/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.RevenueRanking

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
