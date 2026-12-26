/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The value function of the two-state stopping problem

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126): the deterministic part of the
proof of Theorem 9.5 and of its extension to arbitrary i.i.d. messages.

There are two states and the messages have densities `dl` and `dr` with respect to a common
reference law. Instead of the belief `p` we use a pair `(x, y)` of nonnegative weights of the two
states; the belief is `x / (x + y)`. In these coordinates Bayes' rule is multiplication by the
densities, and value functions are positively homogeneous and subadditive. The value function is the
increasing limit of the value functions with a finite horizon. It satisfies the Bellman equation,
and the set where stopping is optimal is given by two constant thresholds on the ratio of the
weights.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory Filter Topology

variable {M : Type*} [MeasurableSpace M]

/-- Two message laws given by their densities with respect to a common reference probability. -/
structure SignalPair (M : Type*) [MeasurableSpace M] where
  /-- the reference law of a message -/
  ref : Measure M
  prob : IsProbabilityMeasure ref
  /-- the density of a message in the first state -/
  dl : M → ℝ
  /-- the density of a message in the second state -/
  dr : M → ℝ
  dl_meas : Measurable dl
  dr_meas : Measurable dr
  dl_nonneg : ∀ m, 0 ≤ dl m
  dr_nonneg : ∀ m, 0 ≤ dr m
  dl_int : Integrable dl ref
  dr_int : Integrable dr ref
  dl_one : ∫ m, dl m ∂ref = 1
  dr_one : ∫ m, dr m ∂ref = 1

/-- The expected value after one more message, in the coordinates `(x, y)`. -/
noncomputable def contOp (S : SignalPair M) (W : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ m, W (x * S.dl m) (y * S.dr m) ∂S.ref

/-- The value of the stopping problem with at most `n` further messages, each at cost `γ`. -/
noncomputable def valueIter (S : SignalPair M) (γ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x y => max x y
  | n + 1 => fun x y => max (max x y) (contOp S (valueIter S γ n) x y - γ * (x + y))

/-- The value function of the stopping problem: the supremum over all finite horizons. -/
noncomputable def valueFn (S : SignalPair M) (γ : ℝ) (x y : ℝ) : ℝ := ⨆ n, valueIter S γ n x y

/-- The properties shared by all value functions: measurable, between the value of stopping and the
value of full information, subadditive and positively homogeneous on nonnegative weights. -/
structure IsConeValue (W : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry W)
  lower : ∀ x y, 0 ≤ x → 0 ≤ y → max x y ≤ W x y
  upper : ∀ x y, 0 ≤ x → 0 ≤ y → W x y ≤ x + y
  sub : ∀ x y x' y', 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → W (x + x') (y + y') ≤ W x y + W x' y'
  homog : ∀ c x y, 0 ≤ c → 0 ≤ x → 0 ≤ y → W (c * x) (c * y) = c * W x y

/-- The value of stopping at once has the properties of a value function. -/
theorem isConeValue_max : IsConeValue (fun x y => max x y) where
  meas := measurable_fst.max measurable_snd
  lower _ _ _ _ := le_rfl
  upper x y hx hy := max_le (by linarith) (by linarith)
  sub x y x' y' _ _ _ _ := max_le
    (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))
  homog c x y hc _ _ := (mul_max_of_nonneg x y hc).symm

theorem cone_nonneg {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ W x y := (hx.trans (le_max_left x y)).trans (hW.lower x y hx hy)

theorem cone_left {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x : ℝ} (hx : 0 ≤ x) : W x 0 = x :=
  le_antisymm (by simpa using hW.upper x 0 hx le_rfl)
    ((le_max_left x 0).trans (hW.lower x 0 hx le_rfl))

theorem cone_right {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {y : ℝ} (hy : 0 ≤ y) : W 0 y = y :=
  le_antisymm (by simpa using hW.upper 0 y le_rfl hy)
    ((le_max_right 0 y).trans (hW.lower 0 y le_rfl hy))

theorem cone_measurable_comp (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) (x y : ℝ) :
    Measurable (fun m => W (x * S.dl m) (y * S.dr m)) :=
  hW.meas.comp ((S.dl_meas.const_mul x).prodMk (S.dr_meas.const_mul y))

theorem cone_dom_integrable (S : SignalPair M) (x y : ℝ) :
    Integrable (fun m => x * S.dl m + y * S.dr m) S.ref :=
  (S.dl_int.const_mul x).add (S.dr_int.const_mul y)

theorem cone_dom_integral (S : SignalPair M) (x y : ℝ) :
    ∫ m, (x * S.dl m + y * S.dr m) ∂S.ref = x + y := by
  rw [integral_add (S.dl_int.const_mul x) (S.dr_int.const_mul y), integral_const_mul,
    integral_const_mul, S.dl_one, S.dr_one, mul_one, mul_one]

theorem cone_integrable (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Integrable (fun m => W (x * S.dl m) (y * S.dr m)) S.ref := by
  refine (cone_dom_integrable S x y).mono' (cone_measurable_comp S hW x y).aestronglyMeasurable
    (ae_of_all _ fun m => ?_)
  have h1 := mul_nonneg hx (S.dl_nonneg m)
  have h2 := mul_nonneg hy (S.dr_nonneg m)
  rw [Real.norm_of_nonneg (cone_nonneg hW h1 h2)]
  exact hW.upper _ _ h1 h2

/-- One more message keeps the properties of a value function. -/
theorem contOp_isConeValue (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) :
    IsConeValue (contOp S W) where
  meas := by
    have := S.prob
    have h : Measurable (fun q : (ℝ × ℝ) × M => W (q.1.1 * S.dl q.2) (q.1.2 * S.dr q.2)) :=
      hW.meas.comp (((measurable_fst.comp measurable_fst).mul
        (S.dl_meas.comp measurable_snd)).prodMk ((measurable_snd.comp measurable_fst).mul
        (S.dr_meas.comp measurable_snd)))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  lower x y hx hy := by
    have hi := cone_integrable S hW hx hy
    refine max_le ?_ ?_
    · calc x = ∫ m, x * S.dl m ∂S.ref := by rw [integral_const_mul, S.dl_one, mul_one]
        _ ≤ _ := integral_mono (S.dl_int.const_mul x) hi fun m =>
          (le_max_left _ _).trans (hW.lower _ _ (mul_nonneg hx (S.dl_nonneg m))
            (mul_nonneg hy (S.dr_nonneg m)))
    · calc y = ∫ m, y * S.dr m ∂S.ref := by rw [integral_const_mul, S.dr_one, mul_one]
        _ ≤ _ := integral_mono (S.dr_int.const_mul y) hi fun m =>
          (le_max_right _ _).trans (hW.lower _ _ (mul_nonneg hx (S.dl_nonneg m))
            (mul_nonneg hy (S.dr_nonneg m)))
  upper x y hx hy := by
    rw [← cone_dom_integral S x y]
    exact integral_mono (cone_integrable S hW hx hy) (cone_dom_integrable S x y) fun m =>
      hW.upper _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
  sub x y x' y' hx hy hx' hy' := by
    unfold contOp
    rw [← integral_add (cone_integrable S hW hx hy) (cone_integrable S hW hx' hy')]
    refine integral_mono (cone_integrable S hW (add_nonneg hx hx') (add_nonneg hy hy'))
      ((cone_integrable S hW hx hy).add (cone_integrable S hW hx' hy')) fun m => ?_
    have := hW.sub _ _ _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
      (mul_nonneg hx' (S.dl_nonneg m)) (mul_nonneg hy' (S.dr_nonneg m))
    simpa only [add_mul] using this
  homog c x y hc hx hy := by
    unfold contOp
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun m => ?_)
    have := hW.homog c _ _ hc (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))
    simpa only [mul_assoc] using this

theorem contOp_mono (S : SignalPair M) {W W' : ℝ → ℝ → ℝ} (hW : IsConeValue W)
    (hW' : IsConeValue W') (h : ∀ x y, 0 ≤ x → 0 ≤ y → W x y ≤ W' x y) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : contOp S W x y ≤ contOp S W' x y :=
  integral_mono (cone_integrable S hW hx hy) (cone_integrable S hW' hx hy) fun m =>
    h _ _ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m))

/-- Every value function with a finite horizon has the properties of a value function. -/
theorem valueIter_isConeValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    IsConeValue (valueIter S γ n) := by
  induction n with
  | zero => exact isConeValue_max
  | succ n ih =>
    have hT := contOp_isConeValue S ih
    refine ⟨?_, fun x y _ _ => le_max_left _ _, fun x y hx hy => ?_,
      fun x y x' y' hx hy hx' hy' => ?_, fun c x y hc hx hy => ?_⟩
    · exact (measurable_fst.max measurable_snd).max
        (hT.meas.sub ((measurable_fst.add measurable_snd).const_mul γ))
    · refine max_le (isConeValue_max.upper x y hx hy) ?_
      have := hT.upper x y hx hy
      have := mul_nonneg hγ (add_nonneg hx hy)
      linarith
    · refine max_le ((isConeValue_max.sub x y x' y' hx hy hx' hy').trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
      have h := hT.sub x y x' y' hx hy hx' hy'
      have h1 := le_max_right (max x y) (contOp S (valueIter S γ n) x y - γ * (x + y))
      have h2 := le_max_right (max x' y') (contOp S (valueIter S γ n) x' y' - γ * (x' + y'))
      simp only [valueIter]
      linarith
    · simp only [valueIter]
      rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, hT.homog c x y hc hx hy]
      congr 1
      ring

theorem valueIter_le_succ (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    ∀ x y, 0 ≤ x → 0 ≤ y → valueIter S γ n x y ≤ valueIter S γ (n + 1) x y := by
  induction n with
  | zero => exact fun x y _ _ => le_max_left _ _
  | succ n ih =>
    intro x y hx hy
    exact max_le_max le_rfl (sub_le_sub_right (contOp_mono S (valueIter_isConeValue S hγ n)
      (valueIter_isConeValue S hγ (n + 1)) ih hx hy) _)

theorem valueIter_monotone (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Monotone fun n => valueIter S γ n x y :=
  monotone_nat_of_le_succ fun n => valueIter_le_succ S hγ n x y hx hy

theorem valueIter_bddAbove (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : BddAbove (Set.range fun n => valueIter S γ n x y) :=
  ⟨x + y, by rintro _ ⟨n, rfl⟩; exact (valueIter_isConeValue S hγ n).upper x y hx hy⟩

/-- The values with a finite horizon converge to the value function. -/
theorem valueIter_tendsto (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Tendsto (fun n => valueIter S γ n x y) atTop (𝓝 (valueFn S γ x y)) :=
  tendsto_atTop_ciSup (valueIter_monotone S hγ hx hy) (valueIter_bddAbove S hγ hx hy)

/-- The value function has the properties of a value function. -/
theorem valueFn_isConeValue (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsConeValue (valueFn S γ) where
  meas := by
    have h : Function.uncurry (valueFn S γ) =
        fun q : ℝ × ℝ => ⨆ n, Function.uncurry (valueIter S γ n) q := rfl
    rw [h]
    exact Measurable.iSup fun n => (valueIter_isConeValue S hγ n).meas
  lower x y hx hy := le_ciSup (valueIter_bddAbove S hγ hx hy) 0
  upper x y hx hy := ciSup_le fun n => (valueIter_isConeValue S hγ n).upper x y hx hy
  sub x y x' y' hx hy hx' hy' := ciSup_le fun n =>
    ((valueIter_isConeValue S hγ n).sub x y x' y' hx hy hx' hy').trans
      (add_le_add (le_ciSup (valueIter_bddAbove S hγ hx hy) n)
        (le_ciSup (valueIter_bddAbove S hγ hx' hy') n))
  homog c x y hc hx hy := by
    unfold valueFn
    rw [Real.mul_iSup_of_nonneg hc]
    exact iSup_congr fun n => (valueIter_isConeValue S hγ n).homog c x y hc hx hy

/-- The Bellman equation: stop, or pay `γ` and look at one more message. -/
theorem valueFn_bellman (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    valueFn S γ x y = max (max x y) (contOp S (valueFn S γ) x y - γ * (x + y)) := by
  have h1 : Tendsto (fun n => valueIter S γ (n + 1) x y) atTop (𝓝 (valueFn S γ x y)) :=
    (valueIter_tendsto S hγ hx hy).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => contOp S (valueIter S γ n) x y) atTop
      (𝓝 (contOp S (valueFn S γ) x y)) := by
    refine tendsto_integral_of_dominated_convergence (fun m => x * S.dl m + y * S.dr m)
      (fun n => (cone_measurable_comp S (valueIter_isConeValue S hγ n) x y).aestronglyMeasurable)
      (cone_dom_integrable S x y) (fun n => ae_of_all _ fun m => ?_) (ae_of_all _ fun m =>
        valueIter_tendsto S hγ (mul_nonneg hx (S.dl_nonneg m)) (mul_nonneg hy (S.dr_nonneg m)))
    have h3 := mul_nonneg hx (S.dl_nonneg m)
    have h4 := mul_nonneg hy (S.dr_nonneg m)
    rw [Real.norm_of_nonneg (cone_nonneg (valueIter_isConeValue S hγ n) h3 h4)]
    exact (valueIter_isConeValue S hγ n).upper _ _ h3 h4
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.max (h2.sub_const _))

/-- The loss from looking at one more message instead of following the optimal rule. -/
noncomputable def waitLoss (S : SignalPair M) (γ : ℝ) (x y : ℝ) : ℝ :=
  valueFn S γ x y - (contOp S (valueFn S γ) x y - γ * (x + y))

theorem waitLoss_nonneg (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ waitLoss S γ x y := by
  have h := valueFn_bellman S hγ hx hy
  have := le_max_right (max x y) (contOp S (valueFn S γ) x y - γ * (x + y))
  unfold waitLoss
  linarith

/-- Where stopping is not optimal, waiting costs nothing. -/
theorem waitLoss_eq_zero (S : SignalPair M) {γ : ℝ} (hγ : 0 ≤ γ) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : max x y < valueFn S γ x y) : waitLoss S γ x y = 0 := by
  have h1 := valueFn_bellman S hγ hx hy
  rcases max_choice (max x y) (contOp S (valueFn S γ) x y - γ * (x + y)) with h2 | h2
  · rw [h2] at h1; exact absurd h1 h.ne'
  · rw [h2] at h1; unfold waitLoss; linarith

/-- Swapping the two states. -/
def SignalPair.swap (S : SignalPair M) : SignalPair M where
  ref := S.ref
  prob := S.prob
  dl := S.dr
  dr := S.dl
  dl_meas := S.dr_meas
  dr_meas := S.dl_meas
  dl_nonneg := S.dr_nonneg
  dr_nonneg := S.dl_nonneg
  dl_int := S.dr_int
  dr_int := S.dl_int
  dl_one := S.dr_one
  dr_one := S.dl_one

theorem valueIter_swap (S : SignalPair M) (γ : ℝ) (n : ℕ) :
    ∀ x y, valueIter S.swap γ n y x = valueIter S γ n x y := by
  induction n with
  | zero => exact fun x y => max_comm _ _
  | succ n ih =>
    intro x y
    have : contOp S.swap (valueIter S.swap γ n) y x = contOp S (valueIter S γ n) x y :=
      integral_congr_ae (ae_of_all _ fun _ => ih _ _)
    simp only [valueIter]
    rw [this, max_comm y x, add_comm y x]

theorem valueFn_swap (S : SignalPair M) (γ x y : ℝ) :
    valueFn S.swap γ y x = valueFn S γ x y := iSup_congr fun n => valueIter_swap S γ n x y

/-- A one-sided threshold: when the first state has the larger weight, stopping is optimal
exactly when the ratio of the weights is at most a constant `c`; and strictly below the
threshold waiting is strictly worse. -/
theorem valueFn_threshold_one_sided (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ γ ⊓ 1 ≤ c ∧
      (∀ x y, 0 < x → 0 ≤ y → y ≤ x → (valueFn S γ x y ≤ x ↔ y ≤ c * x)) ∧
      (∀ x y, 0 < x → 0 ≤ y → y < c * x → 0 < waitLoss S γ x y) := by
  have hV := valueFn_isConeValue S hγ.le
  have hT := contOp_isConeValue S hV
  set A : Set ℝ := {y | 0 < y ∧ y ≤ 1 ∧ valueFn S γ 1 y ≤ 1} with hA
  have hA1 : γ ⊓ 1 ∈ A := by
    have h0 : 0 < γ ⊓ 1 := lt_min hγ one_pos
    have h1 : γ ⊓ 1 ≤ 1 := min_le_right _ _
    have h2 : γ ⊓ 1 ≤ γ := min_le_left _ _
    refine ⟨h0, h1, ?_⟩
    rw [valueFn_bellman S hγ.le zero_le_one h0.le]
    refine max_le (max_le le_rfl h1) ?_
    have := hT.upper 1 (γ ⊓ 1) zero_le_one h0.le
    nlinarith
  have hbdd : BddAbove A := ⟨1, fun y hy => hy.2.1⟩
  set c := sSup A with hc
  have hc0 : γ ⊓ 1 ≤ c := le_csSup hbdd hA1
  have hcpos : 0 < c := lt_of_lt_of_le hA1.1 hc0
  have hc1 : c ≤ 1 := csSup_le ⟨_, hA1⟩ fun y hy => hy.2.1
  have hcA : valueFn S γ 1 c ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hyc⟩ := exists_lt_of_lt_csSup ⟨_, hA1⟩ (sub_lt_self c hε)
    have hyc' : y ≤ c := le_csSup hbdd hy
    have h := hV.sub 1 y 0 (c - y) zero_le_one hy.1.le le_rfl (sub_nonneg.2 hyc')
    rw [cone_right hV (sub_nonneg.2 hyc'), add_zero, add_sub_cancel] at h
    have := hy.2.2
    linarith
  -- a point below the threshold is a mixture of the threshold and of certainty
  have hmix : ∀ W : ℝ → ℝ → ℝ, IsConeValue W → ∀ y, 0 ≤ y → y ≤ c →
      W 1 y ≤ y / c * W 1 c + (1 - y / c) * W 1 0 := by
    intro W hW y hy hyc
    have ht0 : 0 ≤ y / c := div_nonneg hy hcpos.le
    have ht1 : 0 ≤ 1 - y / c := sub_nonneg.2 ((div_le_one hcpos).2 hyc)
    rw [← hW.homog _ _ _ ht0 zero_le_one hcpos.le, ← hW.homog _ _ _ ht1 zero_le_one le_rfl]
    have := hW.sub (y / c * 1) (y / c * c) ((1 - y / c) * 1) ((1 - y / c) * 0)
      (by positivity) (by positivity) (by simpa using ht1) (by simp)
    have e1 : y / c * 1 + (1 - y / c) * 1 = 1 := by ring
    have e2 : y / c * c + (1 - y / c) * 0 = y := by field_simp; ring
    rwa [e1, e2] at this
  have hbelow : ∀ y, 0 ≤ y → y ≤ c → valueFn S γ 1 y ≤ 1 := by
    intro y hy hyc
    have h := hmix _ hV y hy hyc
    rw [cone_left hV zero_le_one] at h
    have ht0 : 0 ≤ y / c := div_nonneg hy hcpos.le
    nlinarith
  have hscale : ∀ x y, 0 < x → 0 ≤ y → valueFn S γ x y = x * valueFn S γ 1 (y / x) := by
    intro x y hx hy
    rw [← hV.homog x 1 (y / x) hx.le zero_le_one (div_nonneg hy hx.le), mul_one,
      mul_div_cancel₀ _ hx.ne']
  refine ⟨c, hcpos, hc1, hc0, fun x y hx hy hyx => ?_, fun x y hx hy hlt => ?_⟩
  · rw [hscale x y hx hy]
    have hyx' : y / x ≤ 1 := (div_le_one hx).2 hyx
    constructor
    · intro h
      have h1 : valueFn S γ 1 (y / x) ≤ 1 := by
        by_contra hcon
        nlinarith
      rcases hy.eq_or_lt with rfl | hy'
      · positivity
      · exact (div_le_iff₀ hx).1 (le_csSup hbdd ⟨div_pos hy' hx, hyx', h1⟩)
    · intro h
      have := hbelow (y / x) (div_nonneg hy hx.le) ((div_le_iff₀ hx).2 h)
      nlinarith
  · have hz0 : 0 ≤ y / x := div_nonneg hy hx.le
    have hzc : y / x < c := (div_lt_iff₀ hx).2 hlt
    have h1 := hmix _ hT (y / x) hz0 hzc.le
    rw [cone_left hT zero_le_one] at h1
    have h2 := waitLoss_nonneg S hγ.le zero_le_one hcpos.le
    have h3 : 1 ≤ valueFn S γ 1 (y / x) :=
      (le_max_left _ _).trans (hV.lower 1 (y / x) zero_le_one hz0)
    have ht0 : 0 ≤ y / x / c := div_nonneg hz0 hcpos.le
    have ht1 : y / x / c < 1 := (div_lt_one hcpos).2 hzc
    have e2 : y / x / c * c = y / x := by field_simp
    have h4 : 0 < waitLoss S γ 1 (y / x) := by
      unfold waitLoss at h2 ⊢
      have h5 : contOp S (valueFn S γ) 1 c ≤ 1 + γ * (1 + c) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 ht0
      have h7 : y / x / c * (1 + γ * (1 + c)) = y / x / c + γ * (y / x / c) + γ * (y / x) := by
        linear_combination γ * e2
      have h8 : 0 < γ * (1 - y / x / c) := mul_pos hγ (by linarith)
      nlinarith
    have h5 : waitLoss S γ x y = x * waitLoss S γ 1 (y / x) := by
      have e : contOp S (valueFn S γ) x y = x * contOp S (valueFn S γ) 1 (y / x) := by
        rw [← hT.homog x 1 (y / x) hx.le zero_le_one hz0, mul_one, mul_div_cancel₀ _ hx.ne']
      unfold waitLoss
      rw [hscale x y hx hy, e]
      field_simp
    rw [h5]
    exact mul_pos hx h4

theorem contOp_swap (S : SignalPair M) (γ x y : ℝ) :
    contOp S.swap (valueFn S.swap γ) y x = contOp S (valueFn S γ) x y :=
  integral_congr_ae (ae_of_all _ fun _ => valueFn_swap S γ _ _)

theorem waitLoss_swap (S : SignalPair M) (γ x y : ℝ) :
    waitLoss S.swap γ y x = waitLoss S γ x y := by
  unfold waitLoss
  rw [valueFn_swap, contOp_swap, add_comm y x]

/-- **Two constant thresholds.** Stopping is optimal exactly when one of the two weights is at most
a constant fraction of the other; and it is strictly better than waiting strictly inside that
region. -/
theorem valueFn_threshold (S : SignalPair M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c d : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < d ∧ d ≤ 1 ∧ (valueFn S γ 1 1 ≤ 1 ↔ c = 1) ∧
      ((∀ x y, valueFn S γ x y = valueFn S γ y x) → c = d) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 < x + y →
        (valueFn S γ x y ≤ max x y ↔ y ≤ c * x ∨ x ≤ d * y)) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 < x + y → y < c * x ∨ x < d * y → 0 < waitLoss S γ x y) := by
  have hV := valueFn_isConeValue S hγ.le
  obtain ⟨c, hc0, hc1, -, hc, hc'⟩ := valueFn_threshold_one_sided S hγ
  obtain ⟨d, hd0, hd1, -, hd, hd'⟩ := valueFn_threshold_one_sided S.swap hγ
  simp only [valueFn_swap, waitLoss_swap] at hd hd'
  have h11 : valueFn S γ 1 1 ≤ 1 ↔ c = 1 := by
    rw [hc 1 1 one_pos zero_le_one le_rfl, mul_one]
    exact ⟨fun h => le_antisymm hc1 h, fun h => h.ge⟩
  have h11d : valueFn S γ 1 1 ≤ 1 ↔ d = 1 := by
    rw [hd 1 1 one_pos zero_le_one le_rfl, mul_one]
    exact ⟨fun h => le_antisymm hd1 h, fun h => h.ge⟩
  refine ⟨c, d, hc0, hc1, hd0, hd1, h11, fun hs => ?_, fun x y hx hy hxy => ?_,
    fun x y hx hy hxy h => ?_⟩
  · apply le_antisymm
    · have := (hc 1 c one_pos hc0.le hc1).2 (by simp)
      rw [hs] at this
      simpa using (hd 1 c one_pos hc0.le hc1).1 this
    · have := (hd 1 d one_pos hd0.le hd1).2 (by simp)
      rw [← hs] at this
      simpa using (hc 1 d one_pos hd0.le hd1).1 this
  · rcases lt_trichotomy y x with h | h | h
    · have hx' : 0 < x := lt_of_le_of_lt hy h
      rw [max_eq_left h.le, hc x y hx' hy h.le]
      refine ⟨Or.inl, fun h1 => h1.resolve_right fun h2 => ?_⟩
      nlinarith
    · subst h
      have hx' : 0 < y := by linarith
      rw [max_self, hc y y hx' hy le_rfl]
      refine ⟨Or.inl, fun h1 => h1.elim id fun h2 => ?_⟩
      have hd2 : d = 1 := le_antisymm hd1 (by by_contra hcon; nlinarith)
      rw [h11.1 (h11d.2 hd2), one_mul]
    · have hy' : 0 < y := lt_of_le_of_lt hx h
      rw [max_eq_right h.le, hd y x hy' hx h.le]
      refine ⟨Or.inr, fun h1 => h1.resolve_left fun h2 => ?_⟩
      nlinarith
  · rcases h with h | h
    · refine hc' x y ?_ hy h
      by_contra hcon
      have : x = 0 := le_antisymm (not_lt.1 hcon) hx
      subst this; simp only [mul_zero] at h; linarith
    · refine hd' y x ?_ hx h
      by_contra hcon
      have : y = 0 := le_antisymm (not_lt.1 hcon) hy
      subst this; simp only [mul_zero] at h; linarith

/-- With a large cost stopping is optimal even at even odds. -/
theorem valueFn_one_one_large (S : SignalPair M) {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    valueFn S γ 1 1 ≤ 1 := by
  have h0 : 0 ≤ γ := by linarith
  rw [valueFn_bellman S h0 zero_le_one zero_le_one]
  have := (contOp_isConeValue S (valueFn_isConeValue S h0)).upper 1 1 zero_le_one zero_le_one
  exact max_le (by simp) (by linarith)

/-- With a cost smaller than the gain in accuracy from one message, waiting is optimal at even
odds. -/
theorem valueFn_one_one_small (S : SignalPair M) {γ : ℝ} (h0 : 0 ≤ γ)
    (hγ : 2 * γ < ∫ m, max (S.dl m) (S.dr m) ∂S.ref - 1) : 1 < valueFn S γ 1 1 := by
  rw [valueFn_bellman S h0 zero_le_one zero_le_one]
  refine lt_max_of_lt_right ?_
  have hV := valueFn_isConeValue S h0
  have h1 : ∫ m, max (S.dl m) (S.dr m) ∂S.ref ≤ contOp S (valueFn S γ) 1 1 := by
    have := contOp_mono S isConeValue_max hV hV.lower zero_le_one zero_le_one
    simpa only [contOp, one_mul] using this
  linarith

end Strzalecki.ResponseTimes
