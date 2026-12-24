/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.Knockout

/-!
# A ring mechanism that balances the budget

Krishna, *Auction Theory*, §11.1.1 (p. 163).

The ring allocates the *ticket*, the right to represent it at the auction. The ticket is worth the
expected profit at the auction, `v(x) = E[max {x - P̂_I, 0}]`, to a member with value `x`
(`ticketValue`). The function `v` is zero for `x ≤ r` and strictly increasing above `r`, so that the
imputed values have an atom at zero if `r > 0`. Proposition 5.6 is stated in project 05 for
arbitrary laws and applies to the imputed values (`ticketEnv`).

* `claim_11_r_surplus`: selling the ticket by a second-price auction never gives a deficit.
* `claim_11_r`: there is a rule for the ticket and for payments among the members such that the
  payments add up to zero at every profile, the ticket goes to the member with the highest value, it
  is optimal to report truthfully and to bid one's value at the auction when one has the ticket, and
  every member is at every value at least as well off as without the ring.
* `claim_11_s`: truth-telling is not a dominant strategy in the mechanism that the proof of
  Proposition 5.6 constructs.

Proposition 5.6 yields `U_i ≥ 0`. That a member does not prefer the noncollusive auction needs an
additional argument, by the revenue equivalence principle.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The imputed value of the ticket -/

/-- Krishna, p. 163: the imputed value of the ticket for a member with value `x`: his expected
profit from participating in the main auction as the ring's representative. -/
noncomputable def ticketValue (D : ι → ValueDist) (C : Finset ι) (r x : ℝ) : ℝ :=
  ∫ y, max (x - topOr r (Finset.univ \ C) y) 0 ∂(Env.ofDists D).prior

theorem ticket_integrand_bounds (r x : ℝ) (hr : 0 ≤ r) (C : Finset ι) (y : ι → ℝ) :
    0 ≤ max (x - topOr r (Finset.univ \ C) y) 0 ∧
      max (x - topOr r (Finset.univ \ C) y) 0 ≤ max x 0 :=
  ⟨le_max_right _ _, max_le_max (by linarith [le_topOr r (Finset.univ \ C) y]) le_rfl⟩

theorem ticket_integrand_integrable (D : ι → ValueDist) (hr : 0 ≤ r) (C : Finset ι) (x : ℝ) :
    Integrable (fun y => max (x - topOr r (Finset.univ \ C) y) 0) (Env.ofDists D).prior := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine Integrable.of_bound (C := max x 0) ((measurable_const.sub
    (measurable_topOr _ _)).max measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h := ticket_integrand_bounds r x hr C y
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem ticketValue_nonneg (D : ι → ValueDist) (C : Finset ι) (r x : ℝ) :
    0 ≤ ticketValue D C r x := integral_nonneg fun _ => le_max_right _ _

theorem ticketValue_mono (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) :
    Monotone (ticketValue D C r) := fun x x' h =>
  integral_mono (ticket_integrand_integrable D hr C x) (ticket_integrand_integrable D hr C x')
    fun _ => max_le_max (by linarith) le_rfl

theorem ticketValue_le (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) (x : ℝ) :
    ticketValue D C r x ≤ max x 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine (integral_mono (ticket_integrand_integrable D hr C x) (integrable_const _)
    fun y => (ticket_integrand_bounds r x hr C y).2).trans ?_
  simp

/-- The ticket is worthless to a member with a value of at most `r`. -/
theorem ticketValue_eq_zero (D : ι → ValueDist) (C : Finset ι) {x : ℝ} (hx : x ≤ r) :
    ticketValue D C r x = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  exact max_eq_right (by linarith [le_topOr r (Finset.univ \ C) y])

/-- Above the reserve price the imputed value is strictly increasing in the value. -/
theorem ticketValue_strictMono (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) {x x' : ℝ}
    (hx' : r < x') (h : x < x') : ticketValue D C r x < ticketValue D C r x' := by
  refine integral_lt_of_measure_ne_zero (ticket_integrand_integrable D hr C x)
    (ticket_integrand_integrable D hr C x')
    (Filter.Eventually.of_forall fun _ => max_le_max (by linarith) le_rfl) fun h0 => ?_
  refine prior_box_ne_zero D (s := fun _ => Set.Iio x')
    (fun k => law_Iio_ne_zero (D k) (hr.trans_lt hx')) (measure_mono_null (fun y hy => ?_) h0)
  have h1 : topOr r (Finset.univ \ C) y < x' :=
    topOr_lt_iff.2 ⟨hx', fun k _ => hy k (Set.mem_univ k)⟩
  have h2 : max (x - topOr r (Finset.univ \ C) y) 0 < x' - topOr r (Finset.univ \ C) y :=
    max_lt (by linarith) (by linarith)
  exact h2.trans_le (le_max_left _ _)

/-- **p. 163** (Krishna): the ticket has a positive imputed value for a member with a value above
the reserve price. (For a value of at most `r` it is `0`, so the text's "each ring member" is not
quite right.) -/
theorem ticketValue_pos_iff (D : ι → ValueDist) (C : Finset ι) (hr : 0 ≤ r) {x : ℝ} :
    0 < ticketValue D C r x ↔ r < x := by
  refine ⟨fun h => not_le.1 fun h' => h.ne' (ticketValue_eq_zero D C h'), fun h => ?_⟩
  rw [← ticketValue_eq_zero D C (le_refl r)]
  exact ticketValue_strictMono D C hr h h

/-- In an all-inclusive ring the ticket is worth `max {x - r, 0}`. -/
theorem ticketValue_univ (D : ι → ValueDist) (r x : ℝ) :
    ticketValue D Finset.univ r x = max (x - r) 0 := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  simp [ticketValue, topOr_empty]

/-! ### Independence of members and outsiders -/

/-- The members' values and the outsiders' values are independent draws. -/
theorem measurePreserving_split (D : ι → ValueDist) (C : Finset ι) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ C))
      (Env.ofDists D).prior ((Measure.pi fun k : {k // k ∈ C} => (D k).law).prod
        (Measure.pi fun k : {k // k ∉ C} => (D k).law)) := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  convert measurePreserving_piEquivPiSubtypeProd (fun i => (D i).law) (· ∈ C)
  rfl

omit [DecidableEq ι] in
/-- A function of the members' values and a function of the outsiders' values are independent. -/
theorem integral_members_outsiders (D : ι → ValueDist) (C : Finset ι) {f g : (ι → ℝ) → ℝ}
    (hf : ∀ y y' : ι → ℝ, (∀ k ∈ C, y k = y' k) → f y = f y')
    (hg : ∀ y y' : ι → ℝ, (∀ k, k ∉ C → y k = y' k) → g y = g y') :
    ∫ y, f y * g y ∂(Env.ofDists D).prior =
      (∫ y, f y ∂(Env.ofDists D).prior) * ∫ y, g y ∂(Env.ofDists D).prior := by
  classical
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ C)
  have he := measurePreserving_split D C
  let f' : ({k // k ∈ C} → ℝ) → ℝ := fun a => f fun k => if h : k ∈ C then a ⟨k, h⟩ else 0
  let g' : ({k // k ∉ C} → ℝ) → ℝ := fun a => g fun k => if h : k ∈ C then 0 else a ⟨k, h⟩
  have hf' : ∀ y, f y = f' (e y).1 := fun y => hf _ _ fun k hk => by
    simp only [hk, ↓reduceDIte]; rfl
  have hg' : ∀ y, g y = g' (e y).2 := fun y => hg _ _ fun k hk => by
    simp only [hk, ↓reduceDIte]; rfl
  have key : ∀ (F : ({k // k ∈ C} → ℝ) → ℝ) (G : ({k // k ∉ C} → ℝ) → ℝ),
      ∫ y, F (e y).1 * G (e y).2 ∂(Env.ofDists D).prior =
        (∫ a, F a ∂(Measure.pi fun k : {k // k ∈ C} => (D k).law)) *
          ∫ a, G a ∂(Measure.pi fun k : {k // k ∉ C} => (D k).law) := fun F G => by
    rw [← integral_prod_mul]
    exact he.integral_comp' (g := fun p => F p.1 * G p.2)
  have h2 := key f' g'
  have h3 := key f' fun _ => 1
  have h4 := key (fun _ => 1) g'
  simp only [mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at h3 h4
  simp only [hf', hg']
  rw [h2, h3, h4]

/-! ### The market for the ticket -/

/-- The environment in which the ticket is allocated: the members' imputed values, with the laws
that they inherit from the values. Every nonnegative number is admitted as a type. -/
noncomputable def ticketEnv (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (hr : 0 ≤ r) :
    Env {k // k ∈ C} where
  lo _ := 0
  X _ := Set.Ici 0
  μ k := (D k).law.map (ticketValue D C r)
  prob k := by
    have := (D k).isProbabilityMeasure_law
    exact (Measure.isProbabilityMeasure_map_iff
      (ticketValue_mono D C hr).measurable.aemeasurable).2 inferInstance
  ordConnected _ := Set.ordConnected_Ici
  isLeast _ := isLeast_Ici
  carried k := (ae_map_iff (ticketValue_mono D C hr).measurable.aemeasurable
    measurableSet_Ici).2 (Filter.Eventually.of_forall fun x => ticketValue_nonneg D C r x)

/-- The members' imputed values at the values `y`. -/
noncomputable def imputed (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (y : ι → ℝ) :
    {k // k ∈ C} → ℝ := fun k => ticketValue D C r (y k)

theorem imputed_isProfile (D : ι → ValueDist) (hr : 0 ≤ r) (y : ι → ℝ) :
    (ticketEnv D C r hr).IsProfile (imputed D C r y) := fun k => ticketValue_nonneg D C r (y k)

theorem imputed_update (D : ι → ValueDist) (y : ι → ℝ) (i : {k // k ∈ C}) (z : ℝ) :
    imputed D C r (Function.update y i z) =
      Function.update (imputed D C r y) i (ticketValue D C r z) := by
  funext k
  by_cases h : k = i
  · subst h; simp [imputed]
  · have h' : (k : ι) ≠ i := fun e => h (Subtype.ext e)
    simp only [imputed, Function.update_of_ne h, Function.update_of_ne h']

theorem measurePreserving_imputed (D : ι → ValueDist) (hr : 0 ≤ r) :
    MeasurePreserving (imputed D C r) (Env.ofDists D).prior (ticketEnv D C r hr).prior := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have := (ticketEnv D C r hr).prob
  have he := measurePreserving_split D C
  have h2 := measurePreserving_fst.comp he
  have h3 := measurePreserving_pi (fun k : {k // k ∈ C} => (D k).law) (ticketEnv D C r hr).μ
    (f := fun _ => ticketValue D C r) fun k =>
      ⟨(ticketValue_mono D C hr).measurable, rfl⟩
  exact h3.comp h2

theorem ticketEnv_finiteMeans {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (C : Finset ι) (hr : 0 ≤ r) : (ticketEnv D C r hr).FiniteMeans := fun k => by
  refine (integrable_map_measure aestronglyMeasurable_id
    (ticketValue_mono D C hr).measurable.aemeasurable).2 ?_
  refine Integrable.mono' (hD k).abs (ticketValue_mono D C hr).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖ticketValue D C r x‖ ≤ |x|
  rw [Real.norm_eq_abs, abs_of_nonneg (ticketValue_nonneg D C r x)]
  exact (ticketValue_le D C hr x).trans (max_le (le_abs_self _) (abs_nonneg _))

/-- **p. 163** (Krishna): if the centre sells the ticket by a second-price auction, the member with
the highest imputed value pays the second-highest imputed value, and the centre never has a
deficit. (The surplus is positive iff two members have values above `r`.) -/
theorem claim_11_r_surplus (D : ι → ValueDist) (hr : 0 ≤ r) (h2 : ∃ i ∈ C, ∃ j ∈ C, i ≠ j)
    (y : ι → ℝ) :
    revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) =
        orderStat 2 (imputed D C r y) ∧
      0 ≤ revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) ∧
      ((∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ r < y i ∧ r < y j) ↔
        0 < revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y)) := by
  obtain ⟨i, hi, j, hj, hij⟩ := h2
  have : Nontrivial {k // k ∈ C} := ⟨⟨i, hi⟩, ⟨j, hj⟩, fun e => hij (congrArg Subtype.val e)⟩
  have hc : 2 ≤ Fintype.card {k // k ∈ C} := Fintype.one_lt_card
  have h1 : revenueAt (secondPriceDirect {k // k ∈ C} 0) (imputed D C r y) =
      orderStat 2 (imputed D C r y) :=
    secondPrice_revenueAt _ fun k => ticketValue_nonneg D C r (y k)
  have h3 : 0 ≤ orderStat 2 (imputed D C r y) := by
    obtain ⟨k, hk⟩ := exists_orderStat_eq (k := 2) (by norm_num) hc (imputed D C r y)
    rw [hk]; exact ticketValue_nonneg D C r (y k)
  refine ⟨h1, h1 ▸ h3, ?_⟩
  rw [h1, ← not_le, orderStat_le_iff (by norm_num) hc, not_lt, Nat.succ_le_iff,
    Finset.one_lt_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, imputed, ticketValue_pos_iff D C hr]
  constructor
  · rintro ⟨a, ha, b, hb, hab, h4, h5⟩
    exact ⟨⟨a, ha⟩, h4, ⟨b, hb⟩, h5, fun e => hab (congrArg Subtype.val e)⟩
  · rintro ⟨a, h4, b, h5, hab⟩
    exact ⟨a, a.2, b, b.2, fun e => hab (Subtype.ext e), h4, h5⟩

/-! ### The game with the ticket -/

/-- The expected payoff of member `i` with value `x` who reports `z` to the centre and bids `b` at
the auction if he gets the ticket, when the other members report truthfully and the outsiders bid
their values. The ticket goes to member `i` with probability `K.Q w i` and he pays `K.M w i` to the
other members, where `w` are the imputed values of the reports. -/
noncomputable def ticketPayoff (D : ι → ValueDist) (C : Finset ι) (r : ℝ)
    (K : DirectMechanism {k // k ∈ C}) (i : {k // k ∈ C}) (x z b : ℝ) : ℝ :=
  ∫ y, (K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x -
    K.M (imputed D C r (Function.update y i z)) i) ∂(Env.ofDists D).prior

theorem expected_auction_payoff [Nontrivial ι] (D : ι → ValueDist) {i : ι}
    (hi : i ∈ C) (x b : ℝ) :
    Integrable (fun y => (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x)
        (Env.ofDists D).prior ∧
      ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x
        ∂(Env.ofDists D).prior ≤ ticketValue D C r x ∧
      ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x
        ∂(Env.ofDists D).prior = ticketValue D C r x := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hI : ∀ b, Integrable (fun y => (secondPrice ι r).payoff
      (ringBids r C i (Function.update y i b)) i x) (Env.ofDists D).prior := fun b => by
    refine Integrable.of_bound (C := |x| + (|r| + |b|)) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (((secondPrice_isMeasurable r).payoff i).comp (((measurable_ringBids r C i).comp
        measurable_update_left).prodMk measurable_const)).aestronglyMeasurable
    · have h := abs_secondPrice_payoff_le r (ringBids r C i (Function.update y i b)) i x
      rwa [ringBids_self, Function.update_self] at h
  have h1 : ∀ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x =
      max (x - topOr r (Finset.univ \ C) y) 0 := fun y => by
    have h := payoff_truthful r (ringBids r C i (Function.update y i x)) i
    rwa [ringBids_self, Function.update_self, claim_11_b_member hi,
      topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hi] at h
  have h2 : ∀ (y : ι → ℝ) (b : ℝ), ringBids r C i (Function.update y i b) =
      Function.update (ringBids r C i y) i b := fun y b => by
    funext j
    by_cases hj : j = i
    · subst hj; simp [ringBids]
    · simp only [ringBids, Function.update_of_ne hj]
  refine ⟨hI b, ?_, integral_congr_ae (Filter.Eventually.of_forall h1)⟩
  rw [ticketValue]
  simp only [← h1]
  refine integral_mono (hI b) (hI x) fun y => ?_
  change (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x ≤
    (secondPrice ι r).payoff (ringBids r C i (Function.update y i x)) i x
  rw [h2, h2]
  exact secondPrice_payoff_le_self r _ i x b

/-- The payoff in the game with the ticket is the payoff in the market for the ticket, with the
expected profit from the bid `b` in place of the imputed value. -/
theorem ticketPayoff_eq [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hK : K.IsRegular (ticketEnv D C r hr))
    (i : {k // k ∈ C}) (x z b : ℝ) :
    ticketPayoff D C r K i x z b = K.q (ticketEnv D C r hr) i (ticketValue D C r z) *
        ∫ y, (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x
          ∂(Env.ofDists D).prior - K.m (ticketEnv D C r hr) i (ticketValue D C r z) := by
  have hp := measurePreserving_imputed (C := C) D hr
  have hz : ticketValue D C r z ∈ (ticketEnv D C r hr).X i := ticketValue_nonneg D C r z
  have h1 := hp.integrable_comp_of_integrable (hK.allocInt i _ hz)
  have h2 := hp.integrable_comp_of_integrable (hK.payInt i _ hz)
  have h3 : ∫ y, K.Q (imputed D C r (Function.update y i z)) i ∂(Env.ofDists D).prior =
      K.q (ticketEnv D C r hr) i (ticketValue D C r z) := by
    simp only [imputed_update]
    have h := integral_map (μ := (Env.ofDists D).prior) hp.measurable.aemeasurable
      (f := fun w => K.Q (Function.update w i (ticketValue D C r z)) i)
      (by rw [hp.map_eq]; exact (hK.allocInt i _ hz).aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have h4 : ∫ y, K.M (imputed D C r (Function.update y i z)) i ∂(Env.ofDists D).prior =
      K.m (ticketEnv D C r hr) i (ticketValue D C r z) := by
    simp only [imputed_update]
    have h := integral_map (μ := (Env.ofDists D).prior) hp.measurable.aemeasurable
      (f := fun w => K.M (Function.update w i (ticketValue D C r z)) i)
      (by rw [hp.map_eq]; exact (hK.payInt i _ hz).aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have hf : ∀ y y' : ι → ℝ, (∀ k ∈ C, y k = y' k) →
      K.Q (imputed D C r (Function.update y i z)) i =
        K.Q (imputed D C r (Function.update y' i z)) i := fun y y' h => by
    have : imputed D C r y = imputed D C r y' := funext fun k => by
      simp only [imputed, h k k.2]
    rw [imputed_update, imputed_update, this]
  have hg : ∀ y y' : ι → ℝ, (∀ k, k ∉ C → y k = y' k) →
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x =
        (secondPrice ι r).payoff (ringBids r C i (Function.update y' i b)) i x :=
    fun y y' h => by
      have : ringBids r C i (Function.update y i b) = ringBids r C i (Function.update y' i b) := by
        funext j
        by_cases hj : j ∈ C
        · by_cases hji : j = i
          · rw [hji]; simp [ringBids]
          · rw [ringBids_of_ne hj hji, ringBids_of_ne hj hji]
        · have hji : j ≠ i := fun e => hj (e ▸ i.2)
          rw [ringBids_of_notMem hj, ringBids_of_notMem hj, Function.update_of_ne hji,
            Function.update_of_ne hji, h j hj]
      rw [this]
  have h5 := integral_members_outsiders D C hf hg
  have hA := (expected_auction_payoff (r := r) D i.2 x b).1
  have h6 : Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payoff (ringBids r C i (Function.update y i b)) i x)
      (Env.ofDists D).prior := by
    simp only [imputed_update]
    -- the auction profit is bounded
    refine h1.mul_bdd (c := |x| + (|r| + |b|)) hA.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have h := abs_secondPrice_payoff_le r (ringBids r C i (Function.update y i b)) i x
    rwa [ringBids_self, Function.update_self] at h
  rw [ticketPayoff, integral_sub h6 (by simp only [imputed_update]; exact h2), h5, h3, h4]

/-- When a member's value is above `r` and above the values of all other members, an efficient rule
gives him the ticket. -/
theorem ticket_to_highest (D : ι → ValueDist) (hr : 0 ≤ r) {Q : ({k // k ∈ C} → ℝ) → _ → ℝ}
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) Q) {y : ι → ℝ}
    {m : {k // k ∈ C}} (hm : r < y m) (hmax : ∀ k ∈ C, k ≠ m → y k < y m) :
    Q (imputed D C r y) m = 1 ∧ ∀ k, k ≠ m → Q (imputed D C r y) k = 0 :=
  claim_5_efficient_unique hQ (imputed_isProfile D hr y) ((ticketValue_pos_iff D C hr).2 hm)
    fun k hk => ticketValue_strictMono D C hr hm (hmax k k.2 fun e => hk (Subtype.ext e))

/-- With an efficient rule for the ticket the members' probabilities of getting the object are those
of the noncollusive auction, except perhaps at the value `r`. -/
theorem ticket_q_eq [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}}
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K.Q)
    (i : {k // k ∈ C}) {z : ℝ} (hz : z ≠ r) :
    ∀ᵐ y ∂(Env.ofDists D).prior, K.Q (imputed D C r (Function.update y i z)) i *
        winProb r (ringBids r C i (Function.update y i z)) i =
      (secondPriceDirect ι r).Q (Function.update y i z) i := by
  filter_upwards [ae_ne_value D z, ae_no_ties D] with y hy hy'
  set x := Function.update y i z with hx
  have hxi : x i = z := by simp [hx]
  have hne : ∀ j k, j ≠ k → x j ≠ x k := fun j k hjk => by
    by_cases hj : j = i
    · subst hj; rw [hxi, hx, Function.update_of_ne hjk.symm]; exact (hy k).symm
    · by_cases hk : k = i
      · subst hk; rw [hxi, hx, Function.update_of_ne hj]; exact hy j
      · rw [hx, Function.update_of_ne hj, Function.update_of_ne hk]; exact hy' j k hjk
  have hcoll := (collusive_of_no_tie (C := C) ⟨i, i.2⟩ r fun j hj => hne j i hj).1
  rw [← hcoll]
  change _ = ∑ k ∈ C, repChance C x k * winProb r (ringBids r C k x) i
  rw [Finset.sum_eq_single_of_mem (i : ι) i.2 fun k _ hk => by
    rw [winProb_of_lt_reserve (by rw [ringBids_of_ne i.2 hk.symm]; linarith), mul_zero]]
  by_cases hzr : z < r
  · rw [winProb_of_lt_reserve (by rwa [ringBids_self, hxi]), mul_zero, mul_zero]
  have hzr' : r < z := lt_of_le_of_ne (not_lt.1 hzr) hz.symm
  congr 1
  obtain ⟨m, hm⟩ := ringTop_nonempty ⟨(i : ι), i.2⟩ x
  obtain ⟨hmC, hmm⟩ := mem_ringTop.1 hm
  have hmax : ∀ k ∈ C, k ≠ m → x k < x m := fun k hk hkm => lt_of_le_of_ne (hmm k hk) (hne k m hkm)
  have hmr : r < x m := hzr'.trans_le (hxi ▸ hmm i i.2)
  have h1 := ticket_to_highest D hr hQ (m := ⟨m, hmC⟩) hmr hmax
  by_cases him : (i : ι) = m
  · have him' : i = ⟨m, hmC⟩ := Subtype.ext him
    rw [him', h1.1]
    exact (repChance_of_forall_lt hmC hmax).symm
  · rw [h1.2 i fun e => him (congrArg Subtype.val e), repChance_of_notMem fun h2 => ?_]
    exact absurd ((mem_ringTop.1 h2).2 m hmC) (not_le.2 (hmax i i.2 him))

/-- The payment in a second-price auction is at most the bid. -/
theorem abs_secondPrice_payment_le (hr : 0 ≤ r) (b : ι → ℝ) (i : ι) :
    |(secondPrice ι r).payment b i| ≤ |b i| := by
  have h : 0 ≤ (secondPrice ι r).payment b i ∧
      (secondPrice ι r).payment b i ≤ winProb r b i * b i := secondPriceDirect_M_mem hr b i
  rw [abs_of_nonneg h.1]
  refine h.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)

/-- The expected quantities of a member who reports and bids `z` exist. -/
theorem ticket_integrable [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hreg : K.IsRegular (ticketEnv D C r hr))
    (i : {k // k ∈ C}) (z : ℝ) :
    Integrable (fun y => K.M (imputed D C r (Function.update y i z)) i) (Env.ofDists D).prior ∧
      Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
        winProb r (ringBids r C i (Function.update y i z)) i) (Env.ofDists D).prior ∧
      Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i *
        (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i)
        (Env.ofDists D).prior := by
  have hp := measurePreserving_imputed (C := C) D hr
  have hz : ticketValue D C r z ∈ (ticketEnv D C r hr).X i := ticketValue_nonneg D C r z
  have h1 := hp.integrable_comp_of_integrable (hreg.allocInt i _ hz)
  have h2 := hp.integrable_comp_of_integrable (hreg.payInt i _ hz)
  have hmeas : Measurable fun y : ι → ℝ => ringBids r C i (Function.update y i z) :=
    (measurable_ringBids r C i).comp measurable_update_left
  have h3 : Integrable (fun y => K.Q (imputed D C r (Function.update y i z)) i)
      (Env.ofDists D).prior := by simp only [imputed_update]; exact h1
  have h4 : Measurable fun y : ι → ℝ => winProb r (ringBids r C i (Function.update y i z)) i := by
    have h := (measurable_winProb r (i : ι)).comp hmeas
    exact h
  have h5 : Measurable fun y : ι → ℝ =>
      (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i :=
    ((secondPrice_isMeasurable r).payment (i : ι)).comp hmeas
  have h6 : ∀ y : ι → ℝ, ‖winProb r (ringBids r C i (Function.update y i z)) i‖ ≤ 1 :=
    fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _
  have h7 : ∀ y : ι → ℝ,
      ‖(secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i‖ ≤ |z| := fun y => by
    have h := abs_secondPrice_payment_le hr (ringBids r C i (Function.update y i z)) i
    rwa [ringBids_self, Function.update_self] at h
  refine ⟨by simp only [imputed_update]; exact h2,
    h3.mul_bdd h4.aestronglyMeasurable (Filter.Eventually.of_forall h6),
    h3.mul_bdd h5.aestronglyMeasurable (Filter.Eventually.of_forall h7)⟩

/-- The payoff from the report `z` followed by the bid `z` is linear in the value, with the same
slope as in the noncollusive auction, except perhaps for `z = r`. -/
theorem ticketPayoff_linear [Nontrivial ι] (D : ι → ValueDist) (hr : 0 ≤ r)
    {K : DirectMechanism {k // k ∈ C}} (hreg : K.IsRegular (ticketEnv D C r hr))
    (hQ : IsEfficientRule (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K.Q)
    (i : {k // k ∈ C}) : ∃ q m : ℝ → ℝ,
      (∀ x z, ticketPayoff D C r K i x z z = q z * x - m z) ∧
      ∀ z, z ≠ r → q z = (secondPriceDirect ι r).q (Env.ofDists D) i z := by
  refine ⟨fun z => ∫ y, K.Q (imputed D C r (Function.update y i z)) i *
      winProb r (ringBids r C i (Function.update y i z)) i ∂(Env.ofDists D).prior,
    fun z => ∫ y, (K.Q (imputed D C r (Function.update y i z)) i *
      (secondPrice ι r).payment (ringBids r C i (Function.update y i z)) i +
        K.M (imputed D C r (Function.update y i z)) i) ∂(Env.ofDists D).prior,
    fun x z => ?_, fun z hz => integral_congr_ae (ticket_q_eq D hr hQ i hz)⟩
  obtain ⟨hM, hq, hm⟩ := ticket_integrable D hr hreg i z
  have hres : (secondPrice ι r).reserve = r := rfl
  have h2 := integral_sub (hq.mul_const x) (hm.add hM)
  rw [integral_mul_const] at h2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h2
  simp only [Format.payoff_eq, hres, Pi.add_apply]
  ring

/-- **p. 163** (Krishna): efficient collusion without outside financing. For every ring `C`, with
asymmetric values that have finite means and any reserve price `r ≥ 0`, there are a rule for the
ticket and payments among the members, depending on the reported values through the imputed values,
such that

* *balanced budget*: the payments add up to zero at every profile of reports;
* *efficient*: if the highest value in the ring is above `r` and unique, that member gets the
  ticket;
* *incentive compatible*: for a member with value `x`, reporting `x` and bidding `x` at the auction
  is optimal among all reports `z` and bids `b`;
* *individually rational*: the expected payoff is nonnegative and at least the noncollusive one, at
  every value.

Proposition 5.6 is applied to the imputed values. -/
theorem claim_11_r [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ K : DirectMechanism {k // k ∈ C},
      IsBalancedMechanism (ticketEnv D C r hr) (saleAlloc {k // k ∈ C}) K ∧
      (∀ y, ∑ i, K.M (imputed D C r y) i = 0) ∧
      (∀ (y : ι → ℝ) (m : {k // k ∈ C}), r < y m → (∀ k ∈ C, k ≠ m → y k < y m) →
        K.Q (imputed D C r y) m = 1) ∧
      (∀ (i : {k // k ∈ C}) (x z b : ℝ),
        ticketPayoff D C r K i x z b ≤ ticketPayoff D C r K i x x x) ∧
      ∀ i : {k // k ∈ C}, ∀ x ∈ closedSupport (D i).ω, 0 ≤ ticketPayoff D C r K i x x x ∧
        (secondPriceDirect ι r).payoff (Env.ofDists D) i x ≤ ticketPayoff D C r K i x x x := by
  have : Nonempty {k // k ∈ C} := hC.to_subtype
  obtain ⟨K, hK⟩ := claim_5_auction_balanced (E := ticketEnv D C r hr)
    (ticketEnv_finiteMeans hD C hr) fun _ => rfl
  have hreg := hK.regular
  have hv : ∀ x, ticketValue D C r x ∈ Set.Ici (0 : ℝ) := ticketValue_nonneg D C r
  -- the payoff of an honest member is his payoff in the market for the ticket
  have hU : ∀ i x, ticketPayoff D C r K i x x x =
      K.payoff (ticketEnv D C r hr) i (ticketValue D C r x) := fun i x => by
    rw [ticketPayoff_eq D hr hreg, (expected_auction_payoff (r := r) D i.2 x x).2.2,
      DirectMechanism.payoff_eq hreg (hv x)]
  have hIC : ∀ i x z b, ticketPayoff D C r K i x z b ≤ ticketPayoff D C r K i x x x :=
    fun i x z b => by
      have h1 := hK.ic i _ (hv x) _ (hv z)
      rw [DirectMechanism.equation_5_3 hreg _ (hv z)] at h1
      rw [hU, ticketPayoff_eq D hr hreg]
      have h2 : 0 ≤ K.q (ticketEnv D C r hr) i (ticketValue D C r z) :=
        DirectMechanism.q_nonneg (fun w hw => (hK.efficient.mem w hw).1 i) (hv z)
      have h3 := mul_le_mul_of_nonneg_left (expected_auction_payoff (r := r) D i.2 x b).2.1 h2
      linarith
  refine ⟨K, hK, fun y => hK.balanced _ (imputed_isProfile D hr y),
    fun y m hm hmax => (ticket_to_highest D hr hK.efficient hm hmax).1, hIC, fun i x hx => ?_⟩
  have h0 : ∀ x, 0 ≤ ticketPayoff D C r K i x x x := fun x => by
    rw [hU]; exact hK.ir i _ (hv x)
  refine ⟨h0 x, ?_⟩
  -- comparison with the noncollusive auction by the payoff formula (5.7)
  obtain ⟨q, m, hW, hqq⟩ := ticketPayoff_linear D hr hreg hK.efficient i
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have hxE : x ∈ (Env.ofDists D).X i := hx
  have h0E : (0 : ℝ) ∈ (Env.ofDists D).X i := (Env.ofDists D).lo_mem i
  have hsub := (Env.ofDists D).Icc_subset h0E hxE
  have hlin : MWG.MechanismDesign.LinearIC q (fun z => -m z) 0 x := fun a _ z _ => by
    have h1 := hIC i a z z
    rw [hW, hW] at h1
    linarith
  have h1 := (MWG.MechanismDesign.linearIC_iff.1 hlin).2 x ⟨hx.1, le_rfl⟩
  have h2 := DirectMechanism.equation_5_7 hadm.regular hadm.ic hxE
  have h3 : ∫ t in (0 : ℝ)..x, q t =
      ∫ t in (0 : ℝ)..x, (secondPriceDirect ι r).q (Env.ofDists D) i t := by
    refine intervalIntegral.integral_congr_ae ?_
    exact (Measure.ae_ne volume r).mono fun t ht _ => hqq t ht
  have h4 : (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 = 0 :=
    noncollusive_payoff_zero hr D i
  change _ = (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 + ∫ t in (0 : ℝ)..x, _ at h2
  have h5 := h0 0
  rw [hW] at h5 ⊢
  rw [h2, h4, ← h3]
  linarith

/-! ### Truth-telling is not dominant -/

/-- **p. 163** (Krishna): the balanced budget mechanism of Proposition 5.6 is incentive compatible,
but truth-telling is not a dominant strategy. The mechanism that the proof constructs has the AGV
payments (5.23) minus constants `d_i`. Take two bidders with values uniform on `[0, 1]`, both in the
ring, and no reserve price, so that the imputed value of the ticket is the value itself. If the
second member reports `1`, a member with value `1/2` does better by reporting `0` than by telling
the truth. -/
theorem claim_11_s (d : Fin 2 → ℝ) :
    (∀ x, 0 ≤ x → ticketValue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ 0 x =
        x) ∧
      (winProb 0 (Function.update ![0, 1] 0 (1 / 2)) (0 : Fin 2)) * (1 / 2) -
          ((agv uniformPair fun x i => winProb 0 x i).M
            (Function.update ![0, 1] 0 (1 / 2)) 0 - d 0) <
        (winProb 0 (Function.update ![0, 1] 0 0) (0 : Fin 2)) * (1 / 2) -
          ((agv uniformPair fun x i => winProb 0 x i).M (Function.update ![0, 1] 0 0) 0 - d 0) := by
  refine ⟨fun x hx => by rw [ticketValue_univ, sub_zero, max_eq_left hx], ?_⟩
  -- the expected welfare of the other member
  have hex : ∀ z ∈ Set.Ico (0 : ℝ) 1, expOthers uniformPair (fun x i => winProb 0 x i) 0 z =
      (1 - z ^ 2) / 2 := fun z hz => by
    have h1 := (integral_pick (0 : Fin 2) (z := z) (w := z) ⟨hz.1, hz.2.le⟩
      (fun t _ => Iff.rfl) 0 0 0 1).2
    have h2 : expOthers uniformPair (fun x i => winProb 0 x i) 0 z =
        ∫ y, (pick (Function.update y (0 : Fin 2) z) 0 * (0 + 0 * y (Fin.rev 0)) +
          (1 - pick (Function.update y (0 : Fin 2) z) 0) * (0 + 1 * y (Fin.rev 0)))
          ∂uniformPair.prior := by
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_value (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) z,
        ae_open_values fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos] with y hy h0
      have hrev : (Fin.rev 0 : Fin 2) = 1 := rfl
      have h3 : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
      have h4 : Function.update y 0 z 1 = y 1 := Function.update_of_ne (by simp) _ _
      simp only [welfareOthers, h3, Finset.sum_singleton, h4, pick, hrev, Function.update_self]
      rcases lt_or_gt_of_ne (hy 1) with h | h
      · rw [winProb_of_lt (j := 0) (by rw [h4, Function.update_self]; exact h)]
        simp only [h, ↓reduceIte]; ring
      · rw [winProb_of_forall_lt (by rw [h4]; exact (h0 1).1.le) fun j hj => by
          have : j = 0 := by omega
          rw [this, h4, Function.update_self]; exact h]
        simp only [h, not_lt.2 h.le, ↓reduceIte]; ring
    rw [h2, h1]; ring
  have hw : ∀ z : ℝ, z < 1 → winProb 0 (Function.update ![0, 1] 0 z) (0 : Fin 2) = 0 :=
    fun z hz => winProb_of_lt (j := 1) (by simpa using hz)
  rw [hw _ (by norm_num), hw _ (by norm_num), agv_M_update, agv_M_update,
    hex _ (by norm_num), hex _ (by norm_num)]
  norm_num

end Krishna.BiddingRings
