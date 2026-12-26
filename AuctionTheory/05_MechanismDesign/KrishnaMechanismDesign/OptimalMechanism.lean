/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.EnvelopePayments
import KrishnaMechanismDesign.ExpectedRevenue

/-!
# The optimal mechanism

Krishna, *Auction Theory*, §5.2.2 (pp. 68-70).

* `IsOptimalAllocation`: the allocation rule (5.14). Ties between maximal virtual valuations may be
  broken in any measurable way.
* `threshold D x i`: the book's `y_i(x_{-i})`, the smallest value with which buyer `i` wins against
  `x_{-i}`; `equation_5_14_threshold`, `claim_5_integral`, `claim_5_payment`.
* `IsMyerson D K`: the mechanism of Proposition 5.3. `proposition_5_3`: it is optimal among all
  incentive compatible and individually rational direct mechanisms, and its expected revenue is
  (5.16). `proposition_5_3_mechanisms`: it is optimal among all equilibria of all mechanisms.
* `virtualAuction D`: a concrete optimal mechanism with uniform tie-breaking.
* `isOptimal_iff`: a characterisation of all optimal mechanisms.

At the value `0` the virtual valuation is not determined, because the density there is arbitrary.
The convention is that a buyer with the value `0` neither gets the object nor pays.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-- **(5.14)** (Krishna, p. 69): the allocation rule of the optimal mechanism. A buyer gets the
object with positive probability only if his virtual valuation is maximal and nonnegative, and the
object is sold if some virtual valuation is positive. (The second condition is implicit in the
text.) Nothing is required about the way in which ties are broken. -/
structure IsOptimalAllocation (D : ι → ValueDist) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  feasible : ∀ x, (Env.ofDists D).IsProfile x → Q x ∈ saleAlloc ι
  win : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i, 0 < Q x i →
    0 ≤ virtualValue (D i) (x i) ∧
      ∀ j, virtualValue (D j) (x j) ≤ virtualValue (D i) (x i)
  sold : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → (∃ i, 0 < virtualValue (D i) (x i)) →
    ∑ i, Q x i = 1
  zero : ∀ x, (Env.ofDists D).IsProfile x → ∀ i, x i = 0 → Q x i = 0

variable {D : ι → ValueDist} {Q : (ι → ℝ) → ι → ℝ}

/-- **p. 69** (Krishna): the rule (5.14) maximises the expression (5.13) at every point. -/
theorem IsOptimalAllocation.sum_eq (hQ : IsOptimalAllocation D Q) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    ∑ i, virtualValue (D i) (x i) * Q x i = maxVirtual D x := by
  have hf := hQ.feasible x (isProfile_of_posSupport hx)
  have h1 : ∀ i, virtualValue (D i) (x i) * Q x i = maxVirtual D x * Q x i := fun i => by
    rcases (hf.1 i).eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · obtain ⟨h0, hj⟩ := hQ.win x hx i h
      rw [le_antisymm (maxVirtual_le h0 hj) (le_maxVirtual D x i)]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  by_cases h : ∃ i, 0 < virtualValue (D i) (x i)
  · rw [hQ.sold x hx h, mul_one]
  · push Not at h
    rw [le_antisymm (maxVirtual_le le_rfl h) (maxVirtual_nonneg D x), zero_mul]

/-! ### Another form of the revenue bound -/

variable [DecidableEq ι]

/-- An admissible mechanism with the allocation rule (5.14) and `m_i(0) = 0` has the expected
revenue (5.16). -/
theorem revenue_eq_of_allocation {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hK : Admissible D K)
    (hQ : IsOptimalAllocation D K.Q) (h0 : ∀ i, K.m (Env.ofDists D) i 0 = 0) :
    K.revenue (Env.ofDists D) = ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
  rw [equation_5_12 hD hK.regular hK.measurable hK.feasible hK.ic,
    Finset.sum_eq_zero fun i _ => h0 i, zero_add]
  exact integral_congr_ae ((ae_posSupport D).mono fun x hx => hQ.sum_eq hx)

theorem isOptimal_of_allocation {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hK : Admissible D K)
    (hQ : IsOptimalAllocation D K.Q) (h0 : ∀ i, K.m (Env.ofDists D) i 0 = 0) : IsOptimal D K :=
  ⟨hK, fun K' hK' => by
    rw [revenue_eq_of_allocation hD hK hQ h0]
    exact revenue_le hD hK'⟩

/-! ### Monotonicity -/

omit [Fintype ι] in
theorem posSupport_update {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) {i : ι} {z : ℝ}
    (hz : z ∈ posSupport (D i).ω) (j : ι) : Function.update x i z j ∈ posSupport (D j).ω := by
  by_cases h : j = i
  · subst h; simpa using hz
  · simpa [h] using hx j

omit [DecidableEq ι] in
/-- If buyer `i`'s virtual valuation is positive and larger than all the others, buyer `i` gets the
object. -/
theorem IsOptimalAllocation.eq_one (hQ : IsOptimalAllocation D Q) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) {i : ι} (h0 : 0 < virtualValue (D i) (x i))
    (h : ∀ j, j ≠ i → virtualValue (D j) (x j) < virtualValue (D i) (x i)) : Q x i = 1 := by
  have hf := hQ.feasible x (isProfile_of_posSupport hx)
  rw [← hQ.sold x hx ⟨i, h0⟩]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).symm
  by_contra hne
  exact absurd ((hQ.win x hx j (lt_of_le_of_ne (hf.1 j) (Ne.symm hne))).2 i) (not_le.2 (h j hj))

/-- **p. 69** (Krishna): in the regular case `Q_i(z_i, x_{-i}) ≤ Q_i(x_i, x_{-i})` for
`z_i < x_i`. -/
theorem IsOptimalAllocation.isMonotoneRule (hQ : IsOptimalAllocation D Q)
    (hR : ∀ i, Regular (D i)) : IsMonotoneRule (Env.ofDists D) Q := by
  refine ⟨hQ.meas, fun x hx i => ⟨(hQ.feasible x hx).1 i, saleAlloc_le_one (hQ.feasible x hx) i⟩,
    fun i => ?_⟩
  filter_upwards [ae_posSupport D] with y hy
  intro z hz x hx hzx
  have hf : ∀ {t}, t ∈ (Env.ofDists D).X i → Q (Function.update y i t) ∈ saleAlloc ι :=
    fun ht => hQ.feasible _ (Env.isProfile_update (isProfile_of_posSupport hy) ht)
  change Q _ i ≤ Q _ i
  rcases hzx.eq_or_lt with h | hlt
  · rw [h]
  rcases ((hf hz).1 i).eq_or_lt with h | h
  · rw [← h]; exact (hf hx).1 i
  have hz0 : z ∈ posSupport (D i).ω := by
    refine mem_posSupport_iff.2 ⟨hz, lt_of_le_of_ne hz.1 fun h0 => h.ne' ?_⟩
    exact hQ.zero _ (Env.isProfile_update (isProfile_of_posSupport hy) hz) i (by simp [← h0])
  have hx0 : x ∈ posSupport (D i).ω := ⟨hz0.1.trans hlt, hx.2⟩
  have hw := hQ.win _ (posSupport_update hy hz0) i h
  have hψ := (hR i).strictMonoOn hz0 hx0 hlt
  simp only [Function.update_self] at hw
  rw [hQ.eq_one (posSupport_update hy hx0) (by simpa using hw.1.trans_lt hψ) fun j hj => ?_]
  · exact saleAlloc_le_one (hf hz) i
  · have := hw.2 j
    simp only [Function.update_of_ne hj, Function.update_self] at this ⊢
    exact this.trans_lt hψ

/-! ### The smallest winning value -/

omit [Fintype ι] [DecidableEq ι] in
/-- The values with which buyer `i` can win against the others' values `x_{-i}`. -/
def winSet (D : ι → ValueDist) (x : ι → ℝ) (i : ι) : Set ℝ :=
  {z | z ∈ posSupport (D i).ω ∧ 0 ≤ virtualValue (D i) z ∧
    ∀ j, j ≠ i → virtualValue (D j) (x j) ≤ virtualValue (D i) z}

omit [Fintype ι] [DecidableEq ι] in
/-- **p. 69** (Krishna): `y_i(x_{-i}) = inf {z_i : ψ_i(z_i) ≥ 0 and ψ_i(z_i) ≥ ψ_j(x_j) for all
j ≠ i}`. If no value wins, the set is empty and the number has no meaning; statements about
`threshold` assume that some value wins. -/
noncomputable def threshold (D : ι → ValueDist) (x : ι → ℝ) (i : ι) : ℝ := sInf (winSet D x i)

omit [Fintype ι] in
theorem winSet_update (x : ι → ℝ) (i : ι) (z : ℝ) :
    winSet D (Function.update x i z) i = winSet D x i := by
  ext t
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne hj]

omit [Fintype ι] [DecidableEq ι] in
theorem winSet_bddBelow (x : ι → ℝ) (i : ι) : BddBelow (winSet D x i) := ⟨0, fun _ hz => hz.1.1.le⟩

omit [Fintype ι] [DecidableEq ι] in
theorem threshold_le {x : ι → ℝ} {i : ι} {z : ℝ} (hz : z ∈ winSet D x i) :
    threshold D x i ≤ z := csInf_le (winSet_bddBelow x i) hz

omit [Fintype ι] [DecidableEq ι] in
theorem threshold_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ threshold D x i :=
  Real.sInf_nonneg fun _ hz => hz.1.1.le

/-- **p. 69** (Krishna): in terms of `y_i`, the rule (5.14) is `Q_i(z_i, x_{-i}) = 1` if
`z_i > y_i(x_{-i})` and `Q_i(z_i, x_{-i}) = 0` if `z_i < y_i(x_{-i})`. If no value of buyer `i` wins
against `x_{-i}`, then `Q_i(z_i, x_{-i}) = 0` for all `z_i`. -/
theorem equation_5_14_threshold (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i))
    {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) {z : ℝ}
    (hz : z ∈ posSupport (D i).ω) :
    ((winSet D x i).Nonempty → threshold D x i < z → Q (Function.update x i z) i = 1) ∧
      (z < threshold D x i → Q (Function.update x i z) i = 0) ∧
      (¬ (winSet D x i).Nonempty → Q (Function.update x i z) i = 0) := by
  have hlose : z ∉ winSet D x i → Q (Function.update x i z) i = 0 := fun h => by
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport (posSupport_update hx hz))).1 i
    have := hQ.win _ (posSupport_update hx hz) i (lt_of_le_of_ne h0 (Ne.symm hne))
    refine h ⟨hz, by simpa using this.1, fun j hj => ?_⟩
    simpa [Function.update_of_ne hj] using this.2 j
  refine ⟨fun hne hlt => ?_, fun hlt => hlose fun h => ?_, fun hne => hlose fun h => hne ⟨z, h⟩⟩
  · obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hne hlt
    have hψ := (hR i).strictMonoOn ht.1 hz htz
    refine hQ.eq_one (posSupport_update hx hz) (by simpa using ht.2.1.trans_lt hψ) fun j hj => ?_
    simpa [Function.update_of_ne hj] using (ht.2.2 j hj).trans_lt hψ
  · exact absurd (threshold_le h) (not_le.2 hlt)

/-- **p. 69** (Krishna): `∫ Q_i(z, x_{-i}) dz` over `[0, x_i]` is `x_i - y_i(x_{-i})` if `x_i` wins
or ties, and `0` otherwise. -/
theorem claim_5_integral (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) :
    (x i ∈ winSet D x i →
      ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = x i - threshold D x i) ∧
    (x i ∉ winSet D x i → ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = 0) := by
  have hpos : ∀ {t}, 0 < t → t ≤ x i → t ∈ posSupport (D i).ω := fun h0 h1 =>
    ⟨h0, (EReal.coe_le_coe_iff.2 h1).trans (hx i).2⟩
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h0 := threshold_nonneg (D := D) x i
    have h1 := threshold_le hw
    have ha : ∫ t in (0 : ℝ)..(threshold D x i), Q (Function.update x i t) i = 0 := by
      rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        (equation_5_14_threshold hQ hR hx i (hpos ht.1 (ht.2.le.trans h1))).2.1 ht.2
    have hb : ∫ t in (threshold D x i)..(x i), Q (Function.update x i t) i =
        x i - threshold D x i := by
      have : ∫ t in (threshold D x i)..(x i), Q (Function.update x i t) i =
          ∫ _ in (threshold D x i)..(x i), (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le h1] at ht
        exact (equation_5_14_threshold hQ hR hx i (hpos (h0.trans_lt ht.1) ht.2)).1 ⟨_, hw⟩ ht.1
      rw [this]; simp
    have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ x i →
        IntervalIntegrable (fun t => Q (Function.update x i t) i) volume a b := fun h0 h1 h2 => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
      refine Integrable.of_bound (C := 1)
        ((hQ.meas i).comp (measurable_update x)).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      have := hQ.feasible _ (isProfile_of_posSupport
        (posSupport_update hx (hpos (h0.trans_lt ht.1) (ht.2.trans h2))))
      rw [Real.norm_eq_abs, abs_of_nonneg (this.1 i)]
      exact saleAlloc_le_one this i
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl h0 h1)
      (hint h0 h1 le_rfl), ha, hb, zero_add]
  · rw [intervalIntegral.integral_of_le (hx i).1.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htp := hpos ht.1 ht.2
    have hnot : t ∉ winSet D x i := fun h => hw ⟨hx i, by
      rcases ht.2.eq_or_lt with h' | h'
      · rw [← h']; exact h.2
      · have hψ := (hR i).strictMonoOn htp (hx i) h'
        exact ⟨h.2.1.trans hψ.le, fun j hj => (h.2.2 j hj).trans hψ.le⟩⟩
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport (posSupport_update hx htp))).1 i
    have := hQ.win _ (posSupport_update hx htp) i (lt_of_le_of_ne h0 (Ne.symm hne))
    refine hnot ⟨htp, by simpa using this.1, fun j hj => ?_⟩
    simpa [Function.update_of_ne hj] using this.2 j

/-- **p. 70** (Krishna): the payment (5.15) is `y_i(x_{-i})` times the probability of getting the
object; only the winner pays, and he pays the smallest value that would win. -/
theorem claim_5_payment (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) :
    (envelopeMechanism (Env.ofDists D) Q).M x i = Q x i * threshold D x i := by
  have h := claim_5_integral hQ hR hx i
  have hthr := equation_5_14_threshold hQ hR hx i (hx i)
  rw [Function.update_eq_self] at hthr
  change Q x i * x i - ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = _
  by_cases hw : x i ∈ winSet D x i
  · rw [h.1 hw]
    rcases (threshold_le hw).eq_or_lt with h1 | h1
    · rw [h1]; ring
    · rw [hthr.1 ⟨_, hw⟩ h1]; ring
  · rw [h.2 hw]
    have : Q x i = 0 := by
      by_contra hne
      have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
      have := hQ.win _ hx i (lt_of_le_of_ne h0 (Ne.symm hne))
      exact hw ⟨hx i, this.1, fun j _ => this.2 j⟩
    rw [this]; ring

/-! ### Proposition 5.3 -/

/-- The mechanism of Proposition 5.3 (Krishna, p. 70): the allocation rule (5.14), and each buyer
pays `y_i(x_{-i})` when he gets the object. If a tie is broken at random, the expected payment is
`Q_i(x) y_i(x_{-i})`. A buyer with the value `0` pays nothing. -/
structure IsMyerson (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  alloc : IsOptimalAllocation D K.Q
  pay : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i, K.M x i = K.Q x i * threshold D x i
  pay_zero : ∀ x, (Env.ofDists D).IsProfile x → ∀ i, x i = 0 → K.M x i = 0

theorem envelopeMechanism_admissible (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) :
    Admissible D (envelopeMechanism (Env.ofDists D) Q) :=
  have h := hQ.isMonotoneRule hR
  ⟨envelopeMechanism_isRegular h, fun i => (hQ.meas i).aestronglyMeasurable, hQ.feasible,
    envelopeMechanism_isIC h, envelopeMechanism_isIR h⟩

/-- The mechanism of Proposition 5.3 has the payments (5.15), up to events of probability zero. -/
theorem IsMyerson.ae_eq_envelope {K : DirectMechanism ι} (hK : IsMyerson D K)
    (hR : ∀ i, Regular (D i)) (i : ι) {z : ℝ} (hz : z ∈ (Env.ofDists D).X i) :
    ∀ᵐ y ∂(Env.ofDists D).prior, K.M (Function.update y i z) i =
      (envelopeMechanism (Env.ofDists D) K.Q).M (Function.update y i z) i := by
  filter_upwards [ae_posSupport D] with y hy
  rcases hz.1.eq_or_lt with h | h
  · subst h
    rw [(envelopeMechanism_m_zero (E := Env.ofDists D) (i := i) rfl).1,
      hK.pay_zero _ (Env.isProfile_update (isProfile_of_posSupport hy) hz) i (by simp)]
  · have hz' : z ∈ posSupport (D i).ω := ⟨h, hz.2⟩
    rw [claim_5_payment hK.alloc hR (posSupport_update hy hz'),
      hK.pay _ (posSupport_update hy hz')]

/-- **Proposition 5.3** (Krishna, p. 70). In the regular case the mechanism that gives the object to
a buyer with the highest virtual valuation, provided it is nonnegative, and lets him pay the
smallest value with which he would win, is optimal: it is incentive compatible and individually
rational, and no such mechanism has a higher expected revenue. Its expected revenue is **(5.16)**,
and `m_i(0) = 0`. The means of the values are assumed to be finite; the supports may be
unbounded. -/
theorem proposition_5_3 {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K) :
    IsOptimal D K ∧ K.revenue (Env.ofDists D) = ∫ x, maxVirtual D x ∂(Env.ofDists D).prior ∧
      ∀ i, K.m (Env.ofDists D) i 0 = 0 := by
  set K₀ := envelopeMechanism (Env.ofDists D) K.Q with hK₀
  have hadm : Admissible D K₀ := envelopeMechanism_admissible hK.alloc hR
  have hc := DirectMechanism.congr_ae (E := Env.ofDists D) (K := K₀) (K' := K) fun i z hz =>
    (hK.ae_eq_envelope hR i hz).mono fun y hy => ⟨rfl, hy.symm⟩
  have hm : ∀ i, K.m (Env.ofDists D) i 0 = 0 := fun i => by
    rw [← (hc.2.1 i 0 (ofDists_zero_mem i)).2.1]
    exact (envelopeMechanism_m_zero (E := Env.ofDists D) (i := i) rfl).2
  have hKadm : Admissible D K := by
    refine ⟨hc.1 hadm.regular, hadm.measurable, hK.alloc.feasible, fun i x hx z hz => ?_,
      fun i x hx => ?_⟩
    · rw [DirectMechanism.payoff, ← (hc.2.1 i z hz).2.2 x, ← (hc.2.1 i x hx).2.2 x]
      exact hadm.ic i x hx z hz
    · rw [DirectMechanism.payoff, ← (hc.2.1 i x hx).2.2 x]
      exact hadm.ir i x hx
  exact ⟨isOptimal_of_allocation hD hKadm hK.alloc hm,
    revenue_eq_of_allocation hD hKadm hK.alloc hm, hm⟩

/-- **Proposition 5.3** and **Proposition 5.1** (Krishna, pp. 62, 67, 70): the optimal mechanism has
at least the expected revenue of every equilibrium of every mechanism, with any message sets, in
which the buyers do not lose by participating. The regularity conditions say that the equilibrium
outcome is measurable and has expected payments. -/
theorem proposition_5_3_mechanisms {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K)
    {B : ι → Type*} {Γ : Mechanism B} {β : ∀ i, ℝ → B i}
    (hβ : Γ.IsEquilibrium (Env.ofDists D) β)
    (hIR : ∀ i, ∀ x ∈ (Env.ofDists D).X i, 0 ≤ Γ.interimPayoff (Env.ofDists D) β i x (β i x))
    (hreg : (Γ.direct β).IsRegular (Env.ofDists D))
    (hmeas : (Γ.direct β).IsMeasurable (Env.ofDists D))
    (hfeas : ∀ b, Γ.alloc b ∈ saleAlloc ι) :
    (Γ.direct β).revenue (Env.ofDists D) ≤ K.revenue (Env.ofDists D) := by
  refine (proposition_5_3 hD hR hK).1.revenue_le _ ⟨hreg, hmeas, fun x _ => hfeas _, ?_,
    Mechanism.direct_isIR_iff.2 hIR⟩
  intro i x hx z _
  rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
  exact hβ i x hx _

/-! ### A concrete optimal mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- The virtual valuation as a score: at the value `0`, where the virtual valuation is not
determined, the score is `-1`, so that this value never wins. -/
noncomputable def score (D : ValueDist) (x : ℝ) : ℝ := if 0 < x then virtualValue D x else -1

theorem measurable_score (D : ValueDist) : Measurable (score D) := by
  classical
  have h : score D = (openSupport D.ω).piecewise (virtualValue D)
      (fun x => if 0 < x then x else -1) := by
    funext x
    by_cases hx : x ∈ openSupport D.ω
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, score]
      simp only [hx.1, ↓reduceIte]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, score]
      split_ifs with h0
      · exact virtualValue_top D (not_lt.1 fun h => hx ⟨h0, h⟩)
      · rfl
  have hv : Measurable ((openSupport D.ω).piecewise (virtualValue D) fun _ => (0 : ℝ)) :=
    (virtualValue_continuousOn D).measurable_piecewise continuousOn_const
      (measurableSet_openSupport _)
  have h2 : score D = (openSupport D.ω).piecewise
      ((openSupport D.ω).piecewise (virtualValue D) fun _ => (0 : ℝ))
      (fun x => if 0 < x then x else -1) := by
    rw [h]
    funext x
    by_cases hx : x ∈ openSupport D.ω <;> simp [hx]
  rw [h2]
  exact hv.piecewise (measurableSet_openSupport _)
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const)

/-- A concrete mechanism as in Proposition 5.3: the object goes to a buyer with the highest virtual
valuation if it is nonnegative, a tie is broken with equal chances, and the winner pays the smallest
winning value. -/
noncomputable def virtualAuction (D : ι → ValueDist) : DirectMechanism ι where
  Q x i := winProb 0 (fun j => score (D j) (x j)) i
  M x i := winProb 0 (fun j => score (D j) (x j)) i * threshold D x i

omit [DecidableEq ι] in
theorem virtualAuction_isMyerson (D : ι → ValueDist) : IsMyerson D (virtualAuction D) := by
  have hsc : ∀ {x : ι → ℝ}, (∀ i, x i ∈ posSupport (D i).ω) →
      ∀ i, score (D i) (x i) = virtualValue (D i) (x i) := fun hx i => by
    simp only [score, (hx i).1, ↓reduceIte]
  have hz : ∀ x : ι → ℝ, ∀ i, x i = 0 → (virtualAuction D).Q x i = 0 := fun x i h =>
    winProb_of_lt_reserve (by simp [score, h])
  refine ⟨⟨fun i => ?_, fun x _ => ⟨fun i => winProb_nonneg _ _ _, ?_⟩, fun x hx i h => ?_,
    fun x hx h => ?_, fun x _ i h => hz x i h⟩, fun x _ i => rfl, fun x _ i h => ?_⟩
  · exact (measurable_winProb 0 i).comp
      (measurable_pi_iff.2 fun j => (measurable_score (D j)).comp (measurable_pi_apply j))
  · by_cases h : ∃ i, 0 ≤ score (D i) (x i)
    · exact (sum_winProb h).le
    · push Not at h
      exact (Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt
        (b := fun j => score (D j) (x j)) h i).le.trans zero_le_one
  · have := mem_winners.1 (winProb_pos_iff.1 h)
    simp only [hsc hx] at this
    exact this
  · obtain ⟨i, hi⟩ := h
    exact sum_winProb ⟨i, by rw [hsc hx]; exact hi.le⟩
  · exact mul_eq_zero_of_left (hz x i h) _

/-- **Proposition 5.3** (Krishna, p. 70), with uniform tie-breaking: an optimal mechanism exists
whenever the design problem is regular and the means are finite. -/
theorem proposition_5_3_exists (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) : IsOptimal D (virtualAuction D) :=
  (proposition_5_3 hD hR (virtualAuction_isMyerson D)).1

/-- A characterisation of all optimal mechanisms in the regular case: `m_i(0) = 0` for every buyer,
and almost surely the allocation maximises the expression (5.13). -/
theorem isOptimal_iff {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : Admissible D K) :
    IsOptimal D K ↔ (∀ i, K.m (Env.ofDists D) i 0 = 0) ∧
      ∀ᵐ x ∂(Env.ofDists D).prior, ∑ i, virtualValue (D i) (x i) * K.Q x i = maxVirtual D x := by
  have hint : Integrable (fun x : ι → ℝ => ∑ i, virtualValue (D i) (x i) * K.Q x i)
      (Env.ofDists D).prior := integrable_finsetSum _ fun i _ =>
    integrable_virtualValue_mul hK.measurable hK.feasible i (hD i)
  have hrev := equation_5_12 hD hK.regular hK.measurable hK.feasible hK.ic
  have hle : ∀ᵐ x ∂(Env.ofDists D).prior,
      ∑ i, virtualValue (D i) (x i) * K.Q x i ≤ maxVirtual D x :=
    (Env.ofDists D).ae_isProfile.mono fun x hx => equation_5_13_le D x (hK.feasible x hx)
  have hI := integral_mono_ae hint (integrable_maxVirtual hD) hle
  have hm : ∑ i, K.m (Env.ofDists D) i 0 ≤ 0 := Finset.sum_nonpos fun i _ => hK.m_zero_le i
  have hopt := proposition_5_3 hD hR (virtualAuction_isMyerson D)
  constructor
  · intro h
    have h1 := h.revenue_le _ hopt.1.admissible
    rw [hopt.2.1, hrev] at h1
    have h2 : ∑ i, K.m (Env.ofDists D) i 0 = 0 := by linarith
    refine ⟨fun i => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hK.m_zero_le i).1 h2 i
      (Finset.mem_univ i), ?_⟩
    exact (integral_eq_iff_of_ae_le hint (integrable_maxVirtual hD) hle).1 (by linarith)
  · rintro ⟨h1, h2⟩
    refine ⟨hK, fun K' hK' => (revenue_le hD hK').trans ?_⟩
    rw [hrev, Finset.sum_eq_zero fun i _ => h1 i, zero_add, integral_congr_ae h2]

end Krishna.MechanismDesign
