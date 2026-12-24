/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.BudgetBalance

/-!
# Bilateral trade

Krishna, *Auction Theory*, §5.3.3 (pp. 79-80).

* `TradeEnv`: a buyer with a value in `[v̲, v̄]` and an independent seller with a cost in
  `[c̲, c̄]`; the laws have full support.
* `TradeMechanism`: the probability of trade `p`, the amount `P` that the buyer pays and the amount
  `R` that the seller receives.
* `trade_deficit`: every mechanism that is incentive compatible, individually rational and trades
  whenever `V > C` runs a deficit in expectation, if `v̲ < c̄` and `v̄ > c̲`.
* `proposition_5_7`: the impossibility theorem of Myerson and Satterthwaite. The text assumes
  `v̄ ≥ c̲`; at `v̄ = c̲` the statement is false (`proposition_5_7_printed_false`).
* `claim_5_agv_not_ir`: the AGV mechanism is not individually rational here.

The trade problem is the case of the general setup of §5.3 with two agents, the values `x₀ = V` and
`x₁ = -C`, and the feasible set `tradeAlloc`. The VCG mechanism of this problem is studied in
`TradeVCG`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-! ### The model -/

/-- **§5.3.3** (Krishna, p. 79): the buyer's value `V` lies in `[vlo, vhi]` and the seller's cost
`C` in `[clo, chi]`. They are independent, and their laws `μV` and `μC` have full support: every
interval of possible values has positive probability. -/
structure TradeEnv where
  vlo : ℝ
  vhi : ℝ
  clo : ℝ
  chi : ℝ
  μV : Measure ℝ
  μC : Measure ℝ
  v_lt : vlo < vhi
  c_lt : clo < chi
  probV : IsProbabilityMeasure μV
  probC : IsProbabilityMeasure μC
  carriedV : ∀ᵐ v ∂μV, v ∈ Set.Icc vlo vhi
  carriedC : ∀ᵐ c ∂μC, c ∈ Set.Icc clo chi
  fullV : ∀ a b, vlo ≤ a → a < b → b ≤ vhi → 0 < μV (Set.Ioo a b)
  fullC : ∀ a b, clo ≤ a → a < b → b ≤ chi → 0 < μC (Set.Ioo a b)

/-- **p. 79** (Krishna): a direct mechanism for the trade problem. At the reports `v` and `c` trade
takes place with probability `p v c`, the buyer pays `P v c` and the seller receives `R v c`. -/
structure TradeMechanism where
  p : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  R : ℝ → ℝ → ℝ

namespace TradeMechanism

variable (M : TradeMechanism) (T : TradeEnv)

/-- The buyer's expected net gain at the value `v` when he reports `z`. -/
noncomputable def buyerPayoff (v z : ℝ) : ℝ := ∫ c, (M.p z c * v - M.P z c) ∂T.μC

/-- The seller's expected net gain at the cost `c` when she reports `z`. -/
noncomputable def sellerPayoff (c z : ℝ) : ℝ := ∫ v, (M.R v z - M.p v z * c) ∂T.μV

/-- The probabilities of trade are measurable numbers in `[0, 1]`, and the payments have finite
expectations, before and after each agent learns his own type. -/
structure IsRegular : Prop where
  meas : Measurable fun x : ℝ × ℝ => M.p x.1 x.2
  prob : ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, M.p v c ∈ Set.Icc 0 1
  buyerInt : ∀ v ∈ Set.Icc T.vlo T.vhi, Integrable (fun c => M.P v c) T.μC
  sellerInt : ∀ c ∈ Set.Icc T.clo T.chi, Integrable (fun v => M.R v c) T.μV
  payInt : Integrable (fun x : ℝ × ℝ => M.P x.1 x.2) (T.μV.prod T.μC)
  recInt : Integrable (fun x : ℝ × ℝ => M.R x.1 x.2) (T.μV.prod T.μC)

/-- Truth-telling is an equilibrium. -/
structure IsIC : Prop where
  buyer : ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ z ∈ Set.Icc T.vlo T.vhi,
    M.buyerPayoff T v z ≤ M.buyerPayoff T v v
  seller : ∀ c ∈ Set.Icc T.clo T.chi, ∀ z ∈ Set.Icc T.clo T.chi,
    M.sellerPayoff T c z ≤ M.sellerPayoff T c c

/-- No type of either agent loses by participating. -/
structure IsIR : Prop where
  buyer : ∀ v ∈ Set.Icc T.vlo T.vhi, 0 ≤ M.buyerPayoff T v v
  seller : ∀ c ∈ Set.Icc T.clo T.chi, 0 ≤ M.sellerPayoff T c c

/-- **p. 79** (Krishna): the mechanism is efficient if the good is traded whenever `V > C`. As in
the text, nothing is required when `V ≤ C`. -/
def IsEfficient : Prop :=
  ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, c < v → M.p v c = 1

/-- The budget balances ex post: what the buyer pays is what the seller receives. -/
def IsBalanced : Prop :=
  ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, M.P v c = M.R v c

end TradeMechanism

/-! ### Trade as a special case of the general setup -/

/-- The feasible quantities: the buyer gets the good with the probability with which the seller
gives it away. -/
def tradeAlloc : Set (Fin 2 → ℝ) := {a | a 0 = a 1 ∧ a 0 ∈ Set.Icc 0 1}

theorem tradeAlloc_nonneg : NonnegAlloc tradeAlloc := fun a ha i => by
  fin_cases i
  · exact ha.2.1
  · exact ha.1 ▸ ha.2.1

theorem tradeAlloc_bounded : BoundedAlloc tradeAlloc := fun a ha i => by
  rw [abs_of_nonneg (tradeAlloc_nonneg a ha i)]
  fin_cases i
  · exact ha.2.2
  · exact ha.1 ▸ ha.2.2

/-- Trade iff the sum of the value and the negative cost is positive. -/
noncomputable def tradeRule (x : Fin 2 → ℝ) (_ : Fin 2) : ℝ := if 0 < x 0 + x 1 then 1 else 0

theorem tradeRule_mem (x : Fin 2 → ℝ) : tradeRule x ∈ tradeAlloc := by
  refine ⟨rfl, ?_⟩
  unfold tradeRule
  split_ifs <;> simp

theorem welfare_trade {Q : (Fin 2 → ℝ) → Fin 2 → ℝ} {x : Fin 2 → ℝ} (h : Q x ∈ tradeAlloc) :
    welfare Q x = Q x 0 * (x 0 + x 1) := by
  rw [welfare, Fin.sum_univ_two, ← h.1]; ring

theorem welfare_tradeRule (x : Fin 2 → ℝ) : welfare tradeRule x = max (x 0 + x 1) 0 := by
  rw [welfare_trade (tradeRule_mem x), tradeRule]
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.1 h)]

theorem tradeRule_efficient (E : Env (Fin 2)) : IsEfficientRule E tradeAlloc tradeRule := by
  refine ⟨fun i => Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply 0).add (measurable_pi_apply 1))) measurable_const measurable_const,
    fun x _ => tradeRule_mem x, fun x _ a ha => ?_⟩
  rw [welfare_tradeRule, Fin.sum_univ_two, ← ha.1, ← mul_add]
  rcases le_total 0 (x 0 + x 1) with h | h
  · exact (mul_le_of_le_one_left h ha.2.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.2.1 h).trans (le_max_right _ _)

/-- The payments of the VCG mechanism for trade add up to a nonpositive number; the sum is negative
if there is trade, neither agent has the lowest type, and the two lowest types do not trade. -/
theorem vcg_trade_sum (E : Env (Fin 2)) {x : Fin 2 → ℝ} (h0 : E.lo 0 ≤ x 0) (h1 : E.lo 1 ≤ x 1)
    (hlo : E.lo 0 + E.lo 1 < 0) :
    ∑ i, (vcg E tradeRule).M x i ≤ 0 ∧
      (0 < x 0 + x 1 → E.lo 0 < x 0 → E.lo 1 < x 1 → ∑ i, (vcg E tradeRule).M x i < 0) := by
  have hM : ∑ i, (vcg E tradeRule).M x i =
      max (E.lo 0 + x 1) 0 + max (x 0 + E.lo 1) 0 - max (x 0 + x 1) 0 := by
    rw [Fin.sum_univ_two, equation_5_22, equation_5_22, welfare_tradeRule, welfare_tradeRule]
    have hw := welfare_tradeRule x
    have e0 := welfare_eq_add tradeRule 0 x
    have e1 := welfare_eq_add tradeRule 1 x
    have hs : welfare tradeRule x = tradeRule x 0 * x 0 + tradeRule x 1 * x 1 := by
      rw [welfare, Fin.sum_univ_two]
    simp only [Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    linarith
  rw [hM]
  constructor
  · rcases max_cases (E.lo 0 + x 1) 0 with h | h <;>
      rcases max_cases (x 0 + E.lo 1) 0 with h' | h' <;>
      rcases max_cases (x 0 + x 1) 0 with h'' | h'' <;>
      linarith [h.1, h'.1, h''.1, h.2, h'.2, h''.2]
  · intro hx h0' h1'
    rw [max_eq_left hx.le]
    rcases max_cases (E.lo 0 + x 1) 0 with h | h <;>
      rcases max_cases (x 0 + E.lo 1) 0 with h' | h' <;>
      linarith [h.1, h'.1, h.2, h'.2]

/-- The deficit in the general setup: every incentive compatible and individually rational mechanism
that trades whenever `x₀ + x₁ > 0` runs an expected deficit. -/
theorem trade_deficit_env {E : Env (Fin 2)} (hE : E.FiniteMeans) (hlo : E.lo 0 + E.lo 1 < 0)
    (hpos : 0 < E.prior {x | 0 < x 0 + x 1 ∧ E.lo 0 < x 0 ∧ E.lo 1 < x 1})
    {K : DirectMechanism (Fin 2)} (hK : K.IsRegular E) (hm : K.IsMeasurable E)
    (hF : K.FeasibleOn E tradeAlloc) (hIC : K.IsIC E) (hIR : K.IsIR E)
    (heff : ∀ x, E.IsProfile x → 0 < x 0 + x 1 → K.Q x 0 = 1) :
    K.revenue E ≤ (vcg E tradeRule).revenue E ∧ (vcg E tradeRule).revenue E < 0 := by
  have hQ := tradeRule_efficient E
  have hA := tradeAlloc_bounded
  obtain ⟨hVr, hVic, -⟩ := claim_5_vcg hE hA tradeAlloc_nonneg hQ
  have hlo' : E.IsProfile E.lo := E.lo_mem
  constructor
  · have hV := revenue_eq_welfare hE hVr (fun i => (hQ.meas i).aestronglyMeasurable)
      (hQ.bdd hA) hVic
    have hKr := revenue_eq_welfare hE hK hm (fun x hx i => hA _ (hF x hx) i) hIC
    have hQge : ∀ x, E.IsProfile x → ∀ i, tradeRule x i ≤ K.Q x i := fun x hx i => by
      have hf := hF x hx
      have h2 : K.Q x i = K.Q x 0 := by fin_cases i <;> [rfl; exact hf.1.symm]
      rw [h2, tradeRule]
      split_ifs with h
      · exact (heff x hx h).ge
      · exact hf.2.1
    have hU : ∀ i, ∀ x ∈ E.X i, (vcg E tradeRule).payoff E i x ≤ K.payoff E i x := fun i x hx => by
      rw [DirectMechanism.equation_5_7 hVr hVic hx, DirectMechanism.equation_5_7 hK hIC hx,
        (vcg_convex_monotone hE hA tradeAlloc_nonneg hQ i).2.2]
      refine add_le_add (hIR i _ (E.lo_mem i)) (intervalIntegral.integral_mono_on (E.lo_le hx)
        (hVic.intervalIntegrable_q hVr (E.lo_mem i) hx)
        (hIC.intervalIntegrable_q hK (E.lo_mem i) hx) fun t ht => ?_)
      have ht' := E.Icc_subset (E.lo_mem i) hx ht
      exact integral_mono_ae (hVr.allocInt i t ht') (hK.allocInt i t ht')
        ((E.ae_isProfile_update ht').mono fun y hy => hQge _ hy i)
    rw [hV.2, hKr.2]
    refine sub_le_sub ?_ (Finset.sum_le_sum fun i _ =>
      integral_mono_ae (hV.1 i) (hKr.1 i) ((E.carried i).mono fun x hx => hU i x hx))
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_alloc_mul hE hm
      (fun x hx i => hA _ (hF x hx) i) j) (integrable_welfare hE hA hQ) ?_
    filter_upwards [E.ae_isProfile] with x hx using hQ.opt x hx _ (hF x hx)
  · obtain ⟨hint, hrev⟩ := vcgAt_revenue hE hA hQ hlo'
    have hle : ∀ᵐ x ∂E.prior, ∑ i, (vcg E tradeRule).M x i ≤ 0 :=
      E.ae_isProfile.mono fun x hx => (vcg_trade_sum E (E.lo_le (hx 0)) (E.lo_le (hx 1)) hlo).1
    have hint' : Integrable (fun x => ∑ i, (vcg E tradeRule).M x i) E.prior :=
      integrable_finsetSum _ fun i _ => hint i
    refine lt_of_le_of_ne (hrev.trans_le (integral_nonpos_of_ae hle)) fun h => ?_
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => -∑ i, (vcg E tradeRule).M x i)
      (hle.mono fun x hx => neg_nonneg.2 hx) hint'.neg).1 (by
        rw [integral_neg]
        exact neg_eq_zero.2 (hrev.symm.trans h))
    refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 (h0.and E.ae_isProfile)))
    rintro ⟨h2, h3⟩
    have h4 := (vcg_trade_sum E (E.lo_le (h3 0)) (E.lo_le (h3 1)) hlo).2 hx.1 hx.2.1 hx.2.2
    exact h4.ne (neg_eq_zero.1 h2)

/-! ### The environment of the trade problem -/

/-- The trade problem as an environment of §5.3: agent `0` is the buyer with the value `V`, agent
`1` is the seller with the value `-C`. -/
noncomputable def TradeEnv.toEnv (T : TradeEnv) : Env (Fin 2) where
  lo := ![T.vlo, -T.chi]
  X := ![Set.Icc T.vlo T.vhi, Set.Icc (-T.chi) (-T.clo)]
  μ := ![T.μV, T.μC.map fun c => -c]
  prob i := by
    have := T.probV
    have := T.probC
    fin_cases i
    · exact T.probV
    · exact (inferInstance : IsProbabilityMeasure (T.μC.map fun c => -c))
  ordConnected i := by fin_cases i <;> exact Set.ordConnected_Icc
  isLeast i := by
    fin_cases i
    · exact isLeast_Icc T.v_lt.le
    · exact isLeast_Icc (neg_le_neg T.c_lt.le)
  carried i := by
    fin_cases i
    · exact T.carriedV
    · refine (ae_map_iff measurable_neg.aemeasurable measurableSet_Icc).2 ?_
      exact T.carriedC.mono fun c hc => ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩

variable (T : TradeEnv)

theorem TradeEnv.finiteMeans : T.toEnv.FiniteMeans := fun i => by
  have := T.toEnv.prob i
  obtain ⟨a, b, hab⟩ : ∃ a b, T.toEnv.X i = Set.Icc a b := by
    fin_cases i
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  refine Integrable.of_bound (C := max |a| |b|) measurable_id.aestronglyMeasurable
    ((T.toEnv.carried i).mono fun x hx => ?_)
  rw [hab] at hx
  exact abs_le_max_abs_abs hx.1 hx.2

/-- The pair `(V, C)` in terms of the profile. -/
theorem TradeEnv.mp_pair : MeasurePreserving (fun x : Fin 2 → ℝ => (x 0, -x 1)) T.toEnv.prior
    (T.μV.prod T.μC) := by
  have := T.probV
  have := T.probC
  have h2 : MeasurePreserving (fun c : ℝ => -c) (T.μC.map fun c => -c) T.μC := by
    refine ⟨measurable_neg, ?_⟩
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  exact ((MeasurePreserving.id T.μV).prod h2).comp
    (measurePreserving_finTwoArrow_vec T.μV (T.μC.map fun c => -c))

theorem TradeEnv.mp_V : MeasurePreserving (fun x : Fin 2 → ℝ => x 0) T.toEnv.prior T.μV := by
  have := T.probC
  exact measurePreserving_fst.comp T.mp_pair

theorem TradeEnv.mp_C : MeasurePreserving (fun x : Fin 2 → ℝ => -x 1) T.toEnv.prior T.μC := by
  have := T.probV
  have := T.probC
  exact measurePreserving_snd.comp T.mp_pair

/-- An expectation is unchanged by a measure preserving map. -/
theorem integral_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

/-- A trade mechanism as a direct mechanism with two agents: the seller's payment is `-R`. -/
def TradeMechanism.toDirect (M : TradeMechanism) : DirectMechanism (Fin 2) where
  Q x _ := M.p (x 0) (-x 1)
  M x := ![M.P (x 0) (-x 1), -M.R (x 0) (-x 1)]

variable {T} {M : TradeMechanism}

theorem TradeEnv.mem_X_one {x : ℝ} : x ∈ T.toEnv.X 1 ↔ -x ∈ Set.Icc T.clo T.chi :=
  ⟨fun h => ⟨le_neg.2 h.2, neg_le.2 h.1⟩, fun h => ⟨neg_le.2 h.2, le_neg.2 h.1⟩⟩

theorem TradeMechanism.p_bound (hM : M.IsRegular T) {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi)
    (hc : c ∈ Set.Icc T.clo T.chi) : ‖M.p v c‖ ≤ 1 := by
  have := hM.prob v hv c hc
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem TradeMechanism.integrable_p_buyer (hM : M.IsRegular T) {v : ℝ}
    (hv : v ∈ Set.Icc T.vlo T.vhi) : Integrable (fun c => M.p v c) T.μC := by
  have := T.probC
  exact Integrable.of_bound (hM.meas.comp measurable_prodMk_left).aestronglyMeasurable 1
    (T.carriedC.mono fun c hc => TradeMechanism.p_bound hM hv hc)

theorem TradeMechanism.integrable_p_seller (hM : M.IsRegular T) {c : ℝ}
    (hc : c ∈ Set.Icc T.clo T.chi) : Integrable (fun v => M.p v c) T.μV := by
  have := T.probV
  exact Integrable.of_bound (hM.meas.comp measurable_prodMk_right).aestronglyMeasurable 1
    (T.carriedV.mono fun v hv => TradeMechanism.p_bound hM hv hc)

theorem TradeMechanism.toDirect_regular (hM : M.IsRegular T) :
    M.toDirect.IsRegular T.toEnv := by
  refine ⟨fun i z hz => ?_, fun i z hz => ?_⟩
  · fin_cases i
    · exact T.mp_C.integrable_comp_of_integrable (TradeMechanism.integrable_p_buyer hM hz)
    · exact T.mp_V.integrable_comp_of_integrable
        (TradeMechanism.integrable_p_seller hM (TradeEnv.mem_X_one.1 hz))
  · fin_cases i
    · exact T.mp_C.integrable_comp_of_integrable (hM.buyerInt z hz)
    · exact T.mp_V.integrable_comp_of_integrable
        (hM.sellerInt _ (TradeEnv.mem_X_one.1 hz)).neg

/-- The expected payoffs of the two agents agree with those of the general setup. -/
theorem TradeMechanism.toDirect_payoff (hM : M.IsRegular T) :
    (∀ v, ∀ z ∈ T.toEnv.X 0, M.toDirect.interimPayoff T.toEnv 0 v z = M.buyerPayoff T v z) ∧
      ∀ x, ∀ z ∈ T.toEnv.X 1,
        M.toDirect.interimPayoff T.toEnv 1 x z = M.sellerPayoff T (-x) (-z) := by
  refine ⟨fun v z hz => ?_, fun x z hz => ?_⟩
  · exact integral_measurePreserving T.mp_C (f := fun c => M.p z c * v - M.P z c)
      (((TradeMechanism.integrable_p_buyer hM hz).mul_const v).sub
        (hM.buyerInt z hz)).aestronglyMeasurable
  · have hz' := TradeEnv.mem_X_one.1 hz
    have h := integral_measurePreserving T.mp_V
      (f := fun v => M.R v (-z) - M.p v (-z) * -x)
      ((hM.sellerInt _ hz').sub
        ((TradeMechanism.integrable_p_seller hM hz').mul_const _)).aestronglyMeasurable
    rw [TradeMechanism.sellerPayoff, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change M.p (y 0) (-z) * x - -M.R (y 0) (-z) = M.R (y 0) (-z) - M.p (y 0) (-z) * -x
    ring

theorem TradeMechanism.toDirect_revenue (hM : M.IsRegular T) :
    M.toDirect.revenue T.toEnv =
      ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) - ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) := by
  have hint : ∀ i, Integrable (fun x => M.toDirect.M x i) T.toEnv.prior := fun i => by
    fin_cases i
    · exact T.mp_pair.integrable_comp_of_integrable hM.payInt
    · exact T.mp_pair.integrable_comp_of_integrable hM.recInt.neg
  rw [DirectMechanism.revenue_eq_integral_sum hint, integral_finsetSum _ fun i _ => hint i,
    Fin.sum_univ_two]
  have h0 := integral_measurePreserving T.mp_pair (f := fun x => M.P x.1 x.2)
    hM.payInt.aestronglyMeasurable
  have h1 := integral_measurePreserving T.mp_pair (f := fun x => -M.R x.1 x.2)
    hM.recInt.neg.aestronglyMeasurable
  rw [sub_eq_add_neg, ← integral_neg, ← h0, ← h1]
  rfl

/-- If `v̲ < c̄` and `v̄ > c̲`, then with positive probability there are gains from trade and
neither agent has the least favourable type. -/
theorem TradeEnv.overlap_pos (h2 : T.clo < T.vhi) :
    0 < T.toEnv.prior {x | 0 < x 0 + x 1 ∧ T.toEnv.lo 0 < x 0 ∧ T.toEnv.lo 1 < x 1} := by
  have := T.probV
  have := T.probC
  set t := (T.clo + T.vhi) / 2 with ht
  have ht1 : T.clo < t := by linarith
  have ht2 : t < T.vhi := by linarith
  have hV := T.fullV (max t T.vlo) T.vhi (le_max_right _ _) (max_lt ht2 T.v_lt) le_rfl
  have hC := T.fullC T.clo (min t T.chi) le_rfl (lt_min ht1 T.c_lt) (min_le_right _ _)
  have hbox : 0 < (T.μV.prod T.μC)
      (Set.Ioo (max t T.vlo) T.vhi ×ˢ Set.Ioo T.clo (min t T.chi)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hV.ne' hC.ne'
  rw [← T.mp_pair.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
    at hbox
  refine hbox.trans_le (measure_mono fun x hx => ?_)
  have h3 : max t T.vlo < x 0 := hx.1.1
  have h4 : -x 1 < min t T.chi := hx.2.2
  refine ⟨?_, (le_max_right _ _).trans_lt h3, ?_⟩
  · have := (le_max_left t T.vlo).trans_lt h3
    have := h4.trans_le (min_le_left _ _)
    linarith
  · change -T.chi < x 1
    have := h4.trans_le (min_le_right _ _)
    linarith

/-! ### Proposition 5.7 -/

/-- Every incentive compatible and individually rational mechanism that trades whenever `V > C` has
at most the expected surplus of the VCG mechanism, and that is negative. -/
theorem trade_revenue_le (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) (hM : M.IsRegular T)
    (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    M.toDirect.revenue T.toEnv ≤ (vcg T.toEnv tradeRule).revenue T.toEnv ∧
      (vcg T.toEnv tradeRule).revenue T.toEnv < 0 := by
  obtain ⟨hp0, hp1⟩ := TradeMechanism.toDirect_payoff hM
  have hneg : ∀ {x : ℝ}, x ∈ T.toEnv.X 1 → -x ∈ Set.Icc T.clo T.chi := TradeEnv.mem_X_one.1
  refine trade_deficit_env (E := T.toEnv) (K := M.toDirect) T.finiteMeans
    (by change T.vlo + -T.chi < 0; linarith) (T.overlap_pos h2)
    (TradeMechanism.toDirect_regular hM)
    (fun i => ((hM.meas.comp T.mp_pair.measurable).aestronglyMeasurable))
    (fun x hx => ⟨rfl, hM.prob _ (hx 0) _ (hneg (hx 1))⟩) (fun i x hx z hz => ?_)
    (fun i x hx => ?_) fun x hx hlt => heff _ (hx 0) _ (hneg (hx 1)) (by linarith)
  · rw [DirectMechanism.payoff]
    fin_cases i
    · exact (hp0 x z hz).trans_le ((hIC.buyer x hx z hz).trans_eq (hp0 x x hx).symm)
    · exact (hp1 x z hz).trans_le
        ((hIC.seller _ (hneg hx) _ (hneg hz)).trans_eq (hp1 x x hx).symm)
  · rw [DirectMechanism.payoff]
    fin_cases i
    · exact (hIR.buyer x hx).trans_eq (hp0 x x hx).symm
    · exact (hIR.seller _ (hneg hx)).trans_eq (hp1 x x hx).symm

/-- **p. 80** (Krishna): if `v̲ < c̄` and `v̄ > c̲`, every incentive compatible and individually
rational mechanism in which the good is traded whenever `V > C` runs a deficit in expectation: the
buyer's expected payment is less than the seller's expected receipt. -/
theorem trade_deficit (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) (hM : M.IsRegular T)
    (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) < ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) := by
  have h := trade_revenue_le h1 h2 hM heff hIC hIR
  rw [TradeMechanism.toDirect_revenue hM] at h
  linarith [h.1, h.2]

/-- **Proposition 5.7** (Krishna, p. 79), Myerson and Satterthwaite. If `v̲ < c̄` and `v̄ > c̲`,
there is no mechanism for the bilateral trade problem that is efficient, incentive compatible and
individually rational and balances the budget. The text allows `v̄ = c̲`, where the statement is
false; see `proposition_5_7_printed_false`. -/
theorem proposition_5_7 (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) :
    ¬ ∃ M : TradeMechanism, M.IsRegular T ∧ M.IsEfficient T ∧ M.IsIC T ∧ M.IsIR T ∧
      M.IsBalanced T := by
  rintro ⟨M, hM, heff, hIC, hIR, hbal⟩
  have := T.probV
  have := T.probC
  refine (trade_deficit h1 h2 hM heff hIC hIR).ne (integral_congr_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae T.carriedV,
    Measure.quasiMeasurePreserving_snd.ae T.carriedC] with x hv hc using hbal _ hv _ hc

/-- A trade environment with uniform laws on `[a, a + 1]` and `[b, b + 1]`. -/
noncomputable def uniformTrade (a b : ℝ) : TradeEnv where
  vlo := a
  vhi := a + 1
  clo := b
  chi := b + 1
  μV := volume.restrict (Set.Icc a (a + 1))
  μC := volume.restrict (Set.Icc b (b + 1))
  v_lt := by linarith
  c_lt := by linarith
  probV := ⟨by simp⟩
  probC := ⟨by simp⟩
  carriedV := ae_restrict_mem measurableSet_Icc
  carriedC := ae_restrict_mem measurableSet_Icc
  fullV s t hs hst ht := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs ht))]
    simpa using hst
  fullC s t hs hst ht := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs ht))]
    simpa using hst

/-- **Proposition 5.7** (Krishna, p. 79), as printed, is false at the boundary `v̄ = c̲`, which the
text allows. If `V` is uniform on `[0, 1]` and `C` is uniform on `[1, 2]`, never trading and never
paying is efficient, incentive compatible, individually rational and balances the budget. -/
theorem proposition_5_7_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo ≤ T.vhi ∧
    ∃ M : TradeMechanism, M.IsRegular T ∧ M.IsEfficient T ∧ M.IsIC T ∧ M.IsIR T ∧
      M.IsBalanced T := by
  refine ⟨uniformTrade 0 1, by norm_num [uniformTrade], by norm_num [uniformTrade],
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩, ?_, fun v hv c hc hlt => ?_, ?_, ?_,
    fun _ _ _ _ => rfl⟩
  · exact ⟨measurable_const, fun _ _ _ _ => by simp, fun _ _ => integrable_zero _ _ _,
      fun _ _ => integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _⟩
  · have h1 : v ≤ 0 + 1 := hv.2
    have h2 : 1 ≤ c := hc.1
    linarith
  · constructor <;> intros <;>
      simp [TradeMechanism.buyerPayoff, TradeMechanism.sellerPayoff]
  · constructor <;> intros <;>
      simp [TradeMechanism.buyerPayoff, TradeMechanism.sellerPayoff]

/-- **p. 77** (Krishna): the AGV mechanism may violate individual rationality. In every trade
problem with `v̲ < c̄` and `v̄ > c̲` it does, because it is efficient, incentive compatible and
balances the budget. -/
theorem claim_5_agv_not_ir (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) :
    ¬ (agv T.toEnv tradeRule).IsIR T.toEnv := by
  intro hIR
  have hE := T.finiteMeans
  have hQ := tradeRule_efficient T.toEnv
  have hA := tradeAlloc_bounded
  have hbal : IsBalancedMechanism T.toEnv tradeAlloc (agv T.toEnv tradeRule) :=
    ⟨agv_isRegular hE hA hQ, agv_M_integrable hE hA hQ, hQ, (agv_isIC hE hA hQ).1, hIR,
      fun x _ => agv_balanced _ _ x⟩
  obtain ⟨hVr, hVic, hVir⟩ := claim_5_vcg hE hA tradeAlloc_nonneg hQ
  have h3 := (proposition_5_6 hE hA tradeAlloc_nonneg hQ).1 ⟨_, hbal⟩
  have hlo : T.toEnv.IsProfile T.toEnv.lo := T.toEnv.lo_mem
  have h4 := (trade_deficit_env (K := vcg T.toEnv tradeRule) hE
    (by change T.vlo + -T.chi < 0; linarith) (T.overlap_pos h2) hVr
    (fun i => (hQ.meas i).aestronglyMeasurable) (fun x _ => tradeRule_mem x) hVic hVir
    fun x _ hx => by simp only [vcg, vcgAt, tradeRule, hx, ↓reduceIte]).2
  have h5 := (vcgAt_revenue hE hA hQ hlo).2
  change (vcgAt T.toEnv.lo tradeRule).revenue T.toEnv < 0 at h4
  rw [h5] at h4
  exact absurd h3 (not_le.2 h4)

end Krishna.MechanismDesign
