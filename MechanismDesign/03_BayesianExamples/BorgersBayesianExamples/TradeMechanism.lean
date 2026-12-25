/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.BudgetBalance

/-!
# Mechanisms for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.4.1 and 3.4.2 (pp. 63-65)
and the reduction of the designer's problem on pp. 69-70.

* Agent `0` is the seller, agent `1` the buyer; `θ = (θ_S, θ_B)`. The types have positive densities
  on intervals that may differ (`D 0`, `D 1`).
* `TradeMechanism` (Definition 3.9): the trading rule `q`, the seller's receipt `tS` and the buyer's
  payment `tB`. `IsTradeRule` allows random rules `q θ ∈ [0, 1]`; the condition `q θ ∈ {0, 1}` of
  the book is `IsYesNo`. Optimality is proved against the larger class, by rules in the smaller one.
* `QS`, `QB`, `TS`, `TB`, `US`, `UB`: the interim quantities. `IsIC`, `IsIR`: Definitions 3.2,
  3.3 for the two traders; the outside option of the seller is to keep the good.
* `claim_3_4_seller_isIC` ((3.55)), `claim_3_4_buyer_isIC`, `claim_3_4_isIR`,
  `claim_3_4_seller_gain_antitone`.
* `equation_3_58`, `equation_3_59`: the expected transfers; `surplus_eq`: the expected surplus of
  the buyer's payments over the seller's receipts. The number `K` of p. 70 is zero
  (`claim_3_4_K_zero`).
* `claim_3_4_exante_to_expost`, `claim_3_4_surplus_to_expost`: it is enough to look at the expected
  budget.
* `tradeCanonical D g`: the payments (iii) of Proposition 3.13; `claim_3_4_implementable`: a trading
  rule belongs to an incentive compatible, individually rational and balanced mechanism iff `Q_S` is
  decreasing, `Q_B` is increasing, and `0 ≤ E[q (ψ_B(θ_B) - ψ_S(θ_S))]`.

A trade mechanism is a mechanism of Section 3.2 in which the seller gets `-q` and pays `-tS`
(`TradeMechanism.toDirect`), so that the results of that section apply.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-! ### Definition 3.9 -/

/-- **Definition 3.9** (Börgers, pp. 63-64). A direct mechanism for bilateral trade at the types
`θ = (θ_S, θ_B)`: the trading rule `q`, the transfer `tS` that the seller receives and the transfer
`tB` that the buyer makes. -/
structure TradeMechanism where
  q : (Fin 2 → ℝ) → ℝ
  tS : (Fin 2 → ℝ) → ℝ
  tB : (Fin 2 → ℝ) → ℝ

/-- A measurable trading rule, possibly random: `g θ` is the probability of trade. -/
structure IsTradeRule (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ θ, IsProfile D θ → g θ ∈ Set.Icc (0 : ℝ) 1

/-- The condition `q : Θ → {0, 1}` of Definition 3.9. -/
def IsYesNo (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → g θ = 0 ∨ g θ = 1

/-- The allocation of Section 3.2: the seller gets `-g`, the buyer `g`. -/
def tradeAlloc (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![-g θ, g θ]

/-- The expectation of `g` conditional on the report `z` of agent `i`. -/
noncomputable def interimMean (D : Fin 2 → TypeDensity) (i : Fin 2) (g : (Fin 2 → ℝ) → ℝ)
    (z : ℝ) : ℝ := ∫ y, g (Function.update y i z) ∂prior D

theorem isProfile_two {D : Fin 2 → TypeDensity} {θ : Fin 2 → ℝ} : IsProfile D θ ↔
    θ 0 ∈ Set.Icc (D 0).lo (D 0).hi ∧ θ 1 ∈ Set.Icc (D 1).lo (D 1).hi := Fin.forall_fin_two

theorem update_zero (y : Fin 2 → ℝ) (z : ℝ) : Function.update y 0 z = ![z, y 1] := by
  funext j; fin_cases j <;> simp

theorem update_one (y : Fin 2 → ℝ) (z : ℝ) : Function.update y 1 z = ![y 0, z] := by
  funext j; fin_cases j <;> simp

theorem measurable_pair_right (z : ℝ) : Measurable fun x : ℝ => (![z, x] : Fin 2 → ℝ) :=
  measurable_pi_iff.2 fun j => by fin_cases j <;> simp [measurable_id']

theorem measurable_pair_left (z : ℝ) : Measurable fun x : ℝ => (![x, z] : Fin 2 → ℝ) :=
  measurable_pi_iff.2 fun j => by fin_cases j <;> simp [measurable_id']

/-- The seller's interim expectation is an integral over the buyer's type. -/
theorem interimMean_zero (D : Fin 2 → TypeDensity) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (z : ℝ) : interimMean D 0 g z = ∫ x, g ![z, x] ∂(D 1).measure := by
  rw [← (measurePreserving_type D 1).map_eq, integral_map (measurable_pi_apply 1).aemeasurable
    (hg.comp (measurable_pair_right z)).aestronglyMeasurable]
  simp only [interimMean, update_zero]

/-- The buyer's interim expectation is an integral over the seller's type. -/
theorem interimMean_one (D : Fin 2 → TypeDensity) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (z : ℝ) : interimMean D 1 g z = ∫ x, g ![x, z] ∂(D 0).measure := by
  rw [← (measurePreserving_type D 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
    (hg.comp (measurable_pair_left z)).aestronglyMeasurable]
  simp only [interimMean, update_one]

theorem integrable_id_measure (D : TypeDensity) : Integrable (fun x : ℝ => x) D.measure := by
  have := D.isProbabilityMeasure
  exact Integrable.of_bound continuous_id.aestronglyMeasurable (|D.lo| + |D.hi|)
    ((ae_type_mem D).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)

namespace IsTradeRule

variable {D : Fin 2 → TypeDensity} {g : (Fin 2 → ℝ) → ℝ}

theorem isAdmissibleRule (hg : IsTradeRule D g) : IsAdmissibleRule D (tradeAlloc g) := by
  refine ⟨fun i => ?_, fun i => ⟨1, fun θ hθ => ?_⟩⟩
  · fin_cases i
    · exact hg.measurable.neg
    · exact hg.measurable
  · obtain ⟨h0, h1⟩ := hg.mem_Icc θ hθ
    fin_cases i
    · change |-g θ| ≤ 1
      rwa [abs_neg, abs_of_nonneg h0]
    · change |g θ| ≤ 1
      rwa [abs_of_nonneg h0]

theorem integrable_mul (hg : IsTradeRule D g) {W : (Fin 2 → ℝ) → ℝ} (hW : Integrable W (prior D)) :
    Integrable (fun θ => g θ * W θ) (prior D) := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_isProfile D] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.mem_Icc θ hθ).1]
  exact (hg.mem_Icc θ hθ).2

theorem integrable (hg : IsTradeRule D g) : Integrable g (prior D) := by
  have := isProbabilityMeasure_prior D
  simpa using hg.integrable_mul (integrable_const (1 : ℝ))

theorem interimMean_mem (hg : IsTradeRule D g) (i : Fin 2) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) : interimMean D i g z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : IsAdmissibleRule D fun θ (_ : Fin 2) => g θ := ⟨fun _ => hg.measurable, fun _ =>
    ⟨1, fun θ hθ => abs_le.2 ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩
  exact h.interimAlloc_mem (fun θ hθ => hg.mem_Icc θ hθ) hz

/-- For a function `f` of the type of agent `i`: `E[f(θ_i) g(θ)] = E[f(θ_i) Q_i(θ_i)]`. -/
theorem integral_mul_eq (hg : IsTradeRule D g) (i : Fin 2) {f : ℝ → ℝ}
    (hf : Integrable f (D i).measure) : ∫ θ, g θ * f (θ i) ∂prior D =
      ∫ z, f z * interimMean D i g z ∂(D i).measure := by
  have h : IsAdmissibleRule D fun θ (_ : Fin 2) => g θ := ⟨fun _ => hg.measurable, fun _ =>
    ⟨1, fun θ hθ => abs_le.2 ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩
  rw [integral_congr_ae (Eventually.of_forall fun θ => mul_comm (g θ) (f (θ i)))]
  exact (h.integral_mul_eq_interim (i := i) hf).2.2

/-- A rule that is monotone in the buyer's type has an increasing `Q_B`. -/
theorem monotoneOn_buyer (hg : IsTradeRule D g) (h : ∀ s ∈ Set.Icc (D 0).lo (D 0).hi,
    MonotoneOn (fun z => g ![s, z]) (Set.Icc (D 1).lo (D 1).hi)) :
    MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi) := by
  refine hg.isAdmissibleRule.monotoneOn_interimAlloc (i := 1) fun y hy => ?_
  simp only [update_one]
  exact h _ (hy 0)

/-- A rule that is decreasing in the seller's type has a decreasing `Q_S`. -/
theorem antitoneOn_seller (hg : IsTradeRule D g) (h : ∀ b ∈ Set.Icc (D 1).lo (D 1).hi,
    AntitoneOn (fun z => g ![z, b]) (Set.Icc (D 0).lo (D 0).hi)) :
    AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi) := by
  have h1 := hg.isAdmissibleRule.monotoneOn_interimAlloc (i := 0) fun y hy => by
    simp only [update_zero]
    exact (h _ (hy 1)).neg
  intro a ha b hb hab
  have h2 := h1 ha hb hab
  simp only [interimAlloc, tradeAlloc, Matrix.cons_val_zero, integral_neg] at h2
  exact neg_le_neg_iff.1 h2

end IsTradeRule

theorem isTradeRule_indicator {D : Fin 2 → TypeDensity} {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet S) : IsTradeRule D (S.indicator 1) ∧ IsYesNo D (S.indicator 1) := by
  refine ⟨⟨measurable_one.indicator hS, fun θ _ => ?_⟩, fun θ _ => ?_⟩ <;>
    by_cases h : θ ∈ S <;> simp [h]

/-! ### One seller -/

/-- **(3.55)** (Börgers, p. 64) for functions `Q`, `T` of one variable: truth telling is optimal for
a seller who trades with probability `Q` and receives `T` iff `Q` is decreasing and the receipts
satisfy (3.55). -/
theorem single_seller_isIC_iff {Q T : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi) :
    (∀ x ∈ Set.Icc lo hi, ∀ z ∈ Set.Icc lo hi, x * (1 - Q z) + T z ≤ T x + (1 - Q x) * x) ↔
      AntitoneOn Q (Set.Icc lo hi) ∧ ∀ x ∈ Set.Icc lo hi,
        T x = T hi + (1 - Q hi) * hi - (1 - Q x) * x - ∫ s in x..hi, (1 - Q s) := by
  have h1 : (∀ x ∈ Set.Icc lo hi, ∀ z ∈ Set.Icc lo hi,
      x * (1 - Q z) + T z ≤ T x + (1 - Q x) * x) ↔
      (⟨fun z => -Q z, fun z => -T z⟩ : Screening.DirectMechanism).IsIC (Set.Icc lo hi) := by
    refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
    simp only [Screening.DirectMechanism.payoff]
    constructor <;> intro h <;> linarith
  rw [h1, Screening.DirectMechanism.isIC_iff_payoff]
  have h2 : MonotoneOn (fun z => -Q z) (Set.Icc lo hi) ↔ AntitoneOn Q (Set.Icc lo hi) :=
    ⟨fun h a ha b hb hab => neg_le_neg_iff.1 (h ha hb hab), fun h => h.neg⟩
  rw [h2]
  refine and_congr_right fun hQ => ?_
  have hii : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, IntervalIntegrable Q volume a b :=
    fun a ha b hb => (hQ.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hle⟩
  have hhi : hi ∈ Set.Icc lo hi := ⟨hle, le_rfl⟩
  have h3 : ∀ x ∈ Set.Icc lo hi, ∫ s in x..hi, (1 - Q s) =
      hi - x - ((∫ s in lo..hi, Q s) - ∫ s in lo..x, Q s) := fun x hx => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hii x hx hi hhi),
      ← intervalIntegral.integral_add_adjacent_intervals (hii lo hlo x hx) (hii x hx hi hhi)]
    simp
  simp only [Screening.DirectMechanism.payoff, intervalIntegral.integral_neg]
  constructor
  · intro h x hx
    have e1 := h x hx
    have e2 := h hi hhi
    rw [h3 x hx]
    linarith
  · intro h x hx
    have e1 := h x hx
    have e2 := h lo hlo
    rw [h3 x hx] at e1
    rw [h3 lo hlo, intervalIntegral.integral_same] at e2
    linarith

namespace TradeMechanism

/-- The trade mechanism as a mechanism of Section 3.2: the seller gets `-q` and pays `-tS`. -/
def toDirect (M : TradeMechanism) : DirectMechanism (Fin 2) :=
  ⟨tradeAlloc M.q, fun θ => ![-M.tS θ, M.tB θ]⟩

variable (D : Fin 2 → TypeDensity) (M : TradeMechanism)

/-- `Q_S(θ_S)`: the probability of trade conditional on the seller's type (Börgers, p. 64). -/
noncomputable def QS : ℝ → ℝ := interimMean D 0 M.q

/-- `Q_B(θ_B)`: the probability of trade conditional on the buyer's type (Börgers, p. 64). -/
noncomputable def QB : ℝ → ℝ := interimMean D 1 M.q

/-- `T_S(θ_S)`: the expected receipt of the seller conditional on her type (Börgers, p. 64). -/
noncomputable def TS : ℝ → ℝ := interimMean D 0 M.tS

/-- `T_B(θ_B)`: the expected payment of the buyer conditional on his type (Börgers, p. 64). -/
noncomputable def TB : ℝ → ℝ := interimMean D 1 M.tB

/-- `U_S(θ_S) = T_S(θ_S) + (1 - Q_S(θ_S)) θ_S` (Börgers, p. 64). -/
noncomputable def US (x : ℝ) : ℝ := M.TS D x + (1 - M.QS D x) * x

/-- `U_B(θ_B) = Q_B(θ_B) θ_B - T_B(θ_B)` (Börgers, p. 64). -/
noncomputable def UB (x : ℝ) : ℝ := M.QB D x * x - M.TB D x

/-- Incentive compatibility for the seller; the left side is (3.56) (Börgers, p. 65). -/
def IsSellerIC : Prop := ∀ x ∈ Set.Icc (D 0).lo (D 0).hi, ∀ z ∈ Set.Icc (D 0).lo (D 0).hi,
  x * (1 - M.QS D z) + M.TS D z ≤ M.US D x

/-- Incentive compatibility for the buyer (Börgers, p. 64). -/
def IsBuyerIC : Prop := ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, ∀ z ∈ Set.Icc (D 1).lo (D 1).hi,
  x * M.QB D z - M.TB D z ≤ M.UB D x

/-- Incentive compatibility of a trade mechanism (Börgers, p. 64). -/
def IsIC : Prop := M.IsSellerIC D ∧ M.IsBuyerIC D

/-- Individual rationality of a trade mechanism (Börgers, p. 64): the seller expects at least the
value of the good, the buyer at least zero. -/
def IsIR : Prop := (∀ x ∈ Set.Icc (D 0).lo (D 0).hi, x ≤ M.US D x) ∧
  ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, 0 ≤ M.UB D x

/-- Ex post budget balance (Börgers, p. 65): the seller receives what the buyer pays. -/
def IsBalanced : Prop := ∀ θ, IsProfile D θ → M.tS θ = M.tB θ

/-- Ex ante budget balance (Börgers, p. 65): the expected transfers are equal. -/
def IsExAnteBalanced : Prop := ∫ θ, M.tS θ ∂prior D = ∫ θ, M.tB θ ∂prior D

/-- The rule is a measurable probability of trade, and the expected transfers exist, also
conditional on every type of the agent concerned. -/
structure IsAdmissible : Prop where
  rule : IsTradeRule D M.q
  direct : M.toDirect.IsAdmissible D

/-- The expected surplus `E[tB - tS]` of the buyer's payments over the seller's receipts. -/
noncomputable def surplus : ℝ := ∫ θ, (M.tB θ - M.tS θ) ∂prior D

/-- **(3.60)** (Börgers, p. 65): the sum of the utilities at a type vector. -/
def welfareAt (θ : Fin 2 → ℝ) : ℝ :=
  M.q θ * θ 1 - M.tB θ + (1 - M.q θ) * θ 0 + M.tS θ

/-- Expected welfare, the expectation of (3.60). -/
noncomputable def welfare : ℝ := ∫ θ, M.welfareAt θ ∂prior D

/-- **(3.60)**, the second line. -/
theorem equation_3_60 (θ : Fin 2 → ℝ) :
    M.welfareAt θ = θ 0 + M.q θ * (θ 1 - θ 0) + M.tS θ - M.tB θ := by
  rw [welfareAt]; ring

variable {D M}

theorem toDirect_zero (z : ℝ) : M.toDirect.Q D 0 z = -M.QS D z ∧ M.toDirect.T D 0 z = -M.TS D z ∧
    M.toDirect.U D 0 z = M.US D z - z := by
  have h1 : M.toDirect.Q D 0 z = -M.QS D z := by
    simp only [DirectMechanism.Q, interimAlloc, toDirect, tradeAlloc, Matrix.cons_val_zero,
      integral_neg, QS, interimMean]
  have h2 : M.toDirect.T D 0 z = -M.TS D z := by
    simp only [DirectMechanism.T, toDirect, Matrix.cons_val_zero, integral_neg, TS, interimMean]
  refine ⟨h1, h2, ?_⟩
  rw [DirectMechanism.U, h1, h2, US]
  ring

theorem toDirect_one (z : ℝ) : M.toDirect.Q D 1 z = M.QB D z ∧ M.toDirect.T D 1 z = M.TB D z ∧
    M.toDirect.U D 1 z = M.UB D z := by
  have h1 : M.toDirect.Q D 1 z = M.QB D z := rfl
  have h2 : M.toDirect.T D 1 z = M.TB D z := rfl
  refine ⟨h1, h2, ?_⟩
  rw [DirectMechanism.U, h1, h2, UB]
  ring

theorem isIC_toDirect : M.toDirect.IsIC D ↔ M.IsIC D := by
  rw [DirectMechanism.isIC_iff_forall, Fin.forall_fin_two]
  refine and_congr (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
    (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
  · rw [(toDirect_zero z).1, (toDirect_zero z).2.1, (toDirect_zero x).2.2]
    constructor <;> intro h <;> linarith
  · rw [(toDirect_one z).1, (toDirect_one z).2.1, (toDirect_one x).2.2]

theorem isIR_toDirect : M.toDirect.IsIR D ↔ M.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall, Fin.forall_fin_two]
  refine and_congr (forall₂_congr fun x _ => ?_) (forall₂_congr fun x _ => ?_)
  · rw [(toDirect_zero x).2.2, sub_nonneg]
  · rw [(toDirect_one x).2.2]

/-! ### Characterisation of incentive compatibility and individual rationality -/

/-- **(3.55)** (Börgers, p. 64). The mechanism is incentive compatible for the seller iff `Q_S` is
decreasing and `T_S(θ_S) = T_S(hi) + (1 - Q_S(hi)) hi - (1 - Q_S(θ_S)) θ_S -
∫_{θ_S}^{hi} (1 - Q_S)`, where `hi` is the highest type of the seller. -/
theorem claim_3_4_seller_isIC : M.IsSellerIC D ↔
    AntitoneOn (M.QS D) (Set.Icc (D 0).lo (D 0).hi) ∧ ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      M.TS D x = M.TS D (D 0).hi + (1 - M.QS D (D 0).hi) * (D 0).hi - (1 - M.QS D x) * x -
        ∫ s in x..(D 0).hi, (1 - M.QS D s) := single_seller_isIC_iff (D 0).lo_lt_hi.le

/-- Börgers, p. 64: for the buyer the conditions of Proposition 3.2 apply. -/
theorem claim_3_4_buyer_isIC : M.IsBuyerIC D ↔
    MonotoneOn (M.QB D) (Set.Icc (D 1).lo (D 1).hi) ∧ ∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      M.TB D x = M.TB D (D 1).lo + (x * M.QB D x - (D 1).lo * M.QB D (D 1).lo) -
        ∫ s in (D 1).lo..x, M.QB D s := by
  rw [← Screening.DirectMechanism.isIC_iff (K := ⟨M.QB D, M.TB D⟩)]
  refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
  rw [UB, Screening.DirectMechanism.payoff, mul_comm (M.QB D x)]

/-- Börgers, p. 65: in an incentive compatible mechanism the seller's gain from participation,
`U_S(θ_S) - θ_S`, is decreasing in her type. By (3.57) it is a maximum of the functions
`T_S(z) - θ_S Q_S(z)` of `θ_S`. -/
theorem claim_3_4_seller_gain_antitone (hM : IsTradeRule D M.q) (h : M.IsSellerIC D) :
    AntitoneOn (fun x => M.US D x - x) (Set.Icc (D 0).lo (D 0).hi) := by
  intro a ha b hb hab
  have h1 := h a ha b hb
  have h2 : a * M.QS D b ≤ b * M.QS D b :=
    mul_le_mul_of_nonneg_right hab (hM.interimMean_mem 0 hb).1
  have h3 : M.US D b = M.TS D b + (1 - M.QS D b) * b := rfl
  change M.US D b - b ≤ M.US D a - a
  linarith

/-- **(3.57)** (Börgers, p. 65): the gain of a seller of type `x` who reports `z`, over the value of
the good. -/
theorem equation_3_57 (x z : ℝ) :
    x * (1 - M.QS D z) + M.TS D z - x = M.TS D z - x * M.QS D z := by ring

/-- Börgers, pp. 64-65: an incentive compatible mechanism is individually rational iff the highest
type of the seller and the lowest type of the buyer participate; (3.65). -/
theorem claim_3_4_isIR (hM : IsTradeRule D M.q) (h : M.IsIC D) :
    M.IsIR D ↔ (D 0).hi ≤ M.US D (D 0).hi ∧ 0 ≤ M.UB D (D 1).lo := by
  refine ⟨fun h' => ⟨h'.1 _ (hi_mem _), h'.2 _ (lo_mem _)⟩,
    fun h' => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have := claim_3_4_seller_gain_antitone hM h.1 hx (hi_mem _) hx.2
    simp only at this
    linarith [h'.1]
  · have h1 := DirectMechanism.U_lowest_le (isIC_toDirect.2 h) (i := 1)
      (fun z hz => by rw [(toDirect_one z).1]; exact (hM.interimMean_mem 1 hz).1) hx
    rw [(toDirect_one x).2.2, (toDirect_one _).2.2] at h1
    exact h'.2.trans h1

/-! ### Expected transfers -/

namespace IsAdmissible

variable (hM : M.IsAdmissible D)
include hM

theorem measurable_tS : Measurable M.tS := by
  have := (hM.direct.measurable_t 0).neg
  simpa [toDirect, Pi.neg_def] using this

theorem measurable_tB : Measurable M.tB := hM.direct.measurable_t 1

theorem integrable_tS : Integrable M.tS (prior D) := by
  have := (hM.direct.integrable_t 0).neg
  simpa [toDirect, Pi.neg_def] using this

theorem integrable_tB : Integrable M.tB (prior D) := hM.direct.integrable_t 1

theorem interim_tS {z : ℝ} (hz : z ∈ Set.Icc (D 0).lo (D 0).hi) :
    Integrable (fun y => M.tS (Function.update y 0 z)) (prior D) := by
  have := (hM.direct.interim_t 0 z hz).neg
  simpa [toDirect, Pi.neg_def] using this

theorem interim_tB {z : ℝ} (hz : z ∈ Set.Icc (D 1).lo (D 1).hi) :
    Integrable (fun y => M.tB (Function.update y 1 z)) (prior D) := hM.direct.interim_t 1 z hz

end IsAdmissible

theorem isAdmissible_mk (hq : IsTradeRule D M.q) (h1 : Measurable M.tS) (h2 : Measurable M.tB)
    (h3 : Integrable M.tS (prior D)) (h4 : Integrable M.tB (prior D))
    (h5 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi,
      Integrable (fun y => M.tS (Function.update y 0 z)) (prior D))
    (h6 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi,
      Integrable (fun y => M.tB (Function.update y 1 z)) (prior D)) : M.IsAdmissible D := by
  refine ⟨hq, hq.isAdmissibleRule, ?_, ?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  exacts [⟨h1.neg, h2⟩, ⟨h3.neg, h4⟩, ⟨fun z hz => (h5 z hz).neg, h6⟩]

/-- Bounded measurable transfers have all expectations. -/
theorem isAdmissible_of_bdd (hq : IsTradeRule D M.q) (h1 : Measurable M.tS) (h2 : Measurable M.tB)
    {B : ℝ} (h3 : ∀ θ, IsProfile D θ → |M.tS θ| ≤ B ∧ |M.tB θ| ≤ B) : M.IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hup : ∀ (i : Fin 2) (z : ℝ), Measurable fun y : Fin 2 → ℝ => Function.update y i z :=
    fun i z => (measurable_replace i).comp measurable_prodMk_left
  refine isAdmissible_mk hq h1 h2 ?_ ?_ (fun z hz => ?_) fun z hz => ?_
  · exact Integrable.of_bound h1.aestronglyMeasurable B
      ((ae_isProfile D).mono fun θ hθ => (h3 θ hθ).1)
  · exact Integrable.of_bound h2.aestronglyMeasurable B
      ((ae_isProfile D).mono fun θ hθ => (h3 θ hθ).2)
  · exact Integrable.of_bound (h1.comp (hup 0 z)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun θ hθ => (h3 _ hθ).1)
  · exact Integrable.of_bound (h2.comp (hup 1 z)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun θ hθ => (h3 _ hθ).2)

theorem surplus_eq_sub (hM : M.IsAdmissible D) :
    M.surplus D = ∫ θ, M.tB θ ∂prior D - ∫ θ, M.tS θ ∂prior D :=
  integral_sub hM.integrable_tB hM.integrable_tS

theorem isExAnteBalanced_iff (hM : M.IsAdmissible D) : M.IsExAnteBalanced D ↔ M.surplus D = 0 := by
  rw [IsExAnteBalanced, surplus_eq_sub hM, sub_eq_zero, eq_comm]

/-- Ex post budget balance implies ex ante budget balance. -/
theorem IsBalanced.exAnte (h : M.IsBalanced D) : M.IsExAnteBalanced D :=
  integral_congr_ae ((ae_isProfile D).mono fun θ hθ => h θ hθ)

end TradeMechanism

/-- The gains from trade `θ_B - θ_S`. -/
def tradeGain (θ : Fin 2 → ℝ) : ℝ := θ 1 - θ 0

/-- The gains from trade in terms of the functions `ψ_B`, `ψ_S` of Assumption 3.3 (Börgers, p. 70):
`ψ_B(θ_B) - ψ_S(θ_S)` with `ψ_B(x) = x - (1 - F_B(x)) / f_B(x)`, `ψ_S(x) = x + F_S(x) / f_S(x)`. -/
noncomputable def virtualGain (D : Fin 2 → TypeDensity) (θ : Fin 2 → ℝ) : ℝ :=
  (D 1).virtualValue (θ 1) - (D 0).virtualCost (θ 0)

theorem measurable_tradeGain : Measurable tradeGain :=
  (measurable_pi_apply 1).sub (measurable_pi_apply 0)

theorem measurable_virtualGain (D : Fin 2 → TypeDensity) : Measurable (virtualGain D) :=
  ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).comp (measurable_pi_apply 1)).sub
    ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).comp (measurable_pi_apply 0))

theorem integrable_type (D : Fin 2 → TypeDensity) (i : Fin 2) :
    Integrable (fun θ => θ i) (prior D) :=
  (measurePreserving_type D i).integrable_comp_of_integrable (integrable_id_measure (D i))

theorem integrable_tradeGain (D : Fin 2 → TypeDensity) : Integrable tradeGain (prior D) :=
  (integrable_type D 1).sub (integrable_type D 0)

theorem integrable_value (D : Fin 2 → TypeDensity) :
    Integrable (fun θ => (D 1).virtualValue (θ 1)) (prior D) :=
  (measurePreserving_type D 1).integrable_comp_of_integrable
    (MWG.MechanismDesign.mss_integrable_virtualValue (D 1))

theorem integrable_cost (D : Fin 2 → TypeDensity) :
    Integrable (fun θ => (D 0).virtualCost (θ 0)) (prior D) :=
  (measurePreserving_type D 0).integrable_comp_of_integrable
    (MWG.MechanismDesign.mss_integrable_virtualCost (D 0))

theorem integrable_virtualGain (D : Fin 2 → TypeDensity) : Integrable (virtualGain D) (prior D) :=
  (integrable_value D).sub (integrable_cost D)

theorem integral_cost (D : Fin 2 → TypeDensity) :
    ∫ θ, (D 0).virtualCost (θ 0) ∂prior D = (D 0).hi := by
  obtain ⟨h1, h2, h3⟩ := MWG.MechanismDesign.mss_integral_virtualCost (D 0)
  rw [← h3, ← h2, ← h1, ← (measurePreserving_type D 0).map_eq]
  refine (integral_map (measurable_pi_apply 0).aemeasurable ?_).symm
  exact (MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).aestronglyMeasurable

/-- The right side `K = hi_S - E[θ_S + F_S(θ_S)/f_S(θ_S)]` of the budget constraint (3.68)
(Börgers, p. 70) is zero, whatever the distributions. -/
theorem claim_3_4_K_zero (D : Fin 2 → TypeDensity) :
    (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D = 0 := by rw [integral_cost, sub_self]

namespace TradeMechanism

variable {D : Fin 2 → TypeDensity} {M : TradeMechanism}

/-- **(3.58)** (Börgers, p. 65): the expected receipt of the seller in an incentive compatible
mechanism, and the shorter form `E[q ψ_S(θ_S)] + U_S(hi) - hi`. -/
theorem equation_3_58 (hM : M.IsAdmissible D) (h : M.IsIC D) :
    ∫ θ, M.tS θ ∂prior D = M.US D (D 0).hi -
        ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D ∧
      ∫ θ, M.tS θ ∂prior D = ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D +
        (M.US D (D 0).hi - (D 0).hi) := by
  have h1 := (DirectMechanism.expected_payment_virtualCost hM.direct (isIC_toDirect.2 h) 0).2
  rw [(toDirect_zero _).2.2] at h1
  have e1 : ∫ θ, M.toDirect.t θ 0 ∂prior D = -∫ θ, M.tS θ ∂prior D := by
    simp only [toDirect, Matrix.cons_val_zero, integral_neg]
  have e2 : ∫ θ, (D 0).virtualCost (θ 0) * M.toDirect.q θ 0 ∂prior D =
      -∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [toDirect, tradeAlloc, Matrix.cons_val_zero]
    ring
  rw [e1, e2] at h1
  have h2 : ∫ θ, M.tS θ ∂prior D = ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D +
      (M.US D (D 0).hi - (D 0).hi) := by linarith
  refine ⟨?_, h2⟩
  have e3 : ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D =
      ∫ θ, (D 0).virtualCost (θ 0) ∂prior D - ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_sub (integrable_cost D) (hM.rule.integrable_mul (integrable_cost D))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [e3, integral_cost, h2]
  ring

/-- **(3.59)** (Börgers, p. 65): the expected payment of the buyer in an incentive compatible
mechanism. -/
theorem equation_3_59 (hM : M.IsAdmissible D) (h : M.IsIC D) :
    ∫ θ, M.tB θ ∂prior D = -M.UB D (D 1).lo + ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D := by
  have h1 := (DirectMechanism.expected_payment_virtualValue hM.direct (isIC_toDirect.2 h) 1).2
  rw [(toDirect_one _).2.2] at h1
  have e1 : ∫ θ, M.toDirect.t θ 1 ∂prior D = ∫ θ, M.tB θ ∂prior D := rfl
  have e2 : ∫ θ, (D 1).virtualValue (θ 1) * M.toDirect.q θ 1 ∂prior D =
      ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D :=
    integral_congr_ae (Eventually.of_forall fun θ => mul_comm _ _)
  rw [e1, e2] at h1
  linarith

/-- The budget of an incentive compatible mechanism (Börgers, (3.66), (3.67), p. 69):
`E[tB - tS] = E[q (ψ_B(θ_B) - ψ_S(θ_S))] - U_B(lo_B) - (U_S(hi_S) - hi_S)`. -/
theorem surplus_eq (hM : M.IsAdmissible D) (h : M.IsIC D) :
    M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D - M.UB D (D 1).lo -
      (M.US D (D 0).hi - (D 0).hi) := by
  have e : ∫ θ, M.q θ * virtualGain D θ ∂prior D =
      ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D -
        ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_sub (hM.rule.integrable_mul (integrable_value D))
      (hM.rule.integrable_mul (integrable_cost D))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [virtualGain]; ring)
  rw [surplus_eq_sub hM, (equation_3_58 hM h).2, equation_3_59 hM h, e]
  ring

/-- **(3.68)** (Börgers, pp. 69-70): in an incentive compatible and individually rational mechanism
the surplus is at most `E[q (ψ_B(θ_B) - ψ_S(θ_S))]`, with equality iff the highest type of the
seller and the lowest type of the buyer do not gain from participation. -/
theorem surplus_le (hM : M.IsAdmissible D) (h : M.IsIC D) (hIR : M.IsIR D) :
    M.surplus D ≤ ∫ θ, M.q θ * virtualGain D θ ∂prior D ∧
      (M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D ↔
        M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0) := by
  have h1 := hIR.1 _ (hi_mem _)
  have h2 := hIR.2 _ (lo_mem _)
  rw [surplus_eq hM h]
  refine ⟨by linarith, fun h' => ⟨by linarith, by linarith⟩, fun h' => ?_⟩
  rw [h'.1, h'.2]
  ring

/-- Expected welfare is the expected value of the seller's good plus the realised gains from trade
minus the surplus that the designer keeps (Börgers, (3.60) and p. 69). -/
theorem welfare_eq (hM : M.IsAdmissible D) :
    M.welfare D = ∫ θ, θ 0 ∂prior D + ∫ θ, M.q θ * tradeGain θ ∂prior D - M.surplus D := by
  have h1 := hM.rule.integrable_mul (integrable_tradeGain D)
  have h2 : Integrable (fun θ => θ 0 + M.q θ * tradeGain θ) (prior D) :=
    (integrable_type D 0).add h1
  have h3 : Integrable (fun θ => M.tB θ - M.tS θ) (prior D) :=
    hM.integrable_tB.sub hM.integrable_tS
  rw [surplus, ← integral_add (integrable_type D 0) h1, ← integral_sub h2 h3]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [welfareAt, tradeGain]
  ring

/-! ### Ex ante and ex post budget balance -/

/-- Constants are added to the seller's receipt and the buyer's payment. -/
def shift (M : TradeMechanism) (a b : ℝ) : TradeMechanism :=
  ⟨M.q, fun θ => M.tS θ + a, fun θ => M.tB θ + b⟩

theorem shift_isAdmissible (hM : M.IsAdmissible D) (a b : ℝ) : (M.shift a b).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  exact isAdmissible_mk hM.rule (hM.measurable_tS.add_const a) (hM.measurable_tB.add_const b)
    (hM.integrable_tS.add (integrable_const a)) (hM.integrable_tB.add (integrable_const b))
    (fun z hz => (hM.interim_tS hz).add (integrable_const a))
    fun z hz => (hM.interim_tB hz).add (integrable_const b)

theorem shift_interim (hM : M.IsAdmissible D) (a b : ℝ) :
    (∀ z ∈ Set.Icc (D 0).lo (D 0).hi, (M.shift a b).TS D z = M.TS D z + a) ∧
      ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, (M.shift a b).TB D z = M.TB D z + b := by
  have := isProbabilityMeasure_prior D
  constructor <;> intro z hz
  · simp only [TS, interimMean, shift]
    rw [integral_add (hM.interim_tS hz) (integrable_const a)]
    simp
  · simp only [TB, interimMean, shift]
    rw [integral_add (hM.interim_tB hz) (integrable_const b)]
    simp

theorem shift_surplus (hM : M.IsAdmissible D) (a b : ℝ) :
    (M.shift a b).surplus D = M.surplus D + b - a := by
  have := isProbabilityMeasure_prior D
  have e : ∀ θ, (M.shift a b).tB θ - (M.shift a b).tS θ = (M.tB θ - M.tS θ) + (b - a) :=
    fun θ => by simp only [shift]; ring
  have h3 : Integrable (fun θ => M.tB θ - M.tS θ) (prior D) :=
    hM.integrable_tB.sub hM.integrable_tS
  simp only [surplus, e]
  rw [integral_add h3 (integrable_const _)]
  simp
  ring

theorem shift_isIC (hM : M.IsAdmissible D) (a b : ℝ) : (M.shift a b).IsIC D ↔ M.IsIC D := by
  obtain ⟨h1, h2⟩ := shift_interim hM a b
  have e1 : (M.shift a b).QS D = M.QS D := rfl
  have e2 : (M.shift a b).QB D = M.QB D := rfl
  refine and_congr (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
    (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
  · rw [US, US, h1 x hx, h1 z hz, e1]
    constructor <;> intro h <;> linarith
  · rw [UB, UB, h2 x hx, h2 z hz, e2]
    constructor <;> intro h <;> linarith

/-- Two mechanisms with the same rule and the same interim transfers are incentive compatible, and
individually rational, together. -/
theorem same_interim {M' : TradeMechanism} (hq : M'.q = M.q)
    (h0 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z)
    (h1 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z) :
    (M'.IsIC D ↔ M.IsIC D) ∧ (M'.IsIR D ↔ M.IsIR D) := by
  have e1 : M'.QS D = M.QS D := by rw [QS, QS, hq]
  have e2 : M'.QB D = M.QB D := by rw [QB, QB, hq]
  refine ⟨and_congr (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
    (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_),
    and_congr (forall₂_congr fun x hx => ?_) (forall₂_congr fun x hx => ?_)⟩
  · rw [US, US, h0 x hx, h0 z hz, e1]
  · rw [UB, UB, h1 x hx, h1 z hz, e2]
  · rw [US, US, h0 x hx, e1]
  · rw [UB, UB, h1 x hx, e2]

/-- Börgers, p. 65: it suffices to find ex ante budget balanced mechanisms. For each of them some
mechanism with the same trading rule and the same interim expected transfers is budget balanced at
every type vector, and it is incentive compatible, or individually rational, together with the
given one. -/
theorem claim_3_4_exante_to_expost (hM : M.IsAdmissible D) (h : M.IsExAnteBalanced D) :
    ∃ M' : TradeMechanism, M'.IsAdmissible D ∧ M'.q = M.q ∧ (∀ θ, M'.tS θ = M'.tB θ) ∧
      (∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z) ∧
      (∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z) ∧
      (M'.IsIC D ↔ M.IsIC D) ∧ (M'.IsIR D ↔ M.IsIR D) := by
  have hrev : M.toDirect.revenue D = ∫ θ, (fun _ => (0 : ℝ)) θ ∂prior D := by
    rw [DirectMechanism.revenue, Fin.sum_univ_two]
    have e1 : ∫ θ, M.toDirect.t θ 0 ∂prior D = -∫ θ, M.tS θ ∂prior D := by
      simp only [toDirect, Matrix.cons_val_zero, integral_neg]
    have e2 : ∫ θ, M.toDirect.t θ 1 ∂prior D = ∫ θ, M.tB θ ∂prior D := rfl
    rw [e1, e2, h]
    simp
  obtain ⟨K, hK, ⟨hq, hT⟩, hsum'⟩ := proposition_3_6_equality hM.direct measurable_const
    (integrable_zero _ _ _) hrev
  have hsum : ∀ θ, ∑ i, K.t θ i = (0 : ℝ) := hsum'
  set M' : TradeMechanism := ⟨M.q, fun θ => -K.t θ 0, fun θ => K.t θ 1⟩ with hM'
  have hd : M'.toDirect = K := by
    have h1 : M'.toDirect.q = K.q := hq.symm
    have h2 : M'.toDirect.t = K.t := by
      funext θ j
      fin_cases j <;> simp [toDirect, hM']
    cases K
    simp only [toDirect] at h1 h2 ⊢
    rw [h1, h2]
  have h0 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z := fun z hz => by
    have := hT 0 z hz
    rw [← hd, (toDirect_zero z).2.1, (toDirect_zero z).2.1] at this
    linarith
  have h1 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z := fun z hz => by
    have := hT 1 z hz
    rwa [← hd, (toDirect_one z).2.1, (toDirect_one z).2.1] at this
  obtain ⟨h2, h3⟩ := same_interim (M := M) (M' := M') rfl h0 h1
  refine ⟨M', ⟨hM.rule, by rw [hd]; exact hK⟩, rfl, fun θ => ?_, h0, h1, h2, h3⟩
  have := hsum θ
  rw [Fin.sum_univ_two] at this
  change -K.t θ 0 = K.t θ 1
  linarith

/-- Börgers, pp. 69-70: if the budget of an incentive compatible and individually rational mechanism
has an expected surplus, the surplus can be given to the traders. The new mechanism has the same
trading rule, balances the budget at every type vector, and yields at least the same welfare. -/
theorem claim_3_4_surplus_to_expost (hM : M.IsAdmissible D) (h : M.IsIC D) (hIR : M.IsIR D)
    (hs : 0 ≤ M.surplus D) :
    ∃ M' : TradeMechanism, M'.IsAdmissible D ∧ M'.q = M.q ∧ (∀ θ, M'.tS θ = M'.tB θ) ∧
      M'.IsIC D ∧ M'.IsIR D ∧ M'.welfare D = M.welfare D + M.surplus D := by
  have h1 := shift_isAdmissible hM (M.surplus D) 0
  have h2 : (M.shift (M.surplus D) 0).surplus D = 0 := by rw [shift_surplus hM]; ring
  obtain ⟨M', a1, a2, a3, -, -, a4, a5⟩ :=
    claim_3_4_exante_to_expost h1 ((isExAnteBalanced_iff h1).2 h2)
  refine ⟨M', a1, a2, a3, a4.2 ((shift_isIC hM _ _).2 h), a5.2 ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have e : (M.shift (M.surplus D) 0).QS D = M.QS D := rfl
    have := hIR.1 x hx
    rw [US] at this ⊢
    rw [(shift_interim hM _ _).1 x hx, e]
    linarith
  · have e : (M.shift (M.surplus D) 0).QB D = M.QB D := rfl
    have := hIR.2 x hx
    rw [UB] at this ⊢
    rw [(shift_interim hM _ _).2 x hx, e]
    linarith
  · have e : M'.surplus D = 0 := by simp [surplus, a3]
    rw [welfare_eq a1, welfare_eq hM, e, a2]
    simp only [shift]
    ring

end TradeMechanism

/-! ### Payments for a given trading rule -/

/-- The mechanism with the trading rule `g` in which each trader's transfer depends on the own type
only, the highest type of the seller gets the utility `hi_S`, and the lowest type of the buyer gets
the utility zero. -/
noncomputable def tradeCanonical (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) :
    TradeMechanism where
  q := g
  tS θ := -(canonical D (tradeAlloc g)
    ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t θ 0
  tB θ := (canonical D (tradeAlloc g)
    ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t θ 1

theorem tradeCanonical_toDirect (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) :
    (tradeCanonical D g).toDirect = canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0] := by
  have h2 : (tradeCanonical D g).toDirect.t = (canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t := by
    funext θ j
    fin_cases j <;> simp [TradeMechanism.toDirect, tradeCanonical]
  have h1 : (tradeCanonical D g).toDirect.q = (canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).q := rfl
  calc (tradeCanonical D g).toDirect
      = ⟨(tradeCanonical D g).toDirect.q, (tradeCanonical D g).toDirect.t⟩ := rfl
    _ = _ := by rw [h1, h2]

/-- The mechanism `tradeCanonical D g` for a rule with decreasing `Q_S` and increasing `Q_B`: it is
incentive compatible and individually rational, and the constraints of the highest type of the
seller and the lowest type of the buyer bind. -/
theorem tradeCanonical_spec {D : Fin 2 → TypeDensity} {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g)
    (hS : AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi))
    (hB : MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi)) :
    (tradeCanonical D g).IsAdmissible D ∧ (tradeCanonical D g).IsIC D ∧
      (tradeCanonical D g).IsIR D ∧ (tradeCanonical D g).US D (D 0).hi = (D 0).hi ∧
      (tradeCanonical D g).UB D (D 1).lo = 0 := by
  set u : Fin 2 → ℝ := ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0] with hu
  have hd : (tradeCanonical D g).toDirect = canonical D (tradeAlloc g) u :=
    tradeCanonical_toDirect D g
  have hQ0 : ∀ z, interimAlloc D (tradeAlloc g) 0 z = -interimMean D 0 g z := fun z => by
    simp only [interimAlloc, tradeAlloc, Matrix.cons_val_zero, integral_neg, interimMean]
  have hA : (tradeCanonical D g).IsAdmissible D :=
    ⟨hg, by rw [hd]; exact hg.isAdmissibleRule.canonical_isAdmissible u⟩
  have hIC : (tradeCanonical D g).IsIC D := by
    rw [← TradeMechanism.isIC_toDirect, hd]
    refine canonical_isIC D (q := tradeAlloc g) (Fin.forall_fin_two.2 ⟨?_, hB⟩) u
    intro a ha b hb hab
    rw [hQ0, hQ0]
    exact neg_le_neg (hS ha hb hab)
  have h1 : (tradeCanonical D g).US D (D 0).hi = (D 0).hi := by
    have h := (TradeMechanism.toDirect_zero (M := tradeCanonical D g) (D := D) (D 0).hi).2.2
    rw [hd, (canonical_interim D _ u 0 (hi_mem _)).2] at h
    simp only [hQ0, intervalIntegral.integral_neg, hu, Matrix.cons_val_zero] at h
    linarith
  have h2 : (tradeCanonical D g).UB D (D 1).lo = 0 := by
    have h := (TradeMechanism.toDirect_one (M := tradeCanonical D g) (D := D) (D 1).lo).2.2
    rw [hd, canonical_U_lowest] at h
    simpa [hu] using h.symm
  exact ⟨hA, hIC, (TradeMechanism.claim_3_4_isIR hg hIC).2 ⟨h1.ge, h2.ge⟩, h1, h2⟩

namespace TradeMechanism

variable {D : Fin 2 → TypeDensity} {M : TradeMechanism}

/-- The payment formulas (iii) of Proposition 3.13 and (ii) of Proposition 3.14 (Börgers, pp. 71,
72): `T_S(θ_S) = hi_S - (1 - Q_S(θ_S)) θ_S - ∫_{θ_S}^{hi_S} (1 - Q_S)` and
`T_B(θ_B) = θ_B Q_B(θ_B) - ∫_{lo_B}^{θ_B} Q_B`. -/
def HasTightPayments (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      M.TB D x = x * M.QB D x - ∫ s in (D 1).lo..x, M.QB D s) ∧
    ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      M.TS D x = (D 0).hi - (1 - M.QS D x) * x - ∫ s in x..(D 0).hi, (1 - M.QS D s)

/-- The payment formulas say that the highest type of the seller and the lowest type of the buyer
do not gain from participation, provided that the mechanism is incentive compatible. -/
theorem hasTightPayments_iff (h : M.IsIC D) : M.HasTightPayments D ↔
    M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0 := by
  constructor
  · intro h'
    have h1 := h'.2 _ (hi_mem _)
    have h2 := h'.1 _ (lo_mem _)
    rw [intervalIntegral.integral_same] at h1 h2
    exact ⟨by rw [US]; linarith, by rw [UB]; linarith⟩
  · rintro ⟨h1, h2⟩
    rw [US] at h1
    rw [UB] at h2
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [(claim_3_4_buyer_isIC.1 h.2).2 x hx]
      linarith
    · rw [(claim_3_4_seller_isIC.1 h.1).2 x hx]
      linarith

/-- With monotone `Q_S` and `Q_B` the payment formulas give incentive compatibility and individual
rationality. -/
theorem HasTightPayments.isIC (h : M.HasTightPayments D)
    (hS : AntitoneOn (M.QS D) (Set.Icc (D 0).lo (D 0).hi))
    (hB : MonotoneOn (M.QB D) (Set.Icc (D 1).lo (D 1).hi)) : M.IsIC D := by
  have h1 := h.2 _ (hi_mem _)
  have h2 := h.1 _ (lo_mem _)
  rw [intervalIntegral.integral_same] at h1 h2
  refine ⟨claim_3_4_seller_isIC.2 ⟨hS, fun x hx => ?_⟩, claim_3_4_buyer_isIC.2 ⟨hB, fun x hx => ?_⟩⟩
  · rw [h.2 x hx]; linarith
  · rw [h.1 x hx]; linarith

/-- **The designer's choice variables** (Börgers, (3.64)-(3.68), pp. 69-70, with the monotonicities
in (3.64) corrected). A measurable trading rule belongs to some incentive compatible, individually
rational and ex post budget balanced mechanism iff `Q_S` is decreasing, `Q_B` is increasing, and
`0 ≤ E[q (ψ_B(θ_B) - ψ_S(θ_S))]`. -/
theorem claim_3_4_implementable {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    (∃ M : TradeMechanism, M.q = g ∧ M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D ∧ M.IsBalanced D) ↔
      AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi) ∧
        MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi) ∧
        0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D := by
  constructor
  · rintro ⟨M, rfl, hM, hIC, hIR, hbal⟩
    refine ⟨(claim_3_4_seller_isIC.1 hIC.1).1, (claim_3_4_buyer_isIC.1 hIC.2).1, ?_⟩
    rw [← (isExAnteBalanced_iff hM).1 hbal.exAnte]
    exact (surplus_le hM hIC hIR).1
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec hg h1 h2
    have hs := (surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩
    obtain ⟨M', b1, b2, b3, b4, b5, -⟩ :=
      claim_3_4_surplus_to_expost a1 a2 a3 (by rw [hs]; exact h3)
    exact ⟨M', b2, b1, b4, b5, fun θ _ => b3 θ⟩

end TradeMechanism

end Borgers.BayesianExamples
