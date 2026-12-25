/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.TradeImpossibility
import BorgersDominantExamples.DominantSetup

/-!
# Bilateral trade: dominant strategies and ex post individual rationality

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.4.1 and 4.4.2 (pp. 90-91).

* The mechanisms are those of Definition 3.9, `BayesianExamples.TradeMechanism`: the trading rule
  `q`, the seller's receipt `tS`, the buyer's payment `tB`. Agent `0` is the seller, agent `1` the
  buyer; the types lie in `[lo 0, hi 0]` and `[lo 1, hi 1]`. In the setup of Chapter 4 the seller
  has the allocation `-q` and the payment `-tS` (`TradeMechanism.toDirect`), so that her utility is
  measured from the value of keeping the good.
* `isDSIC_trade_iff`, `isExPostIR_trade_iff`, `isBalanced_trade_iff`: the three requirements in the
  notation of the book. `isDSIC_iff_isDominant`, `isExPostIR_iff_trade`: they are the conditions
  used in Chapter 3 for types with densities, and they imply the Bayesian ones
  (`claim_4_4_bayesian`).
* `proposition_4_9`, `proposition_4_10`; `claim_4_4_random_rules`: dominant strategy incentive
  compatibility for random trading rules.
* `claim_4_4_revelation`: the revelation principle for bilateral trade.
-/

namespace Borgers.DominantExamples

open MeasureTheory
open Borgers.BayesianExamples (TradeMechanism MixedStrategies)
open MWG.MechanismDesign (TypeDensity)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### The three requirements -/

theorem trade_isTypeProfile {θ : Fin 2 → ℝ} : IsTypeProfile lo hi θ ↔
    θ 0 ∈ Set.Icc (lo 0) (hi 0) ∧ θ 1 ∈ Set.Icc (lo 1) (hi 1) := Fin.forall_fin_two

theorem trade_isTypeProfile_mk {s b : ℝ} : IsTypeProfile lo hi ![s, b] ↔
    s ∈ Set.Icc (lo 0) (hi 0) ∧ b ∈ Set.Icc (lo 1) (hi 1) := by
  rw [trade_isTypeProfile]; simp

theorem trade_eta (θ : Fin 2 → ℝ) : ![θ 0, θ 1] = θ := by
  funext j; fin_cases j <;> rfl

/-- The trading rule is deterministic, as in Definition 3.9 (Börgers, pp. 63, 90). -/
def IsDeterministicTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ = 0 ∨ M.q θ = 1

/-- The values of the trading rule are probabilities. -/
def IsRandomTrade (lo hi : Fin 2 → ℝ) (M : TradeMechanism) : Prop :=
  ∀ θ, IsTypeProfile lo hi θ → M.q θ ∈ Set.Icc (0 : ℝ) 1

theorem IsDeterministicTrade.isRandomTrade (h : IsDeterministicTrade lo hi M) :
    IsRandomTrade lo hi M := fun θ hθ => by rcases h θ hθ with h | h <;> rw [h] <;> simp

/-- The utilities at the types `θ` (Börgers, p. 90): `t_S + (1 - q) θ_S` for the seller, from which
the value `θ_S` of keeping the good is subtracted, and `θ_B q - t_B` for the buyer. -/
theorem trade_expostUtility (M : TradeMechanism) (θ : Fin 2 → ℝ) :
    expostUtility M.toDirect θ 0 = M.tS θ + (1 - M.q θ) * θ 0 - θ 0 ∧
      expostUtility M.toDirect θ 1 = θ 1 * M.q θ - M.tB θ := by
  constructor
  · simp only [expostUtility, TradeMechanism.toDirect, BayesianExamples.tradeAlloc,
      Matrix.cons_val_zero]
    ring
  · simp [expostUtility, TradeMechanism.toDirect, BayesianExamples.tradeAlloc]

/-- Definition 4.1 for bilateral trade: for every type of the buyer the seller cannot gain by a
false report, and for every type of the seller the buyer cannot. -/
theorem isDSIC_trade_iff : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), ∀ x ∈ Set.Icc (lo 0) (hi 0), ∀ z ∈ Set.Icc (lo 0) (hi 0),
      M.tS ![z, b] + (1 - M.q ![z, b]) * x ≤ M.tS ![x, b] + (1 - M.q ![x, b]) * x) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ x ∈ Set.Icc (lo 1) (hi 1), ∀ z ∈ Set.Icc (lo 1) (hi 1),
      x * M.q ![s, z] - M.tB ![s, z] ≤ x * M.q ![s, x] - M.tB ![s, x] := by
  have e0 : ∀ (θ : Fin 2 → ℝ) (x z : ℝ), x * M.toDirect.q (Function.update θ 0 z) 0 -
      M.toDirect.t (Function.update θ 0 z) 0 = M.tS ![z, θ 1] - x * M.q ![z, θ 1] :=
    fun θ x z => by
      rw [BayesianExamples.update_zero]
      simp only [TradeMechanism.toDirect, BayesianExamples.tradeAlloc, Matrix.cons_val_zero]
      ring
  have e1 : ∀ (θ : Fin 2 → ℝ) (x z : ℝ), x * M.toDirect.q (Function.update θ 1 z) 1 -
      M.toDirect.t (Function.update θ 1 z) 1 = x * M.q ![θ 0, z] - M.tB ![θ 0, z] :=
    fun θ x z => by
      rw [BayesianExamples.update_one]
      simp [TradeMechanism.toDirect, BayesianExamples.tradeAlloc]
  constructor
  · intro h
    refine ⟨fun b hb x hx z hz => ?_, fun s hs x hx z hz => ?_⟩
    · have := h 0 ![x, b] (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) x hx z hz
      rw [e0, e0] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
    · have := h 1 ![s, x] (trade_isTypeProfile_mk.2 ⟨hs, hx⟩) x hx z hz
      rw [e1, e1] at this
      simpa using this
  · rintro ⟨h0, h1⟩
    refine Fin.forall_fin_two.2 ⟨fun θ hθ x hx z hz => ?_, fun θ hθ x hx z hz => ?_⟩
    · rw [e0, e0]
      linarith [h0 _ (hθ 1) x hx z hz]
    · rw [e1, e1]
      exact h1 _ (hθ 0) x hx z hz

/-- Definition 4.2 for bilateral trade: at every type vector the seller has at least the utility
`θ_S` of keeping the good, that is `θ_S q ≤ t_S`, and `t_B ≤ θ_B q`. -/
theorem isExPostIR_trade_iff : IsExPostIR lo hi M.toDirect ↔
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
      s * M.q ![s, b] ≤ M.tS ![s, b] ∧ M.tB ![s, b] ≤ b * M.q ![s, b] := by
  constructor
  · intro h s hs b hb
    have h1 := h _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have h2 := h1 0
    have h3 := h1 1
    rw [(trade_expostUtility M _).1] at h2
    rw [(trade_expostUtility M _).2] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 h3
    constructor <;> linarith
  · intro h θ hθ
    have h1 := h _ (hθ 0) _ (hθ 1)
    rw [trade_eta] at h1
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [(trade_expostUtility M θ).1]; linarith [h1.1]
    · rw [(trade_expostUtility M θ).2]; linarith [h1.2]

/-- Ex post exact budget balance (Börgers, p. 92): `t_B(θ) = t_S(θ)` for all `θ`. -/
theorem isBalanced_trade_iff : IsExactlyBalanced lo hi M.toDirect (fun _ => 0) ↔
    ∀ θ, IsTypeProfile lo hi θ → M.tB θ = M.tS θ := by
  refine forall₂_congr fun θ _ => ?_
  rw [Fin.sum_univ_two]
  simp only [TradeMechanism.toDirect, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- For types with densities on `[lo_i, hi_i]` the condition is the one used in Chapter 3. -/
theorem isDSIC_iff_isDominant (D : Fin 2 → TypeDensity) :
    IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect ↔ M.IsDominant D := by
  rw [isDSIC_trade_iff, TradeMechanism.IsDominant]
  refine and_congr (forall₂_congr fun b _ => forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
    Iff.rfl
  constructor <;> intro h <;> linarith

theorem isExPostIR_iff_trade (D : Fin 2 → TypeDensity) :
    IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect ↔
      BayesianExamples.TradeMechanism.IsExPostIR D M := by
  refine forall₂_congr fun θ _ => ?_
  rw [Fin.forall_fin_two, (trade_expostUtility M θ).1, (trade_expostUtility M θ).2]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro h <;> linarith

/-- A dominant strategy incentive-compatible and ex post individually rational trade mechanism has
the Bayesian properties of Chapter 3 for all distributions of the types. -/
theorem claim_4_4_bayesian (D : Fin 2 → TypeDensity) (hM : M.IsAdmissible D)
    (hIC : IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect)
    (hIR : IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) M.toDirect) :
    M.IsIC D ∧ M.IsIR D :=
  ⟨((isDSIC_iff_isDominant D).1 hIC).isIC hM, ((isExPostIR_iff_trade D).1 hIR).isIR hM⟩

/-! ### Propositions 4.9 and 4.10 -/

/-- **Proposition 4.9** (Börgers, pp. 90-91; stated there without proof). A direct mechanism with a
deterministic trading rule is dominant strategy incentive-compatible iff for every type `b` of the
buyer there are a cutoff `p` and payments `τ`, `τ'` with `τ' - τ = p` such that sellers below `p`
trade and receive `τ'`, sellers above `p` do not trade and receive `τ`, and seller `p` has one of
the two; and for every type `s` of the seller there are such a cutoff and payments for the buyer,
who trades if his type is above the cutoff. The cutoffs need not be possible types (endnote 3). -/
theorem proposition_4_9 (hq : IsDeterministicTrade lo hi M) : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), ∃ p τ τ' : ℝ, ∀ s ∈ Set.Icc (lo 0) (hi 0),
      (s < p → M.q ![s, b] = 1 ∧ M.tS ![s, b] = τ') ∧
      (p < s → M.q ![s, b] = 0 ∧ M.tS ![s, b] = τ) ∧
      (s = p → (M.q ![s, b] = 0 ∧ M.tS ![s, b] = τ) ∨ (M.q ![s, b] = 1 ∧ M.tS ![s, b] = τ')) ∧
      τ' - τ = p) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∃ p τ τ' : ℝ, ∀ b ∈ Set.Icc (lo 1) (hi 1),
      (b < p → M.q ![s, b] = 0 ∧ M.tB ![s, b] = τ) ∧
      (p < b → M.q ![s, b] = 1 ∧ M.tB ![s, b] = τ') ∧
      (b = p → (M.q ![s, b] = 0 ∧ M.tB ![s, b] = τ) ∨ (M.q ![s, b] = 1 ∧ M.tB ![s, b] = τ')) ∧
      τ' - τ = p := by
  rw [isDSIC_trade_iff]
  refine and_congr (forall₂_congr fun b hb => ?_) (forall₂_congr fun s hs => ?_)
  · have h1 := isIC_iff_threshold (a := lo 0) (b := hi 0)
      (S := ⟨fun s => 1 - M.q ![s, b], fun s => -M.tS ![s, b]⟩) fun x hx => by
        rcases hq _ (trade_isTypeProfile_mk.2 ⟨hx, hb⟩) with h | h <;> simp [h]
    have h2 : (⟨fun s => 1 - M.q ![s, b], fun s => -M.tS ![s, b]⟩ :
        Screening.DirectMechanism).IsIC (Set.Icc (lo 0) (hi 0)) ↔
        ∀ x ∈ Set.Icc (lo 0) (hi 0), ∀ z ∈ Set.Icc (lo 0) (hi 0),
          M.tS ![z, b] + (1 - M.q ![z, b]) * x ≤ M.tS ![x, b] + (1 - M.q ![x, b]) * x := by
      refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
      simp only [Screening.DirectMechanism.payoff]
      constructor <;> intro h <;> linarith
    rw [← h2, h1]
    constructor
    · rintro ⟨p, τ₀, τ₁, h3, h4, h5, h6⟩
      refine ⟨p, -τ₁, -τ₀, fun s hs => ⟨fun h => ?_, fun h => ?_, fun h => ?_, by linarith⟩⟩
      · obtain ⟨h7, h8⟩ := h3 s hs h
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h7, h8⟩ := h4 s hs h
        exact ⟨by linarith, by linarith⟩
      · rcases h5 s hs h with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro ⟨p, τ, τ', h⟩
      refine ⟨p, -τ', -τ' + p, fun s hs h' => ?_, fun s hs h' => ?_, fun s hs h' => ?_, by ring⟩
      · obtain ⟨h7, h8⟩ := (h s hs).1 h'
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h7, h8⟩ := (h s hs).2.1 h'
        exact ⟨by linarith, by linarith [(h s hs).2.2.2]⟩
      · rcases (h s hs).2.2.1 h' with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · exact Or.inr ⟨by linarith, by linarith [(h s hs).2.2.2]⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
  · have h1 := isIC_iff_threshold (a := lo 1) (b := hi 1)
      (S := ⟨fun b => M.q ![s, b], fun b => M.tB ![s, b]⟩) fun x hx =>
        hq _ (trade_isTypeProfile_mk.2 ⟨hs, hx⟩)
    refine Iff.trans Iff.rfl (h1.trans ?_)
    constructor
    · rintro ⟨p, τ₀, τ₁, h3, h4, h5, h6⟩
      exact ⟨p, τ₀, τ₁, fun b hb => ⟨h3 b hb, h4 b hb, h5 b hb, h6⟩⟩
    · rintro ⟨p, τ, τ', h⟩
      refine ⟨p, τ, τ + p, fun b hb => (h b hb).1, fun b hb h' => ?_, fun b hb h' => ?_, by ring⟩
      · obtain ⟨h7, h8⟩ := (h b hb).2.1 h'
        exact ⟨h7, by linarith [(h b hb).2.2.2]⟩
      · exact ((h b hb).2.2.1 h').imp id fun h7 => ⟨h7.1, by linarith [(h b hb).2.2.2, h7.2]⟩

/-- **Proposition 4.10** (Börgers, p. 91; stated there without proof). A dominant strategy
incentive-compatible direct mechanism is ex post individually rational iff the highest type of the
seller and the lowest type of the buyer participate: `t_S(hi_S, θ_B) ≥ hi_S q(hi_S, θ_B)` for every
`θ_B` and `t_B(θ_S, lo_B) ≤ lo_B q(θ_S, lo_B)` for every `θ_S`. The trading rule may be random. -/
theorem proposition_4_10 (hl : ∀ i, lo i ≤ hi i) (hq : IsRandomTrade lo hi M)
    (h : IsDSIC lo hi M.toDirect) : IsExPostIR lo hi M.toDirect ↔
      (∀ b ∈ Set.Icc (lo 1) (hi 1), hi 0 * M.q ![hi 0, b] ≤ M.tS ![hi 0, b]) ∧
        ∀ s ∈ Set.Icc (lo 0) (hi 0), M.tB ![s, lo 1] ≤ lo 1 * M.q ![s, lo 1] := by
  rw [isExPostIR_trade_iff]
  refine ⟨fun h' => ⟨fun b hb => (h' _ ⟨hl 0, le_rfl⟩ b hb).1,
    fun s hs => (h' s hs _ ⟨le_rfl, hl 1⟩).2⟩, fun h' s hs b hb => ?_⟩
  obtain ⟨h0, h1⟩ := isDSIC_trade_iff.1 h
  have h2 := h0 b hb s hs _ ⟨hl 0, le_rfl⟩
  have h3 := h1 s hs b hb _ ⟨le_rfl, hl 1⟩
  have h4 := mul_nonneg (sub_nonneg.2 hs.2)
    (hq _ (trade_isTypeProfile_mk.2 ⟨⟨hl 0, le_rfl⟩, hb⟩)).1
  have h5 := mul_nonneg (sub_nonneg.2 hb.1)
    (hq _ (trade_isTypeProfile_mk.2 ⟨hs, ⟨le_rfl, hl 1⟩⟩)).1
  have h6 := h'.1 b hb
  have h7 := h'.2 s hs
  constructor <;> linarith

/-- Dominant strategy incentive compatibility for random trading rules, the counterpart of
Proposition 4.2: the probability of trade is decreasing in the seller's type and increasing in the
buyer's type, and the utilities are integrals of the probabilities of trade. -/
theorem claim_4_4_random_rules (hl : ∀ i, lo i ≤ hi i) : IsDSIC lo hi M.toDirect ↔
    (∀ b ∈ Set.Icc (lo 1) (hi 1), AntitoneOn (fun s => M.q ![s, b]) (Set.Icc (lo 0) (hi 0)) ∧
      ∀ s ∈ Set.Icc (lo 0) (hi 0), M.tS ![s, b] - s * M.q ![s, b] =
        M.tS ![hi 0, b] - hi 0 * M.q ![hi 0, b] + ∫ x in s..hi 0, M.q ![x, b]) ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), MonotoneOn (fun b => M.q ![s, b]) (Set.Icc (lo 1) (hi 1)) ∧
      ∀ b ∈ Set.Icc (lo 1) (hi 1), b * M.q ![s, b] - M.tB ![s, b] =
        lo 1 * M.q ![s, lo 1] - M.tB ![s, lo 1] + ∫ x in lo 1..b, M.q ![s, x] := by
  rw [isDSIC_trade_iff]
  refine and_congr (forall₂_congr fun b _ => ?_) (forall₂_congr fun s _ =>
    Screening.DirectMechanism.isIC_iff_payoff (K := ⟨fun b => M.q ![s, b], fun b => M.tB ![s, b]⟩))
  have h1 := BayesianExamples.single_seller_isIC_iff (Q := fun s => M.q ![s, b])
    (T := fun s => M.tS ![s, b]) (hl 0)
  refine Iff.trans (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_) (h1.trans ?_)
  · constructor <;> intro h <;> linarith
  · refine and_congr_right fun hQ => forall₂_congr fun x hx => ?_
    have h2 : IntervalIntegrable (fun s => M.q ![s, b]) volume x (hi 0) :=
      (hQ.mono (Set.uIcc_subset_Icc hx ⟨hl 0, le_rfl⟩)).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith

/-! ### The revelation principle -/

variable {S Ω : Fin 2 → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **The revelation principle for bilateral trade** (Börgers, p. 90), a case of Proposition 4.1.
Let `Γ` be a mechanism with arbitrary strategies in which trade has a probability and the seller
gives up what the buyer gets, and let `σ` be dominant strategies. There is a direct trade mechanism
with the same expected outcome at every type vector in which truth telling is a dominant strategy;
it inherits individual rationality and exact budget balance from `Γ`. -/
theorem claim_4_4_revelation {Γ : Krishna.MechanismDesign.Mechanism S} {σ : MixedStrategies S Ω}
    (hr : IsIntegrablePlay lo hi Γ σ) (h : IsDominantPlay lo hi Γ σ)
    (hΓ : ∀ s, Γ.alloc s 0 = -Γ.alloc s 1) (hΓ' : ∀ s, Γ.alloc s 1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M : TradeMechanism, IsDSIC lo hi M.toDirect ∧ IsRandomTrade lo hi M ∧
      (∀ θ, M.q θ = ∫ ω, Γ.alloc (σ.profile θ ω) 1 ∂σ.devices) ∧
      (∀ θ, M.tS θ = -∫ ω, Γ.pay (σ.profile θ ω) 0 ∂σ.devices) ∧
      (∀ θ, M.tB θ = ∫ ω, Γ.pay (σ.profile θ ω) 1 ∂σ.devices) ∧
      (IsParticipationDominant lo hi Γ σ → IsExPostIR lo hi M.toDirect) ∧
      ((∀ s, Γ.pay s 0 + Γ.pay s 1 = 0) →
        IsExactlyBalanced lo hi M.toDirect fun _ => 0) := by
  have := σ.isProbabilityMeasure_devices
  obtain ⟨K, h1, h2, h3, h4⟩ := proposition_4_1_general hr h
  set M : TradeMechanism := ⟨fun θ => K.q θ 1, fun θ => -K.t θ 0, fun θ => K.t θ 1⟩ with hM
  have e : M.toDirect = K := by
    have e1 : M.toDirect.q = K.q := by
      funext θ j
      fin_cases j
      · simp only [hM, TradeMechanism.toDirect, BayesianExamples.tradeAlloc, Fin.zero_eta,
          Matrix.cons_val_zero, h2, hΓ, integral_neg]
      · rfl
    have e2 : M.toDirect.t = K.t := by
      funext θ j
      fin_cases j <;> simp [hM, TradeMechanism.toDirect]
    cases K
    simp only [TradeMechanism.toDirect] at e1 e2 ⊢
    rw [e1, e2]
  refine ⟨M, by rw [e]; exact h1, fun θ hθ => ?_, fun θ => h2 θ 1, fun θ => ?_, fun θ => h3 θ 1,
    by rw [e]; exact h4, fun hb => isBalanced_trade_iff.2 fun θ _ => ?_⟩
  · change K.q θ 1 ∈ _
    rw [h2]
    refine ⟨integral_nonneg fun ω => (hΓ' _).1, ?_⟩
    have := integral_mono (hr.alloc θ hθ 1) (integrable_const (1 : ℝ)) fun ω => (hΓ' _).2
    simpa using this
  · change -K.t θ 0 = _
    rw [h3]
  · change K.t θ 1 = -K.t θ 0
    rw [h3, h3, ← integral_neg]
    exact congrArg _ (funext fun ω => by linarith [hb (σ.profile θ ω)])

/-- The mechanism in which both traders say whether they accept the price `p`; the good is traded
at the price `p` if both accept. -/
noncomputable def acceptPrice (p : ℝ) :
    Krishna.MechanismDesign.Mechanism fun _ : Fin 2 => Bool where
  alloc s := if s 0 = true ∧ s 1 = true then ![-1, 1] else 0
  pay s := if s 0 = true ∧ s 1 = true then ![-p, p] else 0

/-- The strategies of the traders in `acceptPrice`: the seller accepts prices of at least her type,
the buyer prices of at most his type. -/
noncomputable def acceptStrategies (p : ℝ) :
    MixedStrategies (fun _ : Fin 2 => Bool) fun _ => Unit where
  P _ := Measure.dirac ()
  prob _ := inferInstance
  play i x _ := if i = 0 then decide (x ≤ p) else decide (p ≤ x)

/-- An instance of the assumptions of `claim_4_4_revelation`. -/
theorem acceptPrice_dominant (lo hi : Fin 2 → ℝ) (p : ℝ) :
    IsIntegrablePlay lo hi (acceptPrice p) (acceptStrategies p) ∧
      IsDominantPlay lo hi (acceptPrice p) (acceptStrategies p) ∧
      IsParticipationDominant lo hi (acceptPrice p) (acceptStrategies p) ∧
      (∀ s, (acceptPrice p).alloc s 0 = -(acceptPrice p).alloc s 1) ∧
      (∀ s, (acceptPrice p).alloc s 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ s, (acceptPrice p).pay s 0 + (acceptPrice p).pay s 1 = 0 := by
  have := (acceptStrategies p).prob
  have := (acceptStrategies p).isProbabilityMeasure_devices
  have key : ∀ i x (s : Fin 2 → Bool) (a : Bool),
      strategyPayoff (acceptPrice p) i x (Function.update s i a) ≤
        strategyPayoff (acceptPrice p) i x
          (Function.update s i ((acceptStrategies p).play i x ())) ∧
      0 ≤ strategyPayoff (acceptPrice p) i x
          (Function.update s i ((acceptStrategies p).play i x ())) := by
    refine Fin.forall_fin_two.2 ⟨fun x s a => ?_, fun x s a => ?_⟩
    · rcases le_or_gt x p with h | h
      · cases a <;> cases h1 : s 1 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h]
      · cases a <;> cases h1 : s 1 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h.not_ge]
        linarith
    · rcases le_or_gt p x with h | h
      · cases a <;> cases h1 : s 0 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h]
      · cases a <;> cases h1 : s 0 <;>
          simp [strategyPayoff, acceptPrice, acceptStrategies, h1, h.not_ge]
        linarith
  refine ⟨⟨fun _ _ _ => Integrable.of_finite, fun _ _ _ => Integrable.of_finite⟩,
    fun i x _ s a => ?_, fun i x _ s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · change _ ≤ ∫ ω, _ ∂Measure.dirac ()
    rw [integral_dirac]
    exact (key i x s a).1
  · change 0 ≤ ∫ ω, _ ∂Measure.dirac ()
    rw [integral_dirac]
    exact (key i x s true).2
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]
  · by_cases h : s 0 = true ∧ s 1 = true <;> simp [acceptPrice, h]

end Borgers.DominantExamples
