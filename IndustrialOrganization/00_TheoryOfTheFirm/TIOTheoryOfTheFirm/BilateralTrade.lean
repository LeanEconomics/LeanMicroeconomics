/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.MyersonSatterthwaite

/-!
# Footnote 28: the Myerson-Satterthwaite theorem in Tirole's bilateral trade setting

Tirole, *The Theory of the Firm*, §1.3, p. 23, Remark and footnote 28.

A supplier with private cost `c ∈ [c̲, c̄]` (distribution `G`) and a buyer with private value
`v ∈ [v̲, v̄]` (distribution `F`), independent. A bargaining process is, by the revelation
principle, a direct mechanism: on announcements `(ĉ, v̂)` trade occurs with probability
`q(ĉ, v̂) ∈ [0, 1]` and the buyer pays the supplier `p(ĉ, v̂)`. The supplier's profit is `p - cq`
and the buyer's `vq - p`; a single payment `p` means that the budget balances. Types are stored as
`θ = (θ₀, θ₁) = (c, v)`, with prior `∏ᵢ μᵢ`.

* `footnote_28` (alias `myerson_satterthwaite`): if supports overlap
  (`(c̲, c̄) ∩ (v̲, v̄) ≠ ∅`) no direct mechanism is incentive compatible
  (`MSIncentive`), gives every type a nonnegative expected surplus ("the parties are free not
  to trade", `MSParticipation`) and trades efficiently (`MSEfficient`: trade when `v > c`, not
  when `v < c`). Proved by the bridge `ms_bridge` to MWG's `proposition_23_E_1_general`
  (seller `0` with `y₀ = 1 - q`, `t₀ = p`; buyer `1` with `y₁ = q`, `t₁ = -p`), for arbitrary
  distributions putting positive mass on every open subinterval of the supports;
  `footnote_28_densities` is the case of positive densities (MWG's `TypeDensity`), and
  `footnote_28_instance` gives an instance of the distributional hypotheses (uniform types).
* `footnote_28_needs_gains`: the overlap cannot be weakened to Tirole's "there is some probability
  that `v < c`" (`c̄ > v̲`): when `v̄ ≤ c̲` the no-trade mechanism is efficient, incentive
  compatible and individually rational (correction: gains from trade must also be possible,
  `v̄ > c̲`; then by MWG's `footnote_23_41` the two conditions are the overlap).

* `footnote_28_envelope`: the envelope bounds of the footnote's sketch, `V(v) ≥ ∫_{v̲}^{v} Q_B` and
  `C(c) ≥ ∫_c^{c̄} Q_S` with the interim trade probabilities `Q_B` (`msQB`) and `Q_S` (`msQS`),
  which are Tirole's `G` and `1 - F` under efficient trade with atomless distributions (via
  MWG's `proposition_23_D_2`).

The last step of the sketch (an integration by parts showing `∫ V f + ∫ C g > W`) is replaced
by MWG's comparison argument (`ms_core`), which needs no densities.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory Function MWG.MechanismDesign

/-- The supplier's interim expected profit (Tirole, fn. 28): his cost is `c`, he announces `ĉ`,
and the buyer's value is drawn from the prior: `E_v[p(ĉ, v) - c q(ĉ, v)]`. -/
noncomputable def msSupplierProfit (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ)
    (c ch : ℝ) : ℝ :=
  ∫ θ, (p (update θ 0 ch) - c * q (update θ 0 ch)) ∂P

/-- The buyer's interim expected profit (Tirole, fn. 28): his value is `v`, he announces `v̂`:
`E_c[v q(c, v̂) - p(c, v̂)]`. -/
noncomputable def msBuyerProfit (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ)
    (v vh : ℝ) : ℝ :=
  ∫ θ, (v * q (update θ 1 vh) - p (update θ 1 vh)) ∂P

/-- Bayesian incentive compatibility of the bargaining mechanism `(q, p)`: no type of either party
gains by announcing another type. -/
def MSIncentive (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (lo hi : Fin 2 → ℝ) :
    Prop :=
  (∀ c ∈ Set.Icc (lo 0) (hi 0), ∀ ch ∈ Set.Icc (lo 0) (hi 0),
      msSupplierProfit P q p c ch ≤ msSupplierProfit P q p c c) ∧
    ∀ v ∈ Set.Icc (lo 1) (hi 1), ∀ vh ∈ Set.Icc (lo 1) (hi 1),
      msBuyerProfit P q p v vh ≤ msBuyerProfit P q p v v

/-- "The parties are free not to trade (i.e., can guarantee themselves a zero surplus by quitting
the bargaining process)": every type has a nonnegative expected profit, `C(c) ≥ 0`, `V(v) ≥ 0`. -/
def MSParticipation (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (lo hi : Fin 2 → ℝ) :
    Prop :=
  (∀ c ∈ Set.Icc (lo 0) (hi 0), 0 ≤ msSupplierProfit P q p c c) ∧
    ∀ v ∈ Set.Icc (lo 1) (hi 1), 0 ≤ msBuyerProfit P q p v v

/-- Efficient trade: `q` is a probability, trade occurs when `v > c` and not when `v < c` (ties
are left free; Tirole trades iff `v ≥ c`, a special case). -/
def MSEfficient (lo hi : Fin 2 → ℝ) (q : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, InTypes lo hi θ → 0 ≤ q θ ∧ q θ ≤ 1 ∧ (θ 0 < θ 1 → q θ = 1) ∧ (θ 1 < θ 0 → q θ = 0)

/-- MWG's allocation for the mechanism `(q, p)`: the supplier keeps the good with probability
`1 - q`, the buyer gets it with probability `q`. -/
def msY (q : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![1 - q θ, q θ]

/-- MWG's transfers for the mechanism `(q, p)`: the supplier receives `p`, the buyer pays `p`. -/
def msT (p : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![p θ, -p θ]

/-- The supplier's MWG utility is his cost plus his profit:
`c(1 - q) + p = c + (p - cq)`. -/
theorem ms_linU_seller (q p : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) (c : ℝ) :
    linU allocV 0 (msY q θ, msT p θ) c = c + (p θ - c * q θ) := by
  simp only [linU, allocV, msY, msT, Matrix.cons_val_zero]
  ring

/-- The buyer's MWG utility is his profit `vq - p`. -/
theorem ms_linU_buyer (q p : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) (v : ℝ) :
    linU allocV 1 (msY q θ, msT p θ) v = v * q θ - p θ := by
  simp only [linU, allocV, msY, msT, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The supplier's expected MWG utility when he announces `a` is `c + C(c, a)`. -/
theorem ms_seller_integral {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P]
    {q p : (Fin 2 → ℝ) → ℝ} {a : ℝ} (hq : Integrable (fun θ => q (update θ 0 a)) P)
    (hp : Integrable (fun θ => p (update θ 0 a)) P) (c : ℝ) :
    ∫ θ, linU allocV 0 (msY q (update θ 0 a), msT p (update θ 0 a)) c ∂P =
      c + msSupplierProfit P q p c a := by
  simp only [ms_linU_seller, msSupplierProfit]
  have hI : Integrable (fun θ => p (update θ 0 a) - c * q (update θ 0 a)) P :=
    hp.sub (hq.const_mul c)
  rw [integral_add (integrable_const c) hI]
  simp

/-- The buyer's expected MWG utility when he announces `a` is `V(v, a)`. -/
theorem ms_buyer_integral (P : Measure (Fin 2 → ℝ)) (q p : (Fin 2 → ℝ) → ℝ) (a v : ℝ) :
    ∫ θ, linU allocV 1 (msY q (update θ 1 a), msT p (update θ 1 a)) v ∂P =
      msBuyerProfit P q p v a := by
  simp only [ms_linU_buyer, msBuyerProfit]

/-- **Bridge** to MWG's bilateral trade setting. For a probability prior `P` and a mechanism whose
interim expectations exist, the MWG translations of the conditions of footnote 28 hold:
the supplier's expected MWG utility is `c + C`, the buyer's is `V`; hence incentive
compatibility, participation and budget balance carry over (efficiency: `ms_bridge_eff`). -/
theorem ms_bridge {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P] {lo hi : Fin 2 → ℝ}
    {q p : (Fin 2 → ℝ) → ℝ}
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i), Integrable (fun θ => q (update θ i a)) P ∧
      Integrable (fun θ => p (update θ i a)) P)
    (hic : MSIncentive P q p lo hi) (hpart : MSParticipation P q p lo hi) :
    InterimIntegrable P allocV (msY q) (msT p) lo hi ∧ BudgetBalancedOn lo hi (msT p) ∧
      BayesianICOn P allocV (msY q) (msT p) lo hi ∧ InterimIR P (msY q) (msT p) lo hi := by
  have hS : ∀ a ∈ Set.Icc (lo 0) (hi 0), ∀ c : ℝ,
      ∫ θ, linU allocV 0 (msY q (update θ 0 a), msT p (update θ 0 a)) c ∂P =
        c + msSupplierProfit P q p c a := fun a ha c =>
    ms_seller_integral (hint 0 a ha).1 (hint 0 a ha).2 c
  have hB := ms_buyer_integral P q p
  have hInt : InterimIntegrable P allocV (msY q) (msT p) lo hi := by
    intro i a ha
    fin_cases i
    · refine ⟨?_, ?_⟩
      · simp only [allocV, msY]
        exact (integrable_const 1).sub (hint 0 a ha).1
      · simp only [msT]
        exact (hint 0 a ha).2
    · refine ⟨?_, ?_⟩
      · simp only [allocV, msY]
        exact (hint 1 a ha).1
      · simp only [msT]
        exact (hint 1 a ha).2.neg
  refine ⟨hInt, ?_, ?_, ?_⟩
  · intro θ _
    simp only [msT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro i θi hθi θh hθh
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hS θh hθh θi, hS θi hθi θi]
      linarith [hic.1 θi hθi θh hθh]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hB θh θi, hB θi θi]
      exact hic.2 θi hθi θh hθh
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h := eq_23_D_10 (hInt 0 x hx).1 (hInt 0 x hx).2 x
      rw [hS x hx x] at h
      change x ≤ x * interimBenefit P allocV (msY q) 0 x + interimTransfer P (msT p) 0 x
      linarith [hpart.1 x hx]
    · have h := eq_23_D_10 (hInt 1 x hx).1 (hInt 1 x hx).2 x
      rw [hB x x] at h
      change 0 ≤ x * interimBenefit P allocV (msY q) 1 x + interimTransfer P (msT p) 1 x
      linarith [hpart.2 x hx]

/-- **Bridge**, efficiency: Tirole's efficient trade is MWG's ex post efficiency of `msY q`. -/
theorem ms_bridge_eff {lo hi : Fin 2 → ℝ} {q : (Fin 2 → ℝ) → ℝ} (heff : MSEfficient lo hi q) :
    ExPostEfficientTrade lo hi (msY q) := by
  intro θ hθ
  obtain ⟨h0, h1, h2, h3⟩ := heff θ hθ
  simp only [msY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, h0, h1, h2, h3⟩

/-- The buyer's interim probability of trade when he announces `s`, `E_c[q(c, s)]`; with
efficient trade and an atomless cost distribution it is `G(s)`. -/
noncomputable def msQB (P : Measure (Fin 2 → ℝ)) (q : (Fin 2 → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, q (update θ 1 s) ∂P

/-- The supplier's interim probability of trade when he announces `s`, `E_v[q(s, v)]`; with
efficient trade and an atomless value distribution it is `1 - F(s)`. -/
noncomputable def msQS (P : Measure (Fin 2 → ℝ)) (q : (Fin 2 → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, q (update θ 0 s) ∂P

/-- **Footnote 28** (Tirole, p. 23), the envelope bounds of the sketch. In an incentive compatible
mechanism that guarantees nonnegative surpluses, the buyer's expected profit satisfies
`V(v) ≥ ∫_{v̲}^{v} Q_B` and the supplier's `C(c) ≥ ∫_c^{c̄} Q_S`, where `Q_B`, `Q_S` are the interim
trade probabilities (Tirole's `G(v)` and `1 - F(c)` under efficient trade with atomless
distributions: "`V̇(v) = G(v)`", "`Ċ(c) = -[1 - F(c)]`", "`V(v̲) ≥ 0` and `C(c̄) ≥ 0`"). Via MWG's
Proposition 23.D.2 (`proposition_23_D_2`). -/
theorem footnote_28_envelope {P : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure P]
    {lo hi : Fin 2 → ℝ} {q p : (Fin 2 → ℝ) → ℝ}
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i), Integrable (fun θ => q (update θ i a)) P ∧
      Integrable (fun θ => p (update θ i a)) P)
    (hic : MSIncentive P q p lo hi) (hpart : MSParticipation P q p lo hi) :
    (∀ v ∈ Set.Icc (lo 1) (hi 1), ∫ s in (lo 1)..v, msQB P q s ≤ msBuyerProfit P q p v v) ∧
      ∀ c ∈ Set.Icc (lo 0) (hi 0), ∫ s in c..(hi 0), msQS P q s ≤ msSupplierProfit P q p c c := by
  obtain ⟨hInt, -, hBIC, -⟩ := ms_bridge hint hic hpart
  have hD := (proposition_23_D_2 hInt).1 hBIC
  have hUS : ∀ c ∈ Set.Icc (lo 0) (hi 0),
      interimU P allocV (msY q) (msT p) 0 c = c + msSupplierProfit P q p c c := by
    intro c hc
    rw [interimU, ← eq_23_D_10 (hInt 0 c hc).1 (hInt 0 c hc).2 c]
    exact ms_seller_integral (hint 0 c hc).1 (hint 0 c hc).2 c
  have hUB : ∀ v ∈ Set.Icc (lo 1) (hi 1),
      interimU P allocV (msY q) (msT p) 1 v = msBuyerProfit P q p v v := by
    intro v hv
    rw [interimU, ← eq_23_D_10 (hInt 1 v hv).1 (hInt 1 v hv).2 v]
    exact ms_buyer_integral P q p v v
  refine ⟨fun v hv => ?_, fun c hc => ?_⟩
  · have hlo : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hv.1.trans hv.2⟩
    have h := (hD 1).2 v hv
    rw [hUB v hv, hUB (lo 1) hlo] at h
    have hb : (∫ s in (lo 1)..v, interimBenefit P allocV (msY q) 1 s) =
        ∫ s in (lo 1)..v, msQB P q s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [interimBenefit, allocV, msY, msQB]
    rw [hb] at h
    linarith [hpart.2 (lo 1) hlo]
  · have hhi : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hc.1.trans hc.2, le_rfl⟩
    have h1 := (hD 0).2 c hc
    have h2 := (hD 0).2 (hi 0) hhi
    rw [hUS c hc] at h1
    rw [hUS (hi 0) hhi] at h2
    set b := interimBenefit P allocV (msY q) 0 with hbdef
    have hmono : MonotoneOn b (Set.uIcc (lo 0) (hi 0)) := by
      rw [Set.uIcc_of_le (hc.1.trans hc.2)]; exact (hD 0).1
    have hii : IntervalIntegrable b MeasureTheory.volume (lo 0) (hi 0) :=
      hmono.intervalIntegrable
    have hii' : IntervalIntegrable b MeasureTheory.volume c (hi 0) :=
      hii.mono_set (by
        rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le (hc.1.trans hc.2)]
        exact Set.Icc_subset_Icc hc.1 le_rfl)
    have hsplit : (∫ s in (lo 0)..(hi 0), b s) - ∫ s in (lo 0)..c, b s =
        ∫ s in c..(hi 0), b s :=
      intervalIntegral.integral_interval_sub_left hii (hii.mono_set (by
        rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le (hc.1.trans hc.2)]
        exact Set.Icc_subset_Icc le_rfl hc.2))
    have hQ : (∫ s in c..(hi 0), msQS P q s) = ∫ s in c..(hi 0), (1 - b s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hc.2] at hs
      have hs' : s ∈ Set.Icc (lo 0) (hi 0) := ⟨hc.1.trans hs.1, hs.2⟩
      simp only [hbdef, interimBenefit, allocV, msY, msQS, Matrix.cons_val_zero]
      rw [integral_sub (integrable_const 1) (hint 0 s hs').1]
      simp
    rw [hQ, intervalIntegral.integral_sub intervalIntegrable_const hii',
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith [hpart.1 (hi 0) hhi]

/-- **Footnote 28** (Tirole, §1.3, p. 23), the Myerson-Satterthwaite theorem. The supplier's
cost `c` and the buyer's value `v` are independent (`c ~ μ₀`, `v ~ μ₁`) with supports in
`[c̲, c̄]` and `[v̲, v̄]` and positive probability of every open subinterval; gains from trade are
possible but not certain, `(c̲, c̄) ∩ (v̲, v̄) ≠ ∅`. Then no bargaining mechanism `(q, p)` (with
measurable `q` and existing interim expectations) is incentive compatible, guarantees every type
a nonnegative expected surplus, and trades efficiently. Bridge to MWG's
`proposition_23_E_1_general`. -/
theorem footnote_28 (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {lo hi : Fin 2 → ℝ} (hsupp : ∀ i, μ i (Set.Icc (lo i) (hi i))ᶜ = 0)
    (hpos : ∀ i, ∀ a b, lo i ≤ a → a < b → b ≤ hi i → 0 < μ i (Set.Ioo a b))
    (hov : (Set.Ioo (lo 0) (hi 0) ∩ Set.Ioo (lo 1) (hi 1)).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q) (hp : Integrable p (Measure.pi μ))
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i),
      Integrable (fun θ => q (update θ i a)) (Measure.pi μ) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi μ))
    (hic : MSIncentive (Measure.pi μ) q p lo hi)
    (hpart : MSParticipation (Measure.pi μ) q p lo hi) (heff : MSEfficient lo hi q) : False := by
  obtain ⟨hI, hBB, hBIC, hIR⟩ := ms_bridge hint hic hpart
  have hE := ms_bridge_eff heff
  have hym : Measurable (msY q) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · simp only [msY, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact measurable_const.sub hqm
    · simp only [msY, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hqm
  have ht : ∀ i, Integrable (fun θ => msT p θ i) (Measure.pi μ) := by
    intro i
    fin_cases i
    · simp only [msT, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact hp
    · simp only [msT, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hp.neg
  exact proposition_23_E_1_general μ hsupp hpos hov hym hI ht hE hBB hBIC hIR

/-- **Footnote 28** (Tirole, p. 23), alias: the Myerson-Satterthwaite theorem. -/
theorem myerson_satterthwaite (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {lo hi : Fin 2 → ℝ} (hsupp : ∀ i, μ i (Set.Icc (lo i) (hi i))ᶜ = 0)
    (hpos : ∀ i, ∀ a b, lo i ≤ a → a < b → b ≤ hi i → 0 < μ i (Set.Ioo a b))
    (hov : (Set.Ioo (lo 0) (hi 0) ∩ Set.Ioo (lo 1) (hi 1)).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q) (hp : Integrable p (Measure.pi μ))
    (hint : ∀ i, ∀ a ∈ Set.Icc (lo i) (hi i),
      Integrable (fun θ => q (update θ i a)) (Measure.pi μ) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi μ))
    (hic : MSIncentive (Measure.pi μ) q p lo hi)
    (hpart : MSParticipation (Measure.pi μ) q p lo hi) (heff : MSEfficient lo hi q) : False :=
  footnote_28 μ hsupp hpos hov hqm hp hint hic hpart heff

/-- **Footnote 28** (Tirole, p. 23) with Tirole's distributional assumptions: `G` and `F` have
strictly positive densities `g` and `f` on `[c̲, c̄]` and `[v̲, v̄]` (MWG's `TypeDensity`), and the
supports overlap. Then no efficient, incentive compatible, individually rational bargaining
mechanism exists. -/
theorem footnote_28_densities (D : Fin 2 → TypeDensity)
    (hov : (Set.Ioo (D 0).lo (D 0).hi ∩ Set.Ioo (D 1).lo (D 1).hi).Nonempty)
    {q p : (Fin 2 → ℝ) → ℝ} (hqm : Measurable q)
    (hp : Integrable p (Measure.pi fun j => (D j).measure))
    (hint : ∀ i, ∀ a ∈ Set.Icc (D i).lo (D i).hi,
      Integrable (fun θ => q (update θ i a)) (Measure.pi fun j => (D j).measure) ∧
        Integrable (fun θ => p (update θ i a)) (Measure.pi fun j => (D j).measure))
    (hic : MSIncentive (Measure.pi fun j => (D j).measure) q p (fun i => (D i).lo)
      fun i => (D i).hi)
    (hpart : MSParticipation (Measure.pi fun j => (D j).measure) q p (fun i => (D i).lo)
      fun i => (D i).hi)
    (heff : MSEfficient (fun i => (D i).lo) (fun i => (D i).hi) q) : False := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  exact footnote_28 (fun j => (D j).measure) (fun i => (D i).measure_compl_Icc)
    (fun i _ _ ha hab hb => (D i).measure_Ioo_pos ha hab hb) hov hqm hp hint hic hpart heff

/-- An instance of the distributional hypotheses of `footnote_28`: cost and value uniform on
`[0, 1]` (MWG's `ms_unif_hyps`); here the supports overlap and there is some probability that
`v < c`. -/
theorem footnote_28_instance :
    (∀ i : Fin 2, uniform01.measure (Set.Icc ((fun _ => (0 : ℝ)) i) ((fun _ => (1 : ℝ)) i))ᶜ
      = 0) ∧
    (∀ i : Fin 2, ∀ a b, (fun _ => (0 : ℝ)) i ≤ a → a < b → b ≤ (fun _ => (1 : ℝ)) i →
      0 < uniform01.measure (Set.Ioo a b)) ∧
    (Set.Ioo ((fun _ : Fin 2 => (0 : ℝ)) 0) ((fun _ : Fin 2 => (1 : ℝ)) 0) ∩
      Set.Ioo ((fun _ : Fin 2 => (0 : ℝ)) 1) ((fun _ : Fin 2 => (1 : ℝ)) 1)).Nonempty :=
  ms_unif_hyps

/-- **Footnote 28** (Tirole, p. 23), correction. "Strictly exceeds `W` if `c̄ > v̲`": the condition
"there is some probability that `v < c`" alone does not give the impossibility. If `v̄ ≤ c̲` (so
`c̄ > v̲` whenever the intervals are nondegenerate) the no-trade mechanism `q = 0`, `p = 0` is
efficient, incentive compatible and individually rational, for every prior. Gains from trade
must also be possible (`v̄ > c̲`). -/
theorem footnote_28_needs_gains (P : Measure (Fin 2 → ℝ)) {lo hi : Fin 2 → ℝ}
    (hno : hi 1 ≤ lo 0) :
    MSIncentive P (fun _ => 0) (fun _ => 0) lo hi ∧
      MSParticipation P (fun _ => 0) (fun _ => 0) lo hi ∧ MSEfficient lo hi (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩, ⟨fun _ _ => ?_, fun _ _ => ?_⟩,
    fun θ hθ => ⟨le_rfl, zero_le_one, fun h => ?_, fun _ => rfl⟩⟩
  · simp [msSupplierProfit]
  · simp [msBuyerProfit]
  · simp [msSupplierProfit]
  · simp [msBuyerProfit]
  · exact absurd ((hθ 1).2.trans (hno.trans (hθ 0).1)) (not_le.2 h)

end TIO.TheoryOfTheFirm
