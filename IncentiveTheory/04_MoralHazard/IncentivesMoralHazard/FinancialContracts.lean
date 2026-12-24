/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.LimitedLiability
import IncentivesMoralHazard.RiskAversion

/-!
# Financial contracts

Laffont and Martimort, Section 4.9.4 (pp. 174-177). A cashless entrepreneur needs the investment
`I`; the project returns `V`, and the borrower repays `z`, keeping `t = V - z`.

* `claim_4_financial_change_of_variables`: the lender's program is that of Section 4.5.
* `equation_4_69_4_70`, `equation_4_71_corrected`, `claim_4_credit_rationing`: which investments
  are financed. The complete-information limit (4.71) must subtract the first-best cost `h(ψ)`:
  `equation_4_71_printed_false`.
* `claim_4_debt_contract`: the optimal contract with limited liability;
  `equation_4_72_reversed`: the inequality (4.72) goes the other way.
* `equation_4_73_4_75`: private benefits.
-/

namespace Incentives.MoralHazard

open Binary

/-- What the borrower keeps, state by state, after the repayments `z` (p. 175). -/
def netPayment (V z : Pair) : Pair := ⟨V.hi - z.hi, V.lo - z.lo⟩

/-- The program of the lender who induces effort (p. 175): repayments `z` that maximize the
expected repayment (net of `I`) subject to (4.67) and (4.68). `U0` is the reservation utility,
which is `0` in this section. -/
def IsOptimalLoan (B : Binary) (U : Utility) (U0 : ℝ) (V : Pair) (I : ℝ) (z : Pair) : Prop :=
  B.IncentiveFeasible U U0 (netPayment V z) ∧ ∀ z', B.IncentiveFeasible U U0 (netPayment V z') →
    z'.mean B.p1 - I ≤ z.mean B.p1 - I

/-- **The change of variables** `t = V - z` (p. 175): repayments are optimal for the lender exactly
when what they leave to the borrower solves the program of Section 4.5. -/
theorem claim_4_financial_change_of_variables {B : Binary} {U : Utility} {U0 : ℝ} {V : Pair}
    {I : ℝ} {z : Pair} : IsOptimalLoan B U U0 V I z ↔ B.IsCostMin U U0 (netPayment V z) := by
  have e : ∀ z : Pair, (netPayment V z).mean B.p1 = V.mean B.p1 - z.mean B.p1 := fun z => by
    simp only [netPayment, Pair.mean]; ring
  have inv : ∀ c : Pair, netPayment V (netPayment V c) = c := fun c => by
    ext <;> simp [netPayment]
  refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h z' hz' => ?_⟩
  · have h1 := h (netPayment V c) (by rwa [inv])
    have h2 := e (netPayment V c)
    rw [inv] at h2
    rw [e]; linarith
  · have h1 := h _ hz'
    rw [e, e] at h1; linarith

/-- **(4.69)-(4.70)** (p. 175). Suppose `Δπ ΔV ≥ C^SB`, so that the lender wants to induce effort.
The best loan gives the lender `V₁ = π₁ V̄ + (1 - π₁) V̲ - C^SB - I`, and some contract, with or
without effort, gives the lender a positive profit if and only if
`I < I^SB = π₁ V̄ + (1 - π₁) V̲ - C^SB`. -/
theorem equation_4_69_4_70 {B : Binary} {U : Utility} (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) {V : Pair} (hV : B.secondBestCost U 0 ≤ B.benefit V)
    (I : ℝ) :
    B.IsSecondBest U 0 V true (B.bindingContract U 0) ∧
    B.profit V true (B.bindingContract U 0) - I = V.mean B.p1 - B.secondBestCost U 0 - I ∧
    ((∃ e c, B.Induces U 0 e c ∧ 0 < B.profit V e c - I) ↔
      I < V.mean B.p1 - B.secondBestCost U 0) := by
  have h1 := (second_best_effort hn.zero_level (binding_isCostMin hb) V).2.2.1
    (by rw [← secondBestCost_eq, hn.h_zero, sub_zero]; exact hV)
  have h2 : B.profit V true (B.bindingContract U 0) = V.mean B.p1 - B.secondBestCost U 0 := by
    rw [profit_eq]; rfl
  refine ⟨h1, by rw [h2], fun ⟨e, c, hc, hpos⟩ => ?_, fun h => ⟨true, _, h1.1, ?_⟩⟩
  · have := h1.2 e c hc
    linarith
  · linarith

/-- **(4.71), corrected** (p. 175). With verifiable effort, and `Δπ ΔV ≥ h(ψ)`, some contract gives
the lender a positive profit if and only if `I < I* = π₁ V̄ + (1 - π₁) V̲ - h(ψ)`: the entrepreneur
must be compensated for the effort. The book omits `h(ψ)`. -/
theorem equation_4_71_corrected {B : Binary} {U : Utility} (hn : U.Normalized)
    (hl : B.psi ∈ U.levels) {V : Pair} (hV : U.h B.psi ≤ B.benefit V) (I : ℝ) :
    (∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I) ↔ I < V.mean B.p1 - U.h B.psi := by
  have hl' : 0 + B.psi ∈ U.levels := by rwa [zero_add]
  obtain ⟨h1, -, h3, -⟩ := first_best_effort (B := B) hn.zero_level hl' V
  obtain ⟨a1, a2, -⟩ := claim_4_first_best_contract (B := B) (U := U) hl'
  rw [hn.h_zero, sub_zero] at h3
  rw [zero_add] at h1 h3 a1 a2
  constructor
  · rintro ⟨e, c, hc, hpos⟩
    obtain ⟨c', hc'⟩ := h3.2 hV
    have k1 := hc'.2 e c hc
    have k2 := a2 c' hc'.1
    rw [profit_eq (e := true)] at k1
    simp only [prob, ite_true] at k1
    linarith
  · exact fun h => ⟨true, _, a1, by rw [h1]; linarith⟩

/-- **(4.71) is wrong as printed** (p. 175): it says that under complete information the project is
financed as soon as `I < π₁ V̄ + (1 - π₁) V̲`. For `I` between this value less `h(ψ)` and this value
no contract gives the lender a positive profit even when effort is verifiable. -/
theorem equation_4_71_printed_false {B : Binary} {U : Utility} (hn : U.Normalized)
    (hl : B.psi ∈ U.levels) {V : Pair} (hV : U.h B.psi ≤ B.benefit V) :
    ∃ I, I < V.mean B.p1 ∧ ¬ ∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I := by
  have hpos : 0 < U.h B.psi := by
    rw [← hn.h_zero]; exact (U.h_lt_iff hn.zero_level hl).2 B.psi_pos
  refine ⟨V.mean B.p1 - U.h B.psi, by linarith, fun h => ?_⟩
  exact lt_irrefl _ ((equation_4_71_corrected hn hl hV _).1 h)

/-- **Credit rationing** (p. 175). For a strictly risk-averse entrepreneur `I^SB < I*`; projects
with `I^SB ≤ I < I*` are financed when effort is verifiable but not under moral hazard, and those
are the only investments treated differently. -/
theorem claim_4_credit_rationing {B : Binary} {U : Utility} (hU : U.RiskAverse)
    (hn : U.Normalized) (hb : (B.binding 0).InSet U.levels) {V : Pair}
    (hV : B.secondBestCost U 0 ≤ B.benefit V) :
    V.mean B.p1 - B.secondBestCost U 0 < V.mean B.p1 - U.h B.psi ∧
    ∀ I, ((∃ e c, B.Accepts U 0 e c ∧ 0 < B.profit V e c - I) ∧
        ¬ ∃ e c, B.Induces U 0 e c ∧ 0 < B.profit V e c - I) ↔
      V.mean B.p1 - B.secondBestCost U 0 ≤ I ∧ I < V.mean B.p1 - U.h B.psi := by
  have h1 := (equation_4_34 hU hb).1
  rw [zero_add] at h1
  have hl : B.psi ∈ U.levels := by
    obtain ⟨b1, b2⟩ := B.binding_between 0
    rw [zero_add] at b1 b2
    exact U.mem_of_between hb.2 hb.1 b1.le b2.le
  refine ⟨by linarith, fun I => ?_⟩
  rw [equation_4_71_corrected hn hl (h1.le.trans hV), (equation_4_69_4_70 hn hb hV I).2.2, not_lt]
  exact and_comm

/-- The low payment of the second-best contract, `h(ψ - π₁ ψ / Δπ) = h(-π₀ ψ / Δπ)`, is negative
exactly when `π₀ > 0` (p. 175). -/
theorem claim_4_loan_violates_limited_liability {B : Binary} {U : Utility} (hn : U.Normalized)
    (hb : (B.binding 0).InSet U.levels) :
    (B.bindingContract U 0).lo = U.h (B.psi - B.p1 * B.psi / B.dp) ∧
      ((B.bindingContract U 0).lo < 0 ↔ 0 < B.p0) := by
  have hd := B.dp_pos.ne'
  have e : (B.binding 0).lo = B.psi - B.p1 * B.psi / B.dp := by simp only [binding]; ring
  have e' : B.psi - B.p1 * B.psi / B.dp = -(B.p0 * (B.psi / B.dp)) := by
    have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
    linear_combination -this
  have h1 : (B.bindingContract U 0).lo = U.h (B.binding 0).lo := rfl
  refine ⟨by rw [h1, e], ?_⟩
  have h2 := U.h_lt_iff hb.2 hn.zero_level
  rw [hn.h_zero] at h2
  rw [h1, h2, e, e', neg_lt_zero]
  exact mul_pos_iff_of_pos_right B.spread_pos

/-- **The debt contract** (pp. 175-176). Add the limited-liability constraint `t ≥ 0`, and let
`π₀ > 0`. The unique optimal contract pays the borrower `t̲ = 0` and `t̄ = h(ψ / Δπ)`; the borrower
keeps the rent `π₀ ψ / Δπ`. As a repayment this is a debt with face value `D = V̄ - h(ψ / Δπ)`: when
`V̲ ≤ D` the borrower gets `max (V - D) 0` in each state. -/
theorem claim_4_debt_contract {B : Binary} {U : Utility} (hn : U.Normalized)
    (hhi : B.psi / B.dp ∈ U.levels) (h0 : 0 < B.p0) (V : Pair) :
    let c : Pair := ⟨U.h (B.psi / B.dp), 0⟩
    let D := V.hi - U.h (B.psi / B.dp)
    B.IsCostMin (U.restrict 0) 0 c ∧ (∀ c', B.IsCostMin (U.restrict 0) 0 c' → c' = c) ∧
      (c.map U.u).mean B.p1 - B.psi = B.p0 / B.dp * B.psi ∧
      (V.lo ≤ D → c = V.map fun x => max (x - D) 0) := by
  intro c D
  have hz : U.h 0 = 0 := hn.h_zero
  have hpos : 0 ≤ U.h (B.psi / B.dp) := by
    rw [← hz]; exact (U.h_le_iff hn.zero_level hhi).2 B.spread_pos.le
  have l1 : (0 : ℝ) ∈ (U.restrict 0).levels := ⟨hn.zero_level, hz.ge⟩
  have l2 : ∀ v ∈ (U.restrict 0).levels, (0 : ℝ) ≤ v := fun v hv =>
    (U.h_le_iff hn.zero_level hv.1).1 (hz.le.trans hv.2)
  have l3 : (B.binding 0).lo < 0 := by
    have : (B.binding 0).lo = -(B.p0 * (B.psi / B.dp)) := by
      have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
      simp only [binding]; linear_combination -this
    rw [this, neg_lt_zero]; exact mul_pos h0 B.spread_pos
  obtain ⟨h1, h2, -, h4, -⟩ := proposition_4_4_bounded_utility (B := B) (U := U.restrict 0)
    (U0 := 0) l1 l2 (by rw [zero_add]; exact ⟨hhi, hpos⟩) l3
  have ec : (⟨(U.restrict 0).h (0 + B.psi / B.dp), (U.restrict 0).h 0⟩ : Pair) = c := by
    rw [zero_add]
    change (⟨U.h (B.psi / B.dp), U.h 0⟩ : Pair) = c
    rw [hz]
  rw [ec] at h1 h2 h4
  refine ⟨h1, h2, by rw [zero_add] at h4; exact h4, fun hV => ?_⟩
  ext
  · simp only [Pair.map, c, D]; rw [sub_sub_cancel, max_eq_left hpos]
  · simp only [Pair.map, c]; rw [max_eq_right (by linarith)]

/-- **The inequality (4.72) is reversed** (p. 176). For strictly convex `h` with `h(0) = 0` and
`π₀ > 0` the spread of payments is *larger* in the debt contract than in the second-best
contract, `h(ψ / Δπ) > t̄^SB - t̲^SB`, although both contracts have the same spread `ψ / Δπ` of
utilities: the debt contract does not have "less incentive power". -/
theorem equation_4_72_reversed {B : Binary} {U : Utility} (hU : U.RiskAverse)
    (hhi : B.psi / B.dp ∈ U.levels) (hb : (B.binding 0).InSet U.levels) (h0 : 0 < B.p0) :
    (B.bindingContract U 0).hi - (B.bindingContract U 0).lo < U.h (B.psi / B.dp) - U.h 0 ∧
      (B.binding 0).hi - (B.binding 0).lo = B.psi / B.dp - 0 := by
  have hsp := B.binding_spread 0
  have hs := B.spread_pos
  refine ⟨?_, by rw [hsp, sub_zero]⟩
  change U.h (B.binding 0).hi - U.h (B.binding 0).lo < _
  set a := (B.binding 0).lo with ha
  have hlo : a < 0 := by
    have : a = -(B.p0 * (B.psi / B.dp)) := by
      have : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
      simp only [ha, binding]; linear_combination -this
    rw [this, neg_lt_zero]; exact mul_pos h0 hs
  set s := B.psi / B.dp with hsdef
  have hhi' : (B.binding 0).hi = a + s := by linarith
  rw [hhi']
  have hbm : a + s ∈ U.levels := hhi' ▸ hb.1
  -- both `0` and `a + s` lie strictly between `a` and `s`
  have hw : 0 < s - a := by linarith
  have k1 := hU.2 hb.2 hhi (by linarith : a ≠ s) (div_pos hs hw)
    (div_pos (neg_pos.2 hlo) hw) (by rw [← add_div]; exact div_self hw.ne')
  have k2 := hU.2 hb.2 hhi (by linarith : a ≠ s) (div_pos (neg_pos.2 hlo) hw)
    (div_pos hs hw) (by rw [← add_div, add_comm]; exact div_self hw.ne')
  simp only [smul_eq_mul] at k1 k2
  have e1 : s / (s - a) * a + -a / (s - a) * s = 0 := by field_simp; ring
  have e2 : -a / (s - a) * a + s / (s - a) * s = a + s := by field_simp; ring
  have e3 : s / (s - a) + -a / (s - a) = 1 := by
    rw [← add_div]; exact div_self hw.ne'
  rw [e1] at k1
  rw [e2] at k2
  have e4 : s / (s - a) = 1 - -a / (s - a) := by linarith
  rw [e4] at k1 k2
  linarith

/-- (4.72) as printed is false: `u(t) = log(1 + t)`, `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`. -/
theorem equation_4_72_printed_false :
    ∃ (B : Binary) (U : Utility), U.RiskAverse ∧ U.Normalized ∧
      ¬ U.h (B.psi / B.dp) < (B.bindingContract U 0).hi - (B.bindingContract U 0).lo := by
  refine ⟨Binary.instanceA, logUtility, logUtility_riskAverse, logUtility_normalized, ?_⟩
  have := (equation_4_72_reversed (B := Binary.instanceA) logUtility_riskAverse
    (Set.mem_univ _) ⟨Set.mem_univ _, Set.mem_univ _⟩
    (by norm_num [Binary.instanceA])).1
  rw [logUtility_normalized.h_zero, sub_zero] at this
  exact not_lt.2 this.le

/-- **Private benefits, (4.73)-(4.75)** (pp. 176-177). The bad project gives the manager the private
benefit `b > 0`. With `t̲ = 0`, (4.73) is `t̄ ≥ b / Δπ` (4.74). Among **all** nonnegative payments
that make the manager choose the good project, `(b / Δπ, 0)` is the unique cheapest; the financier
then gets `π₁ (V̄ - b / Δπ) - I` (4.75); and the investments that are worth financing shrink from
`I < π₁ V̄` (complete information) to `I < π₁ (V̄ - b / Δπ)`. -/
theorem equation_4_73_4_75 {p0 p1 b : ℝ} (h0 : 0 ≤ p0) (h1 : p0 < p1) (hb : 0 < b) (Vhi I : ℝ) :
    (∀ t : ℝ, p0 * t + b ≤ p1 * t ↔ b / (p1 - p0) ≤ t) ∧
    (∀ c : Pair, 0 ≤ c.hi → 0 ≤ c.lo → c.mean p0 + b ≤ c.mean p1 →
      p1 * (b / (p1 - p0)) ≤ c.mean p1 ∧
        (c.mean p1 = p1 * (b / (p1 - p0)) → c = ⟨b / (p1 - p0), 0⟩)) ∧
    ((⟨Vhi, 0⟩ : Pair).mean p1 - (⟨b / (p1 - p0), 0⟩ : Pair).mean p1 - I =
      p1 * (Vhi - b / (p1 - p0)) - I) ∧
    ((∃ c : Pair, 0 ≤ c.hi ∧ 0 ≤ c.lo ∧ c.mean p0 + b ≤ c.mean p1 ∧
        0 < (⟨Vhi, 0⟩ : Pair).mean p1 - c.mean p1 - I) ↔ I < p1 * (Vhi - b / (p1 - p0))) ∧
    p1 * (Vhi - b / (p1 - p0)) < p1 * Vhi := by
  have hd := sub_pos.2 h1
  have hp1 := h0.trans_lt h1
  have hs : 0 < b / (p1 - p0) := div_pos hb hd
  have hk : (p1 - p0) * (b / (p1 - p0)) = b := mul_div_cancel₀ _ hd.ne'
  have key : ∀ c : Pair, 0 ≤ c.hi → 0 ≤ c.lo → c.mean p0 + b ≤ c.mean p1 →
      p1 * (b / (p1 - p0)) ≤ c.mean p1 ∧
        (c.mean p1 = p1 * (b / (p1 - p0)) → c = ⟨b / (p1 - p0), 0⟩) := by
    intro c _ hlo hic
    have h3 : b / (p1 - p0) ≤ c.hi - c.lo := by
      rw [div_le_iff₀ hd]
      have := c.mean_sub_mean p1 p0
      linarith
    have e : c.mean p1 = c.lo + p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
    have h4 := mul_le_mul_of_nonneg_left h3 hp1.le
    refine ⟨by linarith, fun h => ?_⟩
    have h5 : c.lo = 0 := by linarith
    have h6 : c.hi - c.lo = b / (p1 - p0) := mul_left_cancel₀ hp1.ne' (by linarith)
    ext
    · change c.hi = b / (p1 - p0); linarith
    · exact h5
  refine ⟨fun t => ?_, key, by simp only [Pair.mean]; ring, ⟨?_, fun h => ?_⟩, ?_⟩
  · rw [div_le_iff₀ hd]; constructor <;> intro h <;> linarith
  · rintro ⟨c, h3, h4, h5, h6⟩
    have := (key c h3 h4 h5).1
    simp only [Pair.mean] at h6 this ⊢; linarith
  · refine ⟨⟨b / (p1 - p0), 0⟩, hs.le, le_rfl, ?_, ?_⟩
    · simp only [Pair.mean]; linarith
    · simp only [Pair.mean]; linarith
  · have := mul_pos hp1 hs
    linarith

end Incentives.MoralHazard
