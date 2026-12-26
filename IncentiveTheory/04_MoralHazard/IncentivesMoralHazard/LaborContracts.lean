/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.LimitedLiability
import IncentivesMoralHazard.RiskAversion

/-!
# Efficiency wages, sharecropping and wholesale contracts

Laffont and Martimort, Sections 4.9.1-4.9.3 (pp. 171-174).

* `claim_4_efficiency_wage`: the efficiency wage `ψ / Δπ` is the unique optimal scheme, and effort
  is induced exactly when `Δπ ΔV ≥ π₁ ψ / Δπ`; `claim_4_efficiency_wage_printed_false` refutes the
  threshold `π₀ ψ / Δπ` printed on p. 172.
* `equation_4_60_4_61`, `equation_4_62_4_64`, `equation_4_65_4_66`: the second-best sharecropping
  contract, the optimal linear sharing rule and their comparison; `claim_4_sharecropping_fixed_fee`.
* `claim_4_wholesale`: transfers and retail prices separate; `claim_4_wholesale_foc`,
  `claim_4_wholesale_price_exists`: the pricing rule `p + D(p) / D'(p) = c`.
-/

namespace Incentives.MoralHazard

open Binary

/-- **The efficiency wage** (Section 4.9.1, pp. 171-172). For a risk-neutral agent protected by
limited liability, the scheme `t̲ = 0`, `t̄ = ψ / Δπ` is the unique optimal scheme subject to
(4.57)-(4.59); the limited-liability constraint (4.59) binds; the agent keeps the rent `π₀ ψ / Δπ`
out of the return `V`; and the firm induces effort if and only if `Δπ ΔV ≥ π₁ ψ / Δπ`. -/
theorem claim_4_efficiency_wage (B : Binary) (V : Pair) :
    B.IsOptimalInducing (limitedLiability 0) 0 V ⟨B.psi / B.dp, 0⟩ ∧
    (∀ c, B.IsOptimalInducing (limitedLiability 0) 0 V c → c = ⟨B.psi / B.dp, 0⟩) ∧
    0 < B.psi / B.dp ∧
    (⟨B.psi / B.dp, 0⟩ : Pair).mean B.p1 - B.psi = B.p0 * B.psi / B.dp ∧
    ((∃ c, B.IsSecondBest (limitedLiability 0) 0 V true c) ↔
      B.p1 * B.psi / B.dp ≤ B.benefit V) := by
  have hc : B.llContract 0 = ⟨B.psi / B.dp, 0⟩ := by simp [llContract]
  have h0 := (proposition_4_2_rent_printed_false B).1
  obtain ⟨h1, h2, -, -, h5, -⟩ := (proposition_4_2 B 0).2 h0
  obtain ⟨-, -, h6, -⟩ := equation_4_22_4_23 B V
  rw [hc] at h1 h2 h5
  refine ⟨(isOptimalInducing_iff _ _ _ _ _).2 h1, fun c hcc => h2 c
    ((isOptimalInducing_iff _ _ _ _ _).1 hcc), B.spread_pos, ?_, h6⟩
  rw [h5]; ring

/-- **The threshold printed on p. 172 is wrong.** It says that the firm induces effort when
`Δπ ΔV ≥ π₀ ψ / Δπ`; but between `π₀ ψ / Δπ` and `π₁ ψ / Δπ` the firm prefers no effort. -/
theorem claim_4_efficiency_wage_printed_false (B : Binary) :
    ∃ V : Pair, B.p0 * B.psi / B.dp ≤ B.benefit V ∧
      ¬ ∃ c, B.IsSecondBest (limitedLiability 0) 0 V true c := by
  have hd := B.dp_pos.ne'
  have hb : B.benefit ⟨B.p0 * B.psi / B.dp / B.dp, 0⟩ = B.p0 * B.psi / B.dp := by
    unfold benefit; rw [sub_zero, mul_div_cancel₀ _ hd]
  refine ⟨_, hb.ge, fun h => ?_⟩
  have := (claim_4_efficiency_wage B _).2.2.2.2.1 h
  rw [hb] at this
  exact absurd this (not_le.2 (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right B.p0_lt_p1 B.psi_pos) B.dp_pos))

/-- **(4.60)-(4.61)** (p. 172): the landlord's and the tenant's expected payoffs in the second-best
sharecropping contract `(ψ / Δπ, 0)`. -/
theorem equation_4_60_4_61 (B : Binary) (q : Pair) :
    let c : Pair := ⟨B.psi / B.dp, 0⟩
    B.IsOptimalInducing (limitedLiability 0) 0 q c ∧
      B.profit q true c = B.p1 * q.hi + (1 - B.p1) * q.lo - B.p1 * B.psi / B.dp ∧
      B.agentUtility riskNeutral c true = B.p0 * B.psi / B.dp := by
  intro c
  obtain ⟨h1, -, -, h4, -⟩ := claim_4_efficiency_wage B q
  refine ⟨h1, ?_, h4⟩
  simp only [profit, prob, ite_true, c]; ring

/-- The share contract `α q` (p. 173). -/
def shareContract (a : ℝ) (q : Pair) : Pair := q.map (a * ·)

/-- **(4.62)-(4.64)** (p. 173). Let `q̲ ≥ 0`. A share `α` satisfies the incentive and participation
constraints exactly when `α ≥ α^SB = ψ / (Δπ Δq)`; it then respects limited liability; `α^SB` is
the unique optimal share; the participation constraint (4.63) is slack at `α^SB` unless output is
zero without effort; and `α^SB < 1` exactly when `Δπ Δq > ψ`. -/
theorem equation_4_62_4_64 (B : Binary) {q : Pair} (hlo : 0 ≤ q.lo) (hq : q.lo < q.hi) :
    let aSB := B.psi / (B.dp * (q.hi - q.lo))
    (∀ a, (a * q.mean B.p0 ≤ a * q.mean B.p1 - B.psi ∧ 0 ≤ a * q.mean B.p1 - B.psi) ↔
      aSB ≤ a) ∧
    (∀ a, aSB ≤ a → B.IncentiveFeasible (limitedLiability 0) 0 (shareContract a q)) ∧
    (∀ a, aSB ≤ a → (1 - a) * q.mean B.p1 ≤ (1 - aSB) * q.mean B.p1 ∧
      ((1 - a) * q.mean B.p1 = (1 - aSB) * q.mean B.p1 → a = aSB)) ∧
    aSB * q.mean B.p1 - B.psi = aSB * q.mean B.p0 ∧
    (aSB < 1 ↔ B.psi < B.dp * (q.hi - q.lo)) := by
  intro aSB
  have hd := B.dp_pos
  have hD : 0 < B.dp * (q.hi - q.lo) := mul_pos hd (sub_pos.2 hq)
  have hdm : q.mean B.p1 - q.mean B.p0 = B.dp * (q.hi - q.lo) := q.mean_sub_mean _ _
  have hm0 : 0 ≤ q.mean B.p0 := add_nonneg (mul_nonneg B.p0_nonneg (hlo.trans hq.le))
    (mul_nonneg (sub_pos.2 B.p0_lt_one).le hlo)
  have hm1 : 0 < q.mean B.p1 := by linarith
  have ha0 : 0 < aSB := div_pos B.psi_pos hD
  have haD : aSB * (B.dp * (q.hi - q.lo)) = B.psi := div_mul_cancel₀ _ hD.ne'
  have key : ∀ a, (a * q.mean B.p0 ≤ a * q.mean B.p1 - B.psi ∧ 0 ≤ a * q.mean B.p1 - B.psi) ↔
      aSB ≤ a := by
    intro a
    have e : a * q.mean B.p1 - a * q.mean B.p0 = a * (B.dp * (q.hi - q.lo)) := by
      rw [← hdm]; ring
    constructor
    · rintro ⟨h1, -⟩
      rw [div_le_iff₀ hD]; linarith
    · intro h
      have h1 : B.psi ≤ a * (B.dp * (q.hi - q.lo)) := (div_le_iff₀ hD).1 h
      have h2 := mul_nonneg (ha0.le.trans h) hm0
      exact ⟨by linarith, by linarith⟩
  refine ⟨key, fun a ha => ?_, fun a ha => ⟨?_, fun h => ?_⟩, ?_, div_lt_one hD⟩
  · have ha' := ha0.le.trans ha
    obtain ⟨h1, h2⟩ := (key a).2 ha
    have e : ∀ p, (shareContract a q).mean p = a * q.mean p := fun p => by
      simp only [shareContract, Pair.map, Pair.mean]; ring
    refine ll_feasible_iff.2 ⟨by rw [e, e]; exact h1, by rw [e]; exact h2, ?_, ?_⟩
    · rw [neg_zero]; exact mul_nonneg ha' (hlo.trans hq.le)
    · rw [neg_zero]; exact mul_nonneg ha' hlo
  · exact mul_le_mul_of_nonneg_right (by linarith) hm1.le
  · linarith [mul_right_cancel₀ hm1.ne' h]
  · linarith [mul_sub aSB (q.mean B.p1) (q.mean B.p0), hdm ▸ haD]

/-- **"High-powered incentives"** (p. 173): the optimal share rises with the disutility of effort
and falls with the gain from effort `Δπ Δq`. -/
theorem claim_4_share_comparative_statics {psi psi' g g' : ℝ} (hpsi : 0 < psi) (hg : 0 < g) :
    (psi < psi' → psi / g < psi' / g) ∧ (g < g' → psi / g' < psi / g) :=
  ⟨fun h => div_lt_div_of_pos_right h hg, fun h => div_lt_div_of_pos_left hpsi hg h⟩

/-- **(4.65)-(4.66) and the comparison on p. 173.** With the optimal share the landlord gets
(4.65) and the tenant (4.66). Compared with the second best (4.60)-(4.61), the amount
`q̲ ψ / (Δq Δπ) ≥ 0` passes from the landlord to the tenant; it is positive exactly when `q̲ > 0`
(for `q̲ = 0` the linear contract **is** the second-best contract). -/
theorem equation_4_65_4_66 (B : Binary) {q : Pair} (hlo : 0 ≤ q.lo) (hq : q.lo < q.hi) :
    let aSB := B.psi / (B.dp * (q.hi - q.lo))
    let gain := q.lo * B.psi / ((q.hi - q.lo) * B.dp)
    B.profit q true (shareContract aSB q) =
      q.mean B.p1 - q.mean B.p1 / (q.hi - q.lo) * (B.psi / B.dp) ∧
    B.agentUtility riskNeutral (shareContract aSB q) true =
      q.mean B.p0 / (q.hi - q.lo) * (B.psi / B.dp) ∧
    B.profit q true (shareContract aSB q) = B.profit q true ⟨B.psi / B.dp, 0⟩ - gain ∧
    B.agentUtility riskNeutral (shareContract aSB q) true =
      B.agentUtility riskNeutral ⟨B.psi / B.dp, 0⟩ true + gain ∧
    0 ≤ gain ∧ (0 < gain ↔ 0 < q.lo) ∧
    (q.lo = 0 → shareContract aSB q = ⟨B.psi / B.dp, 0⟩) := by
  intro aSB gain
  have hd := B.dp_pos
  have hD := sub_pos.2 hq
  have hd' : B.p1 - B.p0 ≠ 0 := hd.ne'
  have hD' := hD.ne'
  have hpos : 0 < B.psi / ((q.hi - q.lo) * B.dp) := div_pos B.psi_pos (mul_pos hD hd)
  have eg : gain = q.lo * (B.psi / ((q.hi - q.lo) * B.dp)) := mul_div_assoc _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · simp only [profit, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB, dp]
    field_simp
  · simp only [agentUtility, disutility, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB,
      dp, riskNeutral, id_eq]
    field_simp; ring
  · simp only [profit, prob, ite_true, shareContract, Pair.map, aSB, gain, dp]
    field_simp; ring
  · simp only [agentUtility, disutility, prob, ite_true, shareContract, Pair.map, Pair.mean, aSB,
      gain, dp, riskNeutral, id_eq]
    field_simp; ring
  · rw [eg]; exact mul_nonneg hlo hpos.le
  · rw [eg]; exact mul_pos_iff_of_pos_right hpos
  · ext
    · simp only [shareContract, Pair.map, aSB, dp]
      rw [h]
      rw [h, sub_zero] at hD'
      rw [sub_zero]; field_simp
    · simp only [shareContract, Pair.map]
      rw [h, mul_zero]

/-- **A linear contract with a fixed fee** (p. 174). With the fee
`β^SB = (π₀ q̄ + (1 - π₀) q̲) / Δq · ψ / Δπ` the contract `α^SB q - β^SB` is the first-best contract
(4.12)-(4.13): the tenant works and gets no rent. It pays `-π₀ ψ / Δπ` in the bad state, so when
`π₀ > 0` it **violates** the limited-liability constraint of this section: the claim on p. 174
needs the tenant to have resources of his own. -/
theorem claim_4_sharecropping_fixed_fee (B : Binary) {q : Pair} (hq : q.lo < q.hi) :
    let c : Pair := (shareContract (B.psi / (B.dp * (q.hi - q.lo))) q).map
      (· - q.mean B.p0 / (q.hi - q.lo) * (B.psi / B.dp))
    c = B.binding 0 ∧ B.IncentiveFeasible riskNeutral 0 c ∧
      B.agentUtility riskNeutral c true = 0 ∧ c.lo = -(B.p0 / B.dp * B.psi) ∧
      (0 < B.p0 → ¬ B.IncentiveFeasible (limitedLiability 0) 0 c) := by
  intro c
  have hd' : B.p1 - B.p0 ≠ 0 := B.dp_pos.ne'
  have hD' := (sub_pos.2 hq).ne'
  have hc : c = B.binding 0 := by
    ext
    · simp only [c, shareContract, Pair.map, Pair.mean, binding, dp]; field_simp; ring
    · simp only [c, shareContract, Pair.map, Pair.mean, binding, dp]; field_simp; ring
  have hlo : c.lo = -(B.p0 / B.dp * B.psi) := by
    rw [hc]; simp only [binding, dp]; field_simp; ring
  refine ⟨hc, ?_, ?_, hlo, fun h0 hf => ?_⟩
  · rw [hc]; exact (rn_binding_cost_min B 0).1.1
  · rw [hc]
    have := B.binding_mean 0
    change (B.binding 0).mean B.p1 - B.psi = 0
    linarith
  · have h1 := (ll_feasible_iff.1 hf).2.2.2
    have := mul_pos (div_pos h0 B.dp_pos) B.psi_pos
    rw [hlo] at h1
    linarith

/-- The manufacturer's expected profit (p. 174) from retail prices `p` and transfers `t`, when
demand is `Dhi` with probability `π₁` and `Dlo` otherwise and the unit cost is `c`. -/
def wholesaleProfit (B : Binary) (Dhi Dlo : ℝ → ℝ) (c : ℝ) (p t : Pair) : ℝ :=
  B.profit ⟨(p.hi - c) * Dhi p.hi, (p.lo - c) * Dlo p.lo⟩ true t

/-- **Wholesale contracts** (Section 4.9.3, p. 174). Prices range over a set `A`. A contract is
optimal among all incentive-feasible ones exactly when its transfers are second-best optimal
((4.32)-(4.33)) and each retail price maximizes the profit `(p - c) D(p)` in its state: moral hazard
does not distort retail prices. -/
theorem claim_4_wholesale {B : Binary} {U : Utility} {U0 : ℝ} (Dhi Dlo : ℝ → ℝ) (c : ℝ)
    {A : Set ℝ} {p t : Pair} (hp : p.InSet A) :
    (B.IncentiveFeasible U U0 t ∧ ∀ p' t' : Pair, p'.InSet A → B.IncentiveFeasible U U0 t' →
      wholesaleProfit B Dhi Dlo c p' t' ≤ wholesaleProfit B Dhi Dlo c p t) ↔
    B.IsCostMin U U0 t ∧ (∀ x ∈ A, (x - c) * Dhi x ≤ (p.hi - c) * Dhi p.hi) ∧
      ∀ x ∈ A, (x - c) * Dlo x ≤ (p.lo - c) * Dlo p.lo := by
  have e : ∀ p t : Pair, wholesaleProfit B Dhi Dlo c p t =
      B.p1 * ((p.hi - c) * Dhi p.hi) + (1 - B.p1) * ((p.lo - c) * Dlo p.lo) - t.mean B.p1 := by
    intro p t
    simp only [wholesaleProfit, profit, prob, ite_true, Pair.mean]; ring
  have h1 := B.p1_pos
  have h2 := sub_pos.2 B.p1_lt_one
  simp only [e]
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨⟨hf, fun t' ht' => by linarith [h p t' hp ht']⟩, fun x hx => ?_, fun x hx => ?_⟩
    · have := h ⟨x, p.lo⟩ t ⟨hx, hp.2⟩ hf
      exact le_of_mul_le_mul_left (by simp only at this; linarith) h1
    · have := h ⟨p.hi, x⟩ t ⟨hp.1, hx⟩ hf
      exact le_of_mul_le_mul_left (by simp only at this; linarith) h2
  · rintro ⟨⟨hf, h⟩, h3, h4⟩
    refine ⟨hf, fun p' t' hp' ht' => ?_⟩
    have := h t' ht'
    have := mul_le_mul_of_nonneg_left (h3 _ hp'.1) h1.le
    have := mul_le_mul_of_nonneg_left (h4 _ hp'.2) h2.le
    linarith

/-- **The retail price** (p. 174): at an interior price that maximizes `(p - c) D(p)` with demand
`D` differentiable and `D'(p) ≠ 0`, `p + D(p) / D'(p) = c`, with `D = D̄` in the good state and
`D = D̲` in the bad one. -/
theorem claim_4_wholesale_foc {D : ℝ → ℝ} {c p dD : ℝ} {A : Set ℝ} (hp : p ∈ interior A)
    (hopt : ∀ x ∈ A, (x - c) * D x ≤ (p - c) * D p) (hD : HasDerivAt D dD p) (hne : dD ≠ 0) :
    p + D p / dD = c := by
  have h1 : HasDerivAt (fun x => (x - c) * D x) (1 * D p + (p - c) * dD) p :=
    ((hasDerivAt_id' p).sub_const c).mul hD
  have hmax : IsLocalMax (fun x => (x - c) * D x) p := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hp] with x hx using hopt x hx
  have h0 := hmax.hasDerivAt_eq_zero h1
  field_simp
  linarith

/-- **An optimal retail price exists** and is interior: suffices that demand is continuous and
nonnegative, vanishes above a choke price `P`, and is positive somewhere between `c` and `P`. -/
theorem claim_4_wholesale_price_exists {D : ℝ → ℝ} {c P : ℝ} (hc : 0 ≤ c) (hcont : Continuous D)
    (hnn : ∀ x, 0 ≤ D x) (hP : ∀ x, P ≤ x → D x = 0) (hpos : ∃ x, c < x ∧ x < P ∧ 0 < D x) :
    ∃ p ∈ interior (Set.Ici (0 : ℝ)), c < p ∧ p < P ∧
      ∀ x ∈ Set.Ici (0 : ℝ), (x - c) * D x ≤ (p - c) * D p := by
  obtain ⟨y, hy1, hy2, hy3⟩ := hpos
  obtain ⟨p, hpm, hpmax⟩ := (isCompact_Icc (a := c) (b := P)).exists_isMaxOn
    ⟨y, hy1.le, hy2.le⟩ (f := fun x => (x - c) * D x) (by fun_prop)
  have hval : 0 < (p - c) * D p :=
    (mul_pos (sub_pos.2 hy1) hy3).trans_le (hpmax ⟨hy1.le, hy2.le⟩)
  have h1 : c < p := lt_of_le_of_ne hpm.1 fun h => by
    rw [← h, sub_self, zero_mul] at hval; simp at hval
  have h2 : p < P := lt_of_le_of_ne hpm.2 fun h => by
    rw [h, hP P le_rfl, mul_zero] at hval; simp at hval
  refine ⟨p, by rw [interior_Ici]; exact hc.trans_lt h1, h1, h2, fun x _ => ?_⟩
  rcases le_total x c with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn x)).trans hval.le
  · rcases le_total x P with h' | h'
    · exact hpmax ⟨h, h'⟩
    · rw [hP x h', mul_zero]; exact hval.le

/-- An instance of the wholesale contract: linear demands `max (4 - p) 0` and `max (2 - p) 0`,
cost `1`, `u(t) = log(1 + t)`. The optimal prices are `5/2` and `3/2`, as the pricing rule says. -/
theorem claim_4_wholesale_instance (B : Binary) :
    B.IsCostMin logUtility 0 (B.bindingContract logUtility 0) ∧
    (∀ x ∈ Set.Ici (0 : ℝ), (x - 1) * max (4 - x) 0 ≤ (5 / 2 - 1) * max (4 - 5 / 2) 0) ∧
    ∀ x ∈ Set.Ici (0 : ℝ), (x - 1) * max (2 - x) 0 ≤ (3 / 2 - 1) * max (2 - 3 / 2) 0 := by
  refine ⟨(proposition_4_4_instance B 0).2.2, fun x _ => ?_, fun x _ => ?_⟩
  · rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 4 - 5 / 2)]
    rcases le_total x 4 with h | h
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (x - 5 / 2)]
    · rw [max_eq_right (by linarith)]; norm_num
  · rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 3 / 2)]
    rcases le_total x 2 with h | h
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (x - 3 / 2)]
    · rw [max_eq_right (by linarith)]; norm_num

end Incentives.MoralHazard
