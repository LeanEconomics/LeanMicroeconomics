/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte

/-!
# Contract theory at work: regulation, pricing, quality, financial contracts, insured labour

Laffont and Martimort, Sections 2.16.1-2.16.4 and the first part of 2.16.5 (pp. 78-82),
(2.96)-(2.112).

* `equation_2_96`: optimal regulation when the rent has the weight `α < 1` in social welfare.
* `ValueModel`: the mirror image of the basic model. The agent has the utility `θ g(q) - t`, the
  principal gets `t - K(q)`; the type with the **high** `θ` has probability `ν`. It covers nonlinear
  pricing (`g = u`, `K = c q`), quality (`g = q`, `K = C`) and loans (`g = f`, `K = R k`).
* `claim_2_sale_optimal_iff`, `claim_2_sale_existsUnique`, `claim_2_sale_distortion`,
  `claim_2_sale_shutdown`: the complete solution for this model, among all incentive feasible menus.
* `equation_2_101_102`, `equation_2_107`, `claim_2_quality_spectrum`, `equation_2_112`: the three
  applications.
* `claim_2_labor_insured`: labour contracts with the utility `v(t - ψ(l))`, an instance of
  Proposition 2.5.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable {M : BasicModel}

/-- **(2.96)** (Laffont-Martimort, p. 78). A regulator whose objective is
`S(q) - t + α U = S(q) - θ q - (1 - α) U`, `α < 1`. A contract, in rents and outputs, is optimal
among all incentive feasible contracts iff `qe = qL`, `qi` solves
`S'(q) = θH + ν/(1 - ν) (1 - α) Δθ` (as a maximiser, corners included), `Ue = Δθ qi` and `Ui = 0`.
-/
theorem equation_2_96 {α : ℝ} (hα : α < 1) {K : RentContract ℝ} :
    IsBest (M.prog.Feasible (exPost 0 0)) (fun K =>
      M.ν * (M.S K.qe - M.θL * K.qe - (1 - α) * K.Ue) +
        (1 - M.ν) * (M.S K.qi - M.θH * K.qi - (1 - α) * K.Ui)) K ↔
      K.qe = M.qL ∧ K.qi = output M.S (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) ∧
        K.Ue = M.Δθ * K.qi ∧ K.Ui = 0 := by
  have hα' := sub_pos.2 hα
  have hν := M.one_sub_ν_pos
  -- the same program with rents measured in units of welfare
  set P : Program ℝ := ⟨Set.Ici 0, fun q => M.S q - M.θL * q, fun q => M.S q - M.θH * q,
    fun q => (1 - α) * (M.Δθ * q), M.ν⟩ with hP
  have hfe : ∀ K : RentContract ℝ, M.prog.Feasible (exPost 0 0) K ↔
      P.Feasible (exPost 0 0) ⟨(1 - α) * K.Ue, K.qe, (1 - α) * K.Ui, K.qi⟩ := fun K => by
    have e : ∀ q, M.θH * q - M.θL * q = M.Δθ * q := fun q => by unfold Δθ; ring
    simp only [Program.Feasible, Program.IC, prog, Menu.program, hP, exPost, e]
    rw [← mul_add, ← mul_sub, mul_le_mul_iff_right₀ hα', mul_le_mul_iff_right₀ hα',
      mul_nonneg_iff_of_pos_left hα', mul_nonneg_iff_of_pos_left hα']
  have hbest : IsBest (M.prog.Feasible (exPost 0 0)) (fun K =>
      M.ν * (M.S K.qe - M.θL * K.qe - (1 - α) * K.Ue) +
        (1 - M.ν) * (M.S K.qi - M.θH * K.qi - (1 - α) * K.Ui)) K ↔
      P.IsOptimal (exPost 0 0) ⟨(1 - α) * K.Ue, K.qe, (1 - α) * K.Ui, K.qi⟩ := by
    refine and_congr (hfe K) ⟨fun h K' hK' => ?_, fun h K' hK' => h _ ((hfe K').1 hK')⟩
    have e : (⟨(1 - α) * (K'.Ue / (1 - α)), K'.qe, (1 - α) * (K'.Ui / (1 - α)), K'.qi⟩ :
        RentContract ℝ) = K' := by
      rw [mul_div_cancel₀ _ hα'.ne', mul_div_cancel₀ _ hα'.ne']
    have := h ⟨K'.Ue / (1 - α), K'.qe, K'.Ui / (1 - α), K'.qi⟩ ((hfe _).2 (by rw [e]; exact hK'))
    simp only [mul_div_cancel₀ _ hα'.ne'] at this
    exact this
  have hpv : P.PrivateValues (1 / (1 - α)) := by
    refine ⟨by positivity, fun q _ => ?_⟩
    simp only [hP, Δθ]; field_simp; ring
  have hcost : M.θL ≤ M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ := by
    have := mul_nonneg (mul_nonneg (div_pos M.ν_pos hν).le hα'.le) M.Δθ_pos.le
    linarith [M.θ_lt]
  have hv : ∀ q, P.virtual q =
      (1 - M.ν) * (M.S q - (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) * q) := fun q => by
    simp only [Program.virtual, Program.virtualWith, hP]; field_simp; ring
  have hvm : P.ArgMax P.virtual K.qi ↔
      K.qi = output M.S (M.θH + M.ν / (1 - M.ν) * (1 - α) * M.Δθ) := by
    change OutputMax P.virtual K.qi ↔ _
    rw [funext hv, outputMax_const_mul_iff hν]
    exact ⟨fun h => (M.surplus.output_eq h).symm,
      fun h => h ▸ M.surplus.output_spec (M.attain_of_le hcost)⟩
  have hLm : P.ArgMax P.We K.qe ↔ K.qe = M.qL := M.prog_We_max_iff
  rw [hbest, Program.optimal_iff M.ν_pos M.ν_lt hpv (fun q hq => by
    rw [zero_add]; exact mul_nonneg hα'.le (mul_nonneg M.Δθ_pos.le hq)), hLm, hvm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [hP, zero_add]
  rw [mul_right_inj' hα'.ne', mul_eq_zero, or_iff_right hα'.ne']

/-- **p. 78** (Laffont-Martimort). A higher weight `α` reduces the distortion: the inefficient
type's output increases with `α`, strictly while positive, and stays below the first best. -/
theorem claim_2_regulation_weight {α β : ℝ} (hαβ : α < β) (hβ : β < 1) :
    let q := fun a => output M.S (M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ)
    q α ≤ q β ∧ (0 < q β → q α < q β) ∧ q β ≤ M.qH ∧ (0 < M.qH → q β < M.qH) := by
  intro q
  have hd : ∀ a b : ℝ, a < b → M.θH + M.ν / (1 - M.ν) * (1 - b) * M.Δθ <
      M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ := fun a b hab => by
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1)
      (div_pos M.ν_pos M.one_sub_ν_pos)) M.Δθ_pos
    linarith
  have h1 : M.θH < M.θH + M.ν / (1 - M.ν) * (1 - β) * M.Δθ := by
    have := hd β 1 hβ
    rwa [sub_self, mul_zero, zero_mul, add_zero] at this
  have hs : ∀ a, M.θH ≤ M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ →
      OutputMax (fun x => M.S x - (M.θH + M.ν / (1 - M.ν) * (1 - a) * M.Δθ) * x) (q a) :=
    fun a ha => M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans ha))
  have hsβ := hs β h1.le
  have hsα := hs α (h1.trans (hd α β hαβ)).le
  exact ⟨M.surplus.output_anti (hd α β hαβ).le hsβ hsα,
    fun h => M.surplus.output_strictAnti (hd α β hαβ) hsβ hsα h,
    M.surplus.output_anti h1.le M.qH_spec hsβ,
    fun h => M.surplus.output_strictAnti h1 M.qH_spec hsβ h⟩

end BasicModel

/-- The model of Sections 2.16.2-2.16.4: gross utility `θ g(q)` of the agent, cost `K(q)` of the
principal, taste parameters `0 < θL < θH`, and probability `ν` of the **high** type `θH`. `g` is
increasing and concave, `K` increasing and convex, one of them strictly. -/
structure ValueModel where
  g : ℝ → ℝ
  g' : ℝ → ℝ
  K : ℝ → ℝ
  K' : ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  g_zero : g 0 = 0
  g_cont : ContinuousOn g (Set.Ici 0)
  K_cont : ContinuousOn K (Set.Ici 0)
  g_deriv : ∀ q, 0 < q → HasDerivAt g (g' q) q
  K_deriv : ∀ q, 0 < q → HasDerivAt K (K' q) q
  g_pos : ∀ q, 0 < q → 0 < g' q
  K_pos : ∀ q, 0 < q → 0 < K' q
  g_anti : AntitoneOn g' (Set.Ioi 0)
  K_mono : MonotoneOn K' (Set.Ioi 0)
  strict : StrictAntiOn g' (Set.Ioi 0) ∨ StrictMonoOn K' (Set.Ioi 0)
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ θH * g' b < K' b

/-- A menu `{(tH, qH), (tL, qL)}`: payments of the agent to the principal and quantities, for the
high and the low type. -/
structure SaleMenu where
  tH : ℝ
  qH : ℝ
  tL : ℝ
  qL : ℝ

namespace ValueModel

variable (M : ValueModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- The low type's virtual valuation `θL - ν/(1 - ν) Δθ`. -/
noncomputable def θV : ℝ := M.θL - M.ν / (1 - M.ν) * M.Δθ

/-- Incentive feasible menus: nonnegative quantities, (2.98), (2.97), (2.100), (2.99) in
payments. -/
def Feasible (m : SaleMenu) : Prop :=
  (0 ≤ m.qH ∧ 0 ≤ m.qL) ∧
    (M.θH * M.g m.qH - m.tH ≥ M.θH * M.g m.qL - m.tL ∧
      M.θL * M.g m.qL - m.tL ≥ M.θL * M.g m.qH - m.tH) ∧
    M.θH * M.g m.qH - m.tH ≥ 0 ∧ M.θL * M.g m.qL - m.tL ≥ 0

/-- The principal's expected profit `ν (tH - K(qH)) + (1 - ν)(tL - K(qL))`. -/
def profit (m : SaleMenu) : ℝ := M.ν * (m.tH - M.K m.qH) + (1 - M.ν) * (m.tL - M.K m.qL)

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem θV_lt : M.θV < M.θL := by
  have := mul_pos (div_pos M.ν_pos M.one_sub_ν_pos) M.Δθ_pos
  unfold θV; linarith

theorem g_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ M.g q := by
  have h : MonotoneOn M.g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) M.g_cont ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => (M.g_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx; rw [(M.g_deriv x hx).deriv]; exact (M.g_pos x hx).le
  rw [← M.g_zero]; exact h (Set.mem_Ici.2 le_rfl) hq hq

/-- The social value `a g(q) - K(q)` for a positive valuation `a`. -/
theorem net {a : ℝ} (ha : 0 < a) :
    ConcaveFn (fun q => a * M.g q - M.K q) (fun q => a * M.g' q - M.K' q) := by
  refine ⟨(M.g_cont.const_smul a).sub M.K_cont,
    fun q hq => ((M.g_deriv q hq).const_mul a).sub (M.K_deriv q hq), fun x hx y hy hxy => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (M.g_anti hx hy hxy.le) ha.le
  have h2 := M.K_mono hx hy hxy.le
  rcases M.strict with h | h
  · have := mul_lt_mul_of_pos_left (h hx hy hxy) ha
    linarith
  · have := h hx hy hxy
    linarith

/-- For every valuation `a ≤ θH` the social value has exactly one maximiser; it is `0` if
`a ≤ 0`. -/
theorem existsUnique_max {a : ℝ} (ha : a ≤ M.θH) :
    (∃! q, OutputMax (fun q => a * M.g q - M.K q) q) ∧
      (a ≤ 0 → ∀ q, OutputMax (fun q => a * M.g q - M.K q) q ↔ q = 0) := by
  have h0 : a ≤ 0 → ∀ q, OutputMax (fun q => a * M.g q - M.K q) q ↔ q = 0 := by
    intro ha0
    have hanti : StrictAntiOn (fun q => a * M.g q - M.K q) (Set.Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 0)
        ((M.g_cont.const_smul a).sub M.K_cont) fun x hx => ?_
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun q => a * M.g q - M.K q) (a * M.g' x - M.K' x) x :=
        ((M.g_deriv x hx).const_mul a).sub (M.K_deriv x hx)
      rw [hd.deriv]
      have := mul_nonneg (neg_nonneg.2 ha0) (M.g_pos x hx).le
      linarith [M.K_pos x hx]
    intro q
    constructor
    · rintro ⟨hq, hmax⟩
      by_contra hne
      exact absurd (hmax 0 le_rfl) (not_le.2 (hanti (Set.mem_Ici.2 le_rfl) hq
        (lt_of_le_of_ne hq (Ne.symm hne))))
    · rintro rfl
      exact ⟨le_rfl, fun x hx => hanti.antitoneOn (Set.mem_Ici.2 le_rfl) hx hx⟩
  refine ⟨?_, h0⟩
  rcases le_or_gt a 0 with h | h
  · exact ⟨0, (h0 h 0).2 rfl, fun y hy => (h0 h y).1 hy⟩
  · obtain ⟨b, hb, hd⟩ := M.attain
    refine (M.net h).existsUnique_max ⟨b, hb, ?_⟩
    have := mul_le_mul_of_nonneg_right ha (M.g_pos b hb).le
    linarith

/-- A model as a program in rents and quantities; the high type is the efficient one. -/
def prog : Program ℝ :=
  ⟨Set.Ici 0, fun q => M.θH * M.g q - M.K q, fun q => M.θL * M.g q - M.K q,
    fun q => M.Δθ * M.g q, M.ν⟩

theorem prog_privateValues : M.prog.PrivateValues 1 :=
  ⟨zero_le_one, fun q _ => by simp only [prog, Δθ]; ring⟩

variable {M}

/-- **Sections 2.16.2-2.16.4** (Laffont-Martimort, pp. 79-82), complete solution. A menu is optimal
among all incentive feasible menus iff the high type's quantity maximises `θH g - K`, the low
type's maximises `(θL - ν/(1 - ν) Δθ) g - K`, the low type gets no rent and the high type gets the
rent `Δθ g(qL)`. -/
theorem claim_2_sale_optimal_iff {m : SaleMenu} : IsBest M.Feasible M.profit m ↔
    OutputMax (fun q => M.θH * M.g q - M.K q) m.qH ∧
      OutputMax (fun q => M.θV * M.g q - M.K q) m.qL ∧
        M.θH * M.g m.qH - m.tH = M.Δθ * M.g m.qL ∧ M.θL * M.g m.qL - m.tL = 0 := by
  have hν := M.one_sub_ν_pos
  set R : SaleMenu → RentContract ℝ := fun m =>
    ⟨M.θH * M.g m.qH - m.tH, m.qH, M.θL * M.g m.qL - m.tL, m.qL⟩ with hR
  have hfe : ∀ m, M.Feasible m ↔ M.prog.Feasible (exPost 0 0) (R m) := fun m => by
    simp only [Feasible, Program.Feasible, Program.IC, prog, exPost, hR, Δθ, Set.mem_Ici]
    refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hpay : ∀ m, M.profit m = M.prog.payoff (R m) := fun m => by
    simp only [profit, Program.payoff, prog, hR]; ring
  have hbest : IsBest M.Feasible M.profit m ↔ M.prog.IsOptimal (exPost 0 0) (R m) := by
    refine and_congr (hfe m) ⟨fun h K hK => ?_, fun h m' hm' => ?_⟩
    · have e : R ⟨M.θH * M.g K.qe - K.Ue, K.qe, M.θL * M.g K.qi - K.Ui, K.qi⟩ = K := by
        simp [hR]
      have := h ⟨M.θH * M.g K.qe - K.Ue, K.qe, M.θL * M.g K.qi - K.Ui, K.qi⟩
        ((hfe _).2 (by rw [e]; exact hK))
      rwa [hpay, hpay, e] at this
    · rw [hpay, hpay]; exact h _ ((hfe m').1 hm')
  have hv : ∀ q, M.prog.virtual q = (1 - M.ν) * (M.θV * M.g q - M.K q) := fun q => by
    simp only [Program.virtual, Program.virtualWith, prog, θV]; field_simp; ring
  have hvm : M.prog.ArgMax M.prog.virtual m.qL ↔
      OutputMax (fun q => M.θV * M.g q - M.K q) m.qL := by
    change OutputMax M.prog.virtual m.qL ↔ _
    rw [funext hv, outputMax_const_mul_iff hν]
  rw [hbest, Program.optimal_iff M.ν_pos M.ν_lt M.prog_privateValues fun q hq => by
    rw [zero_add]; exact mul_nonneg M.Δθ_pos.le (M.g_nonneg hq)]
  refine and_congr Iff.rfl (and_congr hvm ?_)
  simp only [hR, prog, zero_add]

/-- Existence and uniqueness of the optimal menu. -/
theorem claim_2_sale_existsUnique : ∃! m, IsBest M.Feasible M.profit m := by
  obtain ⟨a, ha, ha'⟩ := (M.existsUnique_max le_rfl).1
  obtain ⟨b, hb, hb'⟩ := (M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).1
  refine ⟨⟨M.θH * M.g a - M.Δθ * M.g b, a, M.θL * M.g b, b⟩,
    claim_2_sale_optimal_iff.2 ⟨ha, hb, by simp, by simp⟩, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := claim_2_sale_optimal_iff.1 hm
  have e1 := ha' _ h1
  have e2 := hb' _ h2
  obtain ⟨tH, qH, tL, qL⟩ := m
  simp only at e1 e2 h3 h4
  subst e1; subst e2
  rw [SaleMenu.mk.injEq]
  exact ⟨by linarith, rfl, by linarith, rfl⟩

/-- **No distortion for the high type, downward distortion for the low type.** Let `fH`, `fL` be the
first-best quantities. At an optimal menu `qH = fH`; `qL ≤ fL`, strictly if `fL > 0`; `fL < fH` if
`fL > 0`. Positive quantities satisfy the first-order conditions `θH g'(qH) = K'(qH)`,
`(θL - ν/(1 - ν) Δθ) g'(qL) = K'(qL)`, `θL g'(fL) = K'(fL)`. -/
theorem claim_2_sale_distortion {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) :
    (m.qH = fH ∧ m.qL ≤ fL ∧ (0 < fL → m.qL < fL ∧ fL < fH)) ∧
      (0 < m.qH → M.θH * M.g' m.qH = M.K' m.qH) ∧
      (0 < m.qL → M.θV * M.g' m.qL = M.K' m.qL) ∧ (0 < fL → M.θL * M.g' fL = M.K' fL) := by
  obtain ⟨h1, h2, -, -⟩ := claim_2_sale_optimal_iff.1 hm
  have hθH := M.θL_pos.trans M.θ_lt
  have cL := M.net M.θL_pos
  have fL0 : 0 < fL → M.θL * M.g' fL = M.K' fL := fun h =>
    sub_eq_zero.1 (cL.foc_of_max h hL)
  have qL0 : 0 < m.qL → 0 < M.θV := fun h => by
    by_contra hc
    exact h.ne' (((M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).2 (not_lt.1 hc) _).1 h2)
  have fq : 0 < m.qL → M.θV * M.g' m.qL = M.K' m.qL := fun h =>
    sub_eq_zero.1 ((M.net (qL0 h)).foc_of_max h h2)
  have hlt : 0 < fL → m.qL < fL := fun h => by
    rcases h2.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact h
    · refine cL.lt_max_of_deriv_pos hL h0 ?_
      have := mul_lt_mul_of_pos_right M.θV_lt (M.g_pos _ h0)
      rw [fq h0] at this; linarith
  refine ⟨⟨(M.net hθH).max_unique h1 hH, ?_, fun h => ⟨hlt h, ?_⟩⟩,
    fun h => sub_eq_zero.1 ((M.net hθH).foc_of_max h h1), fq, fL0⟩
  · rcases hL.1.eq_or_lt with h0 | h0
    · by_contra hc
      have hq := hL.1.trans_lt (not_le.1 hc)
      have h3 := cL.deriv_neg_of_gt hL (not_le.1 hc)
      have h4 := mul_lt_mul_of_pos_right M.θV_lt (M.g_pos _ hq)
      rw [fq hq] at h4; linarith
    · exact (hlt h0).le
  · refine (M.net hθH).lt_max_of_deriv_pos hH h ?_
    have := mul_lt_mul_of_pos_right M.θ_lt (M.g_pos _ h)
    rw [fL0 h] at this; linarith

/-- Qualification of (2.102), (2.107), (2.112): if `θL ≤ ν/(1 - ν) Δθ`, the low type is not served,
even under the Inada condition; otherwise he is served iff `(θL - ν/(1 - ν) Δθ) g' > K'` at some
quantity. -/
theorem claim_2_sale_shutdown {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) :
    (M.θL ≤ M.ν / (1 - M.ν) * M.Δθ → m.qL = 0 ∧ M.θH * M.g m.qH - m.tH = 0) ∧
      (M.ν / (1 - M.ν) * M.Δθ < M.θL →
        (0 < m.qL ↔ ∃ a, 0 < a ∧ M.K' a < M.θV * M.g' a)) := by
  obtain ⟨-, h2, h3, -⟩ := claim_2_sale_optimal_iff.1 hm
  constructor
  · intro h
    have h0 := ((M.existsUnique_max (M.θV_lt.trans M.θ_lt).le).2
      (by unfold θV; linarith) _).1 h2
    exact ⟨h0, by rw [h3, h0, M.g_zero, mul_zero]⟩
  · intro h
    rw [(M.net (by unfold θV; linarith)).max_pos_iff h2]
    simp only [sub_pos]

/-- **The binding constraints** (Laffont-Martimort, pp. 79-81): at an optimal menu (2.98) and (2.99)
bind, and the neglected constraints (2.97), (2.100) hold; the high type has a positive rent iff
the low type is served. -/
theorem claim_2_sale_binding {m : SaleMenu} (hm : IsBest M.Feasible M.profit m) :
    M.θH * M.g m.qH - m.tH = (M.θL * M.g m.qL - m.tL) + M.Δθ * M.g m.qL ∧
      M.θL * M.g m.qL - m.tL = 0 ∧
      M.θL * M.g m.qL - m.tL ≥ (M.θH * M.g m.qH - m.tH) - M.Δθ * M.g m.qH ∧
      (0 < M.g m.qL → 0 < M.θH * M.g m.qH - m.tH) := by
  obtain ⟨-, -, h3, h4⟩ := claim_2_sale_optimal_iff.1 hm
  have h5 := hm.1.2.1.2
  refine ⟨by rw [h4, zero_add, h3], h4, by unfold Δθ; linarith, fun h => ?_⟩
  rw [h3]; exact mul_pos M.Δθ_pos h

/-- **Labour contracts, the case `V = v(t - ψ(l))`** (Laffont-Martimort, p. 82). The firm (risk
neutral, profit `θ f(l) - t`, ex ante participation) is the agent, and the union (risk averse) the
principal; `g = f`, `K = ψ`. A contract in rents and employment is optimal iff employment is at the
first-best levels, defined by `θ f'(l) = ψ'(l)`, and the rents are those of (2.71), (2.72); then the
workers' net income `t - ψ(l)` is the same in both states. -/
theorem claim_2_labor_insured {v v' : ℝ → ℝ} (hv : UtilityFn v v') {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) {C : RentContract ℝ} :
    let D := M.θH * M.g fH - M.K fH - (M.θL * M.g fL - M.K fL)
    (IsBest (M.prog.Feasible (exAnte M.ν 0)) (fun C =>
      M.ν * v ((M.θH * M.g C.qe - C.Ue) - M.K C.qe) +
        (1 - M.ν) * v ((M.θL * M.g C.qi - C.Ui) - M.K C.qi)) C ↔
      C = ⟨(1 - M.ν) * D, fH, -M.ν * D, fL⟩) ∧
    (M.θH * M.g fH - (1 - M.ν) * D) - M.K fH = (M.θL * M.g fL - -M.ν * D) - M.K fL ∧
      (0 < fH → M.θH * M.g' fH = M.K' fH) ∧ (0 < fL → M.θL * M.g' fL = M.K' fL) := by
  intro D
  have hθH := M.θL_pos.trans M.θ_lt
  have h := Program.optimal_riskAverse_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues hv
    (a := fH) (b := fL) hH hL (K := C)
  have hpay : (fun C : RentContract ℝ => M.ν * v ((M.θH * M.g C.qe - C.Ue) - M.K C.qe) +
      (1 - M.ν) * v ((M.θL * M.g C.qi - C.Ui) - M.K C.qi)) = M.prog.payoffV v := by
    funext C
    simp only [Program.payoffV, prog]
    congr 3 <;> ring
  refine ⟨?_, by simp only [D]; ring, fun h0 => sub_eq_zero.1 ((M.net hθH).foc_of_max h0 hH),
    fun h0 => sub_eq_zero.1 ((M.net M.θL_pos).foc_of_max h0 hL)⟩
  rw [hpay]
  refine h.trans ?_
  obtain ⟨Ue, x, Ui, y⟩ := C
  simp only [RentContract.mk.injEq]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨c, (M.net hθH).max_unique a hH, d, (M.net M.θL_pos).max_unique b hL⟩
  · rintro ⟨c, rfl, d, rfl⟩
    exact ⟨hH, hL, c, d⟩

end ValueModel

/-- **Nonlinear pricing** (Section 2.16.2): utility `θ u(q)`, cost `c q`, `c > 0`. -/
def pricingModel {u u' : ℝ → ℝ} (hu : SurplusFn u u') {c θL θH ν : ℝ} (hc : 0 < c) (hL : 0 < θL)
    (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * u' b < c) : ValueModel :=
  ⟨u, u', fun q => c * q, fun _ => c, θL, θH, ν, hu.zero, hu.cont, by fun_prop, hu.deriv,
    fun q _ => by simpa using (hasDerivAt_id q).const_mul c, hu.pos, fun _ _ => hc,
    hu.anti.antitoneOn, fun _ _ _ _ _ => le_rfl, Or.inl hu.anti, hL, hθ, h0, h1, hb⟩

/-- **Quality** (Section 2.16.3): utility `θ q`, cost `C(q)` with `C' > 0` strictly increasing. -/
def qualityModel {C C' : ℝ → ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt C (C' q) q) (hp : ∀ q, 0 < q → 0 < C' q)
    (hm : StrictMonoOn C' (Set.Ioi 0)) {θL θH ν : ℝ} (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν)
    (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH < C' b) : ValueModel :=
  ⟨fun q => q, fun _ => 1, C, C', θL, θH, ν, rfl, continuousOn_id, hc, fun q _ => hasDerivAt_id q,
    hd, fun _ _ => one_pos, hp, fun _ _ _ _ _ => le_rfl, hm.monotoneOn, Or.inr hm, hL, hθ, h0, h1,
    by simpa only [mul_one] using hb⟩

/-- **(2.101), (2.102)** (Laffont-Martimort, p. 79). Nonlinear pricing: at the optimal menu
`θH u'(qH) = c`, no distortion; `(θL - ν/(1 - ν) Δθ) u'(qL) = c` for a served low type, and `qL` is
below the first best, which satisfies `θL u'(fL) = c`. -/
theorem equation_2_101_102 {u u' : ℝ → ℝ} (hu : SurplusFn u u') {c θL θH ν : ℝ} (hc : 0 < c)
    (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * u' b < c)
    {m : SaleMenu} (hm : IsBest (pricingModel hu hc hL hθ h0 h1 hb).Feasible
      (pricingModel hu hc hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {fL : ℝ}
    (hf : OutputMax (fun q => θL * u q - c * q) fL) :
    θH * u' m.qH = c ∧ (θL - ν / (1 - ν) * (θH - θL)) * u' m.qL = c ∧ θL * u' fL = c ∧
      m.qL < fL ∧ fL < m.qH := by
  obtain ⟨h2, -⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  obtain ⟨⟨-, a, b⟩, c1, d, e⟩ := ValueModel.claim_2_sale_distortion hm h2 hf
  have hf0 := hq.trans_le a
  exact ⟨c1 ((hf0.trans (b hf0).2)), d hq, e hf0, (b hf0).1, (b hf0).2⟩

/-- **(2.107)** (Laffont-Martimort, p. 80). Quality: `C'(qH) = θH`, no distortion;
`θL = C'(qL) + ν/(1 - ν) Δθ` for a served low type, below the first best `C'(fL) = θL`. -/
theorem equation_2_107 {C C' : ℝ → ℝ} (hc : ContinuousOn C (Set.Ici 0))
    (hd : ∀ q, 0 < q → HasDerivAt C (C' q) q) (hp : ∀ q, 0 < q → 0 < C' q)
    (hmo : StrictMonoOn C' (Set.Ioi 0)) {θL θH ν : ℝ} (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν)
    (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH < C' b) {m : SaleMenu}
    (hm : IsBest (qualityModel hc hd hp hmo hL hθ h0 h1 hb).Feasible
      (qualityModel hc hd hp hmo hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {fL : ℝ}
    (hf : OutputMax (fun q => θL * q - C q) fL) :
    C' m.qH = θH ∧ θL = C' m.qL + ν / (1 - ν) * (θH - θL) ∧ C' fL = θL ∧ m.qL < fL ∧
      fL < m.qH := by
  obtain ⟨h2, -⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  obtain ⟨⟨-, a, b⟩, c1, d, e⟩ := ValueModel.claim_2_sale_distortion hm h2 hf
  have hf0 := hq.trans_le a
  have c2 := c1 (hf0.trans (b hf0).2)
  have d2 := d hq
  have e2 := e hf0
  simp only [qualityModel, ValueModel.θV, ValueModel.Δθ, mul_one] at c2 d2 e2
  exact ⟨c2.symm, by linarith, e2.symm, (b hf0).1, (b hf0).2⟩

/-- **p. 81** (Laffont-Martimort). The spectrum of qualities (quantities, loans) is wider under
asymmetric than under complete information, if the low type is served in the first best. -/
theorem claim_2_quality_spectrum {M : ValueModel} {m : SaleMenu}
    (hm : IsBest M.Feasible M.profit m) {fH fL : ℝ}
    (hH : OutputMax (fun q => M.θH * M.g q - M.K q) fH)
    (hL : OutputMax (fun q => M.θL * M.g q - M.K q) fL) (h0 : 0 < fL) :
    fH - fL < m.qH - m.qL := by
  obtain ⟨⟨a, -, b⟩, -⟩ := ValueModel.claim_2_sale_distortion hm hH hL
  rw [a]; linarith [(b h0).1]

/-- **(2.112)** (Laffont-Martimort, pp. 81-82). Financial contracts: return `θ f(k)`, cost of funds
`R k`; the high-productivity borrower has the first-best loan `θH f'(kH) = R`, and the other type's
loan satisfies `(θL - ν/(1 - ν) Δθ) f'(kL) = R` and is below the first best `θL f'(k) = R`. The
model is `pricingModel` with `u = f`, `c = R`; (2.109) and (2.110) are the binding constraints. -/
theorem equation_2_112 {f f' : ℝ → ℝ} (hf : SurplusFn f f') {R θL θH ν : ℝ} (hR : 0 < R)
    (hL : 0 < θL) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ θH * f' b < R)
    {m : SaleMenu} (hm : IsBest (pricingModel hf hR hL hθ h0 h1 hb).Feasible
      (pricingModel hf hR hL hθ h0 h1 hb).profit m) (hq : 0 < m.qL) {kL : ℝ}
    (hk : OutputMax (fun k => θL * f k - R * k) kL) :
    θH * f' m.qH = R ∧ (θL - ν / (1 - ν) * (θH - θL)) * f' m.qL = R ∧ θL * f' kL = R ∧
      m.qL < kL ∧ θL * f m.qL - m.tL = 0 ∧ θH * f m.qH - m.tH = (θH - θL) * f m.qL := by
  obtain ⟨a, b, c, d, -⟩ := equation_2_101_102 hf hR hL hθ h0 h1 hb hm hq hk
  obtain ⟨-, -, e1, e2⟩ := ValueModel.claim_2_sale_optimal_iff.1 hm
  exact ⟨a, b, c, d, e2, e1⟩

/-- Instances. Pricing with `u(q) = 2√q`, `c = 1`, `θ ∈ {3, 4}`, `ν = 1/2`: the optimal quantities
are `16` and `4`, with first best `16` and `9`. -/
theorem pricingExample : ∃ hb, IsBest
    (pricingModel sqrtSurplus.1 (c := 1) (θL := 3) (θH := 4) (ν := 1 / 2) one_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb).Feasible
    (pricingModel sqrtSurplus.1 (c := 1) (θL := 3) (θH := 4) (ν := 1 / 2) one_pos (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hb).profit ⟨28, 16, 12, 4⟩ := by
  have s4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s25 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨25, by norm_num, by rw [s25]; norm_num⟩,
    ValueModel.claim_2_sale_optimal_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (ValueModel.net _ (by norm_num [pricingModel])).max_of_foc (by norm_num) ?_
    simp only [pricingModel]; rw [s16]; norm_num
  · refine (ValueModel.net _ (by norm_num [pricingModel, ValueModel.θV,
      ValueModel.Δθ])).max_of_foc (by norm_num) ?_
    simp only [pricingModel, ValueModel.θV, ValueModel.Δθ]; rw [s4]; norm_num
  · simp only [pricingModel, ValueModel.Δθ]; rw [s4, s16]; norm_num
  · simp only [pricingModel]; rw [s4]; norm_num

end Incentives.RentExtraction
