/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.NashEquilibriumTwo
import MWGMechanismDesign.DifferentiableCase
import MWGMechanismDesign.ExpectedExternality
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Answer 11.3: Green-Laffont and the expected-externality mechanism, bridged to MWG Ch 23

Tirole, Answer 11.3 (p. 454), cites two results after the Groves mechanism of Exercise 11.3:
Green and Laffont (1977), no dominant-strategy mechanism implements the first best with a
balanced budget "in general"; and Arrow (1979), d'Aspremont and Gérard-Varet (1979), the first
best with a balanced budget is implementable in Bayesian equilibrium. Both are proved here from
MWG Chapter 23 (`MWGMechanismDesign`).

**Encoding.** Tirole's setting (`NashEquilibriumTwo`): consumers `I` (`n = |I|`), decisions `D`,
parameters `Θ`, consumer `i`'s utility `t_i + g_i(a, θ_i)`, cost `C(a)`, government budget
`∑_i t_i = T − C(a)`. MWG's quasilinear environment (Section 23.C) has utilities
`v_i(k, θ_i) + (m̄_i + τ_i)` and budget balance `∑_i τ_i = 0`. We split the cost and the
government's endowment equally: `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n` (`tioValuation`),
`τ_i = t_i + (C(a) − T)/n` (`tioNetTransfer`), `m̄_i = T/n`. Then
* MWG utility equals Tirole utility exactly (`qlU_tio`);
* `∑_i v_i(a, θ_i) = ∑_i g_i(a, θ_i) − C(a)`, so MWG's (23.C.7) is Tirole's first best
  (`efficientProject_tio_iff`);
* `∑_i τ_i = 0` iff `∑_i t_i = T − C(a)` (`budgetBalanced_tio_iff`);
* truth-telling is dominant in Tirole's sense iff MWG strategy-proofness holds
  (`strategyProof_tio_iff`), and Tirole's Groves transfers are MWG's (23.C.8) with
  `h_i = K_i − T/n` (`tio_grovesTransfer_eq`).

The split of `C` and `T` is a bookkeeping choice: any shares summing to `C(a)` and `T` give the
same objects; equal shares keep the encoding symmetric.

**Results.**
* `answer_11_3_green_laffont` (MWG Proposition 23.C.6): with at least two consumers, at least
  two decisions and every valuation function `a ↦ g_i(a, θ_i)` possible for each consumer, no
  dominant-strategy truthful mechanism implementing the first best balances the government
  budget. This is Tirole's "in general": it fails for EVERY environment of this rich class (not
  merely for some). `answer_11_3_green_laffont_groves`: in particular Tirole's Groves mechanism,
  whatever the constants `K_i`; `answer_11_3_rich_instance`: the rich class is nonempty.
* `answer_11_3_green_laffont_differentiable` (MWG, p. 882): the differentiable form, with two
  consumers, `a ∈ ℝ`, types in nondegenerate intervals, `∂²g_i/∂a² < 0`, `C'' ≥ 0`,
  `∂²g_i/∂a∂θ_i ≠ 0` (`SmoothPublicGood`); it fails for every such environment.
* `answer_11_3_agv` (MWG `agv_exPostEfficient_bic`): with independent types the
  expected-externality mechanism `tioAGVTransfer` implements the first best, is Bayesian
  incentive compatible, and satisfies `∑_i t_i = T − C(a)` for every `T`;
  `answer_11_3_agv_finite` with finitely many types (no integrability hypotheses), and
  `answer_11_3_agv_instance` a concrete two-consumer instance.
-/

namespace TIO.GameTheoryManual

open Function Finset MeasureTheory

variable {I D Θ : Type*} [Fintype I]

/-! ### The encoding of Tirole's setting in MWG's quasilinear environment -/

/-- **Answer 11.3** (Tirole, p. 454), encoding. Consumer `i`'s MWG valuation of decision `a`:
his benefit net of an equal share of the cost, `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n`. -/
noncomputable def tioValuation (g : I → D → Θ → ℝ) (C : D → ℝ) : I → D → Θ → ℝ :=
  fun i a θi => g i a θi - C a / Fintype.card I

/-- **Answer 11.3** (Tirole, p. 454), encoding. Consumer `i`'s MWG net transfer: Tirole's
`t_i(θ)` plus his equal share of the cost of `a*(θ)` minus his share of the endowment `T`,
`τ_i(θ) = t_i(θ) + (C(a*(θ)) − T)/n`. -/
noncomputable def tioNetTransfer (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) : (I → Θ) → I → ℝ :=
  fun θ i => t θ i + (C (aStar θ) - T) / Fintype.card I

/-- **Answer 11.3** (Tirole, p. 454), encoding. With `m̄_i = T/n`, MWG's quasilinear utility of
the outcome `(a*(θ'), τ(θ'))` is Tirole's utility `t_i(θ') + g_i(a*(θ'), θ_i)`. -/
theorem qlU_tio (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) (i : I) (θ' : I → Θ) (θi : Θ) :
    MWG.MechanismDesign.qlU (Θ := fun _ : I => Θ) (tioValuation g C)
        (fun _ => T / Fintype.card I) i (aStar θ', tioNetTransfer C T aStar t θ') θi =
      t θ' i + g i (aStar θ') θi := by
  simp only [MWG.MechanismDesign.qlU, tioValuation, tioNetTransfer]
  ring

/-- **Answer 11.3** (Tirole, p. 454), encoding. The total MWG valuation is Tirole's net social
surplus: `∑_i v_i(a, θ_i) = ∑_i g_i(a, θ_i) − C(a)`. -/
theorem sum_tioValuation [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (a : D) :
    ∑ i, tioValuation g C i a (θ i) = grovesSurplus g C θ a := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [tioValuation, grovesSurplus, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Answer 11.3** (Tirole, p. 454), encoding. MWG's efficient project rule (23.C.7) for the
valuations `tioValuation` is Tirole's first-best rule (Exercise 11.3 (i)). -/
theorem efficientProject_tio_iff [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ)
    (aStar : (I → Θ) → D) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ : I => Θ) (tioValuation g C) aStar ↔
      IsOptimalRule g C aStar := by
  simp only [MWG.MechanismDesign.EfficientProject, IsOptimalRule, sum_tioValuation]

/-- **Answer 11.3** (Tirole, p. 454), encoding. MWG's budget balance (23.C.12) for the net
transfers is Tirole's government budget constraint `∑_i t_i(θ) = T − C(a*(θ))`. -/
theorem budgetBalanced_tio_iff [Nonempty I] (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) :
    MWG.MechanismDesign.BudgetBalanced (Θ := fun _ : I => Θ) (tioNetTransfer C T aStar t) ↔
      ∀ θ, ∑ i, t θ i = T - C (aStar θ) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ θ, ∑ i, tioNetTransfer C T aStar t θ i = ∑ i, t θ i - (T - C (aStar θ)) := by
    intro θ
    simp only [tioNetTransfer, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  simp only [MWG.MechanismDesign.BudgetBalanced, e, sub_eq_zero]

/-- **Exercise 11.3 (ii)** (Tirole, p. 427), the dominant-strategy property for an arbitrary
mechanism `(a*, t)`: whatever the others announce, consumer `i` of parameter `θ_i` cannot gain
by announcing `x` instead of `θ_i`. -/
def TruthDominant [DecidableEq I] (g : I → D → Θ → ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) : Prop :=
  ∀ i (θ : I → Θ) (x : Θ),
    t (update θ i x) i + g i (aStar (update θ i x)) (θ i) ≤ t θ i + g i (aStar θ) (θ i)

/-- **Answer 11.3** (Tirole, p. 454), encoding. Tirole's dominant-strategy truth-telling is MWG's
strategy-proofness (Definition 23.C.3) of the encoded social choice function. -/
theorem strategyProof_tio_iff [DecidableEq I] (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (aStar : (I → Θ) → D) (t : (I → Θ) → I → ℝ) :
    MWG.MechanismDesign.StrategyProof (Θ := fun _ : I => Θ)
        (MWG.MechanismDesign.qlU (tioValuation g C) (fun _ => T / Fintype.card I))
        (fun θ => (aStar θ, tioNetTransfer C T aStar t θ)) ↔ TruthDominant g aStar t := by
  simp only [MWG.MechanismDesign.StrategyProof, TruthDominant, qlU_tio]

/-- **Exercise 11.3 (ii)** and **Answer 11.3** (Tirole, pp. 427, 454), encoding. Tirole's Groves
transfers `t_i = K_i + ∑_{j≠i} g_j(a*, θ̃_j) − C(a*)` are, in net terms, MWG's Groves transfers
(23.C.8) for the valuations `tioValuation`, with `h_i(θ₋ᵢ) = K_i − T/n`. -/
theorem tio_grovesTransfer_eq [DecidableEq I] [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ)
    (T : ℝ) (aStar : (I → Θ) → D) (K : I → ℝ) (θ : I → Θ) (i : I) :
    tioNetTransfer C T aStar (fun θ' j => grovesTransfer g C aStar K j θ') θ i =
      MWG.MechanismDesign.grovesTransfer (Θ := fun _ : I => Θ) (tioValuation g C) aStar
        (fun j _ => K j - T / Fintype.card I) θ i := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ((univ.erase i).card : ℝ) = Fintype.card I - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero), Nat.cast_one]
  simp only [tioNetTransfer, grovesTransfer, MWG.MechanismDesign.grovesTransfer, tioValuation,
    sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  field_simp
  ring

/-! ### Green-Laffont (1977): no balanced budget in dominant strategies -/

/-- **Answer 11.3** (Tirole, p. 454): Green and Laffont (1977), via MWG Proposition 23.C.6. Suppose
there are at least two consumers and two decisions `a₀ ≠ a₁`, and every valuation function
`D → ℝ` is `a ↦ g_i(a, θ_i)` for some parameter `θ_i` of consumer `i` (the class in which MWG
prove the theorem). Then no mechanism `(a*, t)` that implements the first best `a*` with
truth-telling as a dominant strategy balances the government budget `∑_i t_i = T − C(a*)`, for
any `T` and any cost function `C`. -/
theorem answer_11_3_green_laffont [DecidableEq I] (hI : 2 ≤ Fintype.card I) {a₀ a₁ : D}
    (ha : a₀ ≠ a₁) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (hrich : ∀ i (w : D → ℝ), ∃ θi : Θ, ∀ a, g i a θi = w a) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) {t : (I → Θ) → I → ℝ} (hDS : TruthDominant g aStar t) :
    ¬∀ θ, ∑ i, t θ i = T - C (aStar θ) := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  rw [← budgetBalanced_tio_iff]
  refine MWG.MechanismDesign.proposition_23_C_6 hI ha (fun _ => T / Fintype.card I)
    (fun i w => ?_) ((efficientProject_tio_iff g C aStar).2 hopt)
    ((strategyProof_tio_iff g C T aStar t).2 hDS)
  obtain ⟨θi, hθi⟩ := hrich i fun a => w a + C a / Fintype.card I
  exact ⟨θi, fun a => by simp only [tioValuation, hθi]; ring⟩

/-- **Answer 11.3** (Tirole, p. 454), for the Groves mechanism of Exercise 11.3 (ii): in the rich
class of `answer_11_3_green_laffont`, the Groves transfers never balance the government budget,
whatever the constants `K_i` (compare `exercise_11_3_budget_not_balanced`, one example). -/
theorem answer_11_3_green_laffont_groves [DecidableEq I] (hI : 2 ≤ Fintype.card I) {a₀ a₁ : D}
    (ha : a₀ ≠ a₁) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (hrich : ∀ i (w : D → ℝ), ∃ θi : Θ, ∀ a, g i a θi = w a) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) :
    ¬∀ θ, ∑ i, grovesTransfer g C aStar K i θ = T - C (aStar θ) :=
  answer_11_3_green_laffont hI ha g C T hrich hopt fun i θ x => by
    have := exercise_11_3_ii g C hopt K i (θ i) θ x
    rw [update_eq_self] at this
    simpa only [grovesUtility] using this

/-- **Answer 11.3** (Tirole, p. 454), non-vacuity of `answer_11_3_green_laffont`: with
parameters `θ_i ∈ D → ℝ` and `g_i(a, θ_i) = θ_i(a)`, the richness hypothesis holds, and with
finitely many decisions a first-best rule exists. -/
theorem answer_11_3_rich_instance [Finite D] [Nonempty D] (C : D → ℝ) :
    (∀ (i : I) (w : D → ℝ), ∃ θi : D → ℝ, ∀ a, (fun (_ : I) a (θi : D → ℝ) => θi a) i a θi = w a) ∧
      ∃ aStar : (I → D → ℝ) → D, IsOptimalRule (fun (_ : I) a (θi : D → ℝ) => θi a) C aStar :=
  ⟨fun _ w => ⟨w, fun _ => rfl⟩, exists_isOptimalRule _ C⟩

/-! ### Green-Laffont in the differentiable case -/

/-- **Answer 11.3** (Tirole, p. 454), the smooth public-good environment of MWG's differentiable
case (p. 881): `a ∈ ℝ`, `θ_i ∈ ℝ`; `g_i` has continuous partials `∂g_i/∂a`, `∂²g_i/∂a²`,
`∂²g_i/∂a∂θ_i` with `∂²g_i/∂a² < 0` and `∂²g_i/∂a∂θ_i ≠ 0`; `C` has continuous `C'`, `C''`
with `C'' ≥ 0`. -/
structure SmoothPublicGood (I : Type*) where
  /-- The benefit `g_i(a, θ_i)`. -/
  g : I → ℝ → ℝ → ℝ
  /-- `∂g_i/∂a`. -/
  ga : I → ℝ → ℝ → ℝ
  /-- `∂²g_i/∂a²`. -/
  gaa : I → ℝ → ℝ → ℝ
  /-- `∂²g_i/∂a∂θ_i`. -/
  gaθ : I → ℝ → ℝ → ℝ
  /-- The cost `C(a)`. -/
  C : ℝ → ℝ
  /-- `C'`. -/
  Ca : ℝ → ℝ
  /-- `C''`. -/
  Caa : ℝ → ℝ
  hasDerivAt_g : ∀ i x θ, HasDerivAt (fun y => g i y θ) (ga i x θ) x
  hasDerivAt_ga : ∀ i x θ, HasDerivAt (fun y => ga i y θ) (gaa i x θ) x
  hasDerivAt_gaθ : ∀ i x θ, HasDerivAt (fun s => ga i x s) (gaθ i x θ) θ
  hasDerivAt_C : ∀ x, HasDerivAt C (Ca x) x
  hasDerivAt_Ca : ∀ x, HasDerivAt Ca (Caa x) x
  continuous_ga : ∀ i, Continuous fun p : ℝ × ℝ => ga i p.1 p.2
  continuous_gaa : ∀ i, Continuous fun p : ℝ × ℝ => gaa i p.1 p.2
  continuous_gaθ : ∀ i, Continuous fun p : ℝ × ℝ => gaθ i p.1 p.2
  continuous_Ca : Continuous Ca
  continuous_Caa : Continuous Caa
  gaa_neg : ∀ i x θ, gaa i x θ < 0
  Caa_nonneg : ∀ x, 0 ≤ Caa x
  gaθ_ne : ∀ i x θ, gaθ i x θ ≠ 0

/-- **Answer 11.3** (Tirole, p. 454), encoding. A smooth public-good environment is an instance of
MWG's differentiable case (`SmallTypeEnv`) with valuations `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n`. -/
noncomputable def SmoothPublicGood.toSmallTypeEnv (P : SmoothPublicGood I) :
    MWG.MechanismDesign.SmallTypeEnv I where
  v := tioValuation P.g P.C
  vk := fun i x θ => P.ga i x θ - P.Ca x / Fintype.card I
  vkk := fun i x θ => P.gaa i x θ - P.Caa x / Fintype.card I
  vkθ := P.gaθ
  hasDerivAt_v := fun i x θ => (P.hasDerivAt_g i x θ).sub ((P.hasDerivAt_C x).div_const _)
  hasDerivAt_vk := fun i x θ => (P.hasDerivAt_ga i x θ).sub ((P.hasDerivAt_Ca x).div_const _)
  hasDerivAt_vkθ := fun i x θ => (P.hasDerivAt_gaθ i x θ).sub_const _
  continuous_vk := fun i =>
    (P.continuous_ga i).sub ((P.continuous_Ca.comp continuous_fst).div_const _)
  continuous_vkk := fun i =>
    (P.continuous_gaa i).sub ((P.continuous_Caa.comp continuous_fst).div_const _)
  continuous_vkθ := P.continuous_gaθ
  vkk_neg := fun i x θ => by
    have := P.gaa_neg i x θ
    have : 0 ≤ P.Caa x / Fintype.card I := div_nonneg (P.Caa_nonneg x) (Nat.cast_nonneg _)
    linarith
  vkθ_ne := P.gaθ_ne

/-- **Answer 11.3** (Tirole, p. 454): Green and Laffont (1977) in the differentiable case, via
MWG `differentiable_case_no_budget_balance` (p. 882). Two consumers, a smooth public-good
environment, parameters in nondegenerate intervals `θ_i ∈ [θ̲_i, θ̄_i]`. If the decision rule
`a*` is first best on the box, the mechanism `(a*, t)` makes truth-telling dominant on the box,
and `a*` and the transfers `t_i` are differentiable, then the government budget
`∑_i t_i = T − C(a*)` is not balanced on the box. (MWG need the net transfers
`t_i + (C(a*) − T)/2` to be differentiable; differentiability of `a*` gives that from that of
`t_i`.) -/
theorem answer_11_3_green_laffont_differentiable (P : SmoothPublicGood (Fin 2))
    {lo hi : Fin 2 → ℝ} (hlt : ∀ i, lo i < hi i) (T : ℝ) {aStar : (Fin 2 → ℝ) → ℝ}
    (hopt : ∀ θ, MWG.MechanismDesign.InBox lo hi θ →
      ∀ a, grovesSurplus P.g P.C θ a ≤ grovesSurplus P.g P.C θ (aStar θ))
    (ha : Differentiable ℝ aStar) {t : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (ht : ∀ i, Differentiable ℝ fun θ => t θ i)
    (hDS : ∀ i θ, MWG.MechanismDesign.InBox lo hi θ → ∀ s ∈ Set.Icc (lo i) (hi i),
      t (update θ i s) i + P.g i (aStar (update θ i s)) (θ i) ≤ t θ i + P.g i (aStar θ) (θ i)) :
    ¬∀ θ, MWG.MechanismDesign.InBox lo hi θ → ∑ i, t θ i = T - P.C (aStar θ) := by
  intro hBB
  have hC : Differentiable ℝ P.C := fun x => (P.hasDerivAt_C x).differentiableAt
  refine MWG.MechanismDesign.differentiable_case_no_budget_balance P.toSmallTypeEnv hlt
    (k := aStar) (t := tioNetTransfer P.C T aStar t) (fun θ hθ x => ?_) (fun i => ?_)
    (fun i θ hθ s hs => ?_) (fun θ hθ => ?_)
  · have e := sum_tioValuation P.g P.C θ
    simp only [SmoothPublicGood.toSmallTypeEnv]
    rw [e, e]
    exact hopt θ hθ x
  · exact (ht i).add (by fun_prop)
  · have := hDS i θ hθ s hs
    simp only [SmoothPublicGood.toSmallTypeEnv, tioValuation, tioNetTransfer]
    ring_nf
    ring_nf at this
    linarith
  · simp only [tioNetTransfer, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hBB θ hθ]
    simp only [Fintype.card_fin]
    ring

/-! ### Arrow, d'Aspremont-Gérard-Varet (1979): the expected-externality mechanism -/


variable [DecidableEq I] [MeasurableSpace Θ]

/-- **Answer 11.3** (Tirole, p. 454): the expected-externality (Arrow, d'Aspremont-Gérard-Varet)
mechanism in Tirole's terms. Consumer `i` receives the expected benefit, net of cost shares, of
the others at the first best when he announces `θ̃_i` and they tell the truth, minus
`1/(n − 1)` of the others' such terms (MWG (23.D.8)-(23.D.9)), adjusted by
`−(C(a*(θ̃)) − T)/n` so that the government budget reads `∑_i t_i = T − C(a*)`. -/
noncomputable def tioAGVTransfer (P : Measure (I → Θ)) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (aStar : (I → Θ) → D) : (I → Θ) → I → ℝ :=
  fun θ i => MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) P (tioValuation g C) aStar
      (MWG.MechanismDesign.agvH P (tioValuation g C) aStar) θ i -
    (C (aStar θ) - T) / Fintype.card I

omit [DecidableEq I] [MeasurableSpace Θ] in
/-- `tioNetTransfer` undoes the adjustment by `(C(a*) − T)/n`: the net transfers of any `t` of the
form `τ_i − (C(a*) − T)/n` are `τ`. -/
theorem tioNetTransfer_sub (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (τ : (I → Θ) → I → ℝ) :
    tioNetTransfer C T aStar (fun θ i => τ θ i - (C (aStar θ) - T) / Fintype.card I) = τ := by
  funext θ i
  simp only [tioNetTransfer]
  ring

/-- **Answer 11.3** (Tirole, p. 454): Arrow (1979) and d'Aspremont-Gérard-Varet (1979), via MWG
`agv_exPostEfficient_bic` (Section 23.D, pp. 885-887). With at least two consumers and
independent parameters (`θ_i ∼ μ_i` independently; each consumer's belief about the others is
the product prior whatever his own parameter), the expected-externality mechanism
`tioAGVTransfer` with the first-best rule `a*`:
* implements the first best ex post: `a*(θ)` maximises `∑_i g_i(a, θ_i) − C(a)`;
* balances the government budget: `∑_i t_i(θ) = T − C(a*(θ))` for all `θ` (for every `T`);
* is Bayesian incentive compatible: announcing `θ_i` maximises consumer `i`'s expected utility
  `E[t_i(θ̃_i, θ₋ᵢ) + g_i(a*(θ̃_i, θ₋ᵢ), θ_i)]` when the others tell the truth.
The hypotheses `hint`, `hξ` say that the expectations defining the mechanism exist (MWG's
integrability hypotheses for the valuations `tioValuation`); they hold automatically with
finitely many parameters (`answer_11_3_agv_finite`). -/
theorem answer_11_3_agv (hI : 2 ≤ Fintype.card I) (μ : I → Measure Θ)
    [∀ i, IsProbabilityMeasure (μ i)] (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    {aStar : (I → Θ) → D} (hopt : IsOptimalRule g C aStar)
    (hint : ∀ i (a θi : Θ) j, Integrable
      (fun θ' => tioValuation g C j (aStar (update θ' i a)) (update θ' i θi j))
      (Measure.pi μ))
    (hξ : ∀ j : I, Integrable (fun θ : I → Θ => MWG.MechanismDesign.expectedExternality
      (Θ := fun _ : I => Θ) (Measure.pi μ) (tioValuation g C) aStar j (θ j)) (Measure.pi μ)) :
    IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C T aStar θ i = T - C (aStar θ)) ∧
      ∀ i (θi x : Θ),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hBB, hBIC⟩ := MWG.MechanismDesign.agv_exPostEfficient_bic hI (Measure.pi μ)
    (fun _ => T / Fintype.card I) ((efficientProject_tio_iff g C aStar).2 hopt) hint hξ
  have hnet : tioNetTransfer C T aStar (tioAGVTransfer (Measure.pi μ) g C T aStar) =
      MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) (Measure.pi μ) (tioValuation g C)
        aStar (MWG.MechanismDesign.agvH (Measure.pi μ) (tioValuation g C) aStar) :=
    tioNetTransfer_sub C T aStar _
  refine ⟨hopt, (budgetBalanced_tio_iff C T aStar _).1 ?_, fun i θi x => ?_⟩
  · rw [hnet]; exact hBB
  · have h := hBIC i θi x
    simp only [MWG.MechanismDesign.indepBeliefs] at h
    have e : ∀ θ' : I → Θ, MWG.MechanismDesign.qlU (Θ := fun _ : I => Θ) (tioValuation g C)
        (fun _ => T / Fintype.card I) i (aStar θ',
          MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) (Measure.pi μ)
            (tioValuation g C) aStar
            (MWG.MechanismDesign.agvH (Measure.pi μ) (tioValuation g C) aStar) θ') θi =
        tioAGVTransfer (Measure.pi μ) g C T aStar θ' i + g i (aStar θ') θi := by
      intro θ'
      have := qlU_tio g C T aStar (tioAGVTransfer (Measure.pi μ) g C T aStar) i θ' θi
      rwa [hnet] at this
    simpa only [e] using h

/-- **Answer 11.3** (Tirole, p. 454), the finite case (MWG `agv_finite`, p. 887). With finitely
many parameters and at least two consumers, independent parameters, and the first-best rule
`a*`, the expected-externality mechanism implements the first best, balances the government
budget `∑_i t_i = T − C(a*)` and is Bayesian incentive compatible; no integrability hypotheses
are needed. -/
theorem answer_11_3_agv_finite [Finite Θ] [MeasurableSingletonClass Θ]
    (hI : 2 ≤ Fintype.card I) (μ : I → Measure Θ) [∀ i, IsProbabilityMeasure (μ i)]
    (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) :
    IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C T aStar θ i = T - C (aStar θ)) ∧
      ∀ i (θi x : Θ),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ :=
  answer_11_3_agv hI μ g C T hopt (fun _ _ _ _ => Integrable.of_finite)
    fun _ => Integrable.of_finite


/-- **Answer 11.3** (Tirole, p. 454), a concrete instance of `answer_11_3_agv_finite`: two
consumers, a project `a ∈ {no, yes}` (`Bool`) of cost `C(yes) = 3/2`, `C(no) = 0`, each consumer
valuing the project `1` if his parameter is high and `0` if low (`θ_i ∈ Bool`), parameters
independent and uniform, `T = 0`. A first-best rule exists, and for it the expected-externality
mechanism balances the budget `∑_i t_i = −C(a*)` and is Bayesian incentive compatible. -/
theorem answer_11_3_agv_instance :
    let g : Fin 2 → Bool → Bool → ℝ := fun _ a θi => if a && θi then 1 else 0
    let C : Bool → ℝ := fun a => if a then 3 / 2 else 0
    let μ : Fin 2 → Measure Bool := fun _ => (PMF.uniformOfFintype Bool).toMeasure
    ∃ aStar : (Fin 2 → Bool) → Bool, IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C 0 aStar θ i = 0 - C (aStar θ)) ∧
      ∀ i (θi x : Bool),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C 0 aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C 0 aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ := by
  intro g C μ
  obtain ⟨aStar, hopt⟩ := exists_isOptimalRule g C
  exact ⟨aStar, answer_11_3_agv_finite (by simp) μ g C 0 hopt⟩

end TIO.GameTheoryManual
