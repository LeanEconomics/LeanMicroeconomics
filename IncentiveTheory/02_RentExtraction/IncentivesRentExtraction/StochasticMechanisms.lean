/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.GeneralCosts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv

/-!
# Stochastic mechanisms

Laffont and Martimort, Section 2.14 (pp. 71-74), (2.76)-(2.82), Figures 2.8 and 2.9.

A random direct mechanism assigns to each report a probability measure over pairs
`(output, transfer)`. Preferences are linear in the transfer.

* `claim_2_random_le`: in the model of Section 2.11 (gross surplus `S(q)` independent of the type,
  costs `CL ≤ CH`, no further assumption), **no** random mechanism gives the principal more than the
  best deterministic menu, whatever the shape of `Φ`; `claim_2_random_optimal`: the deterministic
  optimum is optimal among all random mechanisms; `claim_2_random_support`: an optimal random
  mechanism only randomises over maximisers of (2.80). Convexity of `Φ` is not needed.
* `claim_2_expost_randomization_printed_false`: the claim of pp. 73-74, that with a non-convex `Φ`
  the principal gains by randomising, is false; the example has two distinct optimal menus, as in
  Figure 2.8, and a non-convex `Φ`.
* `claim_2_jensen`: the book's argument by Jensen's inequality for convex `Φ`.
* `equation_2_81`: the set (2.81) is convex iff `Φ` is.

The reduction works because the neglected constraint (2.77) is implied at the optimum. Where (2.77)
matters, as under the common values of Section 2.11.2, randomisation can help:
`claim_2_random_commonValues`.
-/

namespace Incentives.RentExtraction

open MeasureTheory

/-- A lottery over pairs `(q, t)` with nonnegative outputs, for which the expected transfer, surplus
and costs exist. -/
structure IsLottery (S CL CH : ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x.1
  int_t : Integrable (fun x : ℝ × ℝ => x.2) μ
  int_S : Integrable (fun x : ℝ × ℝ => S x.1) μ
  int_L : Integrable (fun x : ℝ × ℝ => CL x.1) μ
  int_H : Integrable (fun x : ℝ × ℝ => CH x.1) μ

/-- The expected utility `E[t - C(q)]` from a lottery. -/
noncomputable def lotteryU (C : ℝ → ℝ) (μ : Measure (ℝ × ℝ)) : ℝ := ∫ x, (x.2 - C x.1) ∂μ

/-- Incentive feasible random direct mechanisms `(μe, μi)`: each type weakly prefers his own
lottery, and accepts it before the draw. -/
def RandomFeasible (S CL CH : ℝ → ℝ) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : Prop :=
  (IsLottery S CL CH p.1 ∧ IsLottery S CL CH p.2) ∧
    (lotteryU CL p.2 ≤ lotteryU CL p.1 ∧ lotteryU CH p.1 ≤ lotteryU CH p.2) ∧
      0 ≤ lotteryU CL p.1 ∧ 0 ≤ lotteryU CH p.2

/-- The principal's expected payoff `ν E[S(q) - t] + (1 - ν) E[S(q) - t]` from the two
lotteries. -/
noncomputable def randomPayoff (S : ℝ → ℝ) (ν : ℝ) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  ν * ∫ x, (S x.1 - x.2) ∂p.1 + (1 - ν) * ∫ x, (S x.1 - x.2) ∂p.2

/-- The random mechanism that puts probability one on the contracts of a menu. -/
noncomputable def Menu.toRandom (m : Menu ℝ) : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) :=
  (Measure.dirac (m.qe, m.te), Measure.dirac (m.qi, m.ti))

/-- The virtual surplus (2.80) for costs `CL`, `CH`. -/
def virtOf (S CL CH : ℝ → ℝ) (ν q : ℝ) : ℝ := (1 - ν) * (S q - CH q) - ν * (CH q - CL q)

variable {S CL CH : ℝ → ℝ} {ν : ℝ}

/-- **p. 72** (Laffont-Martimort): randomness of transfers is useless. Expected utilities and
payoffs depend on the transfer lottery only through its mean. -/
theorem claim_2_random_transfers {μ : Measure (ℝ × ℝ)} (h : IsLottery S CL CH μ) :
    lotteryU CL μ = ∫ x, x.2 ∂μ - ∫ x, CL x.1 ∂μ ∧ lotteryU CH μ = ∫ x, x.2 ∂μ - ∫ x, CH x.1 ∂μ ∧
      ∫ x, (S x.1 - x.2) ∂μ = ∫ x, S x.1 ∂μ - ∫ x, x.2 ∂μ :=
  ⟨integral_sub h.int_t h.int_L, integral_sub h.int_t h.int_H, integral_sub h.int_S h.int_t⟩

/-- Deterministic menus are random mechanisms, with the same constraints and the same payoff. -/
theorem Menu.toRandom_spec (m : Menu ℝ) :
    (RandomFeasible S CL CH m.toRandom ↔ m.Feasible (Set.Ici 0) CL CH (exPost 0 0)) ∧
      randomPayoff S ν m.toRandom = m.payoff S S ν := by
  have hl : ∀ q t : ℝ, 0 ≤ q → IsLottery S CL CH (Measure.dirac (q, t)) := fun q t hq =>
    ⟨inferInstance, by rw [ae_dirac_eq]; exact hq, integrable_dirac (by simp),
      integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp)⟩
  constructor
  · simp only [RandomFeasible, toRandom, lotteryU, integral_dirac]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have a1 := h1.nonneg
      have a2 := h2.nonneg
      rw [ae_dirac_eq] at a1 a2
      exact ⟨⟨a1, a2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hl _ _ h1, hl _ _ h2⟩, h3⟩
  · simp only [randomPayoff, toRandom, integral_dirac, payoff]

/-- Upper bound of the payoff of a random mechanism by expected social values. -/
theorem random_payoff_le (h0 : 0 < ν) {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : RandomFeasible S CL CH p) : randomPayoff S ν p ≤
      ν * ∫ x, (S x.1 - CL x.1) ∂p.1 + ∫ x, virtOf S CL CH ν x.1 ∂p.2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, h5, h6⟩ := hp
  obtain ⟨a1, -, a3⟩ := claim_2_random_transfers h1
  obtain ⟨b1, b2, b3⟩ := claim_2_random_transfers h2
  have c1 : ∫ x, (S x.1 - CL x.1) ∂p.1 = ∫ x, S x.1 ∂p.1 - ∫ x, CL x.1 ∂p.1 :=
    integral_sub h1.int_S h1.int_L
  have c2 : ∫ x, virtOf S CL CH ν x.1 ∂p.2 =
      (1 - ν) * (∫ x, S x.1 ∂p.2 - ∫ x, CH x.1 ∂p.2) -
        ν * (∫ x, CH x.1 ∂p.2 - ∫ x, CL x.1 ∂p.2) := by
    have i1 : Integrable (fun x : ℝ × ℝ => (1 - ν) * (S x.1 - CH x.1)) p.2 :=
      (h2.int_S.sub h2.int_H).const_mul _
    have i2 : Integrable (fun x : ℝ × ℝ => ν * (CH x.1 - CL x.1)) p.2 :=
      (h2.int_H.sub h2.int_L).const_mul _
    unfold virtOf
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_sub h2.int_S h2.int_H,
      integral_sub h2.int_H h2.int_L]
  rw [a1] at h3 h5; rw [b1] at h3; rw [b2] at h6
  rw [randomPayoff, a3, b3, c1, c2]
  have := mul_le_mul_of_nonneg_left h3 h0.le
  linarith

/-- The mean of a function of the output under a lottery is at most its maximum over `q ≥ 0`, with
equality iff the output is a maximiser almost surely. -/
theorem lottery_mean_le {μ : Measure (ℝ × ℝ)} (h : IsLottery S CL CH μ) {W : ℝ → ℝ} {a : ℝ}
    (hW : Integrable (fun x : ℝ × ℝ => W x.1) μ) (ha : OutputMax W a) :
    ∫ x, W x.1 ∂μ ≤ W a ∧ (∫ x, W x.1 ∂μ = W a → ∀ᵐ x ∂μ, OutputMax W x.1) := by
  have := h.prob
  have hle : ∀ᵐ x ∂μ, W x.1 ≤ W a := h.nonneg.mono fun x hx => ha.2 _ hx
  have hi : Integrable (fun x : ℝ × ℝ => W a - W x.1) μ := (integrable_const _).sub hW
  have he : ∫ x, (W a - W x.1) ∂μ = W a - ∫ x, W x.1 ∂μ := by
    rw [integral_sub (integrable_const _) hW]; simp
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ × ℝ => W a - W x.1 := hle.mono fun x hx => sub_nonneg.2 hx
  refine ⟨by have := integral_nonneg_of_ae hnn; linarith, fun heq => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 (by rw [he, heq, sub_self])
  filter_upwards [hz, h.nonneg] with x hx hx0
  exact ⟨hx0, fun y hy => (ha.2 y hy).trans (sub_eq_zero.1 hx).le⟩

/-- **Section 2.14** (Laffont-Martimort, pp. 71-74), corrected. Let `CL ≤ CH` on `q ≥ 0`. If `m` is
an optimal deterministic menu, then no incentive feasible random mechanism gives the principal a
higher payoff. Nothing is assumed on the curvature of `S`, `CL`, `CH` or `Φ`. -/
theorem claim_2_random_le (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q) {m : Menu ℝ}
    (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0))
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)} (hp : RandomFeasible S CL CH p) :
    randomPayoff S ν p ≤ m.payoff S S ν ∧
      (randomPayoff S ν p = m.payoff S S ν →
        (∀ᵐ x ∂p.1, OutputMax (fun q => S q - CL q) x.1) ∧
          ∀ᵐ x ∂p.2, OutputMax (virtOf S CL CH ν) x.1) := by
  have hopt := (Program.optimal_iff (P := Menu.program (Set.Ici 0) S S CL CH ν) (k := 1) (ue := 0)
    (ui := 0) h0 h1 ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
    (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (hC q hq)) (K := m.toRent CL CH)).1
    ((Menu.isOptimal_iff _ S S CL CH ν _ m).1 hm)
  obtain ⟨e1, e2, e3, e4⟩ := hopt
  have hqe : OutputMax (fun q => S q - CL q) m.qe := e1
  have hqi : OutputMax (virtOf S CL CH ν) m.qi := e2
  have hval : m.payoff S S ν = ν * (S m.qe - CL m.qe) + virtOf S CL CH ν m.qi := by
    simp only [Menu.toRent, Menu.program] at e3 e4
    unfold Menu.payoff virtOf
    linear_combination -ν * e3 - (1 - ν) * e4
  have hub := random_payoff_le h0 hp
  obtain ⟨a1, a2⟩ := lottery_mean_le (W := fun q => S q - CL q) hp.1.1
    (hp.1.1.int_S.sub hp.1.1.int_L) hqe
  obtain ⟨b1, b2⟩ := lottery_mean_le (W := virtOf S CL CH ν) hp.1.2
    (((hp.1.2.int_S.sub hp.1.2.int_H).const_mul _).sub
      ((hp.1.2.int_H.sub hp.1.2.int_L).const_mul _)) hqi
  have a3 := mul_le_mul_of_nonneg_left a1 h0.le
  refine ⟨by rw [hval]; linarith, fun heq => ⟨a2 ?_, b2 ?_⟩⟩
  · refine le_antisymm a1 (le_of_mul_le_mul_left ?_ h0)
    linarith
  · linarith

/-- **Section 2.14** (Laffont-Martimort), corrected: an optimal deterministic menu is optimal among
all random mechanisms. -/
theorem claim_2_random_optimal (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q)
    {m : Menu ℝ} (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0)) :
    IsBest (RandomFeasible S CL CH) (randomPayoff S ν) m.toRandom :=
  ⟨(m.toRandom_spec (ν := ν)).1.2 hm.1, fun _ hp => by
    rw [(m.toRandom_spec (CL := CL) (CH := CH)).2]; exact (claim_2_random_le h0 h1 hC hm hp).1⟩

/-- **p. 72** (Laffont-Martimort): "the optimal mechanism cannot be stochastic". If (2.80) and
`S - CL` have unique maximisers, in particular if `S` is strictly concave and `Φ` convex, then the
outputs of an optimal random mechanism are deterministic. -/
theorem claim_2_random_support (h0 : 0 < ν) (h1 : ν < 1) (hC : ∀ q, 0 ≤ q → CL q ≤ CH q)
    {m : Menu ℝ} (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0))
    (hu1 : ∀ x y, OutputMax (fun q => S q - CL q) x → OutputMax (fun q => S q - CL q) y → x = y)
    (hu2 : ∀ x y, OutputMax (virtOf S CL CH ν) x → OutputMax (virtOf S CL CH ν) y → x = y)
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : IsBest (RandomFeasible S CL CH) (randomPayoff S ν) p) :
    ∃ qe qi, (∀ᵐ x ∂p.1, x.1 = qe) ∧ ∀ᵐ x ∂p.2, x.1 = qi := by
  have hopt := claim_2_random_optimal h0 h1 hC hm
  have heq : randomPayoff S ν p = m.payoff S S ν := by
    rw [← m.toRandom_spec (S := S) (CL := CL) (CH := CH) (ν := ν) |>.2]
    exact le_antisymm (hopt.2 _ hp.1) (hp.2 _ hopt.1)
  obtain ⟨a, b⟩ := (claim_2_random_le h0 h1 hC hm hp.1).2 heq
  have := hp.1.1.1.prob
  have := hp.1.1.2.prob
  obtain ⟨x, hx⟩ := a.exists
  obtain ⟨y, hy⟩ := b.exists
  exact ⟨x.1, y.1, a.mono fun z hz => hu1 _ _ hz hx, b.mono fun z hz => hu2 _ _ hz hy⟩

/-- **p. 72** (Laffont-Martimort), for the cost model of Section 2.11 with `Φ` convex: an optimal
random mechanism has deterministic outputs. -/
theorem claim_2_convexRent_deterministic {M : CostModel} (hc : M.ConvexRent) {m : Menu ℝ}
    (hm : M.Optimal m) {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)}
    (hp : IsBest (RandomFeasible M.S (fun q => M.C q M.θL) (fun q => M.C q M.θH))
      (randomPayoff M.S M.ν) p) :
    ∃ qe qi, (∀ᵐ x ∂p.1, x.1 = qe) ∧ ∀ᵐ x ∂p.2, x.1 = qi :=
  claim_2_random_support M.ν_pos M.ν_lt M.C_le hm
    (fun _ _ h1 h2 => (M.net M.θL_mem).max_unique h1 h2)
    (fun _ _ h1 h2 => (M.virt_concaveFn hc).max_unique h1 h2) hp

/-- **p. 73** (Laffont-Martimort), ex ante randomisation. A lottery, observed by the agent before he
reports, over incentive feasible menus gives at most the payoff of an optimal menu; the mixture of
two optimal menus gives exactly the same. -/
theorem claim_2_exante_randomization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Menu ℝ}
    (hm : m.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0)) {f : Ω → Menu ℝ}
    (hf : ∀ᵐ ω ∂P, (f ω).Feasible (Set.Ici 0) CL CH (exPost 0 0))
    (hi : Integrable (fun ω => (f ω).payoff S S ν) P) :
    ∫ ω, (f ω).payoff S S ν ∂P ≤ m.payoff S S ν ∧
      ∀ n : Menu ℝ, n.IsOptimal (Set.Ici 0) S S CL CH ν (exPost 0 0) → ∀ a : ℝ,
        a * m.payoff S S ν + (1 - a) * n.payoff S S ν = m.payoff S S ν := by
  constructor
  · have := integral_mono_ae hi (integrable_const (m.payoff S S ν))
      (hf.mono fun ω hω => hm.2 _ hω)
    simpa using this
  · intro n hn a
    rw [le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1)]; ring

/-- **p. 72** (Laffont-Martimort): Jensen's argument. Let `S - CH` and `S - CL` be concave and `Φ`
convex on `q ≥ 0`. Replace an incentive feasible random mechanism by its expected outputs and
expected rents. Then (2.76), (2.78), (2.79) still hold and the principal's payoff does not fall. The
constraint (2.77), which the book neglects, need not be preserved. -/
theorem claim_2_jensen (h0 : 0 < ν) (h1 : ν < 1)
    (hL : ConcaveOn ℝ (Set.Ici 0) fun q => S q - CL q)
    (hH : ConcaveOn ℝ (Set.Ici 0) fun q => S q - CH q)
    (hcL : ContinuousOn (fun q => S q - CL q) (Set.Ici 0))
    (hcH : ContinuousOn (fun q => S q - CH q) (Set.Ici 0))
    (hΦ : ConvexOn ℝ (Set.Ici 0) fun q => CH q - CL q)
    {p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)} (hp : RandomFeasible S CL CH p)
    (hq1 : Integrable (fun x : ℝ × ℝ => x.1) p.1) (hq2 : Integrable (fun x : ℝ × ℝ => x.1) p.2) :
    let Ue := lotteryU CL p.1
    let Ui := lotteryU CH p.2
    let qe := ∫ x, x.1 ∂p.1
    let qi := ∫ x, x.1 ∂p.2
    Ue ≥ Ui + (CH qi - CL qi) ∧ 0 ≤ Ue ∧ 0 ≤ Ui ∧
      randomPayoff S ν p ≤ ν * (S qe - CL qe - Ue) + (1 - ν) * (S qi - CH qi - Ui) := by
  intro Ue Ui qe qi
  obtain ⟨⟨l1, l2⟩, ⟨h3, -⟩, h5, h6⟩ := hp
  have := l1.prob
  have := l2.prob
  have hcΦ : ContinuousOn (fun q => CH q - CL q) (Set.Ici 0) := by
    refine (hcL.sub hcH).congr fun x _ => ?_
    change _ = S x - CL x - (S x - CH x)
    ring
  have j1 := hΦ.map_integral_le hcΦ isClosed_Ici l2.nonneg hq2 (l2.int_H.sub l2.int_L)
  have j2 := hL.le_map_integral hcL isClosed_Ici l1.nonneg hq1 (l1.int_S.sub l1.int_L)
  have j3 := hH.le_map_integral hcH isClosed_Ici l2.nonneg hq2 (l2.int_S.sub l2.int_H)
  obtain ⟨a1, -, a3⟩ := claim_2_random_transfers l1
  obtain ⟨b1, b2, b3⟩ := claim_2_random_transfers l2
  rw [integral_sub l2.int_H l2.int_L] at j1
  rw [integral_sub l1.int_S l1.int_L] at j2
  rw [integral_sub l2.int_S l2.int_H] at j3
  have k1 := mul_le_mul_of_nonneg_left j2 h0.le
  have k2 := mul_le_mul_of_nonneg_left j3 (sub_pos.2 h1).le
  refine ⟨?_, h5, h6, ?_⟩
  · simp only [Ue, Ui, qi]
    rw [b2]; rw [b1] at h3; linarith
  · simp only [Ue, Ui, qe, qi]
    rw [randomPayoff, a3, b3, a1, b2]; linarith

/-- **(2.81)** (Laffont-Martimort, p. 73). The set of pairs `(q, Ue)` with `Ue ≥ Φ(q)`, `q ≥ 0`, is
convex iff `Φ` is convex. -/
theorem equation_2_81 {Φ : ℝ → ℝ} :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ici (0 : ℝ) ∧ Φ p.1 ≤ p.2} ↔ ConvexOn ℝ (Set.Ici 0) Φ :=
  convexOn_iff_convex_epigraph.symm

/-- **p. 72** (Laffont-Martimort): `C_qqθ ≥ 0`, in the form `ConvexRent`, makes `Φ` convex. -/
theorem claim_2_convexRent {M : CostModel} (hc : M.ConvexRent) :
    ConvexOn ℝ (Set.Ici 0) M.Φ := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) M.Φ_cont ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (M.Φ_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(M.Φ_deriv hx).deriv, (M.Φ_deriv hy).deriv]
    exact hc hx hy hxy

/-- The surplus `12 √q` of the example with two maximisers. -/
noncomputable def twoPeakS (q : ℝ) : ℝ := 12 * √q

/-- The inefficient type's cost `7 q - 3 q √q + q²/2` of the example with two maximisers. The
efficient type's cost is `q`. -/
noncomputable def twoPeakCH (q : ℝ) : ℝ := 7 * q - 3 * (q * √q) + q ^ 2 / 2

/-- The example of Figure 2.8: surplus `12 √q`, costs `q` and `7 q - 3 q √q + q²/2`, `ν = 1/2`. Then
`Φ` is nonnegative but not convex, and (2.80) is maximal exactly at `q = 1` and `q = 4`. -/
theorem twoPeak_spec : (∀ q : ℝ, 0 ≤ q → q ≤ twoPeakCH q) ∧
    ¬ ConvexOn ℝ (Set.Ici 0) (fun q => twoPeakCH q - q) ∧
    OutputMax (fun q => twoPeakS q - q) 36 ∧
    ∀ q, OutputMax (virtOf twoPeakS id twoPeakCH (1 / 2)) q ↔ q = 1 ∨ q = 4 := by
  have s4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s94 : √(9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s36 : √(36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv : ∀ q, 0 ≤ q → virtOf twoPeakS id twoPeakCH (1 / 2) q =
      2 - ((√q - 1) * (√q - 2)) ^ 2 / 2 := fun q hq => by
    have := Real.sq_sqrt hq
    simp only [virtOf, twoPeakS, twoPeakCH, id]
    set x := √q
    rw [← this]; ring
  refine ⟨fun q hq => ?_, fun hc => ?_, ⟨by norm_num, fun q hq => ?_⟩, fun q => ?_⟩
  · have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg q
    unfold twoPeakCH
    set x := √q
    rw [← h1]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 3))]
  · have := hc.2 (Set.mem_Ici.2 (zero_le_one (α := ℝ))) (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 4))
      (by norm_num : (0 : ℝ) ≤ 7 / 12) (by norm_num : (0 : ℝ) ≤ 5 / 12) (by norm_num)
    norm_num [twoPeakCH, s4, s94] at this
  · have h1 := Real.sq_sqrt hq
    simp only [twoPeakS]
    rw [s36]
    nlinarith [sq_nonneg (√q - 6)]
  · constructor
    · rintro ⟨h0, hmax⟩
      have h1 := hmax 1 zero_le_one
      rw [hv q h0, hv 1 zero_le_one, Real.sqrt_one] at h1
      have h2 : (√q - 1) * (√q - 2) = 0 := by
        have : ((√q - 1) * (√q - 2)) ^ 2 = 0 :=
          le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have h3 := Real.sq_sqrt h0
      rcases mul_eq_zero.1 h2 with h | h
      · left; rw [← h3, sub_eq_zero.1 h]; norm_num
      · right; rw [← h3, sub_eq_zero.1 h]; norm_num
    · have hz : ∀ q, 0 ≤ q → (√q - 1) * (√q - 2) = 0 →
          OutputMax (virtOf twoPeakS id twoPeakCH (1 / 2)) q := fun q h0 h => by
        refine ⟨h0, fun x hx => ?_⟩
        rw [hv q h0, hv x hx, h]
        linarith [sq_nonneg ((√x - 1) * (√x - 2))]
      rintro (rfl | rfl)
      · exact hz 1 zero_le_one (by simp)
      · exact hz 4 (by norm_num) (by rw [s4]; norm_num)

/-- **pp. 73-74, Figures 2.8 and 2.9** (Laffont-Martimort), as printed, are false: "the principal
can achieve a payoff which is strictly greater than what he obtains with deterministic mechanisms".
In the example `twoPeak_spec`, with `Φ` not convex and two distinct optimal deterministic menus `A`
and `B` (outputs 1 and 4), the principal's payoff from every random mechanism is at most that of
`A`, which equals that of `B`. The point
`D` of Figure 2.9 evaluates (2.82) at the mean output of the lottery, but the principal receives
the mean of (2.82), which is smaller because `S - CH` is concave. -/
theorem claim_2_expost_randomization_printed_false :
    ∃ A B : Menu ℝ, A.qi ≠ B.qi ∧
      A.IsOptimal (Set.Ici 0) twoPeakS twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) ∧
      B.IsOptimal (Set.Ici 0) twoPeakS twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) ∧
      ¬ ∃ p, RandomFeasible twoPeakS id twoPeakCH p ∧
        A.payoff twoPeakS twoPeakS (1 / 2) < randomPayoff twoPeakS (1 / 2) p := by
  obtain ⟨h1, -, h3, h4⟩ := twoPeak_spec
  have hopt : ∀ q, (q = 1 ∨ q = 4) →
      (⟨36 + (twoPeakCH q - q), 36, twoPeakCH q, q⟩ : Menu ℝ).IsOptimal (Set.Ici 0) twoPeakS
        twoPeakS id twoPeakCH (1 / 2) (exPost 0 0) := fun q hq => by
    rw [Menu.isOptimal_iff, Program.optimal_iff (k := 1) (by norm_num [Menu.program])
      (by norm_num [Menu.program]) ⟨zero_le_one, fun q _ => by simp only [Menu.program]; ring⟩
      (fun q hq => by rw [zero_add]; exact sub_nonneg.2 (h1 q hq))]
    refine ⟨h3, (h4 q).2 hq, ?_, ?_⟩
    · simp only [Menu.toRent, Menu.program, id]; ring
    · simp only [Menu.toRent]; ring
  refine ⟨_, _, ?_, hopt 1 (Or.inl rfl), hopt 4 (Or.inr rfl), ?_⟩
  · norm_num
  · rintro ⟨p, hp, hlt⟩
    exact absurd (claim_2_random_le (by norm_num) (by norm_num) h1 (hopt 1 (Or.inl rfl)) hp).1
      (not_le.2 hlt)

/-- **Random mechanisms can help under common values**, where the constraint (2.77) binds. Let
`ν = 1/2`, costs `q + q²` and `q + q² + q³` (so that `Φ(q) = q³` is even convex), and surpluses `q`
with the efficient and `9 q` with the inefficient type. Let the efficient type produce `2` with
probability `1/8` and `0` otherwise, for the transfer `7/4`, and the inefficient type produce `1`
for the transfer `3`. All incentive and participation constraints hold in expectation, and the
principal gets `9/4`, strictly more than from any incentive feasible deterministic menu. -/
theorem claim_2_random_commonValues :
    let CL : ℝ → ℝ := fun q => q + q ^ 2
    let CH : ℝ → ℝ := fun q => q + q ^ 2 + q ^ 3
    ((7 / 4 - (1 / 8 * CL 2 + 7 / 8 * CL 0) ≥ 3 - CL 1 ∧
        3 - CH 1 ≥ 7 / 4 - (1 / 8 * CH 2 + 7 / 8 * CH 0)) ∧
      0 ≤ 7 / 4 - (1 / 8 * CL 2 + 7 / 8 * CL 0) ∧ 0 ≤ 3 - CH 1) ∧
    (1 / 2 * ((1 / 8 * 2 + 7 / 8 * 0) - 7 / 4) + 1 / 2 * (9 * 1 - 3) = (9 / 4 : ℝ)) ∧
    ∀ m : Menu ℝ, m.Feasible (Set.Ici 0) CL CH (exPost 0 0) →
      m.payoff (fun q => q) (fun q => 9 * q) (1 / 2) < 9 / 4 := by
  intro CL CH
  refine ⟨by simp only [CL, CH]; norm_num, by norm_num, ?_⟩
  rintro ⟨te, x, ti, y⟩ ⟨⟨hx, hy⟩, ⟨h1, h2⟩, h3, h4⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  simp only [CL, CH] at h1 h2 h3 h4
  have h5 : y ^ 3 ≤ x ^ 3 := by linarith
  have h6 : y ≤ x := le_of_pow_le_pow_left₀ three_ne_zero hx' h5
  have h7 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy' h6 2
  simp only [Menu.payoff]
  nlinarith [mul_nonneg hy' (sq_nonneg (y - 7 / 8)), sq_nonneg (y - 7 / 8)]

end Incentives.RentExtraction
