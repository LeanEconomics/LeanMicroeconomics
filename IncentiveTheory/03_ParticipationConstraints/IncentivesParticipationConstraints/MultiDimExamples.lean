/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.ThreeTypes
import IncentivesParticipationConstraints.TwoDimensional

/-!
# Two-dimensional private information: the two examples

Laffont and Martimort, p. 106.

* Example 1 (unknown fixed cost): the marginal cost is common knowledge, the fixed cost is `F₁` with
  probability `ν` and `F₂ > F₁` otherwise, and the contract says whether production takes place.
  `claim_3_fixed_cost`: outputs of all active types are efficient, and the only screening device is
  the shut-down of the type with the high fixed cost, which is used iff the surplus of production is
  below `F₂ + ν/(1 - ν) (F₂ - F₁)`.
* Example 2 (unknown cost and demand): a retailer with inverse demand `a - θ₁ - q` and marginal cost
  `θ₂`. `RetailMenu.net_utility`: the change of variables of the book. Because the same quantity is
  sold and produced, only `θ₁ + θ₂` matters: `claim_3_retail_optimal_iff` shows that the optimum
  among all four-type mechanisms is the optimum of the three-type model of Section 3.2, not that of
  Section 3.3. `claim_3_retail_inflexible`: strong correlation gives one quantity for all types but
  one. -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Example 1: unknown fixed cost** (Laffont-Martimort, p. 106), with a known marginal cost `c`.
An allocation is a pair `(x, q)`: `x` says whether production takes place. The fixed cost is `F₁`
with probability `ν` and `F₂` otherwise; `Φ` is the difference in costs. -/
def fixedCostProgram (S : ℝ → ℝ) (c F₁ F₂ ν : ℝ) : Program (Bool × ℝ) where
  X := {a | 0 ≤ a.2}
  We a := cond a.1 (S a.2 - c * a.2 - F₁) 0
  Wi a := cond a.1 (S a.2 - c * a.2 - F₂) 0
  Φ a := cond a.1 (F₂ - F₁) 0
  ν := ν

/-- **Example 1** (Laffont-Martimort, p. 106). Let `qs` be the efficient output and suppose that
producing it is worthwhile with the low fixed cost. A menu is optimal among all incentive-feasible
menus iff: the low-fixed-cost type produces `qs`; the other type is shut down or produces `qs`,
according to whether the surplus is below or above `F₂ + ν/(1 - ν) (F₂ - F₁)`; the rents are `F₂ -
F₁` or `0` for the first type and `0` for the second. -/
theorem claim_3_fixed_cost {S : ℝ → ℝ} {c F₁ F₂ ν qs : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hF : F₁ < F₂)
    (hq : StrictMax (fun q => S q - c * q) qs) (hs : F₁ < S qs - c * qs)
    {K : RentContract (Bool × ℝ)} :
    (fixedCostProgram S c F₁ F₂ ν).IsOptimal (exPost 0 0) K ↔ K.qe = (true, qs) ∧
      ((K.qi = (true, qs) ∧ F₂ + ν / (1 - ν) * (F₂ - F₁) ≤ S qs - c * qs ∧ K.Ue = F₂ - F₁) ∨
        (K.qi.1 = false ∧ 0 ≤ K.qi.2 ∧ S qs - c * qs ≤ F₂ + ν / (1 - ν) * (F₂ - F₁) ∧ K.Ue = 0)) ∧
      K.Ui = 0 := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  set P := fixedCostProgram S c F₁ F₂ ν with hP
  have hpv : P.PrivateValues 1 := by
    refine ⟨zero_le_one, ?_⟩
    rintro ⟨x, q⟩ -
    cases x
    · change (0 : ℝ) = 0 + 1 * 0; ring
    · change S q - c * q - F₁ = S q - c * q - F₂ + 1 * (F₂ - F₁); ring
  have hdom : ∀ a ∈ P.X, (0 : ℝ) ≤ 0 + P.Φ a := by
    rintro ⟨x, q⟩ -
    cases x
    · exact (add_zero (0 : ℝ)).ge
    · change (0 : ℝ) ≤ 0 + (F₂ - F₁); linarith
  set v := S qs - c * qs with hv
  have hvirt : ∀ x q, P.virtual (x, q) =
      cond x ((1 - ν) * (S q - c * q - (F₂ + ν / (1 - ν) * (F₂ - F₁)))) 0 := by
    intro x q
    cases x
    · change (1 - ν) * 0 - ν * 0 = (0 : ℝ); ring
    · change (1 - ν) * (S q - c * q - F₂) - ν * (F₂ - F₁) = (1 - ν) * _
      field_simp; ring
  have hle : ∀ q, 0 ≤ q → S q - c * q ≤ v := fun q h => hq.le h
  rw [Program.optimal_iff (P := P) h0 h1 hpv hdom]
  have A1 : P.ArgMax P.We K.qe ↔ K.qe = (true, qs) := by
    obtain ⟨x, q⟩ := K.qe
    constructor
    · rintro ⟨hx, hm⟩
      have := hm (true, qs) hq.1
      cases x
      · change v - F₁ ≤ 0 at this; linarith
      · change v - F₁ ≤ S q - c * q - F₁ at this
        rw [hq.eq (x := q) hx (by linarith)]
    · intro h
      rw [h]
      refine ⟨hq.1, ?_⟩
      rintro ⟨x, q⟩ hx
      cases x
      · change 0 ≤ v - F₁; linarith
      · change S q - c * q - F₁ ≤ v - F₁; linarith [hle q hx]
  rw [A1]
  obtain ⟨Ue, qe, Ui, x, q⟩ := K
  simp only
  constructor
  · rintro ⟨h2, ⟨hx, hm⟩, h4, h5⟩
    refine ⟨h2, ?_, h5⟩
    subst h5
    cases x
    · right
      refine ⟨rfl, hx, ?_, ?_⟩
      · have := hm (true, qs) hq.1
        rw [hvirt, hvirt] at this
        simp only [Bool.cond_true, Bool.cond_false] at this
        by_contra hc
        exact absurd this (not_le.2 (mul_pos hn (sub_pos.2 (not_le.1 hc))))
      · rw [h4]; exact add_zero 0
    · left
      have a1 := hm (true, qs) hq.1
      have a2 := hm (false, 0) (le_refl (0 : ℝ))
      rw [hvirt, hvirt] at a1 a2
      simp only [Bool.cond_true, Bool.cond_false] at a1 a2
      have a3 := le_of_mul_le_mul_left a1 hn
      have a4 := (mul_nonneg_iff_of_pos_left hn).1 a2
      have e := hq.eq (x := q) hx (by linarith)
      subst e
      refine ⟨rfl, by linarith, ?_⟩
      rw [h4]; exact zero_add _
  · rintro ⟨h2, h3 | h3, rfl⟩
    · obtain ⟨h4, h5, h6⟩ := h3
      rw [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨h2, ⟨hq.1, ?_⟩, ?_, rfl⟩
      · rintro ⟨x, y⟩ hy
        rw [hvirt, hvirt]
        cases x <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact mul_nonneg hn.le (by linarith)
        · exact mul_le_mul_of_nonneg_left (by linarith [hle y hy]) hn.le
      · rw [h6]; exact (zero_add _).symm
    · obtain ⟨rfl, h4, h5, h6⟩ := h3
      refine ⟨h2, ⟨h4, ?_⟩, ?_, rfl⟩
      · rintro ⟨x, y⟩ hy
        rw [hvirt, hvirt]
        cases x <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact le_rfl
        · exact mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith [hle y hy])
      · rw [h6]; exact (zero_add _).symm

/-- **Shut-down as a screening device** (p. 106): with `S(q) = 2√q`, marginal cost 1, fixed costs
`1/4` and `3/4` with equal probabilities, production is efficient for both types, but the type with
the high fixed cost is shut down at every optimal menu. -/
theorem claim_3_fixed_cost_shutdown : ∃ qs : ℝ, StrictMax (fun q => 2 * √q - 1 * q) qs ∧
    3 / 4 < 2 * √qs - 1 * qs ∧ ∀ K : RentContract (Bool × ℝ),
      (fixedCostProgram (fun q => 2 * √q) 1 (1 / 4) (3 / 4) (1 / 2)).IsOptimal (exPost 0 0) K →
        K.qe = (true, qs) ∧ K.qi.1 = false := by
  have hs : StrictMax (fun q => 2 * √q - 1 * q) 1 := by
    have h := conc_strictMax sqrtSurplus.1.concaveFn (sqrtSurplus.2.2.exists_lt one_pos)
    have e : output (fun q => 2 * √q) 1 = 1 := by
      refine conc_eq_of_foc sqrtSurplus.1.concaveFn one_pos ?_
      norm_num
    rwa [e] at h
  refine ⟨1, hs, by norm_num, fun K hK => ?_⟩
  obtain ⟨h1, h2, -⟩ := (claim_3_fixed_cost (S := fun q => 2 * √q) (by norm_num) (by norm_num)
    (by norm_num) hs (by norm_num)).1 hK
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · have := h2.2.1
    norm_num at this
  · exact h2.1

/-- **Example 2: unknown cost and demand** (Laffont-Martimort, p. 106). A mechanism for the
retailer: payments `s` from the manufacturer to the retailer (the book's `t` with a tilde) and
quantities, for each pair of a demand parameter `θ₁` and a cost parameter `θ₂`, high if `true`. -/
structure RetailMenu where
  s : Bool → Bool → ℝ
  q : Bool → Bool → ℝ

/-- The retailer's profit `s + (a - θ₁ - q) q - θ₂ q`. -/
def retailProfit (a s q x y : ℝ) : ℝ := s + (a - x - q) * q - y * q

/-- **The change of variables of Example 2** (Laffont-Martimort, p. 106). With `t = s + a q - q²`
the retailer's profit is `t - (θ₁ + θ₂) q` and the manufacturer's payoff `-s` is `a q - q² - t`. -/
theorem claim_3_retail_change (a s q x y : ℝ) :
    retailProfit a s q x y = (s + a * q - q ^ 2) - (x + y) * q ∧
      -s = (a * q - q ^ 2) - (s + a * q - q ^ 2) := by
  unfold retailProfit; constructor <;> ring

namespace RetailMenu

/-- The parameter value: low `x` or high `x + d`. -/
def par (x d : ℝ) (i : Bool) : ℝ := cond i (x + d) x

/-- Incentive feasible menus for the four types: nonnegative quantities, all incentive constraints,
nonnegative profits. -/
def Feasible (a x d : ℝ) (m : RetailMenu) : Prop :=
  (∀ i j, 0 ≤ m.q i j) ∧
  (∀ i j i' j', retailProfit a (m.s i' j') (m.q i' j') (par x d i) (par x d j) ≤
    retailProfit a (m.s i j) (m.q i j) (par x d i) (par x d j)) ∧
  ∀ i j, 0 ≤ retailProfit a (m.s i j) (m.q i j) (par x d i) (par x d j)

/-- The manufacturer's expected payoff. -/
noncomputable def payoff (νL νM νH : ℝ) (m : RetailMenu) : ℝ :=
  -(νL * m.s false false + νM / 2 * m.s false true + νM / 2 * m.s true false + νH * m.s true true)

end RetailMenu

/-- `S(q) = a q - q²` has a strictly decreasing derivative. It is not increasing on `[0, ∞)`, so it
is not a surplus function in the sense of Chapter 2. -/
theorem retail_concave (a : ℝ) : ConcaveFn (fun q => a * q - q ^ 2) (fun q => a - 2 * q) where
  cont := by fun_prop
  deriv q _ := by
    have h1 := (hasDerivAt_id' q).const_mul a
    have h2 := hasDerivAt_pow 2 q
    exact (h1.sub h2).congr_deriv (by norm_num)
  anti := fun x _ y _ hxy => by simp only; linarith

/-- The three-type model in the sum `θ₁ + θ₂` to which Example 2 reduces. -/
def retailModel (a x d νL νM νH : ℝ) (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM) (h3 : 0 < νH)
    (hs : νL + νM + νH = 1) : ThreeTypeModel :=
  ⟨fun q => a * q - q ^ 2, fun q => a - 2 * q, 2 * x, d, νL, νM, νH, retail_concave a, hd, h1, h2,
    h3,
    hs, ⟨max 1 (a - 2 * x), lt_of_lt_of_le one_pos (le_max_left _ _), by
      have h4 := le_max_left (1 : ℝ) (a - 2 * x)
      have h5 := le_max_right (1 : ℝ) (a - 2 * x)
      linarith⟩⟩

/-- **Example 2 solved** (Laffont-Martimort, p. 106). A menu for the four types is optimal among all
incentive-feasible ones iff types with the same sum `θ₁ + θ₂` get the same contract, and quantities
and transfers `s + a q - q²` are those of the optimal menu of the three-type model of Proposition
3.1 with costs `2x`, `2x + d`, `2x + 2d`. (The book refers to the solution of Section 3.3.2, in
which the two quantities can differ.) -/
theorem claim_3_retail_optimal_iff {a x d νL νM νH : ℝ} (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM)
    (h3 : 0 < νH) (hs : νL + νM + νH = 1) {m : RetailMenu} :
    let T := (retailModel a x d νL νM νH hd h1 h2 h3 hs).sbMenu
    IsBest (RetailMenu.Feasible a x d) (RetailMenu.payoff νL νM νH) m ↔
      (m.q false false = T.qL ∧ m.s false false + a * m.q false false - m.q false false ^ 2 =
        T.tL) ∧
      (m.q false true = T.qM ∧ m.s false true + a * m.q false true - m.q false true ^ 2 = T.tM) ∧
      (m.q true false = T.qM ∧ m.s true false + a * m.q true false - m.q true false ^ 2 = T.tM) ∧
      (m.q true true = T.qH ∧ m.s true true + a * m.q true true - m.q true true ^ 2 = T.tH) := by
  intro T
  set M := retailModel a x d νL νM νH hd h1 h2 h3 hs with hM
  let tr : RetailMenu → Bool → Bool → ℝ := fun m i j => m.s i j + a * m.q i j - m.q i j ^ 2
  let tri : RetailMenu → Bool → TriMenu := fun m i =>
    ⟨tr m false false, m.q false false, tr m i (!i), m.q i (!i), tr m true true, m.q true true⟩
  have hpay : ∀ m, RetailMenu.payoff νL νM νH m =
      1 / 2 * (M.payoff (tri m false) + M.payoff (tri m true)) := by
    intro m
    simp only [RetailMenu.payoff, ThreeTypeModel.payoff, tri, tr, hM, retailModel, Bool.not_true,
      Bool.not_false]
    ring
  have hfea : ∀ m, RetailMenu.Feasible a x d m → ∀ i, M.Feasible (tri m i) := by
    rintro m ⟨f1, f2, f3⟩ i
    simp only [(claim_3_retail_change a _ _ _ _).1] at f2 f3
    have g1 := f2 false false i (!i)
    have g2 := f2 false false true true
    have g3 := f2 i (!i) true true
    have g4 := f2 i (!i) false false
    have g5 := f2 true true i (!i)
    have g6 := f2 true true false false
    have k1 := f3 false false
    have k2 := f3 i (!i)
    have k3 := f3 true true
    refine ⟨⟨f1 _ _, f1 _ _, f1 _ _⟩, ?_, ?_, ?_, ?_⟩ <;>
      cases i <;> simp only [RetailMenu.par, Bool.cond_true, Bool.cond_false, Bool.not_true,
        Bool.not_false] at * <;>
      simp only [ThreeTypeModel.IC, ThreeTypeModel.UL, ThreeTypeModel.UM, ThreeTypeModel.UH,
        ThreeTypeModel.θM, ThreeTypeModel.θH, tri, tr, hM, retailModel, Bool.not_true,
        Bool.not_false]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    all_goals linarith
  have hopt := ThreeTypeModel.proposition_3_1_optimal_iff (M := M) (m := M.sbMenu)|>.2 rfl
  have hchar : (tri m false = T ∧ tri m true = T) ↔
      (m.q false false = T.qL ∧ m.s false false + a * m.q false false - m.q false false ^ 2 =
        T.tL) ∧
      (m.q false true = T.qM ∧ m.s false true + a * m.q false true - m.q false true ^ 2 = T.tM) ∧
      (m.q true false = T.qM ∧ m.s true false + a * m.q true false - m.q true false ^ 2 = T.tM) ∧
      (m.q true true = T.qH ∧ m.s true true + a * m.q true true - m.q true true ^ 2 = T.tH) := by
    generalize T = T'
    obtain ⟨tL, qL, tM, qM, tH, qH⟩ := T'
    simp only [tri, tr, TriMenu.mk.injEq, Bool.not_true, Bool.not_false]
    tauto
  rw [← hchar]
  have hT : ∃ m₀, RetailMenu.Feasible a x d m₀ ∧ tri m₀ false = T ∧ tri m₀ true = T := by
    let g : Bool → Bool → ℝ := fun i j => cond i (cond j T.qH T.qM) (cond j T.qM T.qL)
    let k : Bool → Bool → ℝ := fun i j => cond i (cond j T.tH T.tM) (cond j T.tM T.tL)
    refine ⟨⟨fun i j => k i j - a * g i j + g i j ^ 2, g⟩, ?_, ?_, ?_⟩
    · obtain ⟨⟨f1, f2, f3⟩, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩, p1, p2, p3⟩ := hopt.1
      change 0 ≤ T.qL at f1
      change 0 ≤ T.qM at f2
      change 0 ≤ T.qH at f3
      change T.tL - 2 * x * T.qL ≥ T.tM - 2 * x * T.qM at c1
      change T.tL - 2 * x * T.qL ≥ T.tH - 2 * x * T.qH at c2
      change T.tM - (2 * x + d) * T.qM ≥ T.tH - (2 * x + d) * T.qH at c3
      change T.tM - (2 * x + d) * T.qM ≥ T.tL - (2 * x + d) * T.qL at c4
      change T.tH - (2 * x + 2 * d) * T.qH ≥ T.tM - (2 * x + 2 * d) * T.qM at c5
      change T.tH - (2 * x + 2 * d) * T.qH ≥ T.tL - (2 * x + 2 * d) * T.qL at c6
      change 0 ≤ T.tL - 2 * x * T.qL at p1
      change 0 ≤ T.tM - (2 * x + d) * T.qM at p2
      change 0 ≤ T.tH - (2 * x + 2 * d) * T.qH at p3
      refine ⟨fun i j => ?_, fun i j i' j' => ?_, fun i j => ?_⟩
      · cases i <;> cases j <;> assumption
      · cases i <;> cases j <;> cases i' <;> cases j' <;>
          simp only [retailProfit, RetailMenu.par, g, k, Bool.cond_true, Bool.cond_false] <;>
          linarith
      · cases i <;> cases j <;>
          simp only [retailProfit, RetailMenu.par, g, k, Bool.cond_true, Bool.cond_false] <;>
          linarith
    · change _ = (⟨T.tL, T.qL, T.tM, T.qM, T.tH, T.qH⟩ : TriMenu)
      simp only [tri, tr, g, k, TriMenu.mk.injEq, Bool.not_false, Bool.cond_true, Bool.cond_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
    · change _ = (⟨T.tL, T.qL, T.tM, T.qM, T.tH, T.qH⟩ : TriMenu)
      simp only [tri, tr, g, k, TriMenu.mk.injEq, Bool.not_true, Bool.cond_true, Bool.cond_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  obtain ⟨m₀, hf0, e1, e2⟩ := hT
  have hv : RetailMenu.payoff νL νM νH m₀ = M.payoff T := by rw [hpay, e1, e2]; ring
  constructor
  · intro h
    have k1 := hopt.2 _ (hfea m h.1 false)
    have k2 := hopt.2 _ (hfea m h.1 true)
    have k3 := h.2 m₀ hf0
    rw [hv, hpay m] at k3
    change _ ≤ M.payoff T at k1 k2
    have u : ∀ i, M.payoff T ≤ M.payoff (tri m i) → tri m i = T := fun i hi =>
      ThreeTypeModel.proposition_3_1_optimal_iff.1
        ⟨hfea m h.1 i, fun m' hm' => (hopt.2 m' hm').trans hi⟩
    exact ⟨u false (by linarith), u true (by linarith)⟩
  · rintro ⟨i1, i2⟩
    have em : m = m₀ := by
      have j1 := hchar.1 ⟨i1, i2⟩
      have a1 : tri m false = tri m₀ false := i1.trans e1.symm
      have a2 : tri m true = tri m₀ true := i2.trans e2.symm
      simp only [tri, tr, TriMenu.mk.injEq, Bool.not_true, Bool.not_false] at a1 a2
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a1
      obtain ⟨-, -, b7, b8, -, -⟩ := a2
      obtain ⟨s, q⟩ := m
      obtain ⟨s', q'⟩ := m₀
      simp only at b1 b2 b3 b4 b5 b6 b7 b8
      have fq : q = q' := by
        funext i j; cases i <;> cases j <;> assumption
      subst fq
      have fs : s = s' := by
        funext i j; cases i <;> cases j <;> linarith
      rw [fs]
    rw [em]
    refine ⟨hf0, fun m' hm' => ?_⟩
    have k1 := hopt.2 _ (hfea m' hm' false)
    have k2 := hopt.2 _ (hfea m' hm' true)
    change _ ≤ M.payoff T at k1 k2
    rw [hv, hpay m']; linarith

/-- **"A relatively inflexible contract"** (Laffont-Martimort, p. 106). If mixed parameter pairs are
unlikely, `νM < νH νL` (which implies `ρ > 0`), the optimal menu of Example 2 has a single quantity
and a single payment for all types except the one with two low parameters. -/
theorem claim_3_retail_inflexible {a x d νL νM νH : ℝ} (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM)
    (h3 : 0 < νH) (hs : νL + νM + νH = 1) (hν : νM < νH * νL) {m : RetailMenu}
    (hm : IsBest (RetailMenu.Feasible a x d) (RetailMenu.payoff νL νM νH) m) :
    0 < νL * νH - νM ^ 2 / 4 ∧
      (m.q false true = m.q true true ∧ m.q true false = m.q true true) ∧
      m.s false true = m.s true true ∧ m.s true false = m.s true true := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := (claim_3_retail_optimal_iff hd h1 h2 h3 hs).1 hm
  obtain ⟨e1, -, e2, -⟩ := ThreeTypeModel.proposition_3_1_bunching
    (M := retailModel a x d νL νM νH hd h1 h2 h3 hs) hν
    (ThreeTypeModel.proposition_3_1_optimal_iff.2 rfl)
  rw [e1, ← d1] at b1 c1
  rw [e2, ← d2] at b2 c2
  rw [b1] at b2
  rw [c1] at c2
  refine ⟨?_, ⟨b1, c1⟩, by linarith, by linarith⟩
  have : νM < 1 := by linarith
  nlinarith

end Incentives.ParticipationConstraints
