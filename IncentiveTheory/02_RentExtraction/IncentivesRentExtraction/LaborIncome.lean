/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Labour contracts with income effects

Laffont and Martimort, second part of Section 2.16.5 (pp. 82-84), (2.113)-(2.122).

The union has the utility `v(t) - ψ(l)`, the firm the profit `θ f(l) - t`, and the contract is
signed ex ante. A contract is a `RentContract`: the firm's profits `Ue`, `Ui` and employment
`qe`, `qi` in the good state `θH` and the bad state `θL`.

* `claim_2_labor_firstBest`, `claim_2_labor_firstBest_exists`: the first best, (2.113)-(2.116);
  `claim_2_labor_firstBest_not_IC`: it violates (2.118) and satisfies (2.117).
* `claim_2_labor_secondBest`, `claim_2_labor_secondBest_exists`: the optimum among all contracts
  satisfying (2.117)-(2.119): both (2.118) and (2.119) bind, and (2.120), (2.121) hold;
  `claim_2_labor_order` proves `lSB < l̄SB`, which the book leaves as a condition.
* `equation_2_122`: the virtual shock exceeds `θH`; employment is above the level that is efficient
  at the workers' actual income.
* `claim_2_overemployment_printed_false`: employment in the good state need not exceed its
  first-best level.
-/

namespace Incentives.RentExtraction

/-- The labour contract model: production `f`, disutility of labour `ψ`, utility of income `v`.
`attain` bounds the relevant employment levels. -/
structure LaborModel where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  ψ : ℝ → ℝ
  ψ' : ℝ → ℝ
  v : ℝ → ℝ
  v' : ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  prod : SurplusFn f f'
  ψ_cont : ContinuousOn ψ (Set.Ici 0)
  ψ_deriv : ∀ l, 0 < l → HasDerivAt ψ (ψ' l) l
  ψ_pos : ∀ l, 0 < l → 0 < ψ' l
  ψ_mono : StrictMonoOn ψ' (Set.Ioi 0)
  util : UtilityFn v v'
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ θH * v' 0 * f' b < ψ' b

/-- A continuous function on the quadrant which does not increase beyond `b` in either argument has
a maximiser. -/
theorem quadrant_max {G : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (h1 : ∀ x y, b < x → 0 ≤ y → G x y ≤ G b y) (h2 : ∀ x y, 0 ≤ x → b < y → G x y ≤ G x b) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ ∀ x' y', 0 ≤ x' → 0 ≤ y' → G x' y' ≤ G x y := by
  obtain ⟨p, hp, hmax⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := b))).exists_isMaxOn ⟨(0, 0), ⟨le_rfl, hb.le⟩, le_rfl, hb.le⟩
    (hG.mono (Set.prod_mono (fun _ h => h.1) (fun _ h => h.1)))
  have hbox : ∀ x y, 0 ≤ x → x ≤ b → 0 ≤ y → y ≤ b → G x y ≤ G p.1 p.2 :=
    fun x y a1 a2 a3 a4 => hmax (a := (x, y)) ⟨⟨a1, a2⟩, a3, a4⟩
  have hy : ∀ x y, 0 ≤ x → x ≤ b → 0 ≤ y → G x y ≤ G p.1 p.2 := fun x y a1 a2 a3 => by
    rcases le_or_gt y b with h | h
    · exact hbox x y a1 a2 a3 h
    · exact (h2 x y a1 h).trans (hbox x b a1 a2 hb.le le_rfl)
  refine ⟨p.1, p.2, hp.1.1, hp.2.1, fun x y a1 a3 => ?_⟩
  rcases le_or_gt x b with h | h
  · exact hy x y a1 h a3
  · exact (h1 x y h a3).trans (hy b y hb.le le_rfl a3)

namespace LaborModel

variable (M : LaborModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- The union's expected utility `E[v(θ f(l) - U) - ψ(l)]`. -/
def payoff (C : RentContract ℝ) : ℝ :=
  M.ν * (M.v (M.θH * M.f C.qe - C.Ue) - M.ψ C.qe) +
    (1 - M.ν) * (M.v (M.θL * M.f C.qi - C.Ui) - M.ψ C.qi)

/-- Nonnegative employment and the firm's ex ante participation constraint (2.119). -/
def Accepted (C : RentContract ℝ) : Prop :=
  (0 ≤ C.qe ∧ 0 ≤ C.qi) ∧ 0 ≤ M.ν * C.Ue + (1 - M.ν) * C.Ui

/-- Incentive feasibility: (2.119) and the firm's incentive constraints (2.117), (2.118). -/
def IncentiveFeasible (C : RentContract ℝ) : Prop :=
  M.Accepted C ∧ C.Ue - C.Ui ≥ M.Δθ * M.f C.qi ∧ C.Ui - C.Ue ≥ -(M.Δθ * M.f C.qe)

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
theorem θH_pos : 0 < M.θH := M.θL_pos.trans M.θ_lt

/-- `-ψ` has a strictly decreasing derivative. -/
theorem neg_ψ : ConcaveFn (fun l => -M.ψ l) (fun l => -M.ψ' l) :=
  ⟨M.ψ_cont.neg, fun q hq => (M.ψ_deriv q hq).neg,
    fun _ hx _ hy hxy => neg_lt_neg (M.ψ_mono hx hy hxy)⟩

theorem f_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : M.f x ≤ M.f y :=
  M.prod.strictMonoOn.monotoneOn hx (hx.trans hxy) hxy

theorem f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.f x := by
  have := M.f_mono le_rfl hx
  rwa [M.prod.zero] at this

/-- One-dimensional slices: `k v(a f(x) + c) + m v(d f(x) + e) - ψ(x)`. -/
theorem slice {k m a c d e : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ConcaveFn (fun x => k * M.v (a * M.f x + c) + m * M.v (d * M.f x + e) - M.ψ x)
      (fun x => k * (M.v' (a * M.f x + c) * (a * M.f' x)) +
        m * (M.v' (d * M.f x + e) * (d * M.f' x)) - M.ψ' x) := by
  have hc : ∀ a c : ℝ, ContinuousOn (fun x => M.v (a * M.f x + c)) (Set.Ici 0) := fun a c =>
    M.util.continuous.comp_continuousOn ((M.prod.cont.const_smul a).add continuousOn_const)
  have hder : ∀ a c x : ℝ, 0 < x →
      HasDerivAt (fun x => M.v (a * M.f x + c)) (M.v' (a * M.f x + c) * (a * M.f' x)) x :=
    fun a c x hx => (M.util.deriv _).comp x (((M.prod.deriv x hx).const_mul a).add_const c)
  have hanti : ∀ a c : ℝ, 0 ≤ a →
      AntitoneOn (fun x => M.v' (a * M.f x + c) * (a * M.f' x)) (Set.Ioi 0) := by
    intro a c ha x hx y hy hxy
    have hx' : 0 < x := hx
    have h1 : M.v' (a * M.f y + c) ≤ M.v' (a * M.f x + c) := M.util.anti.antitone (by
      have := mul_le_mul_of_nonneg_left (M.f_mono hx'.le hxy) ha
      linarith)
    have h2 : a * M.f' y ≤ a * M.f' x :=
      mul_le_mul_of_nonneg_left (M.prod.anti.antitoneOn hx hy hxy) ha
    exact mul_le_mul h1 h2 (mul_nonneg ha (M.prod.pos y hy).le) (M.util.pos _).le
  refine ⟨(((hc a c).const_smul k).add ((hc d e).const_smul m)).sub M.ψ_cont,
    fun x hx => (((hder a c x hx).const_mul k).add ((hder d e x hx).const_mul m)).sub
      (M.ψ_deriv x hx), fun x hx y hy hxy => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hanti a c ha hx hy hxy.le) hk
  have h2 := mul_le_mul_of_nonneg_left (hanti d e hd hx hy hxy.le) hm
  have h3 := M.ψ_mono hx hy hxy
  simp only at h1 h2 ⊢
  linarith

/-- Beyond the bound of `attain`, additional employment does not pay even at the highest marginal
utility of income `v'(0)`. -/
theorem beyond {b : ℝ} (hb0 : 0 < b) (hb : M.θH * M.v' 0 * M.f' b < M.ψ' b) {a x : ℝ}
    (ha : a ≤ M.θH) (hx : b < x) :
    a * M.v' 0 * (M.f x - M.f b) ≤ M.ψ x - M.ψ b := by
  have hv := M.util.pos 0
  have hf := sub_nonneg.2 (M.f_mono hb0.le hx.le)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hv.le) hf
  have h2 := M.prod.concaveFn.le_tangent hb0 (hb0.trans hx).le
  have h3 := M.neg_ψ.le_tangent hb0 (hb0.trans hx).le
  have h4 := mul_le_mul_of_nonneg_left (show M.f x - M.f b ≤ M.f' b * (x - b) by linarith)
    (mul_pos M.θH_pos hv).le
  have h5 := mul_lt_mul_of_pos_right hb (sub_pos.2 hx)
  linarith

/-- `v` rises by at most `v'(0)` per unit of income, at nonnegative incomes. -/
theorem v_incr {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : M.v t - M.v s ≤ M.v' 0 * (t - s) := by
  have h1 := M.util.le_tangent s t
  have h2 := mul_le_mul_of_nonneg_right (M.util.anti.antitone hs) (sub_nonneg.2 hst)
  linarith

variable {M}

/-- **(2.113)-(2.116)** (Laffont-Martimort, p. 83). Let `x`, `y > 0` satisfy the first-order
conditions (2.115), (2.116) with the wage `T = E[θ f(l)]`. Then the contract that pays `T` in both
states is the only optimal contract among all contracts satisfying the participation constraint
(2.119), which binds; and `y < x`. -/
theorem claim_2_labor_firstBest {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.θH * M.f' x * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' y) :
    let T := M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)
    (∀ C, IsBest M.Accepted M.payoff C ↔ C = ⟨M.θH * M.f x - T, x, M.θL * M.f y - T, y⟩) ∧
      M.ν * (M.θH * M.f x - T) + (1 - M.ν) * (M.θL * M.f y - T) = 0 ∧ y < x := by
  intro T
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hT := M.util.pos T
  set S : RentContract ℝ := ⟨M.θH * M.f x - T, x, M.θL * M.f y - T, y⟩ with hS
  have hSA : M.Accepted S := ⟨⟨hx.le, hy.le⟩, by simp only [hS, T]; linarith⟩
  have key : ∀ C, M.Accepted C → M.payoff C ≤ M.payoff S ∧ (M.payoff C = M.payoff S → C = S) := by
    rintro ⟨Ue, a, Ui, b⟩ ⟨⟨ha, hb⟩, hm⟩
    simp only at ha hb hm
    have gH := sub_nonneg.2 (M.util.le_tangent T (M.θH * M.f a - Ue))
    have gL := sub_nonneg.2 (M.util.le_tangent T (M.θL * M.f b - Ui))
    have pH := sub_nonneg.2 (M.neg_ψ.le_tangent hx ha)
    have pL := sub_nonneg.2 (M.neg_ψ.le_tangent hy hb)
    have kH := sub_nonneg.2 (M.prod.concaveFn.le_tangent hx ha)
    have kL := sub_nonneg.2 (M.prod.concaveFn.le_tangent hy hb)
    have e : M.payoff S - M.payoff ⟨Ue, a, Ui, b⟩ =
        M.ν * (M.v T + M.v' T * (M.θH * M.f a - Ue - T) - M.v (M.θH * M.f a - Ue)) +
        (1 - M.ν) * (M.v T + M.v' T * (M.θL * M.f b - Ui - T) - M.v (M.θL * M.f b - Ui)) +
        M.ν * (-M.ψ x + -M.ψ' x * (a - x) - -M.ψ a) +
        (1 - M.ν) * (-M.ψ y + -M.ψ' y * (b - y) - -M.ψ b) +
        M.ν * M.θH * M.v' T * (M.f x + M.f' x * (a - x) - M.f a) +
        (1 - M.ν) * M.θL * M.v' T * (M.f y + M.f' y * (b - y) - M.f b) +
        M.v' T * (M.ν * Ue + (1 - M.ν) * Ui) := by
      change M.θH * M.f' x * M.v' T = M.ψ' x at h1
      change M.θL * M.f' y * M.v' T = M.ψ' y at h2
      have hTe : T = M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) := rfl
      simp only [payoff, hS]
      rw [show M.θH * M.f x - (M.θH * M.f x - T) = T by ring,
        show M.θL * M.f y - (M.θL * M.f y - T) = T by ring]
      linear_combination -M.ν * (a - x) * h1 - (1 - M.ν) * (b - y) * h2 + M.v' T * hTe
    have t1 := mul_nonneg h0.le gH
    have t2 := mul_nonneg hν.le gL
    have t3 := mul_nonneg h0.le pH
    have t4 := mul_nonneg hν.le pL
    have t5 := mul_nonneg (mul_pos (mul_pos h0 M.θH_pos) hT).le kH
    have t6 := mul_nonneg (mul_pos (mul_pos hν M.θL_pos) hT).le kL
    have t7 := mul_nonneg hT.le hm
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at e
    have hax : a = x := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.neg_ψ.lt_tangent hx ha hne))
      linarith
    have hby : b = y := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.neg_ψ.lt_tangent hy hb hne))
      linarith
    have hUe : M.θH * M.f a - Ue = T := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    have hUi : M.θL * M.f b - Ui = T := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    subst hax; subst hby
    rw [hS, RentContract.mk.injEq]
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  refine ⟨fun C => ⟨fun h => (key C h.1).2 (le_antisymm (key C h.1).1 (h.2 S hSA)), ?_⟩,
    by simp only [T]; ring, ?_⟩
  · rintro rfl; exact ⟨hSA, fun C hC => (key C hC).1⟩
  · by_contra hc
    have hxy := not_lt.1 hc
    have a1 := M.prod.anti.antitoneOn hx hy hxy
    have a2 := M.ψ_mono.monotoneOn hx hy hxy
    rw [← h1, ← h2] at a2
    have a3 := le_of_mul_le_mul_right a2 hT
    have a4 := mul_le_mul_of_nonneg_left a1 M.θL_pos.le
    have a5 := mul_lt_mul_of_pos_right M.θ_lt (M.prod.pos x hx)
    linarith

/-- Under the Inada condition a slice with a positive weight on output has a positive maximiser. -/
theorem slice_pos (hI : Inada M.f') {k m a c d e z : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (ha : 0 < a)
    (hd : 0 ≤ d)
    (hz : OutputMax (fun x => k * M.v (a * M.f x + c) + m * M.v (d * M.f x + e) - M.ψ x) z) :
    0 < z := by
  rw [(M.slice hk.le hm ha.le hd).max_pos_iff hz]
  have hw := mul_pos (mul_pos hk (M.util.pos (a * M.f 1 + c))) ha
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := ((((hI.eventually (Filter.eventually_gt_atTop
    (M.ψ' 1 / (k * M.v' (a * M.f 1 + c) * a)))).and
      ((gt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds))).and
        self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  rw [div_lt_iff₀ hw] at ht
  have a1 := M.ψ_mono ht0' (Set.mem_Ioi.2 one_pos) ht1
  have a2 : M.v' (a * M.f 1 + c) ≤ M.v' (a * M.f t + c) := M.util.anti.antitone (by
    have := mul_le_mul_of_nonneg_left (M.f_mono ht0'.le ht1.le) ha.le
    linarith)
  have hf := M.prod.pos t ht0'
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2 (mul_pos ha hf).le) hk.le
  have a4 := mul_nonneg hm (mul_nonneg (M.util.pos (d * M.f t + e)).le (mul_nonneg hd hf.le))
  refine ⟨t, ht0', ?_⟩
  linarith

/-- Existence of the first best with positive employment in both states, under the Inada condition
`f'(0) = +∞`. -/
theorem claim_2_labor_firstBest_exists (hI : Inada M.f') : ∃ x y, 0 < x ∧ 0 < y ∧
    M.θH * M.f' x * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' x ∧
    M.θL * M.f' y * M.v' (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) = M.ψ' y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  obtain ⟨b, hb0, hb⟩ := M.attain
  have hH : ∀ x, 0 ≤ x → 0 ≤ M.ν * (M.θH * M.f x) := fun x hx =>
    mul_nonneg h0.le (mul_nonneg M.θH_pos.le (M.f_nonneg hx))
  have hL : ∀ y, 0 ≤ y → 0 ≤ (1 - M.ν) * (M.θL * M.f y) := fun y hy =>
    mul_nonneg hν.le (mul_nonneg M.θL_pos.le (M.f_nonneg hy))
  have hfc1 : ContinuousOn (fun p : ℝ × ℝ => M.f p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_fst fun _ h => h.1
  have hfc2 : ContinuousOn (fun p : ℝ × ℝ => M.f p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_snd fun _ h => h.2
  have hpc1 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_fst fun _ h => h.1
  have hpc2 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_snd fun _ h => h.2
  obtain ⟨x, y, hx, hy, hmax⟩ := quadrant_max (b := b)
    (G := fun x y => M.v (M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y)) -
      M.ν * M.ψ x - (1 - M.ν) * M.ψ y) hb0
    (((M.util.continuous.comp_continuousOn (((hfc1.const_smul M.θH).const_smul M.ν).add
      ((hfc2.const_smul M.θL).const_smul (1 - M.ν)))).sub (hpc1.const_smul M.ν)).sub
      (hpc2.const_smul (1 - M.ν)))
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hx.le
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 M.θH_pos.le) h0.le
      have a3 := M.v_incr (add_nonneg (hH b hb0.le) (hL y hy))
        (show M.ν * (M.θH * M.f b) + (1 - M.ν) * (M.θL * M.f y) ≤
          M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) by linarith)
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb le_rfl hx) h0.le
      linarith)
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hy.le
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) hν.le
      have a3 := M.v_incr (add_nonneg (hH x hx) (hL b hb0.le))
        (show M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f b) ≤
          M.ν * (M.θH * M.f x) + (1 - M.ν) * (M.θL * M.f y) by linarith)
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb M.θ_lt.le hy) hν.le
      linarith)
  have ha := mul_pos h0 M.θH_pos
  have ha' := mul_pos hν M.θL_pos
  have sx : OutputMax (fun z => 1 / M.ν * M.v (M.ν * M.θH * M.f z + (1 - M.ν) * (M.θL * M.f y)) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) x := ⟨hx, fun z hz => by
    have h := hmax z y hz hy
    beta_reduce
    simp only [zero_mul, add_zero, mul_assoc]
    refine le_of_mul_le_mul_left ?_ h0
    have e : ∀ A B : ℝ, M.ν * (1 / M.ν * A - B) = A - M.ν * B := fun A B => by field_simp
    rw [e, e]; linarith⟩
  have sy : OutputMax (fun z => 1 / (1 - M.ν) *
      M.v ((1 - M.ν) * M.θL * M.f z + M.ν * (M.θH * M.f x)) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) y := ⟨hy, fun z hz => by
    have h := hmax x z hx hz
    beta_reduce
    simp only [zero_mul, add_zero, mul_assoc]
    refine le_of_mul_le_mul_left ?_ hν
    have e : ∀ A B : ℝ, (1 - M.ν) * (1 / (1 - M.ν) * A - B) = A - (1 - M.ν) * B := fun A B => by
      field_simp
    rw [e, e, add_comm ((1 - M.ν) * (M.θL * M.f z)), add_comm ((1 - M.ν) * (M.θL * M.f y))]
    linarith⟩
  have hx0 := slice_pos hI (one_div_pos.2 h0) le_rfl ha le_rfl sx
  have hy0 := slice_pos hI (one_div_pos.2 hν) le_rfl ha' le_rfl sy
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · have := (M.slice (one_div_pos.2 h0).le le_rfl ha.le le_rfl).foc_of_max hx0 sx
    rw [zero_mul, add_zero, sub_eq_zero] at this
    rw [← this, mul_assoc M.ν]; field_simp
  · have := (M.slice (one_div_pos.2 hν).le le_rfl ha'.le le_rfl).foc_of_max hy0 sy
    rw [zero_mul, add_zero, sub_eq_zero] at this
    rw [← this, add_comm, mul_assoc (1 - M.ν)]; field_simp

/-- **p. 83** (Laffont-Martimort). The first-best contract satisfies (2.117) but violates (2.118),
whenever employment is higher in the good state. -/
theorem claim_2_labor_firstBest_not_IC {x y T : ℝ} (hy : 0 ≤ y) (hxy : y < x) :
    (M.θH * M.f x - T) - (M.θL * M.f y - T) ≥ M.Δθ * M.f y ∧
      ¬ (M.θL * M.f y - T) - (M.θH * M.f x - T) ≥ -(M.Δθ * M.f x) := by
  have h := M.prod.strictMonoOn (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (hy.trans hxy.le)) hxy
  have h1 := mul_lt_mul_of_pos_left h M.θH_pos
  have h2 := mul_lt_mul_of_pos_left h M.θL_pos
  unfold Δθ
  exact ⟨by linarith, by rw [not_le]; linarith⟩

/-- **p. 84** (Laffont-Martimort): the implementability condition `l̄SB > lSB`, which the book
leaves as a condition, follows from the first-order conditions (2.120), (2.121). -/
theorem claim_2_labor_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    y < x ∧ M.θL * M.f y + M.ν * (M.Δθ * M.f x) < M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) := by
  have hν := M.one_sub_ν_pos
  have hD := M.Δθ_pos
  have hμ : 0 < M.θH - (1 - M.ν) * M.Δθ := by
    have : M.θH - (1 - M.ν) * M.Δθ = M.θL + M.ν * M.Δθ := by unfold Δθ; ring
    rw [this]; exact add_pos M.θL_pos (mul_pos M.ν_pos hD)
  have hV : M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) - (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) =
      M.θL * (M.f x - M.f y) := by unfold Δθ; ring
  have hlt : y < x := by
    by_contra hc
    have hxy := not_lt.1 hc
    have a1 := M.prod.anti.antitoneOn hx hy hxy
    have a2 := M.ψ_mono.monotoneOn hx hy hxy
    have a3 := mul_nonneg M.θL_pos.le (sub_nonneg.2 (M.f_mono hx.le hxy))
    set A := M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x))
    set B := M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))
    have hB : 0 < B := M.util.pos _
    have hAB : B ≤ A := M.util.anti.antitone (by linarith)
    have hfx := M.prod.pos x hx
    rw [← h1, ← h2] at a2
    have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB hμ.le) hfx.le
    have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) hB.le
    have b3 := mul_pos (mul_pos hfx hB) (sub_pos.2 M.θ_lt)
    linarith
  refine ⟨hlt, ?_⟩
  have h := M.prod.strictMonoOn (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le) hlt
  linarith [mul_pos M.θL_pos (sub_pos.2 h)]

/-- **(2.118)-(2.121)** (Laffont-Martimort, pp. 83-84), complete form. Let `x`, `y > 0` satisfy the
first-order conditions (2.120), (2.121). Then the contract with employment `(x, y)` and rents
`((1 - ν) Δθ f(x), -ν Δθ f(x))` is the only optimal contract among **all** contracts satisfying
(2.117), (2.118), (2.119). Constraints (2.118) and (2.119) bind there, and (2.117) is slack. -/
theorem claim_2_labor_secondBest {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    (∀ C, IsBest M.IncentiveFeasible M.payoff C ↔
      C = ⟨(1 - M.ν) * (M.Δθ * M.f x), x, -(M.ν * (M.Δθ * M.f x)), y⟩) ∧
      (1 - M.ν) * (M.Δθ * M.f x) - -(M.ν * (M.Δθ * M.f x)) > M.Δθ * M.f y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hD := M.Δθ_pos
  obtain ⟨hyx, hVV⟩ := claim_2_labor_order hx hy h1 h2
  have hf := M.prod.strictMonoOn (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le) hyx
  have hDf := mul_lt_mul_of_pos_left hf hD
  have hμ : 0 < M.θH - (1 - M.ν) * M.Δθ := by
    have : M.θH - (1 - M.ν) * M.Δθ = M.θL + M.ν * M.Δθ := by unfold Δθ; ring
    rw [this]; exact add_pos M.θL_pos (mul_pos h0 hD)
  set VH := M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) with hVH
  set VL := M.θL * M.f y + M.ν * (M.Δθ * M.f x) with hVL
  have hA := M.util.pos VH
  have hB := M.util.pos VL
  have hAB := M.util.anti hVV
  set S : RentContract ℝ := ⟨(1 - M.ν) * (M.Δθ * M.f x), x, -(M.ν * (M.Δθ * M.f x)), y⟩ with hS
  have hSA : M.IncentiveFeasible S := by
    refine ⟨⟨⟨hx.le, hy.le⟩, ?_⟩, ?_, ?_⟩ <;> simp only [hS] <;> linarith
  have key : ∀ C, M.IncentiveFeasible C →
      M.payoff C ≤ M.payoff S ∧ (M.payoff C = M.payoff S → C = S) := by
    rintro ⟨Ue, a, Ui, b⟩ ⟨⟨⟨ha, hb⟩, hm⟩, -, hi⟩
    simp only at ha hb hm hi
    have gH := sub_nonneg.2 (M.util.le_tangent VH (M.θH * M.f a - Ue))
    have gL := sub_nonneg.2 (M.util.le_tangent VL (M.θL * M.f b - Ui))
    have pH := sub_nonneg.2 (M.neg_ψ.le_tangent hx ha)
    have pL := sub_nonneg.2 (M.neg_ψ.le_tangent hy hb)
    have kH := sub_nonneg.2 (M.prod.concaveFn.le_tangent hx ha)
    have kL := sub_nonneg.2 (M.prod.concaveFn.le_tangent hy hb)
    have hd : 0 ≤ M.Δθ * M.f a - (Ue - Ui) := by linarith
    have e : M.payoff S - M.payoff ⟨Ue, a, Ui, b⟩ =
        M.ν * (M.v VH + M.v' VH * (M.θH * M.f a - Ue - VH) - M.v (M.θH * M.f a - Ue)) +
        (1 - M.ν) * (M.v VL + M.v' VL * (M.θL * M.f b - Ui - VL) - M.v (M.θL * M.f b - Ui)) +
        M.ν * (-M.ψ x + -M.ψ' x * (a - x) - -M.ψ a) +
        (1 - M.ν) * (-M.ψ y + -M.ψ' y * (b - y) - -M.ψ b) +
        M.ν * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' VH + (1 - M.ν) * M.Δθ * M.v' VL) *
          (M.f x + M.f' x * (a - x) - M.f a) +
        (1 - M.ν) * M.θL * M.v' VL * (M.f y + M.f' y * (b - y) - M.f b) +
        (M.ν * M.v' VH + (1 - M.ν) * M.v' VL) * (M.ν * Ue + (1 - M.ν) * Ui) +
        M.ν * (1 - M.ν) * (M.v' VL - M.v' VH) * (M.Δθ * M.f a - (Ue - Ui)) := by
      simp only [payoff, hS]
      rw [show M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) = VH from rfl,
        show M.θL * M.f y - -(M.ν * (M.Δθ * M.f x)) = VL by rw [hVL]; ring]
      linear_combination -M.ν * (a - x) * h1 - (1 - M.ν) * (b - y) * h2 +
        M.ν * M.v' VH * hVH + (1 - M.ν) * M.v' VL * hVL
    have t1 := mul_nonneg h0.le gH
    have t2 := mul_nonneg hν.le gL
    have t3 := mul_nonneg h0.le pH
    have t4 := mul_nonneg hν.le pL
    have t5 := mul_nonneg (mul_pos h0 (add_pos (mul_pos hμ hA)
      (mul_pos (mul_pos hν hD) hB))).le kH
    have t6 := mul_nonneg (mul_pos (mul_pos hν M.θL_pos) hB).le kL
    have t7 := mul_nonneg (add_pos (mul_pos h0 hA) (mul_pos hν hB)).le hm
    have t8 := mul_nonneg (mul_pos (mul_pos h0 hν) (sub_pos.2 hAB)).le hd
    refine ⟨by linarith, fun heq => ?_⟩
    rw [heq, sub_self] at e
    have hax : a = x := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.neg_ψ.lt_tangent hx ha hne))
      linarith
    have hby : b = y := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.neg_ψ.lt_tangent hy hb hne))
      linarith
    have hUe : M.θH * M.f a - Ue = VH := by
      by_contra hne
      have := mul_pos h0 (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    have hUi : M.θL * M.f b - Ui = VL := by
      by_contra hne
      have := mul_pos hν (sub_pos.2 (M.util.lt_tangent hne))
      linarith
    subst hax; subst hby
    rw [hS, RentContract.mk.injEq]
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  refine ⟨fun C => ⟨fun h => (key C h.1).2 (le_antisymm (key C h.1).1 (h.2 S hSA)), ?_⟩,
    by linarith⟩
  rintro rfl; exact ⟨hSA, fun C hC => (key C hC).1⟩

/-- Existence of a solution of (2.120), (2.121) with positive employment, under the Inada condition;
with `claim_2_labor_secondBest`, existence and uniqueness of the optimal contract. -/
theorem claim_2_labor_secondBest_exists (hI : Inada M.f') : ∃ x y, 0 < x ∧ 0 < y ∧
    M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x ∧
    M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y := by
  have hν := M.one_sub_ν_pos
  have h0 := M.ν_pos
  have hD := M.Δθ_pos
  have hv0 := M.util.pos 0
  obtain ⟨b, hb0, hb⟩ := M.attain
  set μ := M.θH - (1 - M.ν) * M.Δθ with hμdef
  have hμe : μ = M.θL + M.ν * M.Δθ := by rw [hμdef]; unfold Δθ; ring
  have hμ : 0 < μ := by rw [hμe]; exact add_pos M.θL_pos (mul_pos h0 hD)
  have hnD := mul_pos h0 hD
  have hH : ∀ x, 0 ≤ x → 0 ≤ μ * M.f x := fun x hx => mul_nonneg hμ.le (M.f_nonneg hx)
  have hL : ∀ y, 0 ≤ y → 0 ≤ M.θL * M.f y := fun y hy =>
    mul_nonneg M.θL_pos.le (M.f_nonneg hy)
  have hX : ∀ x, 0 ≤ x → 0 ≤ M.ν * M.Δθ * M.f x := fun x hx =>
    mul_nonneg hnD.le (M.f_nonneg hx)
  have hfc1 : ContinuousOn (fun p : ℝ × ℝ => M.f p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_fst fun _ h => h.1
  have hfc2 : ContinuousOn (fun p : ℝ × ℝ => M.f p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.prod.cont.comp continuousOn_snd fun _ h => h.2
  have hpc1 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_fst fun _ h => h.1
  have hpc2 : ContinuousOn (fun p : ℝ × ℝ => M.ψ p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    M.ψ_cont.comp continuousOn_snd fun _ h => h.2
  obtain ⟨x, y, hx, hy, hmax⟩ := quadrant_max (b := b)
    (G := fun x y => M.ν * M.v (μ * M.f x) + (1 - M.ν) * M.v (M.θL * M.f y + M.ν * M.Δθ * M.f x) -
      M.ν * M.ψ x - (1 - M.ν) * M.ψ y) hb0
    ((((((M.util.continuous.comp_continuousOn (hfc1.const_smul μ)).const_smul M.ν).add
      ((M.util.continuous.comp_continuousOn ((hfc2.const_smul M.θL).add
        (hfc1.const_smul (M.ν * M.Δθ)))).const_smul (1 - M.ν))).sub (hpc1.const_smul M.ν))).sub
      (hpc2.const_smul (1 - M.ν)))
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hx.le
      have a3 := mul_le_mul_of_nonneg_left (M.v_incr (hH b hb0.le)
        (mul_le_mul_of_nonneg_left a1 hμ.le)) h0.le
      have a5 := mul_le_mul_of_nonneg_left (M.v_incr (add_nonneg (hL y hy) (hX b hb0.le))
        (add_le_add_right (mul_le_mul_of_nonneg_left a1 hnD.le) (M.θL * M.f y))) hν.le
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb le_rfl hx) h0.le
      have e : M.ν * (M.v' 0 * (μ * M.f x - μ * M.f b)) + (1 - M.ν) * (M.v' 0 *
          (M.θL * M.f y + M.ν * M.Δθ * M.f x - (M.θL * M.f y + M.ν * M.Δθ * M.f b))) =
          M.ν * (M.θH * M.v' 0 * (M.f x - M.f b)) := by rw [hμdef]; ring
      linarith)
    (fun x y hx hy => by
      have a1 := M.f_mono hb0.le hy.le
      have a5 := mul_le_mul_of_nonneg_left (M.v_incr (add_nonneg (hL b hb0.le) (hX x hx))
        (add_le_add_left (mul_le_mul_of_nonneg_left a1 M.θL_pos.le) (M.ν * M.Δθ * M.f x))) hν.le
      have a4 := mul_le_mul_of_nonneg_left (M.beyond hb0 hb M.θ_lt.le hy) hν.le
      linarith)
  have hk := div_pos hν h0
  have sx : OutputMax (fun z => 1 * M.v (μ * M.f z + 0) + (1 - M.ν) / M.ν *
      M.v (M.ν * M.Δθ * M.f z + M.θL * M.f y) - M.ψ z) x := ⟨hx, fun z hz => by
    have h := hmax z y hz hy
    refine le_of_mul_le_mul_left ?_ h0
    have e : ∀ A B C : ℝ, M.ν * (1 * A + (1 - M.ν) / M.ν * B - C) =
        M.ν * A + (1 - M.ν) * B - M.ν * C := fun A B C => by field_simp
    rw [e, e, add_zero, add_zero, add_comm (M.ν * M.Δθ * M.f z),
      add_comm (M.ν * M.Δθ * M.f x)]
    linarith⟩
  have sy : OutputMax (fun z => 1 * M.v (M.θL * M.f z + M.ν * M.Δθ * M.f x) +
      0 * M.v (0 * M.f z + 0) - M.ψ z) y := ⟨hy, fun z hz => by
    have h := hmax x z hx hz
    refine le_of_mul_le_mul_left ?_ hν
    linarith⟩
  have hx0 := slice_pos hI one_pos hk.le hμ hnD.le sx
  have hy0 := slice_pos hI one_pos le_rfl M.θL_pos le_rfl sy
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · have := (M.slice zero_le_one hk.le hμ.le hnD.le).foc_of_max hx0 sx
    rw [sub_eq_zero] at this
    rw [← this, show M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x) = μ * M.f x + 0 by
      rw [hμdef]; ring, show M.θL * M.f y + M.ν * (M.Δθ * M.f x) =
        M.ν * M.Δθ * M.f x + M.θL * M.f y by ring]
    field_simp
  · have := (M.slice zero_le_one le_rfl M.θL_pos.le le_rfl).foc_of_max hy0 sy
    rw [zero_mul, add_zero, one_mul, sub_eq_zero] at this
    rw [← this, ← mul_assoc M.ν]; ring

/-- **(2.121), (2.122)** (Laffont-Martimort, p. 84). The first-order condition for the good state in
the printed form, with the virtual shock `θ̃ = θH - (1 - ν) Δθ (v'(VH) - v'(VL))/v'(VH)`; the
virtual shock exceeds `θH`. Hence employment `x` in the good state is above the level that would be
efficient at the workers' marginal utility of income: `θH f'(x) < ψ'(x)/v'(VH)`. -/
theorem equation_2_122 {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' (M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)) +
      (1 - M.ν) * M.Δθ * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x))) = M.ψ' x)
    (h2 : M.θL * M.f' y * M.v' (M.θL * M.f y + M.ν * (M.Δθ * M.f x)) = M.ψ' y) :
    let VH := M.θH * M.f x - (1 - M.ν) * (M.Δθ * M.f x)
    let VL := M.θL * M.f y + M.ν * (M.Δθ * M.f x)
    (M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH) * M.f' x = M.ψ' x / M.v' VH ∧
      M.θH < M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH ∧
      M.θH * M.f' x < M.ψ' x / M.v' VH := by
  intro VH VL
  have hA : 0 < M.v' VH := M.util.pos _
  have hAB : M.v' VH < M.v' VL := M.util.anti (claim_2_labor_order hx hy h1 h2).2
  have e : (M.θH - (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH) * M.f' x =
      M.ψ' x / M.v' VH := by
    rw [← h1]
    change _ = M.f' x * ((M.θH - (1 - M.ν) * M.Δθ) * M.v' VH + (1 - M.ν) * M.Δθ * M.v' VL) / _
    field_simp; ring
  have h3 : (1 - M.ν) * M.Δθ * (M.v' VH - M.v' VL) / M.v' VH < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos M.one_sub_ν_pos M.Δθ_pos)
      (sub_neg.2 hAB)) hA
  refine ⟨e, by linarith, ?_⟩
  rw [← e]
  exact mul_lt_mul_of_pos_right (by linarith) (M.prod.pos x hx)

end LaborModel

/-- The labour model of the counterexample: `f(l) = 2√l`, `v(x) = 1 - exp(-x)`,
`ψ(l) = exp(-4)(11 l + 2 l²)/15`, `θ ∈ {1, 2}`, `ν = 1/2`. -/
noncomputable def laborExample : LaborModel where
  f := fun l => 2 * √l
  f' := fun l => 1 / √l
  ψ := fun l => Real.exp (-4) * ((11 * l + 2 * l ^ 2) / 15)
  ψ' := fun l => Real.exp (-4) * ((11 + 4 * l) / 15)
  v := fun x => (1 - Real.exp (-1 * x)) / 1
  v' := fun x => Real.exp (-1 * x)
  θL := 1
  θH := 2
  ν := 1 / 2
  prod := sqrtSurplus.1
  ψ_cont := by fun_prop
  ψ_deriv := fun l _ => by
    have h1 : HasDerivAt (fun l : ℝ => (11 * l + 2 * l ^ 2) / 15) ((11 + 4 * l) / 15) l := by
      have h2 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * l) l := by simpa using hasDerivAt_pow 2 l
      have h3 := (((hasDerivAt_id l).const_mul 11).add (h2.const_mul 2)).div_const 15
      have e : (11 * 1 + 2 * (2 * l)) / 15 = (11 + 4 * l) / 15 := by ring
      rw [← e]; exact h3
    exact h1.const_mul _
  ψ_pos := fun l hl => mul_pos (Real.exp_pos _) (by linarith)
  ψ_mono := fun x _ y _ hxy => mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  util := caraUtility one_pos
  θL_pos := one_pos
  θ_lt := one_lt_two
  ν_pos := by norm_num
  ν_lt := by norm_num
  attain := by
    have he := Real.exp_pos 4
    refine ⟨(15 * Real.exp 4 + 1) ^ 2, by positivity, ?_⟩
    have h1 : √((15 * Real.exp 4 + 1) ^ 2) = 15 * Real.exp 4 + 1 := Real.sqrt_sq (by positivity)
    rw [h1, mul_zero, Real.exp_zero, Real.exp_neg]
    rw [mul_one, mul_one_div, div_lt_iff₀ (by positivity)]
    have h2 : (Real.exp 4)⁻¹ * ((11 + 4 * (15 * Real.exp 4 + 1) ^ 2) / 15) *
        (15 * Real.exp 4 + 1) = (11 + 4 * (15 * Real.exp 4 + 1) ^ 2) *
          (15 * Real.exp 4 + 1) / (15 * Real.exp 4) := by field_simp
    rw [h2, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos he he, mul_pos (mul_pos he he) he]

/-- **p. 84** (Laffont-Martimort): "asymmetric information creates an incentive for the union to
expand output over the first-best level `l̄*`", as printed, is false in general. In `laborExample`
the first-best employment levels are `9/4` in the good state and `1` in the bad state, whereas in
the unique second-best contract the employment in the good state is strictly **below** `9/4`. The
reason is the income effect: at the first-best employment levels the binding constraint (2.118)
gives the workers a higher income in the good state than the first-best wage. -/
theorem claim_2_overemployment_printed_false :
    (∀ C, IsBest laborExample.Accepted laborExample.payoff C ↔ C = ⟨2, 9 / 4, -2, 1⟩) ∧
      ∃ C, IsBest laborExample.IncentiveFeasible laborExample.payoff C ∧ C.qe < 9 / 4 ∧
        ∀ C', IsBest laborExample.IncentiveFeasible laborExample.payoff C' → C' = C := by
  have s94 : √(9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have h := (LaborModel.claim_2_labor_firstBest (M := laborExample) (x := 9 / 4) (y := 1)
      (by norm_num) one_pos ?_ ?_).1
    · intro C
      rw [h C]
      simp only [laborExample]
      rw [s94, Real.sqrt_one]
      norm_num
    · simp only [laborExample]; rw [s94, Real.sqrt_one]; norm_num; ring
    · simp only [laborExample]; rw [s94, Real.sqrt_one]; norm_num
  · obtain ⟨x, y, hx, hy, h1, h2⟩ :=
      LaborModel.claim_2_labor_secondBest_exists (M := laborExample) sqrtSurplus.2.1
    obtain ⟨h3, -⟩ := LaborModel.claim_2_labor_secondBest hx hy h1 h2
    refine ⟨_, (h3 _).2 rfl, ?_, fun C' hC' => (h3 C').1 hC'⟩
    simp only [laborExample, LaborModel.Δθ] at h1 h2 ⊢
    by_contra hc
    have hxc := not_lt.1 hc
    have hsx0 := Real.sqrt_pos.2 hx
    have hsy0 := Real.sqrt_pos.2 hy
    have hsx : 3 / 2 ≤ √x := by rw [← s94]; exact Real.sqrt_le_sqrt hxc
    set s := √x
    set r := √y
    rw [show (-1 : ℝ) * (2 * (2 * s) - (1 - 1 / 2) * ((2 - 1) * (2 * s))) = -(3 * s) by ring] at h1
    rw [show (-1 : ℝ) * (1 * (2 * r) + 1 / 2 * ((2 - 1) * (2 * s))) = -(2 * r + s) by ring] at h1 h2
    -- the marginal utilities relative to `exp(-4)`
    have e4 := Real.exp_pos (-4 : ℝ)
    set A := Real.exp (-(3 * s)) with hA
    set B := Real.exp (-(2 * r + s)) with hB
    set k := Real.exp (-4 : ℝ) with hk
    have hh := Real.exp_pos (1 / 2 : ℝ)
    set w := Real.exp (1 / 2 : ℝ) with hw
    have hw1 : 1 < w := Real.one_lt_exp_iff.2 (by norm_num)
    have hw3 : w < 3 := by
      have h5 : w * w = Real.exp 1 := by rw [hw, ← Real.exp_add]; norm_num
      have h6 := Real.exp_one_lt_d9
      nlinarith
    have hA' : A * w ≤ k := by
      rw [hA, hk, hw, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    -- lower bound for the income in the bad state
    have hB' : B ≤ k * w := by
      rcases le_or_gt 1 r with hr | hr
      · rw [hB, hk, hw, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      · have hy1 : y < 1 := by
          have := Real.sq_sqrt hy.le
          nlinarith
        have h5 : B < k := by
          have h6 : 1 * (1 / r) * B < k * 1 := by
            rw [h2]; exact mul_lt_mul_of_pos_left (by linarith) e4
          have h7 : 1 < 1 / r := by rw [lt_div_iff₀ hsy0]; linarith
          have h8 : 0 < B := Real.exp_pos _
          nlinarith
        nlinarith
    have hP : k * ((11 + 4 * (9 / 4)) / 15) ≤ k * ((11 + 4 * x) / 15) :=
      mul_le_mul_of_nonneg_left (by linarith) e4.le
    rw [← h1] at hP
    have hinv : 1 / s ≤ 2 / 3 := by rw [div_le_div_iff₀ hsx0 (by norm_num)]; linarith
    have hAB : 0 < (2 - (1 - 1 / 2) * (2 - 1)) * A + (1 - 1 / 2) * (2 - 1) * B := by
      have := Real.exp_pos (-(3 * s)); have := Real.exp_pos (-(2 * r + s)); positivity
    have h9 := mul_le_mul_of_nonneg_right hinv hAB.le
    have h10 : k * 2 ≤ 3 / 2 * A + 1 / 2 * B := by linarith
    have h11 := mul_le_mul_of_nonneg_right h10 hh.le
    have h12 := mul_le_mul_of_nonneg_right hB' hh.le
    have h13 : 0 < k * ((w - 1) * (3 - w)) :=
      mul_pos e4 (mul_pos (sub_pos.2 hw1) (sub_pos.2 hw3))
    nlinarith

end Incentives.RentExtraction
