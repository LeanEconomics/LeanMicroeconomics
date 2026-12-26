/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.QuadraticLongRun
import IncentivesFullCommitment.Memory

/-!
# The first-order conditions of the recursive program

Laffont and Martimort, (8.59)-(8.66) (pp. 314-315): the multipliers, memory and the martingale
property of the marginal value in the infinitely repeated relationship, for a general cost of
utility. `C` is the least cost of a promise, so that the book's value function is `V = const - C`
and `V' = -C'`.

* `BellmanBound`: `C` satisfies the inequality of the dynamic program (8.57)-(8.58).
* `Attains`: a choice of levels and promises that attains `C` at a promise.
* `envelope`: `C` is differentiable where it is attained by interior levels, with
  `C'(U) = E[h'(ũ)]`; differentiability is derived.
* `equation_8_59_8_66`: the printed conditions, with `λ > 0`, `μ > 0` and memory, derived.
* `equation_8_59_8_66_quadratic`: all hypotheses hold in the quadratic model.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

namespace LongRun

variable (M : LongRun)

/-- The expected cost of the current levels `x` and the promises `YH`, `YL`, valued by `C`. -/
def choiceCost (C : ℝ → ℝ) (x : Pair) (YH YL : ℝ) : ℝ :=
  (x.map M.h).mean M.B.p1 + M.δ * (M.B.p1 * C YH + (1 - M.B.p1) * C YL)

/-- The utility that levels `x` and promises `YH`, `YL` give, the left-hand side of (8.58). -/
def choiceValue (x : Pair) (YH YL : ℝ) : ℝ :=
  M.B.p1 * (x.hi + M.δ * YH) + (1 - M.B.p1) * (x.lo + M.δ * YL) - M.B.psi

/-- A choice of available levels and possible promises that satisfies the incentive constraint
(8.57). -/
def Choice (D : Set ℝ) (x : Pair) (YH YL : ℝ) : Prop :=
  x.InSet M.levels ∧ (YH ∈ D ∧ YL ∈ D) ∧
    M.B.psi / M.B.dp ≤ (x.hi + M.δ * YH) - (x.lo + M.δ * YL)

/-- `C` on the promises `D` is below the cost of every choice of the dynamic program. -/
def BellmanBound (D : Set ℝ) (C : ℝ → ℝ) : Prop := ∀ x YH YL, M.Choice D x YH YL →
  M.choiceValue x YH YL ∈ D ∧ C (M.choiceValue x YH YL) ≤ M.choiceCost C x YH YL

/-- The choice `(x, YH, YL)` is optimal for the promise `U` in the dynamic program. -/
def Attains (D : Set ℝ) (C : ℝ → ℝ) (U : ℝ) (x : Pair) (YH YL : ℝ) : Prop :=
  M.Choice D x YH YL ∧ M.choiceValue x YH YL = U ∧ C U = M.choiceCost C x YH YL

variable {M} {D : Set ℝ} {C : ℝ → ℝ} {dh : ℝ → ℝ} {U : ℝ} {x : Pair} {YH YL : ℝ}

/-- A function between two functions with the same value and derivative at zero is differentiable.
-/
theorem hasDerivAt_squeeze {f g k : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (hk : HasDerivAt k d 0)
    (e1 : g 0 = f 0) (e2 : k 0 = f 0) (h : ∀ᶠ ε in nhds (0 : ℝ), g ε ≤ f ε ∧ f ε ≤ k ε) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_isLittleO] at hg hk ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
    (hg.norm_left.add hk.norm_left)
  filter_upwards [h] with ε hε
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul, e1, e2]
  have k1 := neg_abs_le (g ε - f 0 - (ε - 0) * d)
  have k2 := le_abs_self (k ε - f 0 - (ε - 0) * d)
  have k3 := abs_nonneg (g ε - f 0 - (ε - 0) * d)
  have k4 := abs_nonneg (k ε - f 0 - (ε - 0) * d)
  rw [abs_of_nonneg (add_nonneg k3 k4), abs_le]
  constructor <;> linarith [hε.1, hε.2]

theorem eventually_mem_levels {a : ℝ} (ha : a ∈ interior M.levels) (s : ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), a + ε * s ∈ M.levels := by
  have hc : ContinuousAt (fun ε : ℝ => a + ε * s) 0 := by fun_prop
  refine hc.eventually_mem ?_
  simpa using mem_interior_iff_mem_nhds.1 ha

theorem hasDerivAt_line {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) (s : ℝ) :
    HasDerivAt (fun ε => f (a + ε * s)) (d * s) 0 := by
  have h2 : HasDerivAt (fun ε : ℝ => a + ε * s) s 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add a
  have h1 : HasDerivAt f d (a + 0 * s) := by rw [zero_mul, add_zero]; exact hf
  exact h1.comp 0 h2

/-- **The envelope property** (Laffont-Martimort, p. 315: "using the Envelope Theorem, `V'(U) =
-μ`"), with differentiability derived. If the convex function `C` satisfies the Bellman inequality
and is attained at `U` by interior levels `x`, then `C` is defined around `U` and
`C'(U) = E[h'(x̃)]`. -/
theorem envelope (hC : ConvexOn ℝ D C) (hB : M.BellmanBound D C) (hA : M.Attains D C U x YH YL)
    (hx : x.InSet (interior M.levels)) (h1 : HasDerivAt M.h (dh x.hi) x.hi)
    (h2 : HasDerivAt M.h (dh x.lo) x.lo) :
    D ∈ nhds U ∧ HasDerivAt C ((x.map dh).mean M.B.p1) U := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hA
  -- raise both current levels by `ε`
  let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL
  have hg : HasDerivAt g ((x.map dh).mean M.B.p1) 0 := by
    have := (((hasDerivAt_line h1 1).const_mul M.B.p1).add
      ((hasDerivAt_line h2 1).const_mul (1 - M.B.p1))).add_const
        (M.δ * (M.B.p1 * C YH + (1 - M.B.p1) * C YL))
    refine this.congr_deriv ?_
    simp [Pair.mean, Pair.map]
  have g0 : g 0 = C U := by rw [a5]; simp [g, choiceCost]
  have hev : ∀ᶠ ε in nhds (0 : ℝ), U + ε ∈ D ∧ C (U + ε) ≤ g ε := by
    filter_upwards [eventually_mem_levels hx.1 1, eventually_mem_levels hx.2 1] with ε k1 k2
    have := hB ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL ⟨⟨k1, k2⟩, a2, by simp only; linarith⟩
    have e : M.choiceValue ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL = U + ε := by
      rw [← a4]; simp only [choiceValue]; ring
    rwa [e] at this
  have hneg : Filter.Tendsto (fun ε : ℝ => -ε) (nhds 0) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev' := hneg.eventually hev
  have hD : D ∈ nhds U := by
    have hs : Continuous fun y : ℝ => y - U := by fun_prop
    have hc : Filter.Tendsto (fun y : ℝ => y - U) (nhds U) (nhds 0) := by
      have := hs.tendsto U
      rwa [sub_self] at this
    filter_upwards [hc.eventually hev] with y hy
    simpa using hy.1
  refine ⟨hD, ?_⟩
  have hgn : HasDerivAt (fun ε => 2 * C U - g (-ε)) ((x.map dh).mean M.B.p1) 0 := by
    have hg' : HasDerivAt g ((x.map dh).mean M.B.p1) (-0) := by rw [neg_zero]; exact hg
    refine ((hg'.comp 0 (hasDerivAt_neg 0)).const_sub (2 * C U)).congr_deriv ?_
    ring
  have hf : HasDerivAt (fun ε => C (U + ε)) ((x.map dh).mean M.B.p1) 0 := by
    refine hasDerivAt_squeeze hgn hg (by rw [neg_zero, g0, add_zero]; ring)
      (by rw [g0, add_zero]) ?_
    filter_upwards [hev, hev'] with ε k1 k2
    refine ⟨?_, k1.2⟩
    -- convexity between `U - ε` and `U + ε`
    have := hC.2 k1.1 k2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * (U + ε) + 1 / 2 * (U + -ε) = U by ring] at this
    linarith [k2.2]
  have h3 : HasDerivAt (fun y => C (U + (y - U))) ((x.map dh).mean M.B.p1) U := by
    have hs : HasDerivAt (fun y : ℝ => y - U) 1 U := (hasDerivAt_id' U).sub_const U
    have hf' : HasDerivAt (fun ε => C (U + ε)) ((x.map dh).mean M.B.p1) (U - U) := by
      rw [sub_self]; exact hf
    have h4 := HasDerivAt.comp (h₂ := fun ε => C (U + ε)) (h := fun y : ℝ => y - U) U hf' hs
    exact h4.congr_deriv (mul_one _)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp

/-- **(8.59)-(8.66)** (Laffont-Martimort, pp. 314-315). Let `C` be strictly convex and satisfy the
dynamic program, let `h` be strictly convex and differentiable, and let the optimal levels at the
promise `U` and at the next promises `Ū`, `U̲` be interior. With
`λ = π₁(1 - π₁)(h'(ū) - h'(u̲))` and `μ = E[h'(ũ)]`: `λ > 0`, and `μ > 0` when `h' > 0`;
(8.59)-(8.60) and (8.62)-(8.63) hold with `V' = -C'`; the incentive constraint (8.57) binds;
success is rewarded now and later, `ū > u̲` and `Ū > U̲`; `C'(U) = μ`; and the marginal value is a
martingale, `V'(U) = E[V'(Ũ)]`. -/
theorem equation_8_59_8_66 (hh : StrictConvexOn ℝ M.levels M.h)
    (hd : ∀ y ∈ interior M.levels, HasDerivAt M.h (dh y) y)
    (hC : StrictConvexOn ℝ D C) (hB : M.BellmanBound D C) (hA : M.Attains D C U x YH YL)
    (hx : x.InSet (interior M.levels)) {xH xL : Pair} {Y1 Y2 Y3 Y4 : ℝ}
    (hAH : M.Attains D C YH xH Y1 Y2) (hxH : xH.InSet (interior M.levels))
    (hAL : M.Attains D C YL xL Y3 Y4) (hxL : xL.InSet (interior M.levels)) :
    let p := M.B.p1
    let lam := p * (1 - p) * (dh x.hi - dh x.lo)
    let mu := (x.map dh).mean p
    ∃ dH dL, (HasDerivAt C mu U ∧ HasDerivAt C dH YH ∧ HasDerivAt C dL YL) ∧
      (0 < lam ∧ ((∀ y ∈ interior M.levels, 0 < dh y) → 0 < mu)) ∧
      (p * dH = lam + p * mu ∧ (1 - p) * dL = -lam + (1 - p) * mu) ∧
      (p * dh x.hi = lam + p * mu ∧ (1 - p) * dh x.lo = -lam + (1 - p) * mu) ∧
      mu = p * dH + (1 - p) * dL ∧ lam = p * (1 - p) * (dH - dL) ∧
      (x.hi + M.δ * YH) - (x.lo + M.δ * YL) = M.B.psi / M.B.dp ∧ x.lo < x.hi ∧ YL < YH := by
  intro p lam mu
  have hp : 0 < p := M.B.p1_pos
  have hq : 0 < 1 - p := sub_pos.2 M.B.p1_lt_one
  have hδ := M.δ_pos
  obtain ⟨-, d0⟩ := envelope hC.convexOn hB hA hx (hd _ hx.1) (hd _ hx.2)
  obtain ⟨n1, d1⟩ := envelope hC.convexOn hB hAH hxH (hd _ hxH.1) (hd _ hxH.2)
  obtain ⟨n2, d2⟩ := envelope hC.convexOn hB hAL hxL (hd _ hxL.1) (hd _ hxL.2)
  set dH := (xH.map dh).mean M.B.p1
  set dL := (xL.map dh).mean M.B.p1
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hA
  have hD : ∀ {Y : ℝ}, D ∈ nhds Y → ∀ᶠ ε in nhds (0 : ℝ), Y + ε * -(1 / M.δ) ∈ D := by
    intro Y hY
    have hc : ContinuousAt (fun ε : ℝ => Y + ε * -(1 / M.δ)) 0 := by fun_prop
    refine hc.eventually_mem ?_
    simpa using hY
  -- pay one unit more now and `1 / δ` less in the promise, after a high output
  have e1 : dh x.hi = dH := by
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL
    have hg : HasDerivAt g (p * dh x.hi - p * dH) 0 := by
      have := (((hasDerivAt_line (hd _ hx.1) 1).const_mul p).add_const ((1 - p) * M.h x.lo)).add
        ((((hasDerivAt_line d1 (-(1 / M.δ))).const_mul p).add_const ((1 - p) * C YL)).const_mul M.δ)
      refine this.congr_deriv ?_
      field_simp; ring
    have hmin : IsLocalMin g 0 := by
      filter_upwards [eventually_mem_levels hx.1 1, hD n1] with ε k1 k2
      have e : x.hi + ε * 1 + M.δ * (YH + ε * -(1 / M.δ)) = x.hi + M.δ * YH := by field_simp; ring
      have := (hB ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL ⟨⟨k1, a1.2⟩, ⟨k2, a2.2⟩, by
        simp only; rw [e]; exact a3⟩).2
      have e' : M.choiceValue ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL = U := by
        rw [← a4]; simp only [choiceValue]; rw [e]
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : p * (dh x.hi - dH) = 0)).resolve_left hp.ne')
  have e2 : dh x.lo = dL := by
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ))
    have hg : HasDerivAt g ((1 - p) * dh x.lo - (1 - p) * dL) 0 := by
      have := (((hasDerivAt_line (hd _ hx.2) 1).const_mul (1 - p)).const_add (p * M.h x.hi)).add
        ((((hasDerivAt_line d2 (-(1 / M.δ))).const_mul (1 - p)).const_add (p * C YH)).const_mul M.δ)
      refine this.congr_deriv ?_
      field_simp; ring
    have hmin : IsLocalMin g 0 := by
      filter_upwards [eventually_mem_levels hx.2 1, hD n2] with ε k1 k2
      have e : x.lo + ε * 1 + M.δ * (YL + ε * -(1 / M.δ)) = x.lo + M.δ * YL := by field_simp; ring
      have := (hB ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ)) ⟨⟨a1.1, k1⟩, ⟨a2.1, k2⟩, by
        simp only; rw [e]; exact a3⟩).2
      have e' : M.choiceValue ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ)) = U := by
        rw [← a4]; simp only [choiceValue]; rw [e]
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - p) * (dh x.lo - dL) = 0)).resolve_left
      hq.ne')
  -- both marginal costs increase strictly
  have m1 : ∀ {s t}, s ∈ interior M.levels → t ∈ interior M.levels → s < t → dh s < dh t :=
    fun hs ht hst => Utility.deriv_lt_of_strictConvex hh (interior_subset hs) (interior_subset ht)
      hst (hd _ hs) (hd _ ht)
  have mem : x.lo < x.hi ∧ YL < YH := by
    rcases lt_trichotomy YL YH with h | h | h
    · have h3 := Utility.deriv_lt_of_strictConvex hC a2.2 a2.1 h d2 d1
      refine ⟨?_, h⟩
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h4 | h4
      · rw [h4] at e1; linarith
      · have := m1 hx.1 hx.2 h4; linarith
    · have h4 : dH = dL := d1.unique (h ▸ d2)
      have h5 : x.hi = x.lo := by
        rcases lt_trichotomy x.hi x.lo with h6 | h6 | h6
        · have := m1 hx.1 hx.2 h6; linarith
        · exact h6
        · have := m1 hx.2 hx.1 h6; linarith
      rw [h, h5] at a3
      linarith [M.B.spread_pos]
    · have h3 := Utility.deriv_lt_of_strictConvex hC a2.1 a2.2 h d1 d2
      have h5 : x.hi ≤ x.lo := by
        by_contra hcon
        have := m1 hx.2 hx.1 (not_le.1 hcon); linarith
      have := mul_lt_mul_of_pos_left h hδ
      linarith [M.B.spread_pos]
  have hlam := m1 hx.2 hx.1 mem.1
  -- a slack incentive constraint would allow less risk
  have hbind : (x.hi + M.δ * YH) - (x.lo + M.δ * YL) = M.B.psi / M.B.dp := by
    by_contra hne
    have hlt := lt_of_le_of_ne a3 (Ne.symm hne)
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL
    have hg : HasDerivAt g (p * (1 - p) * (dh x.lo - dh x.hi)) 0 := by
      have := (((hasDerivAt_line (hd _ hx.1) (-(1 - p))).const_mul p).add
        ((hasDerivAt_line (hd _ hx.2) p).const_mul (1 - p))).add_const
          (M.δ * (p * C YH + (1 - p) * C YL))
      refine this.congr_deriv ?_
      ring
    have hmin : IsLocalMin g 0 := by
      have hc : ContinuousAt (fun ε : ℝ => (x.hi + ε * -(1 - p) + M.δ * YH) -
          (x.lo + ε * p + M.δ * YL)) 0 := by fun_prop
      filter_upwards [eventually_mem_levels hx.1 (-(1 - p)), eventually_mem_levels hx.2 p,
        hc.eventually (lt_mem_nhds (by simpa using hlt))] with ε k1 k2 k3
      have := (hB ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL ⟨⟨k1, k2⟩, a2, k3.le⟩).2
      have e' : M.choiceValue ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL = U := by
        rw [← a4]; simp only [choiceValue, p]; ring
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    have := mul_pos (mul_pos hp hq) (sub_pos.2 hlam)
    linarith
  have emu : mu = p * dh x.hi + (1 - p) * dh x.lo := rfl
  refine ⟨dH, dL, ⟨d0, d1, d2⟩, ⟨mul_pos (mul_pos hp hq) (sub_pos.2 hlam),
    fun hpos =>
    add_pos (mul_pos hp (hpos _ hx.1)) (mul_pos hq (hpos _ hx.2))⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_,
    hbind, mem⟩
  · rw [← e1, emu]; ring
  · rw [← e2, emu]; ring
  · rw [emu]; ring
  · rw [emu]; ring
  · rw [← e1, ← e2, emu]
  · rw [← e1, ← e2]

end LongRun

/-- **An instance of the dynamic program.** In the quadratic model with every real promise, the
least cost `quadCost` is strictly convex, satisfies the Bellman inequality and is attained at every
promise by the policy (8.69)-(8.72), whose levels are interior. -/
theorem equation_8_59_8_66_quadratic {B : Binary} {r δ : ℝ} (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    StrictConvexOn ℝ Set.univ (quadCost B r δ) ∧
      (quadRun B r δ hr h0 h1).BellmanBound Set.univ (quadCost B r δ) ∧
      ∀ U, (quadRun B r δ hr h0 h1).Attains Set.univ (quadCost B r δ) U (optimalLevels B δ U)
        (U + shock B true) (U + shock B false) := by
  have h1' := sub_pos.2 h1
  have hq := sub_pos.2 B.p1_lt_one
  have hp := B.p1_pos
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩,
    fun x YH YL hx => ⟨Set.mem_univ _, ?_⟩,
    fun U => ⟨⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩, ?_, ?_⟩⟩
  · have hb' : b = 1 - a := by linarith
    have e : a * quadCost B r δ x + b * quadCost B r δ y - quadCost B r δ (a * x + b * y) =
        r * (1 - δ) / 2 * (a * b) * (x - y) ^ 2 := by
      subst hb'; unfold quadCost; ring
    have := mul_pos (mul_pos (half_pos (mul_pos hr h1')) (mul_pos ha hb))
      (pow_two_pos_of_ne_zero (sub_ne_zero.2 hxy))
    simp only [smul_eq_mul]
    linarith
  · have b := quad_bellman (B := B) (r := r) h1 (x := x) (YH := YH) (YL := YL) rfl
    have hic : B.psi / B.dp ≤ (x.hi + δ * YH) - (x.lo + δ * YL) := hx.2.2
    set W := B.p1 * (x.hi + δ * YH) + (1 - B.p1) * (x.lo + δ * YL) - B.psi
    change quadCost B r δ W ≤ (x.map fun u => u + r * u ^ 2 / 2).mean B.p1 +
      δ * (B.p1 * quadCost B r δ YH + (1 - B.p1) * quadCost B r δ YL)
    rw [b]
    have k1 := mul_nonneg (half_pos hr).le (add_nonneg
      (mul_nonneg hp.le (sq_nonneg (x.hi - (optimalLevels B δ W).hi)))
      (mul_nonneg hq.le (sq_nonneg (x.lo - (optimalLevels B δ W).lo))))
    have k2 := mul_nonneg (half_pos (mul_pos h0 (mul_pos hr h1'))).le (add_nonneg
      (mul_nonneg hp.le (sq_nonneg (YH - (W + shock B true))))
      (mul_nonneg hq.le (sq_nonneg (YL - (W + shock B false)))))
    have k3 := mul_nonneg (mul_pos (mul_pos (mul_pos hr h1') (mul_pos hp hq)) B.spread_pos).le
      (sub_nonneg.2 hic)
    linarith
  · exact (optimalLevels_spec (B := B) (δ := δ) U).2.ge
  · exact (optimalLevels_spec (B := B) (δ := δ) U).1.symm
  · obtain ⟨s1, s2⟩ := optimalLevels_spec (B := B) (δ := δ) U
    have b := quad_bellman (B := B) (r := r) h1 s1
    rw [s2] at b
    refine Eq.trans ?_ b.symm
    ring

end Incentives.FullCommitment
