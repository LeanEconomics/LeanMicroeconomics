/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.RationingTiming
import TIOShortRunPriceCompetition.CournotLimit
import TIOShortRunPriceCompetition.ConcentrationIndices
import MWGMarketPower.Entry
import MWGMarketPower.RepeatedBertrand
import MWGMarketPower.EntryDeterrence

/-!
# Review Exercises 20-26 (first tag [5])

Tirole, *The Theory of Industrial Organization*, Review Exercises, pp. 466-467.

* Review Exercise 20: with a concave, strictly decreasing inverse demand and convex costs, every
  Cournot best-response selection `Rᵢ` is nonincreasing and `qⱼ ↦ Rᵢ(qⱼ) + qⱼ` nondecreasing, so
  the slope of `Rᵢ` lies in `[−1, 0]` (`review_exercise_20`; no differentiability needed).
* Review Exercise 22: `P(Q) = Q^{−1/ε}`, `ε > 1`, `n` firms with cost `c > 0`. (i) the symmetric
  profile `q = Q/n`, `Q = P^{−ε}`, `P = cnε/(nε − 1)`, is a Cournot equilibrium (best responses
  verified globally by the mean value theorem) and the only symmetric one; (ii) equilibrium
  profit `cQ/(n(nε − 1))` is strictly decreasing in `c`; (iii) for `n = 2`, `Π¹₁₂ > 0` iff
  `q₂ < q₁/ε` (`Π¹₁₂ = 0` at `q₂ = q₁/ε`: correction).
* Review Exercise 23: (i) Bertrand: price `c` (`claim_5_5_f`); (ii) Nash-reversion collusion
  (MWG's `exercise_12_D_2_corrected`).
* Review Exercise 24: (i) linear Cournot with free entry (real `n`): `q(n) = (a − c)/((n + 1)b)`,
  `(n^c + 1)² = (n* + 1)³ = (a − c)²/(bf)`, too much entry when `(a − c)²/(bf) > 1`;
  (ii) Mankiw–Whinston (real `n`): profit per firm decreasing, `W'(n^c) < 0`, `n* < n^c`;
  (iii) integer version `n^c ≥ n* − 1` (MWG's `proposition_12_E_1`) and a homogeneous-good
  (Bertrand) industry with `n^c = 1 < 2 = n*`.
* Review Exercise 25: Kreps–Scheinkman with the unit step demand `D(p) = 1` for `p ≤ 1`
  (`reStepD`): the reduced-form gross profits `reKSGross` for all capacities, each achieved by an
  explicit price equilibrium (`review_exercise_25_reduced`; the mixed one is
  `review_exercise_25_mixed`), unique payoffs in the pure region (`review_exercise_25_pure`)
  and in every region (`review_exercise_25_unique` for the mixed region, a Lemma 3 analogue via
  `re25_bottom` and `re25_top`; `review_exercise_25_payoffs` for all capacities);
  for a capacity cost `c₀ ∈ (0, 1)` the capacity equilibria are exactly the pairs with
  `q̄₁ + q̄₂ = 1` and `(1 − c₀)q̄ⱼ ≤ q̄ᵢ` (`review_exercise_25_capacity`), a subset of the Cournot
  equilibria `q̄₁ + q̄₂ = 1` (`review_exercise_25_cournot`, `review_exercise_25`); the same
  holds for any selection of price equilibria (`review_exercise_25_capacity_all`).
* Review Exercises 21, 26 and 23(ii) are verbal (rows in the source map).

Departures: `P` strictly decreasing in 20; strict inequality in 22(iii); `c₀ ∈ (0, 1)` in 25,
where the capacity equilibria are a proper subset of the Cournot equilibria.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MeasureTheory Filter Topology

/-! ### Review Exercise 20 (p. 466) -/

/-- Strictly decreasing differences: with `P` concave and strictly decreasing on `[0, ∞)`,
for `0 ≤ y < y'` and `0 ≤ b < b'`, `Π(y', b') − Π(y, b') < Π(y', b) − Π(y, b)`. -/
theorem re_decreasing_differences {P C : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) {y y' b b' : ℝ} (hy : 0 ≤ y) (hyy : y < y')
    (hb : 0 ≤ b) (hbb : b < b') :
    courProfit P C y' b' - courProfit P C y b' < courProfit P C y' b - courProfit P C y b := by
  have hinc := appendixB_concave_increment hPc (show 0 ≤ y + b by linarith)
    (show y + b ≤ y' + b by linarith) (show 0 ≤ b' - b by linarith)
  have e1 : y' + b + (b' - b) = y' + b' := by ring
  have e2 : y + b + (b' - b) = y + b' := by ring
  rw [e1, e2] at hinc
  have hneg : P (y' + b') < P (y' + b) :=
    hPd (show (0 : ℝ) ≤ y' + b by linarith) (show (0 : ℝ) ≤ y' + b' by linarith) (by linarith)
  unfold courProfit
  nlinarith [mul_le_mul_of_nonneg_left hinc hy]

/-- With `P` concave and strictly decreasing on `[0, ∞)`, every best-response selection is
nonincreasing on `[0, ∞)` (no assumption on costs). -/
theorem re_br_antitone {P C R : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    AntitoneOn R (Set.Ici 0) := by
  intro b hb b' hb' hbb'
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hbb' with h | h
  · subst h; exact lt_irrefl _ hlt
  have h1 := (hR b hb).2 (R b') (hR b' hb').1
  have h2 := (hR b' hb').2 (R b) (hR b hb).1
  have := re_decreasing_differences (C := C) hPc hPd (hR b hb).1 hlt hb h
  linarith

/-- **Review Exercise 20** (Tirole, p. 466). Duopoly with a concave (and strictly decreasing)
inverse demand `P` and convex costs `C`, static Cournot game. Every best-response selection
`Rᵢ(qⱼ)` (a best response for each `qⱼ ≥ 0`) is monotonic (nonincreasing) in `qⱼ`, and its slope
is between `−1` and `0`: for `0 ≤ q ≤ q'`, `−(q' − q) ≤ R(q') − R(q) ≤ 0`, and wherever `R` is
differentiable at `q ≥ 0`, `−1 ≤ R'(q) ≤ 0`. The lower bound is `claim_5_7_f` (convex costs);
the upper bound is `re_br_antitone` (concave demand). -/
theorem review_exercise_20 {P C R : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) (hC : ConvexOn ℝ (Set.Ici 0) C)
    (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    AntitoneOn R (Set.Ici 0) ∧ MonotoneOn (fun q => R q + q) (Set.Ici 0) ∧
      (∀ q q', 0 ≤ q → q ≤ q' → -(q' - q) ≤ R q' - R q ∧ R q' - R q ≤ 0) ∧
      ∀ q R', 0 ≤ q → HasDerivAt R R' q → -1 ≤ R' ∧ R' ≤ 0 := by
  have hA := re_br_antitone hPc hPd hR
  have hM := (claim_5_7_f hPd hC hR).1
  refine ⟨hA, hM, fun q q' hq hqq => ⟨?_, ?_⟩, fun q R' hq hd => ?_⟩
  · have := hM (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hqq)) hqq
    simp only at this
    linarith
  · have := hA (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hqq)) hqq
    linarith
  · have hacc : AccPt q (𝓟 (Set.Ioi q)) := by
      rw [accPt_principal_iff_nhdsWithin,
        Set.sdiff_singleton_eq_self (show q ∉ Set.Ioi q from lt_irrefl q)]
      infer_instance
    have hsub : Set.Ioi q ⊆ Set.Ici 0 := fun x hx => hq.trans (le_of_lt hx)
    have h1 := (hd.add (hasDerivAt_id q)).hasDerivWithinAt.nonneg_of_monotoneOn hacc
      (hM.mono hsub)
    have h2 := hd.hasDerivWithinAt.nonpos_of_antitoneOn hacc (hA.mono hsub)
    exact ⟨by linarith, h2⟩

/-- **Review Exercise 20, instance**: `P(Q) = 1 − Q` (concave, strictly decreasing), `C(q) = cq`
(convex), and the best response `R(q) = max{0, (1 − q − c)/2}` (`claim_5_4_i`) satisfy every
hypothesis of `review_exercise_20`. -/
theorem review_exercise_20_instance (c : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun Q : ℝ => 1 - Q) ∧ StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun z : ℝ => c * z) ∧
      ∀ q, 0 ≤ q → IsCourBR (fun Q => 1 - Q) (fun z => c * z) q (max 0 ((1 - q - c) / 2)) := by
  refine ⟨?_, fun x _ y _ h => by simp only; linarith, ?_, fun q hq => (claim_5_4_i c hq).1⟩
  · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination hab)
  · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)

/-! ### Review Exercise 22 (p. 466) -/

/-- The constant-elasticity inverse demand `P(Q) = Q^{−1/ε}` (Review Exercise 22). -/
noncomputable def reIsoP (ε Q : ℝ) : ℝ := Q ^ (-(1 / ε))

/-- The Cournot price `P = cnε/(nε − 1)` with `n` firms. -/
noncomputable def reIsoPrice (ε c : ℝ) (n : ℕ) : ℝ := c * n * ε / (n * ε - 1)

/-- The Cournot aggregate output `Q = P^{−ε}`. -/
noncomputable def reIsoQ (ε c : ℝ) (n : ℕ) : ℝ := reIsoPrice ε c n ^ (-ε)

/-- The derivative of `h(s) = s^{−a}(s − B) − c(s − B)` (profit of a firm whose rivals produce
`B`, as a function of aggregate output `s`). -/
theorem re22_hasDeriv {a B c s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => s ^ (-a) * (s - B) - c * (s - B))
      ((1 - a) * s ^ (-a) + a * B * (s ^ (-a) / s) - c) s := by
  have h1 := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s - B) 1 s := (hasDerivAt_id s).sub_const B
  refine ((h1.mul h2).sub (h2.const_mul c)).congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne']
  field_simp
  ring

/-- `d(s) = (1 − a)s^{−a} + aBs^{−a}/s − c` is nonincreasing on `(0, ∞)`. -/
theorem re22_deriv_anti {a B c x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hB : 0 ≤ B) (hx : 0 < x)
    (hxy : x ≤ y) :
    (1 - a) * y ^ (-a) + a * B * (y ^ (-a) / y) - c ≤
      (1 - a) * x ^ (-a) + a * B * (x ^ (-a) / x) - c := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have e1 : y ^ (-a) ≤ x ^ (-a) := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have e2 : y ^ (-a) / y ≤ x ^ (-a) / x :=
    div_le_div₀ (Real.rpow_nonneg hx.le _) e1 hx hxy
  have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 - a by linarith)
  have := mul_le_mul_of_nonneg_left e2 (mul_nonneg ha0 hB)
  linarith

/-- The best response in the constant-elasticity model: if `Q > 0` satisfies the first-order
condition `d(Q) = 0` (rivals' output `B ≥ 0`, `0 < a = 1/ε < 1`), then `y = Q − B` maximises
`P(y + B)y − cy` over all `y ≥ 0`. Proved by the mean value theorem (the derivative is
decreasing); no global concavity assumption is used. -/
theorem re22_br {a B c Q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) (hQ : 0 < Q)
    (hfoc : (1 - a) * Q ^ (-a) + a * B * (Q ^ (-a) / Q) - c = 0) {y : ℝ} (hy : 0 ≤ y) :
    (y + B) ^ (-a) * y - c * y ≤ Q ^ (-a) * (Q - B) - c * (Q - B) := by
  set h : ℝ → ℝ := fun s => s ^ (-a) * (s - B) - c * (s - B) with hh
  set d : ℝ → ℝ := fun s => (1 - a) * s ^ (-a) + a * B * (s ^ (-a) / s) - c with hd
  have hder : ∀ s, 0 < s → HasDerivAt h (d s) s := fun s hs => re22_hasDeriv hs
  have hdQ : d Q = 0 := hfoc
  have hlhs : (y + B) ^ (-a) * y - c * y = h (y + B) := by simp only [hh]; ring
  have hrhs : Q ^ (-a) * (Q - B) - c * (Q - B) = h Q := rfl
  rw [hlhs, hrhs]
  rcases eq_or_lt_of_le (add_nonneg hy hB) with h0 | hpos
  · -- `y = B = 0`
    have hy0 : y = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [← h0]
    simp only [hh, hB0, sub_zero, mul_zero, zero_mul, mul_zero] at hfoc ⊢
    have hQa : 0 < Q ^ (-a) := Real.rpow_pos_of_pos hQ _
    have hc : c = (1 - a) * Q ^ (-a) := by linarith
    rw [hc]
    nlinarith [mul_pos ha0 (mul_pos hQa hQ)]
  set s := y + B
  have hcont : ∀ u v : ℝ, 0 < u → ContinuousOn h (Set.Icc u v) := fun u v hu x hx =>
    (hder x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
  rcases lt_trichotomy s Q with hsQ | hsQ | hsQ
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope h d hsQ (hcont s Q hpos)
      (fun x hx => hder x (hpos.trans hx.1))
    have hdξ : 0 ≤ d ξ := by
      rw [← hdQ]; exact re22_deriv_anti ha0.le ha1.le hB (hpos.trans hξ.1) hξ.2.le
    rw [hξd] at hdξ
    have := (div_nonneg_iff.1 hdξ)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · rw [hsQ]
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope h d hsQ (hcont Q s hQ)
      (fun x hx => hder x (hQ.trans hx.1))
    have hdξ : d ξ ≤ 0 := by
      rw [← hdQ]; exact re22_deriv_anti ha0.le ha1.le hB hQ hξ.1.le
    rw [hξd, div_nonpos_iff] at hdξ
    rcases hdξ with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith

theorem re22_price_pos {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < reIsoPrice ε c n ∧ 0 < (n : ℝ) * ε - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) * ε - 1 := by nlinarith
  exact ⟨div_pos (by positivity) h1, h1⟩

/-- `P(Q) = Q^{−1/ε}` at `Q = P^{−ε}` is `P`. -/
theorem re22_P_Q {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) : reIsoP ε (p ^ (-ε)) = p := by
  unfold reIsoP
  rw [← Real.rpow_mul hp.le, show -ε * -(1 / ε) = 1 by field_simp, Real.rpow_one]

/-- **Review Exercise 22 (i)** (Tirole, p. 466). With `P(Q) = Q^{−1/ε}` (`ε > 1`), `n ≥ 1`
firms and constant marginal cost `c > 0`, the symmetric profile in which each firm produces
`q = Q/n`, with `Q = P^{−ε}` and `P = cnε/(nε − 1)`, is a Cournot equilibrium (MWG's
`IsCournotNE`: every firm's quantity is a best response among all `y ≥ 0`, verified globally by
`re22_br`), the market price is `P(Q) = cnε/(nε − 1)`, and it is the only symmetric Cournot
equilibrium. -/
theorem review_exercise_22_i {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    reIsoP ε (reIsoQ ε c n) = reIsoPrice ε c n ∧
      IsCournotNE (reIsoP ε) c (fun _ : Fin n => reIsoQ ε c n / n) ∧
      ∀ x, IsCournotNE (reIsoP ε) c (fun _ : Fin n => x) → x = reIsoQ ε c n / n := by
  obtain ⟨hp, hnε⟩ := re22_price_pos hε hc hn
  have hε0 : 0 < ε := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p := reIsoPrice ε c n with hpdef
  set Q := reIsoQ ε c n with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hp _
  have hPQ : reIsoP ε Q = p := re22_P_Q hε0 hp
  have ha0 : 0 < 1 / ε := by positivity
  have ha1 : 1 / ε < 1 := by rw [div_lt_one hε0]; exact hε
  have hsum : ∀ x : ℝ, ∑ _k : Fin n, x = n * x := fun x => by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hPQ, ⟨fun _ => div_nonneg hQ.le hn0.le, fun j y hy => ?_⟩, fun x hx => ?_⟩
  · unfold cournotProfit
    rw [sum_update_eq, Function.update_self, hsum, mul_div_cancel₀ _ hn0.ne']
    have hB : 0 ≤ Q - Q / n := by
      rw [sub_nonneg]; exact div_le_self hQ.le (by exact_mod_cast hn)
    have hfoc : (1 - 1 / ε) * Q ^ (-(1 / ε)) + 1 / ε * (Q - Q / n) * (Q ^ (-(1 / ε)) / Q) - c
        = 0 := by
      have : Q ^ (-(1 / ε)) = p := hPQ
      have key : p * (n * ε - 1) = c * n * ε := by
        rw [hpdef, reIsoPrice]; field_simp
      rw [this]
      field_simp
      linear_combination key
    have := re22_br ha0 ha1 hB hQ hfoc hy
    have e : Q - (Q - Q / n) = Q / n := by ring
    rw [e] at this
    unfold reIsoP
    linarith
  · obtain ⟨hx0, hbr⟩ := hx
    have hx0' : 0 ≤ x := hx0 ⟨0, hn⟩
    set j : Fin n := ⟨0, hn⟩
    have hdev : ∀ y, 0 ≤ y →
        reIsoP ε (y + (n * x - x)) * y - c * y ≤ reIsoP ε (x + (n * x - x)) * x - c * x := by
      intro y hy
      have := hbr j y hy
      unfold cournotProfit at this
      rw [sum_update_eq, Function.update_self, hsum] at this
      simpa [show x + (n * x - x) = n * x by ring] using this
    rcases eq_or_lt_of_le hx0' with h0 | hxpos
    · -- `x = 0` is not an equilibrium: a small output earns a positive profit
      exfalso
      subst h0
      have hy : 0 < (2 * c) ^ (-ε) := Real.rpow_pos_of_pos (by linarith) _
      have := hdev _ hy.le
      rw [show (2 * c) ^ (-ε) + ((n : ℝ) * 0 - 0) = (2 * c) ^ (-ε) by ring,
        re22_P_Q hε0 (by linarith)] at this
      nlinarith
    · set B := (n : ℝ) * x - x with hBdef
      have hB : 0 ≤ B := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hs : 0 < x + B := by linarith
      have hderiv : HasDerivAt (fun y => reIsoP ε (y + B) * y - c * y)
          ((1 - 1 / ε) * (x + B) ^ (-(1 / ε)) + 1 / ε * B * ((x + B) ^ (-(1 / ε)) / (x + B)) - c)
          x := by
        have := (re22_hasDeriv (a := 1 / ε) (B := B) (c := c) hs).comp_add_const x B
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only [reIsoP]
        ring
      have hmax : IsLocalMax (fun y => reIsoP ε (y + B) * y - c * y) x := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        exact hdev y (le_of_lt hy)
      have hfoc := hmax.hasDerivAt_eq_zero hderiv
      have hsn : x + B = n * x := by rw [hBdef]; ring
      rw [hsn] at hfoc
      have hnx : 0 < (n : ℝ) * x := by positivity
      set t := ((n : ℝ) * x) ^ (-(1 / ε)) with ht
      have htp : t = p := by
        rw [hBdef] at hfoc
        rw [hpdef, reIsoPrice, eq_div_iff hnε.ne']
        field_simp at hfoc
        linear_combination hfoc
      have hsQ : (n : ℝ) * x = Q := by
        rw [hQdef, reIsoQ, ← hpdef, ← htp, ht, ← Real.rpow_mul hnx.le,
          show -(1 / ε) * -ε = 1 by field_simp, Real.rpow_one]
      rw [← hsQ]
      field_simp

/-- Each firm's profit in the Cournot equilibrium of Review Exercise 22. -/
noncomputable def reIsoProfit (ε c : ℝ) (n : ℕ) : ℝ :=
  reIsoP ε (reIsoQ ε c n) * (reIsoQ ε c n / n) - c * (reIsoQ ε c n / n)

/-- **Review Exercise 22 (ii)** (Tirole, p. 466). Each firm's equilibrium profit is
`cQ/(n(nε − 1)) = K c^{1−ε}` with `K = (k − 1)k^{−ε}/n > 0`, `k = nε/(nε − 1)`; since `ε > 1` it
strictly decreases when `c` goes up. -/
theorem review_exercise_22_ii {ε : ℝ} (hε : 1 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (∀ c, 0 < c → reIsoProfit ε c n = c * reIsoQ ε c n / (n * (n * ε - 1))) ∧
      (∀ c, 0 < c → reIsoProfit ε c n =
        (n * ε / (n * ε - 1) - 1) * (n * ε / (n * ε - 1)) ^ (-ε) / n * c ^ (1 - ε)) ∧
      StrictAntiOn (fun c => reIsoProfit ε c n) (Set.Ioi 0) := by
  have hε0 : 0 < ε := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : 0 < (n : ℝ) * ε - 1 := (re22_price_pos hε one_pos hn).2
  set k := (n : ℝ) * ε / (n * ε - 1) with hk
  have hk1 : 1 < k := by rw [hk, one_lt_div hnε]; linarith
  have hpk : ∀ c, reIsoPrice ε c n = k * c := fun c => by
    rw [reIsoPrice, hk]; field_simp
  have hform1 : ∀ c, 0 < c → reIsoProfit ε c n = c * reIsoQ ε c n / (n * (n * ε - 1)) := by
    intro c hc
    have hp := (re22_price_pos hε hc hn).1
    unfold reIsoProfit
    rw [reIsoQ, re22_P_Q hε0 hp, reIsoPrice]
    field_simp
    ring
  have hform : ∀ c, 0 < c → reIsoProfit ε c n = (k - 1) * k ^ (-ε) / n * c ^ (1 - ε) := by
    intro c hc
    have hp := (re22_price_pos hε hc hn).1
    unfold reIsoProfit
    rw [reIsoQ, re22_P_Q hε0 hp, hpk, Real.mul_rpow (by linarith) hc.le,
      show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hc, Real.rpow_one]
    field_simp
  refine ⟨hform1, hform, fun c hc c' hc' hcc => ?_⟩
  simp only
  rw [hform c hc, hform c' hc']
  have hK : 0 < (k - 1) * k ^ (-ε) / n :=
    div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) hn0
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hc hcc (by linarith)) hK

/-- `P'(Q) = −(1/ε)Q^{−1/ε − 1}`. -/
noncomputable def reIsoP' (ε Q : ℝ) : ℝ := -(1 / ε) * Q ^ (-(1 / ε) - 1)

/-- `P''(Q) = (1/ε)(1/ε + 1)Q^{−1/ε − 2}`. -/
noncomputable def reIsoP'' (ε Q : ℝ) : ℝ := -(1 / ε) * ((-(1 / ε) - 1) * Q ^ (-(1 / ε) - 1 - 1))

/-- **Review Exercise 22 (iii)** (Tirole, p. 466). Take `n = 2`. On `Q > 0`, `P'` and `P''` are
the derivatives of `P(Q) = Q^{−1/ε}`; the cross partial `Π¹₁₂ = P'(q₁ + q₂) + q₁P''(q₁ + q₂)`
is the derivative in `q₂` of firm 1's marginal profit `Π¹₁ = P − c + q₁P'` (`courMarg`). For
`q₁ > 0`, `q₂ ≥ 0`: `q₂` is a strategic complement for `q₁` (`Π¹₁₂ > 0`) iff `q₂ < q₁/ε`;
`Π¹₁₂ = 0` iff `q₂ = q₁/ε`, and `Π¹₁₂ ≥ 0` iff `0 ≤ q₂ ≤ q₁/ε` (the printed weak inequality
gives `Π¹₁₂ ≥ 0`, not `> 0`; see `review_exercise_22_iii_printed`). -/
theorem review_exercise_22_iii {ε c q₁ q₂ : ℝ} (hε : 1 < ε) (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    (∀ Q, 0 < Q → HasDerivAt (reIsoP ε) (reIsoP' ε Q) Q) ∧
      (∀ Q, 0 < Q → HasDerivAt (reIsoP' ε) (reIsoP'' ε Q) Q) ∧
      HasDerivAt (fun x => courMarg (reIsoP ε) (reIsoP' ε) (fun _ => c) q₁ x)
        (reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂)) q₂ ∧
      (0 < reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) ↔ q₂ < q₁ / ε) ∧
      (reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) = 0 ↔ q₂ = q₁ / ε) ∧
      (0 ≤ reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) ↔ q₂ ≤ q₁ / ε) := by
  have hε0 : 0 < ε := by linarith
  have hd1 : ∀ Q, 0 < Q → HasDerivAt (reIsoP ε) (reIsoP' ε Q) Q := fun Q hQ =>
    Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
  have hd2 : ∀ Q, 0 < Q → HasDerivAt (reIsoP' ε) (reIsoP'' ε Q) Q := fun Q hQ =>
    (Real.hasDerivAt_rpow_const (Or.inl hQ.ne')).const_mul _
  have hQ : 0 < q₁ + q₂ := by linarith
  refine ⟨hd1, hd2, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => q₁ + x) 1 q₂ := (hasDerivAt_id q₂).const_add q₁
    have hP := (hd1 _ hQ).comp q₂ h1
    have hP' := ((hd2 _ hQ).comp q₂ h1).const_mul q₁
    refine ((hP.sub_const c).add hP').congr_deriv (by ring)
  -- the sign: `Π¹₁₂ = (a t/Q)((a + 1)q₁ − Q)` with `a = 1/ε`, `t = Q^{−a−1} > 0`
  set Q := q₁ + q₂ with hQdef
  have ht : 0 < Q ^ (-(1 / ε) - 1) := Real.rpow_pos_of_pos hQ _
  have e : reIsoP' ε Q + q₁ * reIsoP'' ε Q =
      (1 / ε) * Q ^ (-(1 / ε) - 1) / Q * (q₁ / ε - q₂) := by
    unfold reIsoP' reIsoP''
    rw [Real.rpow_sub_one hQ.ne' (-(1 / ε) - 1), hQdef]
    field_simp
    ring
  have hpos : 0 < (1 / ε) * Q ^ (-(1 / ε) - 1) / Q := by positivity
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => mul_pos hpos (by linarith)⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => mul_nonneg hpos.le (by linarith)⟩⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (show q₁ / ε - q₂ ≤ 0 by linarith)]
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hpos.ne'
    · linarith
  · rw [h, sub_self, mul_zero]
  · by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg hpos (show q₁ / ε - q₂ < 0 by linarith)]

/-- **Review Exercise 22 (iii), the printed boundary** (Tirole, p. 466): at `q₂ = q₁/ε`, which
the printed condition `0 ≤ q₂ ≤ (1/ε)q₁` allows, `Π¹₁₂ = 0`, so `q₂` is not a strategic
complement in the strict sense `Π¹₁₂ > 0` (`StrategicComplements`); e.g. `ε = 2`, `q₁ = 2`,
`q₂ = 1`. -/
theorem review_exercise_22_iii_printed :
    reIsoP' 2 (2 + 1) + 2 * reIsoP'' 2 (2 + 1) = 0 :=
  (review_exercise_22_iii (c := 0) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1.2
    (by norm_num)

/-! ### Review Exercise 23 (p. 466) -/

/-- **Review Exercise 23 (i)** (Tirole, p. 466). Homogeneous good, `n ≥ 2` firms with constant
marginal cost `c`, simultaneous one-shot pricing: the price that prevails is `c` (the Bertrand
paradox): all firms pricing at `c` is a Nash equilibrium, in every Nash equilibrium the lowest
price is `c` and every firm earns zero. This is `claim_5_5_f` (for two firms also
`bertrand_paradox`). -/
theorem review_exercise_23_i {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar c : ℝ}
    (hx : IsBertrandDemand x pbar) (hc : 0 < c) (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (bertrandGame ι x c) (fun _ => c) ∧
      ∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium (bertrandGame ι x c) p →
        (∃ j, (∀ k, p j ≤ p k) ∧ p j = c) ∧ ∀ k, bertrandProfit x c p k = 0 :=
  claim_5_5_f hx hc hxc h2

/-- **Review Exercise 23 (ii)** (Tirole, p. 466), one precise theory of tacit collusion: when the
firms meet infinitely often with discount factor `δ`, repeated choice of a price `p ∈ (c, pᵐ]`
(with `(a − c)x(a)` nondecreasing on `[0, p]`) is sustained by Nash-reversion (grim-trigger)
strategies iff `δ ≥ (n − 1)/n`, a threshold increasing in `n`. MWG's
`exercise_12_D_2_corrected`; the rest of the question (theories of repeated interaction, the
stylised facts) is verbal and belongs to Chapter 6. -/
theorem review_exercise_23_ii {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar δ : ℝ}
    (hx : IsBertrandDemand x pbar) (cc p : Set.Ici (0 : ℝ)) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h2 : 2 ≤ Fintype.card ι) (hpc : (cc : ℝ) < p) (hxp : 0 < x p)
    (hmono : MonotoneOn (fun a : ℝ => (a - cc) * x a) (Set.Icc 0 p)) :
    (IsRepeatedSPNE (bertrandStage (ι := ι) x cc) δ
        (nashReversion (fun _ => constPrice ι p) (constPrice ι cc)) ↔
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι ≤ δ) ∧
    StrictMono (fun J : ℕ => ((J : ℝ) + 1 - 1) / ((J : ℝ) + 1)) :=
  exercise_12_D_2_corrected hx cc p hpbar hδ0 hδ1 h2 hpc hxp hmono

/-! ### Review Exercise 24 (pp. 466-467) -/

/-- Per-firm Cournot output with `n` (real) firms, `P(Q) = a − bQ`, `C(q) = cq`. -/
noncomputable def reCQ (a b c n : ℝ) : ℝ := (a - c) / ((n + 1) * b)

/-- Social welfare with `n` (real) firms: `∫₀^{nq(n)} P − nC(q(n)) − nf`. -/
noncomputable def reCW (a b c f n : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..n * reCQ a b c n, (a - b * x)) - n * (c * reCQ a b c n) - n * f

/-- **Review Exercise 24 (i), the Cournot output** (Tirole, p. 466). With `P(Q) = a − bQ`,
`C(q) = cq`: for every real `n ≥ 0`, the symmetric first-order condition
`P(nq) − c + qP'(nq) = 0` holds iff `q = q(n) = (a − c)/((n + 1)b)`; for every integer `n ≥ 1`
this symmetric profile is the (unique) Cournot equilibrium (MWG's `exercise_12_C_7`). -/
theorem review_exercise_24_i {a b c : ℝ} (hac : c < a) (hb : 0 < b) :
    (∀ n q : ℝ, 0 ≤ n → (a - b * (n * q) - c + q * (-b) = 0 ↔ q = reCQ a b c n)) ∧
      ∀ n : ℕ, 1 ≤ n → IsCournotNE (fun z => a - b * z) c (fun _ : Fin n => reCQ a b c n) ∧
        ∀ q, IsCournotNE (fun z => a - b * z) c q → q = fun _ : Fin n => reCQ a b c n := by
  refine ⟨fun n q hn => ?_, fun n hn => ?_⟩
  · have hpos : 0 < (n + 1) * b := by positivity
    rw [reCQ, eq_div_iff hpos.ne']
    constructor <;> intro h <;> linarith
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e : (fun _ : Fin n => (a - c) / (b * (Fintype.card (Fin n) + 1))) =
        fun _ : Fin n => reCQ a b c n := by
      funext; rw [Fintype.card_fin, reCQ, mul_comm]
    obtain ⟨h1, h2, -⟩ := exercise_12_C_7 (ι := Fin n) hac hb
    rw [e] at h1 h2
    exact ⟨h1, h2⟩

/-- **Review Exercise 24 (i), free entry** (Tirole, p. 466). Per-firm Cournot profit with `n`
firms is `(P(nq(n)) − c)q(n) = (a − c)²/(b(n + 1)²)`, so the free-entry number `n^c ≥ 0`
(profit equal to the entry cost `f`) satisfies `(n^c + 1)² = (a − c)²/(bf)`. -/
theorem review_exercise_24_i_entry {a b c f : ℝ} (hb : 0 < b) (hf : 0 < f) {n : ℝ}
    (hn : 0 ≤ n) :
    (a - b * (n * reCQ a b c n) - c) * reCQ a b c n = (a - c) ^ 2 / (b * (n + 1) ^ 2) ∧
      ((a - b * (n * reCQ a b c n) - c) * reCQ a b c n = f ↔
        (n + 1) ^ 2 = (a - c) ^ 2 / (b * f)) := by
  have hn1 : 0 < n + 1 := by linarith
  have e : (a - b * (n * reCQ a b c n) - c) * reCQ a b c n = (a - c) ^ 2 / (b * (n + 1) ^ 2) := by
    unfold reCQ; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e, div_eq_iff (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The welfare function of the linear Cournot model with `n > −1` real firms:
`W(n) = ((a − c)²/(2b))(1 − 1/(n + 1)²) − nf`. -/
theorem re24_welfare {a b c f n : ℝ} (hb : 0 < b) (hn : -1 < n) :
    reCW a b c f n = (a - c) ^ 2 / (2 * b) * (1 - 1 / (n + 1) ^ 2) - n * f := by
  have hn1 : n + 1 ≠ 0 := by linarith
  unfold reCW
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ => b * s).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul, reCQ]
  field_simp
  ring

/-- **Review Exercise 24 (i), the constrained optimum** (Tirole, p. 466). For `n > −1`,
`W'(n) = (a − c)²/(b(n + 1)³) − f`, which vanishes iff `(n + 1)³ = (a − c)²/(bf)`; and if
`(n* + 1)³ = (a − c)²/(bf)` with `n* > 0`, then `n*` maximises `W` over all real `n ≥ 0`
(via MWG's `example_12_E_3_aux`). -/
theorem review_exercise_24_i_optimum {a b c f : ℝ} (hb : 0 < b) (hf : 0 < f) :
    (∀ n, -1 < n → HasDerivAt (reCW a b c f) ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f) n) ∧
      (∀ n, -1 < n → ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f = 0 ↔
        (n + 1) ^ 3 = (a - c) ^ 2 / (b * f))) ∧
      ∀ ns, 0 < ns → (ns + 1) ^ 3 = (a - c) ^ 2 / (b * f) →
        ∀ n, 0 ≤ n → reCW a b c f n ≤ reCW a b c f ns := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun ns hns hK n hn => ?_⟩
  · have hn1 : n + 1 ≠ 0 := by linarith
    have hd : HasDerivAt (fun n : ℝ => (a - c) ^ 2 / (2 * b) * (1 - 1 / (n + 1) ^ 2) - n * f)
        ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f) n := by
      have h1 : HasDerivAt (fun m : ℝ => (m + 1) ^ 2) (2 * (n + 1)) n := by
        have := ((hasDerivAt_id n).add_const 1).fun_pow 2
        simpa using this
      have h2 : HasDerivAt (fun m : ℝ => 1 / (m + 1) ^ 2) (-(2 * (n + 1)) / ((n + 1) ^ 2) ^ 2)
          n := by
        simpa [one_div] using h1.fun_inv (pow_ne_zero 2 hn1)
      have h3 := ((h2.const_sub 1).const_mul ((a - c) ^ 2 / (2 * b))).sub
        ((hasDerivAt_id n).mul_const f)
      refine h3.congr_deriv ?_
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hn] with m hm
    exact re24_welfare hb hm
  · have hn1 : 0 < n + 1 := by linarith
    rw [sub_eq_zero, div_eq_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [re24_welfare hb (by linarith), re24_welfare hb (by linarith)]
    have hA : (a - c) ^ 2 / b = (ns + 1) ^ 3 * f := by
      rw [hK]; field_simp
    have aux := example_12_E_3_aux ((ns + 1) ^ 3) n hn ns hns rfl
    have e : ∀ m : ℝ, -1 < m → (a - c) ^ 2 / (2 * b) * (1 - 1 / (m + 1) ^ 2) - m * f =
        f * ((ns + 1) ^ 3 * ((m ^ 2 + 2 * m) / (2 * (m + 1) ^ 2)) - m) := by
      intro m hm
      have hm1 : m + 1 ≠ 0 := by linarith
      rw [show (a - c) ^ 2 / (2 * b) = (a - c) ^ 2 / b / 2 by ring, hA]
      field_simp
      ring
    rw [e n (by linarith), e ns (by linarith)]
    exact mul_le_mul_of_nonneg_left aux hf.le

/-- **Review Exercise 24 (i), too much entry** (Tirole, p. 467). If `(n^c + 1)² = (n* + 1)³ =
(a − c)²/(bf) > 1` (with `n^c, n* > −1`), then `n^c > n*`: free entry yields socially too much
entry. -/
theorem review_exercise_24_i_excess {a b c f nc ns : ℝ} (hnc : -1 < nc) (hns : -1 < ns)
    (hc : (nc + 1) ^ 2 = (a - c) ^ 2 / (b * f)) (hs : (ns + 1) ^ 3 = (a - c) ^ 2 / (b * f))
    (hK : 1 < (a - c) ^ 2 / (b * f)) : ns < nc := by
  set x := nc + 1
  set y := ns + 1
  have hx : 0 < x := by simp only [x]; linarith
  have hy : 0 < y := by simp only [y]; linarith
  have hy1 : 1 < y := by
    by_contra h
    push Not at h
    have : y ^ 3 ≤ 1 := pow_le_one₀ hy.le h
    linarith
  have hxy : y ^ 2 < x ^ 2 := by nlinarith [pow_pos hy 2]
  have : y < x := by nlinarith
  simp only [x, y] at this
  linarith

/-- Per-firm profit `π(n) = P(nq(n))q(n) − C(q(n))` with `n` (real) firms. -/
noncomputable def reMWProfit (P C q : ℝ → ℝ) (n : ℝ) : ℝ := P (n * q n) * q n - C (q n)

/-- Social welfare `W(n) = ∫₀^{Q(n)} P(x)dx − nC(q(n)) − nf`, `Q(n) = nq(n)`. -/
noncomputable def reMWWelfare (P C q : ℝ → ℝ) (f n : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..n * q n, P x) - n * C (q n) - n * f

/-- **Review Exercise 24 (ii)** (Tirole, p. 467; Mankiw–Whinston). Real numbers of firms
`n > 0`; `P` differentiable and nonincreasing (`P' ≤ 0`), `C` differentiable, the symmetric
per-firm output `q(n) ≥ 0` differentiable, with A1 `Q'(n) = q + nq' > 0`, A2 `q' < 0`
(business stealing) and A3 `P(Q(n)) − C'(q(n)) > 0` (market power). Then (a) profit per firm
strictly decreases with `n`; (b) `W'(n) = [π(n) − f] + n(P − C')q'(n)`; (c) at the free-entry
number `n^c` (`π(n^c) = f`), `W'(n^c) < 0`; (d) every maximiser `n*` of `W` over `n > 0`
satisfies `n* < n^c`. -/
theorem review_exercise_24_ii {P P' C C' q q' : ℝ → ℝ} {f : ℝ}
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hP'0 : ∀ Q, P' Q ≤ 0) (hC : ∀ y, HasDerivAt C (C' y) y)
    (hq : ∀ n, 0 < n → HasDerivAt q (q' n) n) (hq0 : ∀ n, 0 < n → 0 ≤ q n)
    (hA1 : ∀ n, 0 < n → 0 < q n + n * q' n) (hA2 : ∀ n, 0 < n → q' n < 0)
    (hA3 : ∀ n, 0 < n → C' (q n) < P (n * q n)) :
    StrictAntiOn (reMWProfit P C q) (Set.Ioi 0) ∧
      (∀ n, 0 < n → HasDerivAt (reMWWelfare P C q f)
        (reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n) n) ∧
      ∀ nc, 0 < nc → reMWProfit P C q nc = f →
        reMWProfit P C q nc - f + nc * (P (nc * q nc) - C' (q nc)) * q' nc < 0 ∧
        ∀ ns, 0 < ns → (∀ n, 0 < n → reMWWelfare P C q f n ≤ reMWWelfare P C q f ns) →
          ns < nc := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun Q => (hP Q).continuousAt
  have hQ : ∀ n, 0 < n → HasDerivAt (fun n => n * q n) (q n + n * q' n) n := fun n hn => by
    exact ((hasDerivAt_id' n).fun_mul (hq n hn)).congr_deriv (by ring)
  -- (a) the derivative of profit per firm
  have hπ : ∀ n, 0 < n → HasDerivAt (reMWProfit P C q)
      (P' (n * q n) * (q n + n * q' n) * q n + (P (n * q n) - C' (q n)) * q' n) n := by
    intro n hn
    have h1 := ((hP (n * q n)).comp n (hQ n hn)).mul (hq n hn)
    have h2 := (hC (q n)).comp n (hq n hn)
    exact (h1.sub h2).congr_deriv (by simp only [Function.comp_def]; ring)
  have hπneg : ∀ n, 0 < n →
      P' (n * q n) * (q n + n * q' n) * q n + (P (n * q n) - C' (q n)) * q' n < 0 := by
    intro n hn
    have e1 : P' (n * q n) * (q n + n * q' n) * q n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hP'0 _) (hA1 n hn).le) (hq0 n hn)
    have e2 : (P (n * q n) - C' (q n)) * q' n < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hA3 n hn]) (hA2 n hn)
    linarith
  have hanti : StrictAntiOn (reMWProfit P C q) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun n hn => (hπ n hn).continuousAt.continuousWithinAt) fun n hn => ?_
    rw [interior_Ioi] at hn
    rw [(hπ n hn).deriv]
    exact hπneg n hn
  -- (b) the derivative of welfare
  have hW : ∀ n, 0 < n → HasDerivAt (reMWWelfare P C q f)
      (reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n) n := by
    intro n hn
    have hI := ((hPc.integral_hasStrictDerivAt 0 (n * q n)).hasDerivAt).comp n (hQ n hn)
    have h2 := (hasDerivAt_id n).mul ((hC (q n)).comp n (hq n hn))
    have h3 := (hasDerivAt_id n).mul_const f
    refine ((hI.sub h2).sub h3).congr_deriv ?_
    simp only [reMWProfit, Function.comp_def, id]
    ring
  refine ⟨hanti, hW, fun nc hnc hfe => ?_⟩
  have hWneg : ∀ n, nc ≤ n →
      reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n < 0 := by
    intro n hn
    have hn0 : 0 < n := lt_of_lt_of_le hnc hn
    have h1 : reMWProfit P C q n ≤ f := by
      rw [← hfe]; exact hanti.antitoneOn hnc hn0 hn
    have h2 : n * (P (n * q n) - C' (q n)) * q' n < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hn0 (by linarith [hA3 n hn0])) (hA2 n hn0)
    linarith
  refine ⟨hWneg nc le_rfl, fun ns hns hmax => ?_⟩
  have hWanti : StrictAntiOn (reMWWelfare P C q f) (Set.Ici nc) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici nc)
      (fun n hn => (hW n (lt_of_lt_of_le hnc hn)).continuousAt.continuousWithinAt)
      fun n hn => ?_
    rw [interior_Ici] at hn
    rw [(hW n (hnc.trans hn)).deriv]
    exact hWneg n hn.le
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h | h
  · subst h
    obtain ⟨y, hy1, -, hy⟩ := cour_exists_left (hW nc hnc) (hWneg nc le_rfl) (half_pos hnc)
    have := hmax y (by linarith)
    linarith
  · have := hWanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
    have := hmax nc hnc
    linarith

/-- **Review Exercise 24 (ii), instance**: the linear Cournot model of part (i)
(`P = a − bQ`, `C = cq`, `q(n) = (a − c)/((n + 1)b)`, `c < a`, `b > 0`) satisfies every
hypothesis of `review_exercise_24_ii`. -/
theorem review_exercise_24_ii_instance {a b c : ℝ} (hac : c < a) (hb : 0 < b) :
    (∀ Q, HasDerivAt (fun Q : ℝ => a - b * Q) ((fun _ => -b) Q) Q) ∧
      (∀ Q : ℝ, (fun _ : ℝ => -b) Q ≤ (0 : ℝ)) ∧
      (∀ y, HasDerivAt (fun y : ℝ => c * y) ((fun _ => c) y) y) ∧
      (∀ n : ℝ, 0 < n →
        HasDerivAt (reCQ a b c) (-(a - c) / ((n + 1) ^ 2 * b)) n) ∧
      (∀ n : ℝ, 0 < n → 0 ≤ reCQ a b c n) ∧
      (∀ n : ℝ, 0 < n → 0 < reCQ a b c n + n * (-(a - c) / ((n + 1) ^ 2 * b))) ∧
      (∀ n : ℝ, 0 < n → -(a - c) / ((n + 1) ^ 2 * b) < 0) ∧
      ∀ n : ℝ, 0 < n → c < a - b * (n * reCQ a b c n) := by
  have hA : 0 < a - c := by linarith
  refine ⟨fun Q => ?_, fun _ => by linarith, fun y => ?_, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · simpa using ((hasDerivAt_id Q).const_mul b).const_sub a
  · simpa using (hasDerivAt_id y).const_mul c
  · have hn1 : (n + 1) * b ≠ 0 := by positivity
    have h := (((hasDerivAt_id' n).add_const 1).mul_const b).fun_inv hn1
    have h2 := h.const_mul (a - c)
    unfold reCQ
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun m => ?_)
    · field_simp
    · simp [div_eq_mul_inv]
  · unfold reCQ; positivity
  · unfold reCQ
    have e : (a - c) / ((n + 1) * b) + n * (-(a - c) / ((n + 1) ^ 2 * b)) =
        (a - c) / ((n + 1) ^ 2 * b) := by
      field_simp; ring
    rw [e]; positivity
  · have : 0 < (n + 1) ^ 2 * b := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  · unfold reCQ
    have e : a - b * (n * ((a - c) / ((n + 1) * b))) - c = (a - c) / (n + 1) := by
      field_simp; ring
    have : 0 < (a - c) / (n + 1) := by positivity
    linarith

/-- **Review Exercise 24 (iii)** (Tirole, p. 467; Mankiw–Whinston). With the integer
constraint, under (A1)-(A3) (MWG's weak form of A3), `P` nonincreasing and continuous and `C`
convex with derivative `C'`, every equilibrium number of entrants is at least `n* − 1`, for
every maximiser `n* ≥ 1` of welfare: MWG's `proposition_12_E_1`. -/
theorem review_exercise_24_iii {p c c' : ℝ → ℝ} {q : ℕ → ℝ} {K : ℝ} (hp : Antitone p)
    (hpc : Continuous p)
    (hc : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt c (c' x) (Set.Ici 0) x)
    (hc' : MonotoneOn c' (Set.Ici 0)) (hq0 : ∀ J, 0 ≤ q J)
    (hA1 : ∀ J J' : ℕ, J' ≤ J → J' * q J' ≤ J * q J) (hA2 : ∀ J J' : ℕ, J' ≤ J → q J ≤ q J')
    (hA3 : ∀ J : ℕ, c' (q J) ≤ p (J * q J)) {Jo : ℕ} (hJo : 1 ≤ Jo)
    (hmax : ∀ J, 1 ≤ J → entryWelfare p c q K J ≤ entryWelfare p c q K Jo) :
    ∀ J, IsEntryEquilibrium (fun J : ℕ => p (J * q J) * q J - c (q J)) K J → Jo - 1 ≤ J :=
  (proposition_12_E_1 hp hpc hc hc' hq0 hA1 hA2 hA3 hJo hmax).2

/-- Outputs in the Bertrand entry example: the monopolist produces `1/2`; with `J ≥ 2` firms
the price is `c = 0` and demand `1` is shared equally. -/
noncomputable def reBq (J : ℕ) : ℝ := if J = 1 then 1 / 2 else 1 / J

theorem re24_int (x : ℝ) : ∫ s in (0 : ℝ)..x, (1 - s) = x - x ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- **Review Exercise 24 (iii), an industry with `n^c < n*`** (Tirole, p. 467). Homogeneous good,
demand `D(p) = 1 − p`, zero marginal cost, Bertrand competition after entry, entry cost
`f = 1/16`. The monopolist produces `1/2` and earns `1/4` (the maximum of `(1 − y)y`); with
`J ≥ 2` firms the price is `c = 0` (`claim_5_5_f`) and each earns `0`. Hence exactly one firm
enters (`n^c = 1`), while welfare is maximised at `n* = 2`: `W(1) = 5/16 < W(2) = 3/8` and
`W(J) ≤ W(2)` for all `J ≥ 1`. -/
theorem review_exercise_24_iii_example :
    (∀ y : ℝ, (1 - y) * y ≤ (1 - 1 / 2) * (1 / 2)) ∧
      IsEntryEquilibrium (fun J : ℕ => (1 - J * reBq J) * reBq J - 0) (1 / 16) 1 ∧
      (∀ J, IsEntryEquilibrium (fun J : ℕ => (1 - J * reBq J) * reBq J - 0) (1 / 16) J →
        J = 1) ∧
      (∀ J, 1 ≤ J → entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) J ≤
        entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 2) ∧
      entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 1 <
        entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 2 := by
  have hq1 : reBq 1 = 1 / 2 := by simp [reBq]
  have hqJ : ∀ J : ℕ, 2 ≤ J → (J : ℝ) * reBq J = 1 := fun J hJ => by
    have hJ0 : (J : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
                                 linarith
    simp only [reBq, show J ≠ 1 by omega, ↓reduceIte]
    field_simp
  have hW1 : entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 1 = 5 / 16 := by
    unfold entryWelfare
    rw [hq1, re24_int]; norm_num
  have hWJ : ∀ J : ℕ, 2 ≤ J →
      entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) J = 1 / 2 - J / 16 := by
    intro J hJ
    unfold entryWelfare
    rw [hqJ J hJ, re24_int]; ring
  have hprof : ∀ J : ℕ, J ≠ 1 → (1 - J * reBq J) * reBq J - 0 = 0 := by
    intro J hJ
    rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 0 := by omega
      subst this; simp [reBq]
    · rw [hqJ J h]; ring
  refine ⟨fun y => by nlinarith [sq_nonneg (y - 1 / 2)], ⟨le_rfl, ?_, ?_⟩, fun J hJ => ?_,
    fun J hJ => ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul, hq1]; norm_num
  · change (1 - ((2 : ℕ) : ℝ) * reBq 2) * reBq 2 - 0 < 1 / 16
    rw [hprof 2 (by norm_num)]; norm_num
  · by_contra h
    have := hJ.2.1
    simp only at this
    rw [hprof J h] at this
    norm_num at this
  · rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 1 := by omega
      subst this; rw [hW1, hWJ 2 le_rfl]; norm_num
    · rw [hWJ J h, hWJ 2 le_rfl]
      have : (2 : ℝ) ≤ J := by exact_mod_cast h
      push_cast; linarith
  · rw [hW1, hWJ 2 le_rfl]; norm_num

/-! ### Review Exercise 25 (p. 467) -/

/-- The demand of Review Exercise 25: a unit mass of consumers with valuation `1`,
`D(p) = 1` for `p ≤ 1` and `0` for `p > 1`. -/
noncomputable def reStepD (p : ℝ) : ℝ := if p ≤ 1 then 1 else 0

theorem reStepD_of_le {p : ℝ} (h : p ≤ 1) : reStepD p = 1 := by simp [reStepD, h]

theorem reStepD_of_gt {p : ℝ} (h : 1 < p) : reStepD p = 0 := by simp [reStepD, not_le.2 h]

theorem reStepD_nonneg (p : ℝ) : 0 ≤ reStepD p := by
  unfold reStepD; split_ifs <;> norm_num

/-- **The reduced-form gross profit** of Review Exercise 25 (capacity `kᵢ`, rival capacity
`kⱼ`): `kᵢ` if `kᵢ + kⱼ ≤ 1` (both charge `1`); otherwise the larger firm earns its residual
monopoly profit `(1 − kⱼ)⁺` and the smaller one `kᵢ(1 − kᵢ)⁺/min{kⱼ, 1}`. -/
noncomputable def reKSGross (ki kj : ℝ) : ℝ :=
  if ki + kj ≤ 1 then ki else if kj ≤ ki then max (1 - kj) 0 else ki * max (1 - ki) 0 / min kj 1

/-- Above the valuation nothing is sold. -/
theorem re25_pay_gt (τ : Measure ℝ) {ki kj p : ℝ} (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hp : 1 < p) :
    ksPay reStepD ki kj τ p = 0 := by
  unfold ksPay ksExpSales
  rw [reStepD_of_gt hp, min_eq_right hki, zero_div, zero_sub,
    max_eq_left (neg_nonpos.2 hkj), max_eq_right (neg_nonpos.2 hkj), min_eq_right hki]
  ring

/-- Against any mixed strategy a firm earns at most `min{kᵢ, 1}`. -/
theorem re25_pay_le (τ : Measure ℝ) [IsProbabilityMeasure τ] {ki kj : ℝ} (hki : 0 ≤ ki)
    (hkj : 0 ≤ kj) (p : ℝ) : ksPay reStepD ki kj τ p ≤ min ki 1 := by
  have hm : 0 ≤ min ki 1 := le_min hki zero_le_one
  rcases lt_or_ge 1 p with hp | hp
  · rw [re25_pay_gt τ hki hkj hp]; exact hm
  · have hD := reStepD_of_le hp
    have h1 := ks_es_le_cap τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
    have h0 := ks_es_nonneg τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
    rw [hD] at h1
    unfold ksPay
    rcases le_total 0 p with hp0 | hp0
    · nlinarith [mul_le_mul_of_nonneg_left h1 hp0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hp0 h0]

/-- Charging the valuation `1` guarantees the residual demand `min{kᵢ, (1 − kⱼ)⁺}`. -/
theorem re25_pay_one (τ : Measure ℝ) [IsProbabilityMeasure τ] {ki kj : ℝ} (hki : 0 ≤ ki)
    (hkj : 0 ≤ kj) : min ki (max (1 - kj) 0) ≤ ksPay reStepD ki kj τ 1 := by
  have h := ks_es_ge_res τ (D := reStepD) (p := 1) hki hkj (reStepD_nonneg 1)
  rw [reStepD_of_le le_rfl] at h
  unfold ksPay
  linarith

/-- In any price equilibrium, each firm earns at least `min{kᵢ, (1 − kⱼ)⁺}` and at most
`min{kᵢ, 1}`. -/
theorem re25_bounds {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    min k1 (max (1 - k2) 0) ≤ V1 ∧ V1 ≤ min k1 1 ∧ min k2 (max (1 - k1) 0) ≤ V2 ∧
      V2 ≤ min k2 1 := by
  have h1 := E.1
  have h2 := E.2.1
  obtain ⟨p1, hp1⟩ := E.2.2.2.1.exists
  obtain ⟨p2, hp2⟩ := E.2.2.2.2.2.exists
  refine ⟨(re25_pay_one σ2 hk1 hk2).trans (E.2.2.1 1), ?_,
    (re25_pay_one σ1 hk2 hk1).trans (E.2.2.2.2.1 1), ?_⟩
  · rw [← hp1]; exact re25_pay_le σ2 hk1 hk2 p1
  · rw [← hp2]; exact re25_pay_le σ1 hk2 hk1 p2

/-- At a rival price `1` in the pure-strategy region, firm `i` earns at most `kᵢ`, exactly `kᵢ`
when it also charges `1`. -/
theorem re25_pure_side {ki kj : ℝ} (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hs : ki + kj ≤ 1) :
    (∀ p, capProfit reStepD 0 ki kj p 1 ≤ ki) ∧ capProfit reStepD 0 ki kj 1 1 = ki := by
  have hki1 : ki ≤ 1 := by linarith
  have htie : min ki (max (reStepD 1 / 2) (reStepD 1 - kj)) = ki := by
    rw [reStepD_of_le le_rfl]
    exact min_eq_left (le_max_of_le_right (by linarith))
  refine ⟨fun p => ?_, ?_⟩
  · unfold capProfit
    rcases lt_trichotomy p 1 with h | h | h
    · rw [capSales_lt h, reStepD_of_le h.le, min_eq_left hki1]
      nlinarith
    · rw [h, capSales_eq, htie]; ring_nf; exact le_rfl
    · rw [capSales_gt h, reStepD_of_gt h, zero_sub, max_eq_right (neg_nonpos.2 hkj),
        min_eq_right hki]
      linarith
  · unfold capProfit
    rw [capSales_eq, htie]
    ring

/-- **Review Exercise 25, the pure-strategy region** (Tirole, p. 467). If `q̄₁ + q̄₂ ≤ 1`, both
firms charging `1` is a price equilibrium paying `q̄ᵢ`, and every (mixed) price equilibrium pays
exactly `q̄ᵢ`: the reduced form is `Πⁱ = q̄ᵢ = q̄ᵢP(q̄₁ + q̄₂)`, the Cournot revenue. -/
theorem review_exercise_25_pure {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hs : k1 + k2 ≤ 1) :
    IsKSMixedEqm reStepD k1 k2 (Measure.dirac 1) (Measure.dirac 1) k1 k2 ∧
      ∀ σ1 σ2 V1 V2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2 → V1 = k1 ∧ V2 = k2 := by
  obtain ⟨a1, b1⟩ := re25_pure_side hk1 hk2 hs
  obtain ⟨a2, b2⟩ := re25_pure_side hk2 hk1 (by linarith)
  have hne : IsCapNE reStepD 0 k1 k2 1 1 :=
    ⟨fun p => by rw [b1]; exact a1 p, fun p => by rw [b2]; exact a2 p⟩
  have E := ks_mixed_of_pure hne
  rw [b1, b2] at E
  refine ⟨E, fun σ1 σ2 V1 V2 E' => ?_⟩
  obtain ⟨l1, u1, l2, u2⟩ := re25_bounds hk1 hk2 E'
  have e1 : min k1 (max (1 - k2) 0) = k1 :=
    min_eq_left (le_max_of_le_left (by linarith))
  have e2 : min k2 (max (1 - k1) 0) = k2 :=
    min_eq_left (le_max_of_le_left (by linarith))
  have f1 : min k1 1 = k1 := min_eq_left (by linarith)
  have f2 : min k2 1 = k2 := min_eq_left (by linarith)
  rw [e1] at l1
  rw [f1] at u1
  rw [e2] at l2
  rw [f2] at u2
  exact ⟨le_antisymm u1 l1, le_antisymm u2 l2⟩

/-- The mixed-strategy region of Review Exercise 25 with firm 1 the (weakly) larger firm:
`0 < q̄₂ ≤ q̄₁`, `q̄₂ < 1`, `q̄₁ + q̄₂ > 1`. -/
structure ReMixPar (k1 k2 : ℝ) : Prop where
  pos : 0 < k2
  le : k2 ≤ k1
  lt_one : k2 < 1
  sum : 1 < k1 + k2

/-- The lower end `p̲ = (1 − q̄₂)/min{q̄₁, 1}` of the supports. -/
noncomputable def reLow (k1 k2 : ℝ) : ℝ := (1 - k2) / min k1 1

/-- `p` clamped to `[p̲, 1]`. -/
noncomputable def reClamp (k1 k2 p : ℝ) : ℝ := max (reLow k1 k2) (min p 1)

/-- Firm 2's equilibrium cdf `G(p) = (m − s/p)/(m − s)` on `[p̲, 1]` (`m = min{q̄₁, 1}`,
`s = 1 − q̄₂`), which makes firm 1 indifferent. -/
noncomputable def reG (k1 k2 p : ℝ) : ℝ :=
  (min k1 1 - (1 - k2) / reClamp k1 k2 p) / (min k1 1 - (1 - k2))

/-- Firm 1's equilibrium cdf `F(p) = (q̄₂/m)G(p)` below `1`, with an atom `1 − q̄₂/m` at `1`;
it makes firm 2 indifferent. -/
noncomputable def reF1 (k1 k2 p : ℝ) : ℝ := if p < 1 then k2 / min k1 1 * reG k1 k2 p else 1

theorem ReMixPar.consts {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 < min k1 1 ∧ 0 < 1 - k2 ∧ 1 - k2 < min k1 1 ∧ k2 ≤ min k1 1 ∧
      min k2 (max (1 - k1) 0) = 1 - min k1 1 := by
  have h1 := H.pos; have h2 := H.le; have h3 := H.lt_one; have h4 := H.sum
  refine ⟨lt_min (by linarith) one_pos, by linarith, lt_min (by linarith) (by linarith),
    le_min h2 h3.le, ?_⟩
  rcases le_total k1 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith), min_eq_right h1.le]; ring

theorem ReMixPar.low {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 < reLow k1 k2 ∧ reLow k1 k2 < 1 := by
  obtain ⟨hm, hs, hsm, -, -⟩ := H.consts
  exact ⟨div_pos hs hm, (div_lt_one hm).2 hsm⟩

theorem ReMixPar.clamp {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    reLow k1 k2 ≤ reClamp k1 k2 p ∧ reClamp k1 k2 p ≤ 1 ∧ 0 < reClamp k1 k2 p ∧
      (p ≤ 1 → p ≤ reClamp k1 k2 p) := by
  have hl := H.low
  refine ⟨le_max_left _ _, max_le hl.2.le (min_le_right _ _),
    lt_of_lt_of_le hl.1 (le_max_left _ _), fun hp => ?_⟩
  exact (min_eq_left hp).symm.le.trans (le_max_right _ _)

theorem reClamp_mid {k1 k2 p : ℝ} (h1 : reLow k1 k2 ≤ p) (h2 : p ≤ 1) : reClamp k1 k2 p = p := by
  rw [reClamp, min_eq_left h2, max_eq_right h1]

theorem reClamp_cont (k1 k2 : ℝ) : Continuous (reClamp k1 k2) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem ReMixPar.G_cont {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Continuous (reG k1 k2) :=
  (continuous_const.sub (continuous_const.div (reClamp_cont k1 k2)
    fun p => (H.clamp p).2.2.1.ne')).div_const _

theorem ReMixPar.G_mono {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Monotone (reG k1 k2) := by
  obtain ⟨-, hs, hsm, -, -⟩ := H.consts
  intro x y hxy
  have hc : reClamp k1 k2 x ≤ reClamp k1 k2 y := max_le_max le_rfl (min_le_min hxy le_rfl)
  have : (1 - k2) / reClamp k1 k2 y ≤ (1 - k2) / reClamp k1 k2 x :=
    div_le_div_of_nonneg_left hs.le (H.clamp x).2.2.1 hc
  unfold reG
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem ReMixPar.G_low {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p ≤ reLow k1 k2) :
    reG k1 k2 p = 0 := by
  obtain ⟨hm, hs, hsm, -, -⟩ := H.consts
  have hl := H.low
  unfold reG
  rw [reClamp, min_eq_left (hp.trans hl.2.le), max_eq_left hp, reLow,
    div_div_cancel₀ hs.ne', sub_self, zero_div]

theorem ReMixPar.G_top {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : 1 ≤ p) : reG k1 k2 p = 1 := by
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  unfold reG
  rw [reClamp, min_eq_right hp, max_eq_right H.low.2.le, div_one, div_self (by linarith)]

/-- The indifference identity: `(1 − G)m + Gs = s/clamp(p)`. -/
theorem ReMixPar.G_key {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    reG k1 k2 p * (min k1 1 - (1 - k2)) = min k1 1 - (1 - k2) / reClamp k1 k2 p := by
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  unfold reG
  rw [div_mul_cancel₀ _ (by linarith)]

theorem ReMixPar.G_bounds {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    0 ≤ reG k1 k2 p ∧ reG k1 k2 p ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← H.G_low (min_le_right p (reLow k1 k2))]
    exact H.G_mono (min_le_left _ _)
  · rw [← H.G_top (le_max_right p 1)]
    exact H.G_mono (le_max_left _ _)

theorem reF1_of_lt {k1 k2 p : ℝ} (h : p < 1) : reF1 k1 k2 p = k2 / min k1 1 * reG k1 k2 p := by
  simp only [reF1, h, ↓reduceIte]

theorem reF1_of_ge {k1 k2 p : ℝ} (h : 1 ≤ p) : reF1 k1 k2 p = 1 := by
  simp only [reF1, not_lt.2 h, ↓reduceIte]

theorem ReMixPar.ratio {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 ≤ k2 / min k1 1 ∧ k2 / min k1 1 ≤ 1 := by
  obtain ⟨hm, -, -, hkm, -⟩ := H.consts
  exact ⟨div_nonneg H.pos.le hm.le, (div_le_one hm).2 hkm⟩

theorem ReMixPar.F1_mono {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Monotone (reF1 k1 k2) := by
  have hr := H.ratio
  intro x y hxy
  rcases lt_or_ge y 1 with hy | hy
  · rw [reF1_of_lt (lt_of_le_of_lt hxy hy), reF1_of_lt hy]
    exact mul_le_mul_of_nonneg_left (H.G_mono hxy) hr.1
  · rw [reF1_of_ge hy]
    rcases lt_or_ge x 1 with hx | hx
    · rw [reF1_of_lt hx]
      have := H.G_bounds x
      nlinarith
    · rw [reF1_of_ge hx]

theorem ReMixPar.F1_contAt {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    ContinuousAt (reF1 k1 k2) p := by
  have hc : Continuous fun p => k2 / min k1 1 * reG k1 k2 p := continuous_const.mul H.G_cont
  refine (hc.continuousAt (x := p)).congr ?_
  filter_upwards [Iio_mem_nhds hp] with x hx
  rw [reF1_of_lt hx]

theorem ReMixPar.F1_rc {k1 k2 : ℝ} (H : ReMixPar k1 k2) (x : ℝ) :
    ContinuousWithinAt (reF1 k1 k2) (Set.Ici x) x := by
  rcases lt_or_ge x 1 with hx | hx
  · exact (H.F1_contAt hx).continuousWithinAt
  · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy => reF1_of_ge (hx.trans hy)) (reF1_of_ge hx)

/-- Firm 2's cdf as a Stieltjes function. -/
noncomputable def reGF {k1 k2 : ℝ} (H : ReMixPar k1 k2) : StieltjesFunction ℝ :=
  ⟨reG k1 k2, H.G_mono, fun _ => H.G_cont.continuousWithinAt⟩

/-- Firm 1's cdf as a Stieltjes function. -/
noncomputable def reF1F {k1 k2 : ℝ} (H : ReMixPar k1 k2) : StieltjesFunction ℝ :=
  ⟨reF1 k1 k2, H.F1_mono, H.F1_rc⟩

/-- Firm 2's mixed strategy (no atoms, support `[p̲, 1]`). -/
noncomputable def reSigma2 {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Measure ℝ := (reGF H).measure

/-- Firm 1's mixed strategy (support `[p̲, 1]`, atom `1 − q̄₂/min{q̄₁, 1}` at `1`). -/
noncomputable def reSigma1 {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Measure ℝ := (reF1F H).measure

theorem ReMixPar.G_bot {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reGF H) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (reLow k1 k2)] with p hp
  exact (H.G_low hp).symm

theorem ReMixPar.G_attop {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reGF H) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (H.G_top hp).symm

theorem ReMixPar.F1_bot {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reF1F H) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (reLow k1 k2)] with p hp
  change 0 = reF1 k1 k2 p
  rw [reF1_of_lt (hp.trans_lt H.low.2), H.G_low hp, mul_zero]

theorem ReMixPar.F1_attop {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reF1F H) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (reF1_of_ge hp).symm

theorem ReMixPar.sigma2_prob {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsProbabilityMeasure (reSigma2 H) :=
  (reGF H).isProbabilityMeasure H.G_bot H.G_attop

theorem ReMixPar.sigma1_prob {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsProbabilityMeasure (reSigma1 H) :=
  (reF1F H).isProbabilityMeasure H.F1_bot H.F1_attop

theorem ReMixPar.sigma2_Ioi {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H).real (Set.Ioi p) = 1 - reG k1 k2 p := by
  have e : (reSigma2 H) (Set.Ioi p) = ENNReal.ofReal (1 - reG k1 k2 p) :=
    (reGF H).measure_Ioi H.G_attop p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith [(H.G_bounds p).2])]

theorem ReMixPar.sigma2_single {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H) {p} = 0 := by
  have hl : Function.leftLim (reGF H) p = reGF H p :=
    leftLim_eq_of_tendsto ((H.G_cont.tendsto p).mono_left nhdsWithin_le_nhds)
  change (reGF H).measure {p} = 0
  rw [(reGF H).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

theorem ReMixPar.sigma2_Iio {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H).real (Set.Iio p) = reG k1 k2 p := by
  have := H.sigma2_prob
  have hs := ks_real_sum (reSigma2 H) p
  rw [H.sigma2_Ioi, measureReal_def, H.sigma2_single, ENNReal.toReal_zero] at hs
  linarith

theorem ReMixPar.sigma1_Ioi {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma1 H).real (Set.Ioi p) = 1 - reF1 k1 k2 p := by
  have e : (reSigma1 H) (Set.Ioi p) = ENNReal.ofReal (1 - reF1 k1 k2 p) :=
    (reF1F H).measure_Ioi H.F1_attop p
  have hle : reF1 k1 k2 p ≤ 1 := by
    have := H.F1_mono (le_max_left p 1)
    rwa [reF1_of_ge (le_max_right p 1)] at this
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith)]

theorem ReMixPar.sigma1_single {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    (reSigma1 H) {p} = 0 := by
  have hl : Function.leftLim (reF1F H) p = reF1F H p :=
    leftLim_eq_of_tendsto ((H.F1_contAt hp).tendsto.mono_left nhdsWithin_le_nhds)
  change (reF1F H).measure {p} = 0
  rw [(reF1F H).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

/-- The atom of firm 1's strategy at `1`. -/
theorem ReMixPar.sigma1_atom {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    (reSigma1 H).real {1} = 1 - k2 / min k1 1 := by
  have hlim : Tendsto (reF1F H) (𝓝[<] 1) (𝓝 (k2 / min k1 1)) := by
    have hc : Continuous fun p => k2 / min k1 1 * reG k1 k2 p :=
      continuous_const.mul H.G_cont
    have h1 := (hc.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rw [H.G_top le_rfl, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (reF1_of_lt hx).symm
  have hl : Function.leftLim (reF1F H) 1 = k2 / min k1 1 := leftLim_eq_of_tendsto hlim
  have hv : reF1F H 1 = 1 := reF1_of_ge le_rfl
  rw [measureReal_def]
  change ((reF1F H).measure {1}).toReal = _
  rw [(reF1F H).measure_singleton 1, hl, hv, ENNReal.toReal_ofReal (by linarith [H.ratio.2])]

theorem ReMixPar.sigma1_Iio {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    (reSigma1 H).real (Set.Iio p) = k2 / min k1 1 * reG k1 k2 p := by
  have := H.sigma1_prob
  have hs := ks_real_sum (reSigma1 H) p
  rw [H.sigma1_Ioi, measureReal_def, H.sigma1_single hp, ENNReal.toReal_zero,
    reF1_of_lt hp] at hs
  linarith

theorem ReMixPar.sigma1_Iio_one {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    (reSigma1 H).real (Set.Iio 1) = k2 / min k1 1 := by
  have := H.sigma1_prob
  have hs := ks_real_sum (reSigma1 H) 1
  rw [H.sigma1_Ioi, H.sigma1_atom, reF1_of_ge le_rfl] at hs
  linarith

/-- Firm 1's expected profit against firm 2's strategy at `p ≤ 1`: `p(1 − q̄₂)/clamp(p)`. -/
theorem ReMixPar.pay1 {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p ≤ 1) :
    ksPay reStepD k1 k2 (reSigma2 H) p = p * ((1 - k2) / reClamp k1 k2 p) := by
  obtain ⟨-, hs, hsm, -, -⟩ := H.consts
  have hk1 : 1 - k2 ≤ k1 := hsm.le.trans (min_le_left _ _)
  unfold ksPay ksExpSales
  rw [H.sigma2_Ioi, measureReal_def, H.sigma2_single, ENNReal.toReal_zero, H.sigma2_Iio,
    reStepD_of_le hp, max_eq_left hs.le, min_eq_right hk1]
  linear_combination (-p) * H.G_key p

/-- Firm 2's expected profit against firm 1's strategy at `p < 1`:
`p q̄₂(1 − q̄₂)/(min{q̄₁, 1} clamp(p))`. -/
theorem ReMixPar.pay2 {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    ksPay reStepD k2 k1 (reSigma1 H) p =
      p * (k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p)) := by
  obtain ⟨hm, -, -, hkm, hres⟩ := H.consts
  unfold ksPay ksExpSales
  rw [H.sigma1_Ioi, measureReal_def, H.sigma1_single hp, ENNReal.toReal_zero, H.sigma1_Iio hp,
    reF1_of_lt hp, reStepD_of_le hp.le, hres, min_eq_left H.lt_one.le]
  have hc := (H.clamp p).2.2.1
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  have hms : min k1 1 - (1 - k2) ≠ 0 := by linarith
  have hc' := hc.ne'
  have hm' := hm.ne'
  unfold reG
  field_simp
  ring

theorem ReMixPar.pay2_one {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    ksPay reStepD k2 k1 (reSigma1 H) 1 ≤ k2 * (1 - k2) / min k1 1 := by
  obtain ⟨hm, -, -, hkm, hres⟩ := H.consts
  have hr := H.ratio
  have htie : min k2 (max (reStepD 1 / 2) (reStepD 1 - k1)) ≤ k2 := min_le_left _ _
  unfold ksPay ksExpSales
  rw [H.sigma1_Ioi, reF1_of_ge le_rfl, H.sigma1_atom, H.sigma1_Iio_one, reStepD_of_le le_rfl,
    hres]
  rw [reStepD_of_le le_rfl] at htie
  have e : k2 * (1 - k2) / min k1 1 =
      (1 - k2 / min k1 1) * k2 + k2 / min k1 1 * (1 - min k1 1) := by
    field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left htie (show 0 ≤ 1 - k2 / min k1 1 by linarith)]

/-- **Review Exercise 25, the mixed-strategy region** (Tirole, p. 467). Let `0 < q̄₂ ≤ q̄₁`,
`q̄₂ < 1 < q̄₁ + q̄₂`, `m = min{q̄₁, 1}`, `p̲ = (1 − q̄₂)/m`. Firm 2 draws its price from
`G(p) = (m − (1 − q̄₂)/p)/(m − (1 − q̄₂))` on `[p̲, 1]` (no atoms), firm 1 from
`F(p) = (q̄₂/m)G(p)` on `[p̲, 1)` with an atom `1 − q̄₂/m` at `1`. This is a price equilibrium
(`IsKSMixedEqm`, efficient rationing, zero production cost) in which the larger firm earns its
residual monopoly profit `1 − q̄₂` and the smaller one `p̲q̄₂ = q̄₂(1 − q̄₂)/m`. -/
theorem review_exercise_25_mixed {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsKSMixedEqm reStepD k1 k2 (reSigma1 H) (reSigma2 H) (1 - k2) (k2 * (1 - k2) / min k1 1) ∧
      reLow k1 k2 = (1 - k2) / min k1 1 ∧
      (∀ p, reLow k1 k2 ≤ p → p ≤ 1 →
        reG k1 k2 p = (min k1 1 - (1 - k2) / p) / (min k1 1 - (1 - k2))) ∧
      (∀ p, (reSigma2 H) {p} = 0) ∧ (reSigma1 H).real {1} = 1 - k2 / min k1 1 ∧
      (reSigma1 H) (Set.Iio (reLow k1 k2) ∪ Set.Ioi 1) = 0 ∧
      (reSigma2 H) (Set.Iio (reLow k1 k2) ∪ Set.Ioi 1) = 0 := by
  obtain ⟨hm, hs, hsm, hkm, -⟩ := H.consts
  have hl := H.low
  have P1 := H.sigma1_prob
  have P2 := H.sigma2_prob
  have hk1 : 0 ≤ k1 := H.pos.le.trans H.le
  -- the payoff bounds
  have le1 : ∀ p, ksPay reStepD k1 k2 (reSigma2 H) p ≤ 1 - k2 := by
    intro p
    rcases le_or_gt p 1 with hp | hp
    · rw [H.pay1 hp]
      have hc := (H.clamp p).2.2.1
      have := mul_le_mul_of_nonneg_right ((H.clamp p).2.2.2 hp)
        (div_nonneg hs.le hc.le)
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    · rw [re25_pay_gt _ hk1 H.pos.le hp]; exact hs.le
  have eq1 : ∀ p, reLow k1 k2 ≤ p → p ≤ 1 → ksPay reStepD k1 k2 (reSigma2 H) p = 1 - k2 := by
    intro p h1 h2
    rw [H.pay1 h2, reClamp_mid h1 h2, mul_div_cancel₀ _ (hl.1.trans_le h1).ne']
  have le2 : ∀ p, ksPay reStepD k2 k1 (reSigma1 H) p ≤ k2 * (1 - k2) / min k1 1 := by
    intro p
    rcases lt_trichotomy p 1 with hp | hp | hp
    · rw [H.pay2 hp]
      have hc := (H.clamp p).2.2.1
      have h0 : 0 ≤ k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p) :=
        div_nonneg (mul_nonneg H.pos.le hs.le) (mul_pos hm hc).le
      have := mul_le_mul_of_nonneg_right ((H.clamp p).2.2.2 hp.le) h0
      rw [show reClamp k1 k2 p * (k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p)) =
        k2 * (1 - k2) / min k1 1 by field_simp] at this
      exact this
    · rw [hp]; exact H.pay2_one
    · rw [re25_pay_gt _ H.pos.le hk1 hp]
      exact div_nonneg (mul_nonneg H.pos.le hs.le) hm.le
  have eq2 : ∀ p, reLow k1 k2 ≤ p → p < 1 →
      ksPay reStepD k2 k1 (reSigma1 H) p = k2 * (1 - k2) / min k1 1 := by
    intro p h1 h2
    have hp0 : 0 < p := hl.1.trans_le h1
    rw [H.pay2 h2, reClamp_mid h1 h2.le]
    field_simp
  -- the supports
  have n1low : (reSigma1 H) (Set.Iio (reLow k1 k2)) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma1_Iio hl.2, H.G_low le_rfl, mul_zero]
  have n1top : (reSigma1 H) (Set.Ioi 1) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma1_Ioi, reF1_of_ge le_rfl, sub_self]
  have n2low : (reSigma2 H) (Set.Iio (reLow k1 k2)) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma2_Iio, H.G_low le_rfl]
  have n2top : (reSigma2 H) (Set.Ioi 1) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma2_Ioi, H.G_top le_rfl, sub_self]
  have N1 := measure_union_null n1low n1top
  have N2 := measure_union_null n2low n2top
  have N2' := measure_union_null N2 (H.sigma2_single 1)
  refine ⟨⟨P1, P2, le1, ?_, le2, ?_⟩, rfl, fun p h1 h2 => by rw [reG, reClamp_mid h1 h2],
    H.sigma2_single, H.sigma1_atom, N1, N2⟩
  · rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) N1
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hc
    exact hp (eq1 p hc.1 hc.2)
  · rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) N2'
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, not_or,
      not_lt] at hc
    exact hp (eq2 p hc.1.1 (lt_of_le_of_ne hc.1.2 hc.2))

theorem re25_capSales_zero {kj p p' : ℝ} : capSales reStepD 0 kj p p' = 0 := by
  have h0 := reStepD_nonneg p
  unfold capSales
  split_ifs
  · exact min_eq_left h0
  · exact min_eq_left (le_max_right _ _)
  · exact min_eq_left ((div_nonneg h0 zero_le_two).trans (le_max_left _ _))

/-- With the rival at price `0` and capacity `kⱼ ≥ 1`, no price earns a positive profit. -/
theorem re25_zero_side {ki kj : ℝ} (hki : 0 ≤ ki) (hkj : 1 ≤ kj) (p : ℝ) :
    capProfit reStepD 0 ki kj p 0 ≤ capProfit reStepD 0 ki kj 0 0 := by
  have h0 : capProfit reStepD 0 ki kj 0 0 = 0 := by unfold capProfit; ring
  rw [h0]
  unfold capProfit
  rcases lt_trichotomy p 0 with h | h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (capSales_nonneg reStepD_nonneg hki)
  · rw [h]; ring_nf; exact le_rfl
  · have hD : reStepD p ≤ 1 := by unfold reStepD; split_ifs <;> norm_num
    rw [capSales_gt h, max_eq_right (by linarith), min_eq_right hki]
    ring_nf; exact le_rfl

/-- The price equilibrium achieving the reduced form when `q̄₂ ≤ q̄₁` and `q̄₁ + q̄₂ > 1`. -/
theorem re25_exists_le {k1 k2 : ℝ} (hk2 : 0 ≤ k2) (h21 : k2 ≤ k1) (hsum : 1 < k1 + k2) :
    ∃ σ1 σ2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 (reKSGross k1 k2) (reKSGross k2 k1) := by
  have hk1 : 0 ≤ k1 := hk2.trans h21
  have g1 : reKSGross k1 k2 = max (1 - k2) 0 := by
    simp only [reKSGross, not_le.2 hsum, h21, ↓reduceIte]
  have hsum' : ¬ k2 + k1 ≤ 1 := by linarith
  rcases eq_or_lt_of_le hk2 with h0 | hpos
  · -- `q̄₂ = 0`: firm 1 is a monopolist and charges `1`
    subst h0
    have hk1' : 1 < k1 := by linarith
    have g2 : reKSGross 0 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte, not_le.2 (show (0 : ℝ) < k1 by linarith),
        zero_mul, zero_div]
    have r1 : capProfit reStepD 0 k1 0 1 1 = 1 := by
      unfold capProfit
      rw [capSales_eq, reStepD_of_le le_rfl, sub_zero,
        max_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 1), min_eq_right hk1'.le, one_mul]
    have hne : IsCapNE reStepD 0 k1 0 1 1 := by
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rw [r1]
        unfold capProfit
        rcases lt_trichotomy p 1 with h | h | h
        · rw [capSales_lt h, reStepD_of_le h.le, min_eq_right hk1'.le]; linarith
        · rw [h]; have := r1.le; unfold capProfit at this; exact this
        · rw [capSales_gt h, reStepD_of_gt h, zero_sub, max_eq_right (by norm_num),
            min_eq_right hk1]
          linarith
      · unfold capProfit
        rw [re25_capSales_zero, re25_capSales_zero]
        simp
    have E := ks_mixed_of_pure hne
    have v1 : capProfit reStepD 0 k1 0 1 1 = reKSGross k1 0 := by
      rw [g1, r1]; norm_num
    have v2 : capProfit reStepD 0 0 k1 1 1 = reKSGross 0 k1 := by
      rw [g2, capProfit, re25_capSales_zero, mul_zero]
    rw [v1, v2] at E
    exact ⟨_, _, E⟩
  rcases le_or_gt 1 k2 with hk21 | hk21
  · -- both capacities cover demand: Bertrand, price `0`
    have g2 : reKSGross k2 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs
      · exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith), mul_zero, zero_div]
    have hne : IsCapNE reStepD 0 k1 k2 0 0 :=
      ⟨re25_zero_side hk1 hk21, re25_zero_side hk2 (hk21.trans h21)⟩
    have E := ks_mixed_of_pure hne
    have v1 : capProfit reStepD 0 k1 k2 0 0 = reKSGross k1 k2 := by
      rw [g1, max_eq_right (by linarith)]; unfold capProfit; ring
    have v2 : capProfit reStepD 0 k2 k1 0 0 = reKSGross k2 k1 := by
      rw [g2]; unfold capProfit; ring
    rw [v1, v2] at E
    exact ⟨_, _, E⟩
  · -- the mixed-strategy region
    have H : ReMixPar k1 k2 := ⟨hpos, h21, hk21, hsum⟩
    have g2 : reKSGross k2 k1 = k2 * (1 - k2) / min k1 1 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs with h
      · have he : k1 = k2 := le_antisymm h h21
        rw [he, min_eq_left hk21.le, max_eq_left (by linarith)]
        field_simp
      · rw [max_eq_left (by linarith)]
    have E := (review_exercise_25_mixed H).1
    rw [g1, max_eq_left (by linarith), g2]
    exact ⟨_, _, E⟩

/-- **Review Exercise 25, the reduced form** (Tirole, p. 467). For all capacities
`q̄₁, q̄₂ ≥ 0` the price game with demand `D(p) = 1` (`p ≤ 1`), efficient rationing and zero
production cost has an equilibrium (pure if `q̄₁ + q̄₂ ≤ 1` or `min{q̄₁, q̄₂} ∈ {0} ∪ [1, ∞)`,
mixed otherwise, `review_exercise_25_mixed`) paying the reduced-form gross profits
`reKSGross q̄₁ q̄₂` and `reKSGross q̄₂ q̄₁`. -/
theorem review_exercise_25_reduced {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) :
    ∃ σ1 σ2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 (reKSGross k1 k2) (reKSGross k2 k1) := by
  rcases le_or_gt (k1 + k2) 1 with hs | hs
  · have g1 : reKSGross k1 k2 = k1 := by simp only [reKSGross, hs, ↓reduceIte]
    have g2 : reKSGross k2 k1 = k2 := by
      simp only [reKSGross, show k2 + k1 ≤ 1 by linarith, ↓reduceIte]
    rw [g1, g2]
    exact ⟨_, _, (review_exercise_25_pure hk1 hk2 hs).1⟩
  · rcases le_total k2 k1 with h | h
    · exact re25_exists_le hk2 h hs
    · obtain ⟨σ2, σ1, E⟩ := re25_exists_le hk1 h (by linarith)
      exact ⟨σ1, σ2, E.symm⟩

/-- Net reduced-form profit with capacity cost `c₀` per unit. -/
noncomputable def reKSNet (c0 ki kj : ℝ) : ℝ := reKSGross ki kj - c0 * ki

/-- A Nash equilibrium of the reduced-form capacity game (capacities `≥ 0`). -/
def IsReCapEqm (c0 k1 k2 : ℝ) : Prop :=
  0 ≤ k1 ∧ 0 ≤ k2 ∧ (∀ k, 0 ≤ k → reKSNet c0 k k2 ≤ reKSNet c0 k1 k2) ∧
    ∀ k, 0 ≤ k → reKSNet c0 k k1 ≤ reKSNet c0 k2 k1

theorem re25_gross_pure {ki kj : ℝ} (h : ki + kj ≤ 1) : reKSGross ki kj = ki := by
  simp only [reKSGross, h, ↓reduceIte]

/-- At `kᵢ + kⱼ = 1`, firm `i` has no profitable capacity deviation iff `(1 − c₀)kⱼ ≤ kᵢ`: the
"if" direction. -/
theorem re25_side_ok {c0 ki kj : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (hki : 0 ≤ ki)
    (hsum : ki + kj = 1) (hcond : (1 - c0) * kj ≤ ki) :
    ∀ k, 0 ≤ k → reKSNet c0 k kj ≤ reKSNet c0 ki kj := by
  intro k hk
  unfold reKSNet
  rw [re25_gross_pure hsum.le]
  rcases le_or_gt (k + kj) 1 with h | h
  · rw [re25_gross_pure h]; nlinarith
  · by_cases hjk : kj ≤ k
    · simp only [reKSGross, not_le.2 h, hjk, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show ki ≤ k by linarith) hc0.le]
    · push Not at hjk
      have hkj1 : kj ≤ 1 := by linarith
      have hkj0 : 0 < kj := lt_of_le_of_lt hk hjk
      simp only [reKSGross, not_le.2 h, not_le.2 hjk, ↓reduceIte]
      rw [max_eq_left (by linarith), min_eq_left hkj1]
      have key : k * (1 - k) ≤ (ki - c0 * ki + c0 * k) * kj := by
        have hki' : ki = 1 - kj := by linarith
        subst hki'
        nlinarith [mul_nonneg (show 0 ≤ k - (1 - kj) by linarith)
          (show 0 ≤ k - (1 - c0) * kj by linarith)]
      have := (div_le_iff₀ hkj0).2 key
      linarith

/-- The "only if" direction: if `kᵢ < (1 − c₀)kⱼ`, a slightly larger capacity pays more. -/
theorem re25_side_bad {c0 ki kj : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (hki : 0 ≤ ki)
    (hsum : ki + kj = 1) (hbad : ki < (1 - c0) * kj) :
    ∃ k, 0 ≤ k ∧ reKSNet c0 ki kj < reKSNet c0 k kj := by
  have hkj : 0 < kj := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - c0 by linarith) hc]
  have hkj1 : kj ≤ 1 := by linarith
  set t := ((1 - c0) * kj - ki) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have htk : ki + t < kj := by rw [ht]; nlinarith
  refine ⟨ki + t, by linarith, ?_⟩
  unfold reKSNet
  rw [re25_gross_pure hsum.le]
  simp only [reKSGross, not_le.2 (show 1 < ki + t + kj by linarith),
    not_le.2 htk, ↓reduceIte]
  rw [max_eq_left (by linarith), min_eq_left hkj1]
  have e : (ki + t) * (1 - (ki + t)) / kj - c0 * (ki + t) - (ki - c0 * ki) = t ^ 2 / kj := by
    have hki' : ki = 1 - kj := by linarith
    rw [hki'] at ht ⊢
    field_simp
    rw [ht]
    ring
  have : 0 < t ^ 2 / kj := by positivity
  linarith

/-- With `kᵢ ≥ kⱼ` and `kᵢ + kⱼ > 1`, firm `i` gains by cutting its capacity. -/
theorem re25_sum_gt_bad {c0 ki kj : ℝ} (hc0 : 0 < c0) (hji : kj ≤ ki)
    (hs : 1 < ki + kj) : ∃ k, 0 ≤ k ∧ reKSNet c0 ki kj < reKSNet c0 k kj := by
  have g : reKSGross ki kj = max (1 - kj) 0 := by
    simp only [reKSGross, not_le.2 hs, hji, ↓reduceIte]
  rcases lt_or_ge kj 1 with h | h
  · refine ⟨1 - kj, by linarith, ?_⟩
    unfold reKSNet
    rw [g, re25_gross_pure (by linarith), max_eq_left (by linarith)]
    nlinarith
  · refine ⟨0, le_rfl, ?_⟩
    have g0 : reKSGross 0 kj = 0 := by
      unfold reKSGross
      split_ifs with h1 h2
      · rfl
      · linarith
      · simp
    unfold reKSNet
    rw [g, g0, max_eq_right (by linarith)]
    nlinarith

/-- **Review Exercise 25, the capacity game** (Tirole, p. 467). With capacity cost
`c₀ ∈ (0, 1)` (Tirole leaves `c₀` implicit; `c₀ < 1` makes capacity worth building), `(q̄₁, q̄₂)`
is a Nash equilibrium of the reduced-form capacity game iff `q̄₁ + q̄₂ = 1` and
`(1 − c₀)q̄ⱼ ≤ q̄ᵢ` for both firms: total capacity equals demand (market price `1`), and the
smaller capacity is at least `1 − c₀` times the larger one. -/
theorem review_exercise_25_capacity {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    IsReCapEqm c0 k1 k2 ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 ∧ (1 - c0) * k2 ≤ k1 ∧ (1 - c0) * k1 ≤ k2 := by
  constructor
  · rintro ⟨hk1, hk2, d1, d2⟩
    have hsum : k1 + k2 = 1 := by
      rcases lt_trichotomy (k1 + k2) 1 with h | h | h
      · exfalso
        have := d1 (1 - k2) (by linarith)
        unfold reKSNet at this
        rw [re25_gross_pure (by linarith), re25_gross_pure h.le] at this
        nlinarith
      · exact h
      · exfalso
        rcases le_total k2 k1 with h21 | h12
        · obtain ⟨k, hk, hlt⟩ := re25_sum_gt_bad hc0 h21 h
          linarith [d1 k hk]
        · obtain ⟨k, hk, hlt⟩ := re25_sum_gt_bad hc0 h12 (by linarith)
          linarith [d2 k hk]
    refine ⟨hk1, hk2, hsum, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      obtain ⟨k, hk, hlt⟩ := re25_side_bad hc0 hc1 hk1 hsum hc
      linarith [d1 k hk]
    · by_contra hc
      push Not at hc
      obtain ⟨k, hk, hlt⟩ := re25_side_bad hc0 hc1 hk2 (by linarith) hc
      linarith [d2 k hk]
  · rintro ⟨hk1, hk2, hsum, h1, h2⟩
    exact ⟨hk1, hk2, re25_side_ok hc0 hc1 hk1 hsum h1,
      re25_side_ok hc0 hc1 hk2 (by linarith) h2⟩

/-! ### Review Exercise 25: uniqueness of the price-equilibrium payoffs -/

/-- At prices `p ≤ 1` the step demand is `1`: the payoff against `τ` in terms of the three
sales levels (rival dearer, tie, rival cheaper). -/
theorem re25_pay_formula (τ : Measure ℝ) {ki kj p : ℝ} (hp : p ≤ 1) :
    ksPay reStepD ki kj τ p = p * (τ.real (Set.Ioi p) * min ki 1 +
      τ.real {p} * min ki (max (1 / 2) (1 - kj)) +
        τ.real (Set.Iio p) * min ki (max (1 - kj) 0)) := by
  unfold ksPay ksExpSales
  rw [reStepD_of_le hp]

/-- If firm `i` earns more than its residual profit `min{kᵢ, (1 − kⱼ)⁺}`, almost every price it
charges lies in `(0, 1]` and is matched or exceeded by the rival with positive probability. -/
theorem re25_ae_top (τ : Measure ℝ) [IsProbabilityMeasure τ] {σ : Measure ℝ} {ki kj V : ℝ}
    (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hae : ∀ᵐ p ∂σ, ksPay reStepD ki kj τ p = V)
    (hV : min ki (max (1 - kj) 0) < V) :
    ∀ᵐ p ∂σ, 0 < p ∧ p ≤ 1 ∧ 0 < τ.real (Set.Ici p) := by
  have hB0 : 0 ≤ min ki (max (1 - kj) 0) := le_min hki (le_max_right _ _)
  filter_upwards [hae] with p hp
  have hp1 : p ≤ 1 := by
    by_contra h
    rw [re25_pay_gt τ hki hkj (not_le.1 h)] at hp
    linarith
  have hES0 := ks_es_nonneg τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
  have hp0 : 0 < p := by
    by_contra h
    have : ksPay reStepD ki kj τ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hES0
    linarith
  refine ⟨hp0, hp1, ?_⟩
  by_contra h
  have h0 : τ.real (Set.Ici p) = 0 := le_antisymm (not_lt.1 h) measureReal_nonneg
  have hI := ks_real_Ici τ p
  have hs := ks_real_sum τ p
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  have e1 : τ.real (Set.Ioi p) = 0 := by linarith
  have e2 : τ.real {p} = 0 := by linarith
  have e3 : τ.real (Set.Iio p) = 1 := by linarith
  rw [re25_pay_formula τ hp1, e1, e2, e3] at hp
  nlinarith

/-- The top `u ≤ 1` of the support of a mixed strategy carried by `(0, 1]`: every `p < u` has
`Pr{p' ≥ p} > 0` and `Pr{p' > u} = 0`. -/
theorem re25_top_facts (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (h : ∀ᵐ p ∂τ, 0 < p ∧ p ≤ 1) :
    ∃ u, u ≤ 1 ∧ (∀ p, p < u → 0 < τ.real (Set.Ici p)) ∧ τ (Set.Ioi u) = 0 := by
  set S := {p | 0 < τ.real (Set.Ici p)} with hS
  have h0 : τ (Set.Iic 0) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro p hp hc
    exact absurd hc.1 (not_lt.2 hp)
  have h1 : τ (Set.Ioi 1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro p hp hc
    exact absurd hc.2 (not_le.2 hp)
  have h0S : (0 : ℝ) ∈ S := by
    change 0 < τ.real (Set.Ici 0)
    have hs := ks_real_sum τ 0
    have e1 : τ.real {0} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have e2 : τ.real (Set.Iio 0) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨1, fun p hp => ?_⟩
    by_contra hlt
    have : τ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 (not_le.1 hlt)) h1)
    change 0 < τ.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, csSup_le ⟨0, h0S⟩ fun p hp => ?_, fun p hp => ?_, ?_⟩
  · by_contra hlt
    have : τ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 (not_le.1 hlt)) h1)
    change 0 < τ.real (Set.Ici p) at hp
    linarith
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : τ.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

/-- Review Exercise 25, the top of the supports (Lemma 3's step (3) for the step demand). In a
price equilibrium both firms cannot earn more than their residual profits
`min{kᵢ, (1 − kⱼ)⁺}` if firm 1 strictly prefers undercutting to a tie at price `1`. -/
theorem re25_top {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2)
    (hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1)
    (h1 : min k1 (max (1 - k2) 0) < V1) (h2 : min k2 (max (1 - k1) 0) < V2) : False := by
  obtain ⟨hP1, hP2, hbr1, hae1, hbr2, hae2⟩ := E
  set m := min k1 1 with hm
  set T1 := min k1 (max (1 / 2) (1 - k2)) with hT1
  set B1 := min k1 (max (1 - k2) 0) with hB1
  set B2 := min k2 (max (1 - k1) 0) with hB2
  set T2 := min k2 (max (1 / 2) (1 - k1)) with hT2
  have hB10 : 0 ≤ B1 := le_min hk1 (le_max_right _ _)
  have hB20 : 0 ≤ B2 := le_min hk2 (le_max_right _ _)
  have hBT1 : B1 ≤ T1 :=
    min_le_min le_rfl (max_le (le_max_right _ _) (le_max_of_le_left (by norm_num)))
  have hT20 : 0 ≤ T2 := le_min hk2 (le_max_of_le_left (by norm_num))
  have hT2k : T2 ≤ min k2 1 := min_le_min le_rfl (max_le (by norm_num) (by linarith))
  have A1 := re25_ae_top σ2 hk1 hk2 hae1 h1
  have A2 := re25_ae_top σ1 hk2 hk1 hae2 h2
  obtain ⟨u1, hu1, hu1p, hu1n⟩ := re25_top_facts σ1 (by
    filter_upwards [A1] with p hp using ⟨hp.1, hp.2.1⟩)
  obtain ⟨u2, hu2, hu2p, hu2n⟩ := re25_top_facts σ2 (by
    filter_upwards [A2] with p hp using ⟨hp.1, hp.2.1⟩)
  -- each firm's prices lie below the other's top
  have c12 : σ1 (Set.Ioi u2) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 A1)
    intro p hp hc
    have : σ2.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 hp) hu2n)
    linarith [hc.2.2]
  have c21 : σ2 (Set.Ioi u1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 A2)
    intro p hp hc
    have : σ1.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 hp) hu1n)
    linarith [hc.2.2]
  have hu12 : u1 = u2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hp := hu2p ((u1 + u2) / 2) (by linarith)
      have : σ2.real (Set.Ici ((u1 + u2) / 2)) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ioi.2 (by linarith)) c21)
      linarith
    · have hp := hu1p ((u1 + u2) / 2) (by linarith)
      have : σ1.real (Set.Ici ((u1 + u2) / 2)) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ioi.2 (by linarith)) c12)
      linarith
  rw [← hu12] at hu2 hu2p hu2n c12
  set u := u1 with hu
  have hIoi2 : σ2.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu2n
  have hIoi1 : σ1.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu1n
  rcases (measureReal_nonneg : 0 ≤ σ2.real {u}).lt_or_eq with ha2 | ha2
  · -- firm 2 has an atom at `u`
    have hpay2 : ksPay reStepD k2 k1 σ1 u = V2 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae2 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at ha2; exact lt_irrefl _ ha2)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    have hs1 := ks_real_sum σ1 u
    have hu0 : 0 < u := by
      by_contra h
      have hES0 := ks_es_nonneg σ1 (D := reStepD) (p := u) hk2 hk1 (reStepD_nonneg u)
      have : ksPay reStepD k2 k1 σ1 u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hES0
      linarith
    rcases (measureReal_nonneg : 0 ≤ σ1.real {u}).lt_or_eq with ha1 | ha1
    · -- both firms have an atom at `u`: firm 1 undercuts
      have hpay1 : ksPay reStepD k1 k2 σ2 u = V1 := by
        obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (s := {u})
          (fun h => by
            rw [measureReal_def, h, ENNReal.toReal_zero] at ha1; exact lt_irrefl _ ha1)
        rw [Set.mem_singleton_iff.1 hp] at hpv
        exact hpv
      have hs2 := ks_real_sum σ2 u
      set a := σ2.real {u} with ha
      rw [re25_pay_formula σ2 hu2, hIoi2] at hpay1
      have hIio : σ2.real (Set.Iio u) = 1 - a := by linarith
      rw [hIio] at hpay1
      set X := m * a + B1 * (1 - a) with hX
      set Y := T1 * a + B1 * (1 - a) with hY
      have ha1' : a ≤ 1 := measureReal_le_one
      have hY0 : 0 ≤ Y := by
        have : 0 ≤ T1 * a := mul_nonneg (hB10.trans hBT1) ha2.le
        have : 0 ≤ B1 * (1 - a) := mul_nonneg hB10 (by linarith)
        linarith
      have hXY : Y < X := by
        have : T1 * a < m * a := mul_lt_mul_of_pos_right hT ha2
        linarith
      have hX0 : 0 < X := lt_of_le_of_lt hY0 hXY
      set p' := u * (X + Y) / (2 * X) with hp'
      have hp'0 : 0 ≤ p' := by positivity
      have hp'u : p' < u := by
        rw [hp', div_lt_iff₀ (by positivity)]
        nlinarith
      have hdev := hbr1 p'
      rw [re25_pay_formula σ2 (hp'u.le.trans hu2)] at hdev
      have hs' := ks_real_sum σ2 p'
      have hw : a ≤ σ2.real (Set.Ioi p') :=
        measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hp'u))
      have w2 : 0 ≤ σ2.real {p'} := measureReal_nonneg
      have w3 : 0 ≤ σ2.real (Set.Iio p') := measureReal_nonneg
      have hmB : B1 ≤ m := hBT1.trans hT.le
      have hES : X ≤ σ2.real (Set.Ioi p') * m + σ2.real {p'} * T1 +
          σ2.real (Set.Iio p') * B1 := by
        nlinarith [mul_le_mul_of_nonneg_left hBT1 w2,
          mul_le_mul_of_nonneg_right hw (show 0 ≤ m - B1 by linarith)]
      have hval : p' * X = u * (X + Y) / 2 := by rw [hp']; field_simp
      have h3 : p' * X ≤ p' * (σ2.real (Set.Ioi p') * m + σ2.real {p'} * T1 +
          σ2.real (Set.Iio p') * B1) := mul_le_mul_of_nonneg_left hES hp'0
      linarith [mul_pos hu0 (sub_pos.2 hXY)]
    · -- only firm 2 has an atom at `u`: it is undercut almost surely there
      rw [re25_pay_formula σ1 hu2, hIoi1, ← ha1] at hpay2
      have w3 : σ1.real (Set.Iio u) ≤ 1 := measureReal_le_one
      have : u * (σ1.real (Set.Iio u) * B2) ≤ B2 := by
        nlinarith [mul_le_mul_of_nonneg_right w3 hB20, mul_nonneg hu0.le hB20]
      nlinarith
  · -- firm 2 has no atom at `u`: firm 1's prices near `u` almost never sell above `B1`
    have hIci : σ2 (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 ha2.symm) hu2n
    have hTt := tendsto_measure_iInter_atTop (μ := σ2)
      (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Ici.nullMeasurableSet)
      (fun n k hnk => Set.Ici_subset_Ici.2 (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)) ⟨0, measure_ne_top _ _⟩
    rw [g9_Ici_iInter, hIci] at hTt
    have hm0 : 0 < m := lt_of_le_of_lt (le_min hk1 (le_max_of_le_left (by norm_num))) hT
    have hε : 0 < (V1 - B1) / m := div_pos (by linarith) hm0
    obtain ⟨n, hn⟩ := (hTt.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    set p0 := u - 1 / ((n : ℝ) + 1) with hp0
    have hn' : σ2.real (Set.Ici p0) < (V1 - B1) / m := ENNReal.toReal_lt_of_lt_ofReal hn
    have hp0u : p0 < u := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hnull : σ1 (Set.Ici p0) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 (hae1.and A1))
      rintro x hx ⟨hxv, hx0, hx1, -⟩
      have hx : p0 ≤ x := hx
      rw [re25_pay_formula σ2 hx1] at hxv
      have hs := ks_real_sum σ2 x
      have hI := ks_real_Ici σ2 x
      have hmono : σ2.real (Set.Ici x) ≤ σ2.real (Set.Ici p0) :=
        measureReal_mono (Set.Ici_subset_Ici.2 hx)
      have w1 : 0 ≤ σ2.real (Set.Ioi x) := measureReal_nonneg
      have w2 : 0 ≤ σ2.real {x} := measureReal_nonneg
      have w3 : 0 ≤ σ2.real (Set.Iio x) := measureReal_nonneg
      have hTm : T1 ≤ m := hT.le
      have e1 : σ2.real {x} * T1 ≤ σ2.real {x} * m := mul_le_mul_of_nonneg_left hTm w2
      have e2 : σ2.real (Set.Iio x) * B1 ≤ B1 := mul_le_of_le_one_left hB10 measureReal_le_one
      have e3 : m * σ2.real (Set.Ici x) ≤ m * σ2.real (Set.Ici p0) :=
        mul_le_mul_of_nonneg_left hmono hm0.le
      rw [hI] at e3
      have hbd : m * σ2.real (Set.Ici p0) < V1 - B1 := by
        rwa [lt_div_iff₀ hm0, mul_comm] at hn'
      set S := σ2.real (Set.Ioi x) * m + σ2.real {x} * T1 + σ2.real (Set.Iio x) * B1 with hSdef
      have hS0 : 0 ≤ S := by
        have : 0 ≤ σ2.real {x} * T1 := mul_nonneg w2 (hB10.trans hBT1)
        have : 0 ≤ σ2.real (Set.Ioi x) * m := mul_nonneg w1 hm0.le
        have : 0 ≤ σ2.real (Set.Iio x) * B1 := mul_nonneg w3 hB10
        linarith
      have hxS : x * S ≤ S := mul_le_of_le_one_left hS0 hx1
      linarith
    have := hu1p p0 hp0u
    rw [(measureReal_eq_zero_iff).2 hnull] at this
    exact lt_irrefl _ this

/-- Review Exercise 25, the bottom of the supports: if firm 1 earns `V₁ > 0`, it never charges
below `V₁/min{k₁, 1}`, so firm 2 earns at least `min{k₂, 1}V₁/min{k₁, 1}` by undercutting. -/
theorem re25_bottom {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) (hV1 : 0 < V1) :
    min k2 1 * V1 / min k1 1 ≤ V2 := by
  obtain ⟨hP1, hP2, hbr1, hae1, hbr2, hae2⟩ := E
  have hVle : V1 ≤ min k1 1 := by
    obtain ⟨p, hp⟩ := hae1.exists
    rw [← hp]; exact re25_pay_le σ2 hk1 hk2 p
  have hm0 : 0 < min k1 1 := lt_of_lt_of_le hV1 hVle
  have hlow : σ1 (Set.Iio (V1 / min k1 1)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae1)
    intro p hp hc
    have hp : p < V1 / min k1 1 := hp
    have hES0 := ks_es_nonneg σ2 (D := reStepD) (p := p) hk1 hk2 (reStepD_nonneg p)
    have hcap := ks_es_le_cap σ2 (D := reStepD) (p := p) hk1 hk2 (reStepD_nonneg p)
    have hcap' : ksExpSales reStepD k1 k2 σ2 p ≤ min k1 1 :=
      hcap.trans (min_le_min le_rfl (by unfold reStepD; split_ifs <;> norm_num))
    unfold ksPay at hc
    rcases le_or_gt p 0 with h0 | h0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hES0]
    · have := (lt_div_iff₀ hm0).1 hp
      nlinarith [mul_le_mul_of_nonneg_left hcap' h0.le]
  have hund : ∀ p, 0 ≤ p → p < V1 / min k1 1 → p * min k2 1 ≤ V2 := by
    intro p hp0 hp
    have hnull : σ1 (Set.Iic p) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 hp) hlow
    have hp1 : p ≤ 1 := by
      have : V1 / min k1 1 ≤ 1 := (div_le_one hm0).2 hVle
      linarith
    have := hbr2 p
    unfold ksPay at this
    rwa [ks_es_of_null σ1 hnull, reStepD_of_le hp1] at this
  have hV20 : 0 ≤ V2 := by have := hbr2 0; rwa [ks_pay_zero] at this
  set x := V1 / min k1 1 with hx
  have hx0 : 0 < x := div_pos hV1 hm0
  have hc0 : 0 ≤ min k2 1 := le_min hk2 zero_le_one
  have goal : x * min k2 1 ≤ V2 := by
    by_contra hlt
    push Not at hlt
    have hc : 0 < min k2 1 := by
      by_contra h
      have : min k2 1 = 0 := le_antisymm (not_lt.1 h) hc0
      rw [this, mul_zero] at hlt
      linarith
    set p := (max 0 (V2 / min k2 1) + x) / 2 with hp
    have hlt' : V2 / min k2 1 < x := (div_lt_iff₀ hc).2 hlt
    have hpx : p < x := by rw [hp]; linarith [max_lt hx0 hlt']
    have hp0 : 0 ≤ p := by rw [hp]; linarith [le_max_left 0 (V2 / min k2 1)]
    have hpV : V2 / min k2 1 < p := by rw [hp]; linarith [le_max_right 0 (V2 / min k2 1)]
    have := hund p hp0 hpx
    have := (div_lt_iff₀ hc).1 hpV
    linarith
  calc min k2 1 * V1 / min k1 1 = x * min k2 1 := by rw [hx]; ring
    _ ≤ V2 := goal

/-- **Review Exercise 25, uniqueness of the payoffs in the mixed region** (Tirole, p. 467), the
analogue of Lemma 3 for the step demand. Let `0 < q̄₂ ≤ q̄₁`, `q̄₂ < 1 < q̄₁ + q̄₂`,
`m = min{q̄₁, 1}`. In every price equilibrium the larger firm earns its residual monopoly profit
`1 − q̄₂` and the smaller one `q̄₂(1 − q̄₂)/m` (the payoffs of `review_exercise_25_mixed`). -/
theorem review_exercise_25_unique {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (H : ReMixPar k1 k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = 1 - k2 ∧ V2 = k2 * (1 - k2) / min k1 1 := by
  obtain ⟨hm, hs, hsm, hkm, hB2⟩ := H.consts
  have hk2 := H.pos
  have hk1 : 0 ≤ k1 := H.pos.le.trans H.le
  have hsum := H.sum
  have hk21 := H.lt_one
  obtain ⟨l1, -, -, -⟩ := re25_bounds hk1 hk2.le E
  have e1 : min k1 (max (1 - k2) 0) = 1 - k2 := by
    rw [max_eq_left (by linarith)]; exact min_eq_right (by linarith)
  rw [e1] at l1
  have hV1 : 0 < V1 := by linarith
  have hk2m : min k2 1 = k2 := min_eq_left hk21.le
  have b1 := re25_bottom hk1 hk2.le E hV1
  rw [hk2m] at b1
  have hV2 : 0 < V2 := lt_of_lt_of_le (by positivity) b1
  have b2 := re25_bottom hk2.le hk1 E.symm hV2
  rw [hk2m] at b2
  have hV2eq : V2 = k2 * V1 / min k1 1 := by
    refine le_antisymm ?_ b1
    rw [le_div_iff₀ hm]
    have := (div_le_iff₀ hk2).1 b2
    linarith
  have hk1h : 1 / 2 < k1 := by linarith [H.le]
  have hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1 :=
    lt_of_le_of_lt (min_le_right _ _)
      (max_lt (lt_min hk1h (by norm_num)) (lt_min (by linarith) (by linarith)))
  have hV1eq : V1 = 1 - k2 := by
    refine le_antisymm ?_ l1
    by_contra hgt
    push Not at hgt
    refine re25_top hk1 hk2.le E hT (by rw [e1]; exact hgt) ?_
    rw [hB2, hV2eq]
    have key : (1 - min k1 1) * min k1 1 ≤ k2 * (1 - k2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hkm) (show 0 ≤ min k1 1 + k2 - 1 by linarith)]
    rw [lt_div_iff₀ hm]
    nlinarith
  exact ⟨hV1eq, by rw [hV2eq, hV1eq]⟩

/-- Review Exercise 25: uniqueness of the payoffs when `q̄₂ ≤ q̄₁` and `q̄₁ + q̄₂ > 1`
(monopoly if `q̄₂ = 0`, Bertrand if `q̄₂ ≥ 1`, the mixed region otherwise). -/
theorem re25_unique_le {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk2 : 0 ≤ k2) (h21 : k2 ≤ k1)
    (hsum : 1 < k1 + k2) (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = reKSGross k1 k2 ∧ V2 = reKSGross k2 k1 := by
  have hk1 : 0 ≤ k1 := hk2.trans h21
  have g1 : reKSGross k1 k2 = max (1 - k2) 0 := by
    simp only [reKSGross, not_le.2 hsum, h21, ↓reduceIte]
  have hsum' : ¬ k2 + k1 ≤ 1 := by linarith
  obtain ⟨l1, u1, l2, u2⟩ := re25_bounds hk1 hk2 E
  rcases eq_or_lt_of_le hk2 with h0 | hpos
  · -- `q̄₂ = 0`: monopoly
    subst h0
    have hk1' : 1 < k1 := by linarith
    have g2 : reKSGross 0 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte, not_le.2 (show (0 : ℝ) < k1 by linarith),
        zero_mul, zero_div]
    rw [g1, g2, sub_zero, max_eq_left zero_le_one]
    rw [sub_zero, max_eq_left zero_le_one, min_eq_right hk1'.le] at l1
    rw [min_eq_right hk1'.le] at u1
    rw [min_eq_left (le_max_right _ _)] at l2
    rw [min_eq_left zero_le_one] at u2
    exact ⟨le_antisymm u1 l1, le_antisymm u2 l2⟩
  rcases le_or_gt 1 k2 with hk21 | hk21
  · -- both capacities cover the demand: Bertrand, zero profits
    have g2 : reKSGross k2 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs
      · exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith), mul_zero, zero_div]
    have z1 : min k1 (max (1 - k2) 0) = 0 := by
      rw [max_eq_right (by linarith)]; exact min_eq_right hk1
    have z2 : min k2 (max (1 - k1) 0) = 0 := by
      rw [max_eq_right (by linarith)]; exact min_eq_right hk2
    have m1 : min k1 1 = 1 := min_eq_right (by linarith)
    have m2 : min k2 1 = 1 := min_eq_right hk21
    have hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1 := by
      rw [max_eq_left (by linarith), m1]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    rw [z1] at l1
    rw [z2] at l2
    have hpos1 : ¬ 0 < V1 := fun hV1 => by
      have b := re25_bottom hk1 hk2 E hV1
      rw [m1, m2] at b
      exact re25_top hk1 hk2 E hT (by rw [z1]; exact hV1) (by rw [z2]; linarith)
    have hpos2 : ¬ 0 < V2 := fun hV2 => by
      have b := re25_bottom hk2 hk1 E.symm hV2
      rw [m1, m2] at b
      exact re25_top hk1 hk2 E hT (by rw [z1]; linarith) (by rw [z2]; exact hV2)
    rw [g1, g2, max_eq_right (by linarith)]
    exact ⟨le_antisymm (not_lt.1 hpos1) l1, le_antisymm (not_lt.1 hpos2) l2⟩
  · -- the mixed-strategy region
    have H : ReMixPar k1 k2 := ⟨hpos, h21, hk21, hsum⟩
    have g2 : reKSGross k2 k1 = k2 * (1 - k2) / min k1 1 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs with h
      · have he : k1 = k2 := le_antisymm h h21
        rw [he, min_eq_left hk21.le, max_eq_left (by linarith)]
        field_simp
      · rw [max_eq_left (by linarith)]
    obtain ⟨v1, v2⟩ := review_exercise_25_unique H E
    rw [g1, g2, max_eq_left (by linarith)]
    exact ⟨v1, v2⟩

/-- **Review Exercise 25, the reduced form is the only one** (Tirole, p. 467). For all capacities
`q̄₁, q̄₂ ≥ 0`, every price equilibrium (`IsKSMixedEqm`) pays exactly the reduced-form gross
profits `reKSGross q̄₁ q̄₂` and `reKSGross q̄₂ q̄₁` (existence: `review_exercise_25_reduced`). -/
theorem review_exercise_25_payoffs {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1)
    (hk2 : 0 ≤ k2) (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = reKSGross k1 k2 ∧ V2 = reKSGross k2 k1 := by
  rcases le_or_gt (k1 + k2) 1 with hs | hs
  · rw [re25_gross_pure hs, re25_gross_pure (by linarith)]
    exact (review_exercise_25_pure hk1 hk2 hs).2 σ1 σ2 V1 V2 E
  · rcases le_total k2 k1 with h | h
    · exact re25_unique_le hk2 h hs E
    · obtain ⟨v2, v1⟩ := re25_unique_le hk1 h (by linarith) E.symm
      exact ⟨v1, v2⟩

/-- **Review Exercise 25, the capacity game for any selection of price equilibria** (Tirole,
p. 467). Let `W(kᵢ, kⱼ)` be firm `i`'s payoff in some price equilibrium after every pair of
capacities (for instance `W = reKSGross`, `review_exercise_25_reduced`). Then the capacity game
with payoffs `W(kᵢ, kⱼ) − c₀kᵢ` has exactly the equilibria of `review_exercise_25_capacity`:
`q̄₁ + q̄₂ = 1` and `(1 − c₀)q̄ⱼ ≤ q̄ᵢ` for both firms. -/
theorem review_exercise_25_capacity_all {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1)
    {W : ℝ → ℝ → ℝ}
    (hW : ∀ ki kj, 0 ≤ ki → 0 ≤ kj →
      ∃ σ1 σ2, IsKSMixedEqm reStepD ki kj σ1 σ2 (W ki kj) (W kj ki)) :
    (0 ≤ k1 ∧ 0 ≤ k2 ∧ (∀ k, 0 ≤ k → W k k2 - c0 * k ≤ W k1 k2 - c0 * k1) ∧
      ∀ k, 0 ≤ k → W k k1 - c0 * k ≤ W k2 k1 - c0 * k2) ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 ∧ (1 - c0) * k2 ≤ k1 ∧ (1 - c0) * k1 ≤ k2 := by
  have hWeq : ∀ ki kj, 0 ≤ ki → 0 ≤ kj → W ki kj = reKSGross ki kj := fun ki kj hi hj => by
    obtain ⟨σ1, σ2, E⟩ := hW ki kj hi hj
    exact (review_exercise_25_payoffs hi hj E).1
  rw [← review_exercise_25_capacity hc0 hc1]
  constructor
  · rintro ⟨h1, h2, d1, d2⟩
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_⟩
    · have := d1 k hk
      rw [hWeq k k2 hk h2, hWeq k1 k2 h1 h2] at this
      exact this
    · have := d2 k hk
      rw [hWeq k k1 hk h1, hWeq k2 k1 h2 h1] at this
      exact this
  · rintro ⟨h1, h2, d1, d2⟩
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hWeq k k2 hk h2, hWeq k1 k2 h1 h2]
      exact d1 k hk
    · rw [hWeq k k1 hk h1, hWeq k2 k1 h2 h1]
      exact d2 k hk

/-- The inverse demand of the step demand: `P(Q) = 1` for `Q ≤ 1`, `0` for `Q > 1`. -/
noncomputable def reStepP (Q : ℝ) : ℝ := if Q ≤ 1 then 1 else 0

/-- **Review Exercise 25, the Cournot outcome** (Tirole, p. 467). With `P(Q) = 1` for `Q ≤ 1`,
`0` above, and cost `c₀ ∈ (0, 1)`, the Cournot equilibria are exactly the pairs `q₁, q₂ ≥ 0`
with `q₁ + q₂ = 1`. -/
theorem review_exercise_25_cournot {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    IsCourEqm reStepP (fun z => c0 * z) (fun z => c0 * z) k1 k2 ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 := by
  have hP1 : ∀ Q, Q ≤ 1 → reStepP Q = 1 := fun Q h => by simp [reStepP, h]
  have hP0 : ∀ Q, 1 < Q → reStepP Q = 0 := fun Q h => by simp [reStepP, not_le.2 h]
  have br : ∀ qj, 0 ≤ qj → qj ≤ 1 → IsCourBR reStepP (fun z => c0 * z) qj (1 - qj) := by
    intro qj h0 h1
    refine ⟨by linarith, fun y hy => ?_⟩
    unfold courProfit
    rw [hP1 (1 - qj + qj) (by linarith)]
    beta_reduce
    rcases le_or_gt (y + qj) 1 with h | h
    · rw [hP1 _ h]; nlinarith
    · rw [hP0 _ h]; nlinarith
  constructor
  · rintro ⟨⟨hk1, d1⟩, ⟨hk2, d2⟩⟩
    refine ⟨hk1, hk2, ?_⟩
    rcases lt_trichotomy (k1 + k2) 1 with h | h | h
    · exfalso
      have := d1 (1 - k2) (by linarith)
      unfold courProfit at this
      rw [hP1 (1 - k2 + k2) (by linarith), hP1 _ h.le] at this
      beta_reduce at this
      nlinarith
    · exact h
    · exfalso
      rcases eq_or_lt_of_le hk1 with h0 | h0
      · have := d2 0 le_rfl
        unfold courProfit at this
        rw [hP0 (k2 + k1) (by linarith)] at this
        beta_reduce at this
        nlinarith
      · have := d1 0 le_rfl
        unfold courProfit at this
        rw [hP0 (k1 + k2) h] at this
        beta_reduce at this
        nlinarith
  · rintro ⟨hk1, hk2, hsum⟩
    have e1 : k1 = 1 - k2 := by linarith
    have e2 : k2 = 1 - k1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [e1]; exact br k2 hk2 (by linarith)
    · rw [e2]; exact br k1 hk1 (by linarith)

/-- **Review Exercise 25** (Tirole, p. 467), the Kreps–Scheinkman conclusion for this demand.
For `c₀ ∈ (0, 1)`: every equilibrium of the reduced-form capacity game is a Cournot equilibrium
(total capacity `1`, price `1`); the symmetric Cournot pair `(1/2, 1/2)` is one; but not every
Cournot equilibrium is: with `c₀ = 1/2`, `(1/10, 9/10)` is a Cournot equilibrium and not an
equilibrium of the capacity game (firm 1 gains by expanding into the mixed-strategy region). -/
theorem review_exercise_25 {c0 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    (∀ k1 k2, IsReCapEqm c0 k1 k2 →
      IsCourEqm reStepP (fun z => c0 * z) (fun z => c0 * z) k1 k2 ∧ reStepP (k1 + k2) = 1) ∧
      IsReCapEqm c0 (1 / 2) (1 / 2) ∧
      IsCourEqm reStepP (fun z => (1 / 2 : ℝ) * z) (fun z => (1 / 2 : ℝ) * z) (1 / 10) (9 / 10) ∧
      ¬ IsReCapEqm (1 / 2) (1 / 10) (9 / 10) := by
  refine ⟨fun k1 k2 h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hk1, hk2, hs, -, -⟩ := (review_exercise_25_capacity hc0 hc1).1 h
    refine ⟨(review_exercise_25_cournot hc0 hc1).2 ⟨hk1, hk2, hs⟩, ?_⟩
    simp [reStepP, hs]
  · refine (review_exercise_25_capacity hc0 hc1).2 ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    all_goals nlinarith
  · exact (review_exercise_25_cournot (by norm_num) (by norm_num)).2
      ⟨by norm_num, by norm_num, by norm_num⟩
  · rw [review_exercise_25_capacity (by norm_num) (by norm_num)]
    norm_num

/-- **Review Exercise 25, hypothesis bundle instance**: `ReMixPar` holds, e.g., at
`q̄₁ = q̄₂ = 3/4` (and at the asymmetric `q̄₁ = 2`, `q̄₂ = 1/2`). -/
theorem reMixPar_instance : ReMixPar (3 / 4) (3 / 4) ∧ ReMixPar 2 (1 / 2) :=
  ⟨⟨by norm_num, le_rfl, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num,
    by norm_num⟩⟩

end TIO.ShortRunPriceCompetition
