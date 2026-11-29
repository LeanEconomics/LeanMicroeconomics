/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOResearchDevelopment.ValueOfInnovation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Patent races: the memoryless model

Tirole, §10.2.1 (pp. 394-396), footnotes 8-13, Exercise 10.5 and its Answer with equations
(10.4) and (10.5) (pp. 416-417).

* **The memoryless race.** Firm `i` discovers at the hazard rate `h(xᵢ)`. The probability that
  nobody has discovered by `t` is `e^{−[h(x₁)+h(x₂)]t}`, the unique solution of the hazard
  equation (`claim_10_2_a`); firm `i` is first with probability `h(xᵢ)/(h(x₁)+h(x₂))`.
* **Values as Lebesgue integrals.** `V₁`, `V₂` are defined as Tirole's integrals over `(0, ∞)`
  and their closed forms are proved (`claim_10_2_b`, `claim_10_2_c`), with the expected-value
  decomposition and the stationarity of the continuation game (`claim_10_2_stationary`).
* **Equilibrium.** Nash equilibrium (`prIsNash`, bridged to Ch 5's `IsNashPair`); at an interior
  point the first-order condition plus concavity of `h` gives a GLOBAL best response
  (`pr_global_br`). The replacement effect (`claim_10_2_f`); Reinganum's result `x₁* < x₂*` in
  the drastic case at every interior equilibrium (`claim_10_2_g`), with a concrete equilibrium
  for `h = √·` (`claim_10_2_g_instance`); the entrant is more likely to win (`claim_10_2_h`);
  footnote 13's linear limit `λh(x/λ) → x h'(0)`. For the concrete `h = √·` and the family
  `λh(x/λ)` (`prSqrtFamily`): above an explicit threshold in `λ`, every interior equilibrium of a
  nondrastic race (strict efficiency effect) has `x₁* > x₂*` and the incumbent wins with
  probability above `1/2` (`claim_10_2_i`, instance `claim_10_2_i_instance`), and the total
  hazard exceeds any given level ("very fast innovation", `footnote_10_13_fast`).
* **Exercise 10.5** (Lee-Wilde). Profit, (10.4), unique best response (strictly quasi-concave
  profit; the Answer's "strictly concave" is false, counterexample), upward-sloping reaction
  curve, (10.5), existence of the symmetric equilibrium, `dx*/dn > 0` and socially excessive
  R&D (per-lab intensity above the planner's).

Departures (see the corrections file): equilibrium strategies are restricted to constant
intensities (Tirole's memorylessness argument); "socially too much R&D" is proved for the
planner choosing a common intensity for the `n` labs; the reaction curve is upward sloping for
`n ≥ 2` (flat for `n = 1`); the large-scale results of p. 396 and footnote 13 are proved for
`h = √·` only, at interior equilibria.
-/

namespace TIO.ResearchDevelopment

/-! ### Discounting a constant flow under a constant hazard -/

/-- `∫₀^∞ e^{−rt} e^{−at} K dt = K/(r + a)` whenever `r + a > 0`. -/
theorem pr_integral {r a : ℝ} (h : 0 < r + a) (K : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-a * t) * K = K / (r + a) := by
  have hf : (fun t : ℝ => Real.exp (-r * t) * Real.exp (-a * t) * K) =
      fun t => K * Real.exp (-(r + a) * t) := by
    funext t
    rw [← Real.exp_add, show -r * t + -a * t = -(r + a) * t by ring, mul_comm]
  have h0 := TIO.EntryAccommodationExit.pvTail_eq h 0 K
  unfold TIO.EntryAccommodationExit.pvTail at h0
  rw [hf, h0, mul_zero, Real.exp_zero, mul_one]

/-- The same integral started at a date `s`, rescaled by `e^{(r+a)s}`. -/
theorem pr_integral_from {r a : ℝ} (h : 0 < r + a) (K s : ℝ) :
    Real.exp ((r + a) * s) *
      ∫ t in Set.Ioi s, Real.exp (-r * t) * Real.exp (-a * t) * K = K / (r + a) := by
  have hf : (fun t : ℝ => Real.exp (-r * t) * Real.exp (-a * t) * K) =
      fun t => K * Real.exp (-(r + a) * t) := by
    funext t
    rw [← Real.exp_add, show -r * t + -a * t = -(r + a) * t by ring, mul_comm]
  have h0 := TIO.EntryAccommodationExit.pvTail_eq h s K
  unfold TIO.EntryAccommodationExit.pvTail at h0
  rw [hf, h0, mul_div_assoc', mul_left_comm, ← Real.exp_add,
    show (r + a) * s + -(r + a) * s = 0 by ring, Real.exp_zero, mul_one]

/-! ### §10.2.1 The memoryless race (p. 395) -/

/-- **Claim** (Tirole, §10.2.1, p. 395). In the Poisson race started at date `0`, firm `i`
discovers at the constant hazard rate `hᵢ = h(xᵢ)`, independently of its rival. (i) The
probability that nobody has discovered by `t` is `e^{−h₁t} e^{−h₂t} = e^{−(h₁+h₂)t}`;
(ii) it is the unique solution `S` of the hazard equation `S' = −(h₁ + h₂)S`, `S(0) = 1`. -/
theorem claim_10_2_a (h₁ h₂ : ℝ) :
    (∀ t, Real.exp (-h₁ * t) * Real.exp (-h₂ * t) = Real.exp (-(h₁ + h₂) * t)) ∧
      ∀ S : ℝ → ℝ, (∀ t, HasDerivAt S (-(h₁ + h₂) * S t) t) → S 0 = 1 →
        ∀ t, S t = Real.exp (-(h₁ + h₂) * t) := by
  refine ⟨fun t => by rw [← Real.exp_add]; ring_nf, fun S hS hS0 t => ?_⟩
  set k := h₁ + h₂
  have hg : ∀ u, HasDerivAt (fun u => S u * Real.exp (k * u)) 0 u := by
    intro u
    have he : HasDerivAt (fun u => Real.exp (k * u)) (Real.exp (k * u) * k) u := by
      simpa using ((hasDerivAt_id u).const_mul k).exp
    convert (hS u).mul he using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  simp only [hS0, mul_zero, Real.exp_zero, mul_one] at hc
  have hpos : Real.exp (k * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -k * t = -(k * t) by ring, Real.exp_neg]
  field_simp
  exact hc

/-- Probability that firm `1` is the first to discover: the density of "firm 1 first at `t`" is
`e^{−(h₁+h₂)t} h₁`, and it integrates to `h₁/(h₁ + h₂)`. -/
theorem pr_first_prob {h₁ h₂ : ℝ} (h : 0 < h₁ + h₂) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(h₁ + h₂) * t) * h₁ = h₁ / (h₁ + h₂) := by
  have := pr_integral (r := 0) (a := h₁ + h₂) (by simpa using h) h₁
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add] at this
  exact this

/-- The monopolist's expected discounted value `V₁(x₁, x₂)` (Tirole, p. 395), defined as the
integral `∫₀^∞ e^{−rt} e^{−[h(x₁)+h(x₂)]t} (Πᵐ(c̄) − x₁ + h(x₁)Πᵐ(c̲)/r + h(x₂)Πᵈ(c̄,c̲)/r) dt`.
Arguments: `Bm = Πᵐ(c̄)`, `Pm = Πᵐ(c̲)`, `Pd1 = Πᵈ(c̄, c̲)`. -/
noncomputable def prV1 (h : ℝ → ℝ) (r Bm Pm Pd1 x₁ x₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
    (Bm - x₁ + h x₁ * (Pm / r) + h x₂ * (Pd1 / r))

/-- The entrant's expected discounted value `V₂(x₁, x₂)` (Tirole, p. 395), the integral
`∫₀^∞ e^{−rt} e^{−[h(x₁)+h(x₂)]t} (h(x₂)Πᵈ(c̲,c̄)/r − x₂) dt`; `Pd2 = Πᵈ(c̲, c̄)`. -/
noncomputable def prV2 (h : ℝ → ℝ) (r Pd2 x₁ x₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
    (h x₂ * (Pd2 / r) - x₂)

/-- **Claim** (Tirole, §10.2.1, p. 395). The closed form
`V₁ = [Πᵐ(c̄) − x₁ + h(x₁)Πᵐ(c̲)/r + h(x₂)Πᵈ(c̄,c̲)/r] / (r + h(x₁) + h(x₂))`. -/
theorem claim_10_2_b {h : ℝ → ℝ} {r : ℝ} (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hD : 0 < r + h x₁ + h x₂) :
    prV1 h r Bm Pm Pd1 x₁ x₂ =
      (Bm - x₁ + h x₁ * (Pm / r) + h x₂ * (Pd1 / r)) / (r + h x₁ + h x₂) := by
  unfold prV1
  rw [pr_integral (by linarith), ← add_assoc]

/-- **Claim** (Tirole, §10.2.1, p. 395). The closed form
`V₂ = [h(x₂)Πᵈ(c̲,c̄)/r − x₂] / (r + h(x₁) + h(x₂))`. -/
theorem claim_10_2_c {h : ℝ → ℝ} {r : ℝ} (Pd2 : ℝ) {x₁ x₂ : ℝ} (hD : 0 < r + h x₁ + h x₂) :
    prV2 h r Pd2 x₁ x₂ = (h x₂ * (Pd2 / r) - x₂) / (r + h x₁ + h x₂) := by
  unfold prV2
  rw [pr_integral (by linarith), ← add_assoc]

/-- **Claim** (Tirole, §10.2.1, p. 395), expected-value form of `V₁`. With `h₁ + h₂ > 0` the
discovery date `τ` is exponential with rate `h₁ + h₂`, `E e^{−rτ} = (h₁ + h₂)/(r + h₁ + h₂)`
(an integral against the density), and firm `i` wins with probability `hᵢ/(h₁ + h₂)`:
`V₁ = (Πᵐ(c̄) − x₁)(1 − E e^{−rτ})/r + E e^{−rτ}·[(h₁/(h₁+h₂))Πᵐ(c̲)/r + (h₂/(h₁+h₂))Πᵈ/r]`. -/
theorem claim_10_2_b_expected {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hpos : 0 < h x₁ + h x₂) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h x₁ + h x₂) * t) *
        (h x₁ + h x₂)) = (h x₁ + h x₂) / (r + (h x₁ + h x₂)) ∧
      prV1 h r Bm Pm Pd1 x₁ x₂ =
        (Bm - x₁) * (1 - (h x₁ + h x₂) / (r + (h x₁ + h x₂))) / r +
          (h x₁ + h x₂) / (r + (h x₁ + h x₂)) *
            (h x₁ / (h x₁ + h x₂) * (Pm / r) + h x₂ / (h x₁ + h x₂) * (Pd1 / r)) := by
  refine ⟨pr_integral (by linarith) _, ?_⟩
  rw [claim_10_2_b Bm Pm Pd1 (by linarith)]
  have h1 : r + (h x₁ + h x₂) ≠ 0 := by linarith
  have h2 : r + h x₁ + h x₂ ≠ 0 := by linarith
  have h3 : h x₁ + h x₂ ≠ 0 := hpos.ne'
  have h4 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- **Claim** (Tirole, §10.2.1, p. 395: "the game starting at that moment is identical to the
initial game"). With constant intensities, the value at any date `s` conditional on no discovery
before `s` (discounted to `s`, divided by the survival probability `e^{−(h₁+h₂)s}`) equals the
value at date `0`, for every flow `K`. -/
theorem claim_10_2_stationary {r h₁ h₂ : ℝ} (hD : 0 < r + (h₁ + h₂)) (K s : ℝ) :
    Real.exp (r * s) / Real.exp (-(h₁ + h₂) * s) *
        (∫ t in Set.Ioi s, Real.exp (-r * t) * Real.exp (-(h₁ + h₂) * t) * K) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h₁ + h₂) * t) * K := by
  rw [pr_integral hD, ← pr_integral_from hD K s, ← Real.exp_sub]
  congr 2
  ring

/-! ### Equilibrium -/

/-- **Claim** (Tirole, §10.2.1, p. 395: definition). A Nash equilibrium of the race in
(constant) research intensities: `xᵢ* ≥ 0` maximises `Vᵢ` over `xᵢ ≥ 0` given `xⱼ*`. -/
def prIsNash (h : ℝ → ℝ) (r Bm Pm Pd1 Pd2 x₁ x₂ : ℝ) : Prop :=
  0 ≤ x₁ ∧ 0 ≤ x₂ ∧ (∀ y, 0 ≤ y → prV1 h r Bm Pm Pd1 y x₂ ≤ prV1 h r Bm Pm Pd1 x₁ x₂) ∧
    ∀ y, 0 ≤ y → prV2 h r Pd2 x₁ y ≤ prV2 h r Pd2 x₁ x₂

/-- **Claim** (Tirole, §10.2.1, p. 395) `claim_10_2_d`: `prIsNash` is Ch 5's Nash equilibrium
(`IsNashPair`, p. 206) of the game with action sets `{x // 0 ≤ x}` and payoffs `V₁`, `V₂`. -/
theorem claim_10_2_d (h : ℝ → ℝ) (r Bm Pm Pd1 Pd2 : ℝ) (x₁ x₂ : {x : ℝ // 0 ≤ x}) :
    prIsNash h r Bm Pm Pd1 Pd2 x₁.1 x₂.1 ↔
      TIO.ShortRunPriceCompetition.IsNashPair
        (fun a b : {x : ℝ // 0 ≤ x} => prV1 h r Bm Pm Pd1 a.1 b.1)
        (fun a b : {x : ℝ // 0 ≤ x} => prV2 h r Pd2 b.1 a.1) x₁ x₂ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun b => h1 b.1 b.2, fun b => h2 b.1 b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x₁.2, x₂.2, fun y hy => h1 ⟨y, hy⟩, fun y hy => h2 ⟨y, hy⟩⟩

/-- The ratio form shared by `V₁`, `V₂` and the profit of Exercise 10.5:
`W(y) = (a − y + m h(y)) / (c + h(y))`. -/
noncomputable def prW (h : ℝ → ℝ) (a m c y : ℝ) : ℝ := (a - y + m * h y) / (c + h y)

/-- The numerator of `W'(y)` when `h'(y) = d`. -/
def prNum (h : ℝ → ℝ) (a m c d y : ℝ) : ℝ :=
  (-1 + m * d) * (c + h y) - (a - y + m * h y) * d

theorem pr_V1_eq_W {h : ℝ → ℝ} {r : ℝ} (Bm Pm Pd1 : ℝ) {x₁ x₂ : ℝ}
    (hD : 0 < r + h x₁ + h x₂) :
    prV1 h r Bm Pm Pd1 x₁ x₂ = prW h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) x₁ := by
  rw [claim_10_2_b Bm Pm Pd1 hD]
  unfold prW
  congr 1 <;> ring

theorem pr_V2_eq_W {h : ℝ → ℝ} {r : ℝ} (Pd2 : ℝ) {x₁ x₂ : ℝ} (hD : 0 < r + h x₁ + h x₂) :
    prV2 h r Pd2 x₁ x₂ = prW h 0 (Pd2 / r) (r + h x₁) x₂ := by
  rw [claim_10_2_c Pd2 hD]
  unfold prW
  congr 1
  ring

/-- The derivative of `W`: `W'(y) = prNum/(c + h(y))²`. -/
theorem pr_W_hasDerivAt {h : ℝ → ℝ} {a m c d y : ℝ} (hd : HasDerivAt h d y)
    (hD : c + h y ≠ 0) :
    HasDerivAt (prW h a m c) (prNum h a m c d y / (c + h y) ^ 2) y := by
  have hN : HasDerivAt (fun y => a - y + m * h y) (-1 + m * d) y :=
    (((hasDerivAt_const y a).sub (hasDerivAt_id' y)).add (hd.const_mul m)).congr_deriv
      (by ring)
  have hDen : HasDerivAt (fun y => c + h y) d y := hd.const_add c
  have := hN.div hDen hD
  unfold prW prNum
  exact this

/-- The first-order condition `W'(y) = 0` in the form `d (m − W(y)) = 1`. -/
theorem pr_foc_iff {h : ℝ → ℝ} {a m c d y : ℝ} (hD : 0 < c + h y) :
    prNum h a m c d y = 0 ↔ d * (m - prW h a m c y) = 1 := by
  unfold prNum prW
  have hD' := hD.ne'
  constructor
  · intro h0
    field_simp
    linarith
  · intro h1
    field_simp at h1
    linarith

/-- Tangent-line inequality for a concave `h` on `[0, ∞)` differentiable at `x ≥ 0`. -/
theorem pr_tangent {h : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) h) {x d : ℝ} (hx : 0 ≤ x)
    (hd : HasDerivAt h d x) {y : ℝ} (hy : 0 ≤ y) : h y ≤ h x + d * (y - x) := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have h1 := hc.le_slope_of_hasDerivAt (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hx) hlt hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    nlinarith
  · simp
  · have h1 := hc.slope_le_of_hasDerivAt (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hgt hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    nlinarith

/-- Strict tangent-line inequality for a strictly concave `h`. -/
theorem pr_tangent_strict {h : ℝ → ℝ} (hc : StrictConcaveOn ℝ (Set.Ici 0) h) {x d : ℝ}
    (hx : 0 ≤ x) (hd : HasDerivAt h d x) {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ x) :
    h y < h x + d * (y - x) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hc.lt_slope_of_hasDerivAt (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hx) hlt hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h1
    nlinarith
  · have h1 := hc.slope_lt_of_hasDerivAt (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hgt hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h1
    nlinarith

/-- **Global best response from the first-order condition.** If `h` satisfies the tangent-line
inequality at `x` (e.g. `h` concave), `h'(x) = d > 0`, the denominators are positive on
`[0, ∞)` and `d (m − W(x)) = 1`, then `x` maximises `W` over `[0, ∞)`. -/
theorem pr_global_br {h : ℝ → ℝ} {a m c x d : ℝ} (hDen : ∀ y, 0 ≤ y → 0 < c + h y)
    (hx : 0 ≤ x) (htan : ∀ y, 0 ≤ y → h y ≤ h x + d * (y - x)) (hd : 0 < d)
    (hfoc : d * (m - prW h a m c x) = 1) : ∀ y, 0 ≤ y → prW h a m c y ≤ prW h a m c x := by
  intro y hy
  set w := prW h a m c x with hw
  have hmw : 0 < m - w := by
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hDx := hDen x hx
  have hgx : a - x + m * h x = w * (c + h x) := by
    rw [hw]; unfold prW; field_simp
  have key : a - y + m * h y ≤ w * (c + h y) := by
    have := htan y hy
    nlinarith
  unfold prW
  rw [div_le_iff₀ (hDen y hy)]
  exact key

/-- Strict version: with the strict tangent inequality, `x` is the unique maximiser. -/
theorem pr_global_br_strict {h : ℝ → ℝ} {a m c x d : ℝ} (hDen : ∀ y, 0 ≤ y → 0 < c + h y)
    (hx : 0 ≤ x) (htan : ∀ y, 0 ≤ y → y ≠ x → h y < h x + d * (y - x)) (hd : 0 < d)
    (hfoc : d * (m - prW h a m c x) = 1) :
    ∀ y, 0 ≤ y → y ≠ x → prW h a m c y < prW h a m c x := by
  intro y hy hne
  set w := prW h a m c x with hw
  have hmw : 0 < m - w := by
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hDx := hDen x hx
  have hgx : a - x + m * h x = w * (c + h x) := by
    rw [hw]; unfold prW; field_simp
  have key : a - y + m * h y < w * (c + h y) := by
    have := htan y hy hne
    nlinarith
  unfold prW
  rw [div_lt_iff₀ (hDen y hy)]
  exact key

/-- At an interior maximiser the first-order condition holds. -/
theorem pr_foc_of_max {h : ℝ → ℝ} {a m c x d : ℝ} (hx : 0 < x) (hd : HasDerivAt h d x)
    (hDx : 0 < c + h x) (hmax : ∀ y, 0 ≤ y → prW h a m c y ≤ prW h a m c x) :
    d * (m - prW h a m c x) = 1 := by
  have hloc : IsLocalMax (prW h a m c) x :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hmax y (le_of_lt hy)
  have h0 := hloc.hasDerivAt_eq_zero (pr_W_hasDerivAt (a := a) (m := m) hd hDx.ne')
  have hnum : prNum h a m c d x = 0 := by
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · exact h1
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hDx.ne'
  exact (pr_foc_iff hDx).1 hnum

/-- **Claim** (Tirole, §10.2.1, pp. 395-396), equilibrium characterisation. For `h ≥ 0` concave
on `[0, ∞)` and interior intensities `x₁, x₂ > 0` where `h` is differentiable with positive
derivatives `d₁, d₂`, `(x₁, x₂)` is a Nash equilibrium (global best responses) iff both
first-order conditions `∂V₁/∂x₁ = ∂V₂/∂x₂ = 0` hold, written `dᵢ (mᵢ − Vᵢ) = 1`. -/
theorem claim_10_2_d_foc {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    {r Bm Pm Pd1 Pd2 : ℝ} (hr : 0 < r) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hp₁ : 0 < d₁) (hp₂ : 0 < d₂) :
    prIsNash h r Bm Pm Pd1 Pd2 x₁ x₂ ↔
      d₁ * (Pm / r - prV1 h r Bm Pm Pd1 x₁ x₂) = 1 ∧
        d₂ * (Pd2 / r - prV2 h r Pd2 x₁ x₂) = 1 := by
  have hD : ∀ y z, 0 < r + h y + h z := fun y z => by linarith [hnn y, hnn z]
  rw [pr_V1_eq_W _ _ _ (hD x₁ x₂), pr_V2_eq_W _ (hD x₁ x₂)]
  constructor
  · rintro ⟨-, -, hN1, hN2⟩
    refine ⟨pr_foc_of_max hx₁ hd₁ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_,
      pr_foc_of_max hx₂ hd₂ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_⟩
    · rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
      exact hN1 y hy
    · rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
      exact hN2 y hy
  · rintro ⟨F1, F2⟩
    refine ⟨hx₁.le, hx₂.le, fun y hy => ?_, fun y hy => ?_⟩
    · rw [pr_V1_eq_W _ _ _ (hD y x₂), pr_V1_eq_W _ _ _ (hD x₁ x₂)]
      exact pr_global_br (fun z _ => by linarith [hnn z, hnn x₂]) hx₁.le
        (fun z hz => pr_tangent hconc hx₁.le hd₁ hz) hp₁ F1 y hy
    · rw [pr_V2_eq_W _ (hD x₁ y), pr_V2_eq_W _ (hD x₁ x₂)]
      exact pr_global_br (fun z _ => by linarith [hnn z, hnn x₁]) hx₂.le
        (fun z hz => pr_tangent hconc hx₂.le hd₂ hz) hp₂ F2 y hy

/-! ### The efficiency and replacement effects (p. 395) -/

/-- **Claim** (Tirole, §10.2.1, p. 395). The efficiency effect `(10.1)` is the comparison of the
numerators' gains: the monopolist's net gain from preempting, `Πᵐ(c̲) − Πᵈ(c̄, c̲)`, is at least
the entrant's gain `Πᵈ(c̲, c̄)`. In the drastic case (`Πᵈ(c̄,c̲) = 0`, `Πᵈ(c̲,c̄) = Πᵐ(c̲)`) the
two gains are equal: there is no efficiency effect. -/
theorem claim_10_2_e (Pm Pd1 Pd2 : ℝ) :
    (EfficiencyEffect Pm Pd1 Pd2 ↔ Pd2 ≤ Pm - Pd1) ∧ Pm - 0 = Pm := by
  unfold EfficiencyEffect
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, sub_zero Pm⟩

/-- `∂V₁/∂x₁` at `(x₁, x₂)` when `h'(x₁) = d`, as a function of the pre-innovation profit. -/
noncomputable def prV1x (h : ℝ → ℝ) (d r Bm Pm Pd1 x₁ x₂ : ℝ) : ℝ :=
  prNum h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) d x₁ / (r + h x₂ + h x₁) ^ 2

/-- **Claim** (Tirole, §10.2.1, p. 395, the replacement effect). `prV1x` is `∂V₁/∂x₁`, and
`∂/∂Πᵐ(c̄) (∂V₁/∂x₁) = −h'(x₁)/(r + h(x₁) + h(x₂))² < 0`: the marginal productivity of the
monopolist's R&D decreases with its pre-innovation profit. -/
theorem claim_10_2_f {h : ℝ → ℝ} (hnn : ∀ x, 0 ≤ h x) {r d : ℝ} (hr : 0 < r) (Bm Pm Pd1 : ℝ)
    {x₁ x₂ : ℝ} (hd : HasDerivAt h d x₁) (hdpos : 0 < d) :
    HasDerivAt (fun y => prV1 h r Bm Pm Pd1 y x₂) (prV1x h d r Bm Pm Pd1 x₁ x₂) x₁ ∧
      HasDerivAt (fun B => prV1x h d r B Pm Pd1 x₁ x₂) (-d / (r + h x₂ + h x₁) ^ 2) Bm ∧
        -d / (r + h x₂ + h x₁) ^ 2 < 0 := by
  have hD : ∀ y, 0 < r + h y + h x₂ := fun y => by linarith [hnn y, hnn x₂]
  have hfun : (fun y => prV1 h r Bm Pm Pd1 y x₂) =
      prW h (Bm + h x₂ * (Pd1 / r)) (Pm / r) (r + h x₂) := by
    funext y; exact pr_V1_eq_W Bm Pm Pd1 (hD y)
  have hD1 : 0 < r + h x₂ + h x₁ := by linarith [hnn x₁, hnn x₂]
  refine ⟨?_, ?_, div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
  · rw [hfun]
    exact pr_W_hasDerivAt hd hD1.ne'
  · have hlin : (fun B => prV1x h d r B Pm Pd1 x₁ x₂) =
        fun B => prV1x h d r 0 Pm Pd1 x₁ x₂ + B * (-d / (r + h x₂ + h x₁) ^ 2) := by
      funext B; unfold prV1x prNum; ring
    rw [hlin]
    simpa using ((hasDerivAt_id Bm).mul_const (-d / (r + h x₂ + h x₁) ^ 2)).const_add
      (prV1x h d r 0 Pm Pd1 x₁ x₂)

/-! ### The drastic case (Reinganum 1983, pp. 395-396) -/

/-- **Claim** (Tirole, §10.2.1, pp. 395-396, Reinganum 1983). Drastic innovation
(`Πᵈ(c̄,c̲) = 0`, `Πᵈ(c̲,c̄) = Πᵐ(c̲)`), `Πᵐ(c̄) > 0`, `h ≥ 0` concave on `[0, ∞)`. At every
Nash equilibrium with interior intensities `x₁*, x₂* > 0` (where `h` is differentiable, with
`h'(x₁*) > 0`) the replacement effect dominates: `x₁* < x₂*`. The proof compares the two
first-order conditions `∂V₁/∂x₁ = ∂V₂/∂x₂ = 0` (p. 396). -/
theorem claim_10_2_g {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    {r Bm Pm : ℝ} (hr : 0 < r) (hB : 0 < Bm) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hpos : 0 < d₁)
    (hN : prIsNash h r Bm Pm 0 Pm x₁ x₂) : x₁ < x₂ := by
  obtain ⟨-, -, hN1, hN2⟩ := hN
  have hD : ∀ y z, 0 < r + h y + h z := fun y z => by linarith [hnn y, hnn z]
  -- first-order conditions
  have F1 : d₁ * (Pm / r - prW h (Bm + h x₂ * (0 / r)) (Pm / r) (r + h x₂) x₁) = 1 := by
    refine pr_foc_of_max hx₁ hd₁ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
    exact hN1 y hy
  have F2 : d₂ * (Pm / r - prW h 0 (Pm / r) (r + h x₁) x₂) = 1 := by
    refine pr_foc_of_max hx₂ hd₂ (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
    exact hN2 y hy
  set P := Pm / r
  set h₁ := h x₁
  set h₂ := h x₂
  have hDp : 0 < r + h₂ + h₁ := by linarith [hnn x₁, hnn x₂]
  have hDp' : 0 < r + h₁ + h₂ := by linarith
  -- rearranged FOCs: `dᵢ · Bracketᵢ = r + h₁ + h₂`
  have hW1 : prW h (Bm + h₂ * (0 / r)) P (r + h₂) x₁ * (r + h₂ + h₁) =
      Bm + h₂ * (0 / r) - x₁ + P * h₁ := by
    unfold prW; exact div_mul_cancel₀ _ hDp.ne'
  have hW2 : prW h 0 P (r + h₁) x₂ * (r + h₁ + h₂) = 0 - x₂ + P * h₂ := by
    unfold prW; exact div_mul_cancel₀ _ hDp'.ne'
  have E1 : d₁ * (P * (r + h₂) + x₁ - Bm) = r + h₁ + h₂ := by
    linear_combination (r + h₂ + h₁) * F1 + d₁ * hW1
  have E2 : d₂ * (P * (r + h₁) + x₂) = r + h₁ + h₂ := by
    linear_combination (r + h₁ + h₂) * F2 + d₂ * hW2
  by_contra hcon0
  have hcon := not_lt.1 hcon0
  have T1 := pr_tangent hconc hx₁.le hd₁ hx₂.le
  have T0 := pr_tangent hconc hx₁.le hd₁ le_rfl
  have T2 := pr_tangent hconc hx₂.le hd₂ hx₁.le
  have h00 := hnn 0
  -- `d₁ P > 1`
  have hdP : 1 < d₁ * P := by
    have : (d₁ * P - 1) * (r + h₂) = h₁ - d₁ * x₁ + d₁ * Bm := by linarith
    have hpos' : 0 < (d₁ * P - 1) * (r + h₂) := by
      rw [this]; nlinarith
    have hr2 : 0 < r + h₂ := by linarith [hnn x₂]
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hP : 0 < P := by
    by_contra hle; have hle' := not_lt.1 hle; nlinarith
  -- `d₂ ≥ d₁`
  have hd21 : d₁ ≤ d₂ := by
    rcases eq_or_lt_of_le hcon with heq | hlt
    · subst heq; exact (hd₁.unique hd₂).le
    · nlinarith
  have hB1 : 0 < P * (r + h₂) + x₁ - Bm := by
    by_contra hle; have hle' := not_lt.1 hle; nlinarith
  have hgap : P * (r + h₂) + x₁ - Bm + Bm ≤ P * (r + h₁) + x₂ := by
    nlinarith
  nlinarith

/-- **Claim** (Tirole, p. 396) `claim_10_2_h`: in the drastic case there is a tendency toward
"entry": at an interior equilibrium, with `h` strictly increasing, the entrant is the first to
innovate with probability `h(x₂*)/(h(x₁*) + h(x₂*)) > 1/2`. -/
theorem claim_10_2_h {h : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) h) (hnn : ∀ x, 0 ≤ h x)
    (hmono : StrictMonoOn h (Set.Ici 0))
    {r Bm Pm : ℝ} (hr : 0 < r) (hB : 0 < Bm) {x₁ x₂ d₁ d₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hd₁ : HasDerivAt h d₁ x₁) (hd₂ : HasDerivAt h d₂ x₂) (hpos : 0 < d₁)
    (hN : prIsNash h r Bm Pm 0 Pm x₁ x₂) :
    1 / 2 < ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(h x₂ + h x₁) * t) * h x₂ := by
  have hlt := claim_10_2_g hconc hnn hr hB hx₁ hx₂ hd₁ hd₂ hpos hN
  have hh : h x₁ < h x₂ := hmono (Set.mem_Ici.2 hx₁.le) (Set.mem_Ici.2 hx₂.le) hlt
  have h1 := hnn x₁
  rw [pr_first_prob (by linarith), lt_div_iff₀ (by linarith)]
  linarith

/-- The concrete technology `h(x) = √x` is strictly concave on `[0, ∞)` and nonnegative. -/
theorem pr_sqrt_concave : StrictConcaveOn ℝ (Set.Ici 0) Real.sqrt := Real.strictConcaveOn_sqrt

theorem pr_sqrt_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'

/-- **Claim** (Tirole, pp. 395-396), instance. With `h = √·`, `r = 1`, `Πᵐ(c̄) = 183/125`,
`Πᵐ(c̲) = 78/25` (drastic), the pair `(x₁*, x₂*) = (1, 36/25)` is a Nash equilibrium (global
best responses), interior, with `x₁* < x₂*` as Reinganum's result predicts. -/
theorem claim_10_2_g_instance :
    prIsNash Real.sqrt 1 (183 / 125) (78 / 25) 0 (78 / 25) 1 (36 / 25) ∧ (1 : ℝ) < 36 / 25 := by
  have hs1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hs2 : Real.sqrt (36 / 25) = 6 / 5 := by
    rw [show (36 / 25 : ℝ) = (6 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnn : ∀ x, 0 ≤ Real.sqrt x := Real.sqrt_nonneg
  have hD : ∀ y z, 0 < 1 + Real.sqrt y + Real.sqrt z := fun y z => by
    linarith [hnn y, hnn z]
  have hc := pr_sqrt_concave.concaveOn
  refine ⟨⟨by norm_num, by norm_num, fun y hy => ?_, fun y hy => ?_⟩, by norm_num⟩
  · rw [pr_V1_eq_W _ _ _ (hD y _), pr_V1_eq_W _ _ _ (hD 1 _)]
    have hd := pr_sqrt_hasDerivAt (x := 1) one_pos
    rw [hs1] at hd
    refine pr_global_br (d := 1 / (2 * 1)) (fun y _ => by linarith [hnn y]) zero_le_one
      (fun z hz => pr_tangent hc zero_le_one hd hz) (by norm_num) ?_ y hy
    unfold prW
    rw [hs1, hs2]
    norm_num
  · rw [pr_V2_eq_W _ (hD 1 y), pr_V2_eq_W _ (hD 1 _)]
    have hd := pr_sqrt_hasDerivAt (x := 36 / 25) (by norm_num)
    rw [hs2] at hd
    refine pr_global_br (d := 1 / (2 * (6 / 5))) (fun y _ => by linarith [hnn y]) (by norm_num)
      (fun z hz => pr_tangent hc (by norm_num) hd hz) (by norm_num) ?_ y hy
    unfold prW
    rw [hs1, hs2]
    norm_num

/-- **Footnote 13** (Tirole, pp. 396-397). For the family `λh(x/λ)` with `h(0) = 0` and `h`
differentiable at `0`, `λh(x/λ) → x h'(0)` as `λ → ∞`: the discovery rate becomes almost
linear in research intensity. -/
theorem footnote_10_13 {h : ℝ → ℝ} {d : ℝ} (h0 : h 0 = 0) (hd : HasDerivAt h d 0) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ => lam * h (x / lam)) Filter.atTop (nhds (x * d)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h0]
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hlim : Filter.Tendsto (fun lam : ℝ => x / lam) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
    · filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
      exact div_ne_zero hx hlam.ne'
  have hc := (hs.comp hlim).const_mul x
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
  simp only [Function.comp_apply, slope_def_field, h0, sub_zero]
  field_simp

/-! ### Large-scale technologies `λh(x/λ)` with `h = √·` (p. 396 and footnote 13) -/

/-- The large-scale technology `λh(x/λ)` of p. 396 for the concrete `h = √·`. -/
noncomputable def prSqrtFamily (lam : ℝ) : ℝ → ℝ := fun x => lam * Real.sqrt (x / lam)

theorem pr_sqrt_family_nonneg {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : 0 ≤ prSqrtFamily lam x :=
  mul_nonneg hlam.le (Real.sqrt_nonneg _)

theorem pr_sqrt_family_hasDerivAt {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (prSqrtFamily lam) (1 / (2 * Real.sqrt (x / lam))) x := by
  have hs : 0 < Real.sqrt (x / lam) := Real.sqrt_pos.2 (div_pos hx hlam)
  have h1 : HasDerivAt (fun y => y / lam) (1 / lam) x := (hasDerivAt_id x).div_const lam
  have h2 := ((Real.hasDerivAt_sqrt (div_pos hx hlam).ne').comp x h1).const_mul lam
  have e : 1 / (2 * Real.sqrt (x / lam)) = lam * (1 / (2 * Real.sqrt (x / lam)) * (1 / lam)) := by
    field_simp
  rw [e]
  exact h2

theorem pr_sqrt_family_tangent {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) {y : ℝ} (hy : 0 ≤ y) :
    prSqrtFamily lam y ≤ prSqrtFamily lam x + 1 / (2 * Real.sqrt (x / lam)) * (y - x) := by
  have ht := pr_tangent pr_sqrt_concave.concaveOn (div_pos hx hlam).le
    (pr_sqrt_hasDerivAt (div_pos hx hlam)) (div_nonneg hy hlam.le)
  unfold prSqrtFamily
  have e : lam * (1 / (2 * Real.sqrt (x / lam)) * (y / lam - x / lam)) =
      1 / (2 * Real.sqrt (x / lam)) * (y - x) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht hlam.le]

/-- The incumbent's first-order condition in the `λ`-race with `h = √·`, at an equilibrium
with `x₁ > 0`, in terms of `sᵢ = √(xᵢ/λ)` (so `λh(xᵢ/λ) = λsᵢ`, `h'` term `1/(2s₁)`):
`(Πᵐ/r)(r + λs₂) + x₁ − Πᵐ(c̄) − λs₂Πᵈ(c̄,c̲)/r = 2s₁(r + λs₁ + λs₂)`. -/
theorem pr_sqrt_family_foc₁ {r Bm Pm Pd1 Pd2 lam x₁ x₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hx₁ : 0 < x₁) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    Pm / r * (r + lam * Real.sqrt (x₂ / lam)) + x₁ - Bm -
        lam * Real.sqrt (x₂ / lam) * (Pd1 / r) =
      2 * Real.sqrt (x₁ / lam) *
        (r + lam * Real.sqrt (x₁ / lam) + lam * Real.sqrt (x₂ / lam)) := by
  obtain ⟨-, -, hN1, -⟩ := hN
  have hnn := pr_sqrt_family_nonneg hlam
  have hD : ∀ y z, 0 < r + prSqrtFamily lam y + prSqrtFamily lam z := fun y z => by
    linarith [hnn y, hnn z]
  have hs : 0 < Real.sqrt (x₁ / lam) := Real.sqrt_pos.2 (div_pos hx₁ hlam)
  have F1 : 1 / (2 * Real.sqrt (x₁ / lam)) * (Pm / r - prW (prSqrtFamily lam)
      (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r) (r + prSqrtFamily lam x₂) x₁) = 1 := by
    refine pr_foc_of_max hx₁ (pr_sqrt_family_hasDerivAt hlam hx₁)
      (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V1_eq_W _ _ _ (hD y x₂), ← pr_V1_eq_W _ _ _ (hD x₁ x₂)]
    exact hN1 y hy
  have hW1 : prW (prSqrtFamily lam) (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r)
      (r + prSqrtFamily lam x₂) x₁ * (r + prSqrtFamily lam x₂ + prSqrtFamily lam x₁) =
      Bm + prSqrtFamily lam x₂ * (Pd1 / r) - x₁ + Pm / r * prSqrtFamily lam x₁ := by
    unfold prW; exact div_mul_cancel₀ _ (by linarith [hnn x₁, hnn x₂])
  generalize prW (prSqrtFamily lam) (Bm + prSqrtFamily lam x₂ * (Pd1 / r)) (Pm / r)
    (r + prSqrtFamily lam x₂) x₁ = W at F1 hW1
  have e1 : prSqrtFamily lam x₁ = lam * Real.sqrt (x₁ / lam) := rfl
  have e2 : prSqrtFamily lam x₂ = lam * Real.sqrt (x₂ / lam) := rfl
  rw [e1, e2] at hW1
  generalize Real.sqrt (x₁ / lam) = s₁ at hs F1 hW1 ⊢
  generalize Real.sqrt (x₂ / lam) = s₂ at F1 hW1 ⊢
  have hd : 1 / (2 * s₁) * (2 * s₁) = 1 := by field_simp
  linear_combination (2 * s₁) * (r + lam * s₂ + lam * s₁) * F1 + (2 * s₁) * (1 / (2 * s₁)) * hW1 -
    (Pm / r * (r + lam * s₂) + x₁ - Bm - lam * s₂ * (Pd1 / r)) * hd

/-- The entrant's first-order condition in the `λ`-race with `h = √·`, at an equilibrium with
`x₂ > 0`: `(Πᵈ(c̲,c̄)/r)(r + λs₁) + x₂ = 2s₂(r + λs₁ + λs₂)`, `sᵢ = √(xᵢ/λ)`. -/
theorem pr_sqrt_family_foc₂ {r Bm Pm Pd1 Pd2 lam x₁ x₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hx₂ : 0 < x₂) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    Pd2 / r * (r + lam * Real.sqrt (x₁ / lam)) + x₂ =
      2 * Real.sqrt (x₂ / lam) *
        (r + lam * Real.sqrt (x₁ / lam) + lam * Real.sqrt (x₂ / lam)) := by
  obtain ⟨-, -, -, hN2⟩ := hN
  have hnn := pr_sqrt_family_nonneg hlam
  have hD : ∀ y z, 0 < r + prSqrtFamily lam y + prSqrtFamily lam z := fun y z => by
    linarith [hnn y, hnn z]
  have hs : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam)
  have F2 : 1 / (2 * Real.sqrt (x₂ / lam)) *
      (Pd2 / r - prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂) = 1 := by
    refine pr_foc_of_max hx₂ (pr_sqrt_family_hasDerivAt hlam hx₂)
      (by linarith [hnn x₁, hnn x₂]) fun y hy => ?_
    rw [← pr_V2_eq_W _ (hD x₁ y), ← pr_V2_eq_W _ (hD x₁ x₂)]
    exact hN2 y hy
  have hW2 : prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂ *
      (r + prSqrtFamily lam x₁ + prSqrtFamily lam x₂) =
      0 - x₂ + Pd2 / r * prSqrtFamily lam x₂ := by
    unfold prW; exact div_mul_cancel₀ _ (by linarith [hnn x₁, hnn x₂])
  generalize prW (prSqrtFamily lam) 0 (Pd2 / r) (r + prSqrtFamily lam x₁) x₂ = W at F2 hW2
  have e1 : prSqrtFamily lam x₁ = lam * Real.sqrt (x₁ / lam) := rfl
  have e2 : prSqrtFamily lam x₂ = lam * Real.sqrt (x₂ / lam) := rfl
  rw [e1, e2] at hW2
  generalize Real.sqrt (x₂ / lam) = s₂ at hs F2 hW2 ⊢
  generalize Real.sqrt (x₁ / lam) = s₁ at F2 hW2 ⊢
  have hd : 1 / (2 * s₂) * (2 * s₂) = 1 := by field_simp
  linear_combination (2 * s₂) * (r + lam * s₁ + lam * s₂) * F2 + (2 * s₂) * (1 / (2 * s₂)) * hW2 -
    (Pd2 / r * (r + lam * s₁) + x₂) * hd

/-- **Claim** (Tirole, §10.2.1, p. 396), large-scale technologies, for the concrete `h = √·`:
in the `λ`-race `λh(x/λ)` with a nondrastic innovation in the sense of a strict efficiency
effect (`Πᵈ(c̄,c̲) + Πᵈ(c̲,c̄) < Πᵐ(c̲)`, `Πᵈ(c̲,c̄) > 0`), for every `λ` above the explicit
threshold `[2rβN + 3N²]/(β²Πᵈ(c̲,c̄))` (`β = (Πᵐ(c̲) − Πᵈ(c̄,c̲) − Πᵈ(c̲,c̄))/r`,
`N = Πᵐ(c̄) + Πᵈ(c̲,c̄) − Πᵐ(c̲)`), every Nash equilibrium with interior intensities has
`x₁* > x₂*` ("preemption dominates") and the incumbent obtains the patent with probability
`h(x₁*)/(h(x₁*) + h(x₂*)) > 1/2` ("the monopoly tends to persist"). -/
theorem claim_10_2_i {r Bm Pm Pd1 Pd2 lam : ℝ} (hr : 0 < r) (hQ : 0 < Pd2)
    (heff : Pd1 + Pd2 < Pm) (hlam0 : 0 < lam)
    (hlam : 2 * r * ((Pm - Pd1 - Pd2) / r) * (Bm + Pd2 - Pm) + 3 * (Bm + Pd2 - Pm) ^ 2 <
      lam * ((Pm - Pd1 - Pd2) / r) ^ 2 * Pd2)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    x₂ < x₁ ∧ 1 / 2 < ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(prSqrtFamily lam x₁ + prSqrtFamily lam x₂) * t) * prSqrtFamily lam x₁ := by
  have G1 := pr_sqrt_family_foc₁ hr hlam0 hx₁ hN
  have G2 := pr_sqrt_family_foc₂ hr hlam0 hx₂ hN
  have hs₁p : 0 < Real.sqrt (x₁ / lam) := Real.sqrt_pos.2 (div_pos hx₁ hlam0)
  have hs₂p : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam0)
  have hx1 : x₁ = lam * Real.sqrt (x₁ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₁ hlam0).le]; field_simp
  have hx2 : x₂ = lam * Real.sqrt (x₂ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₂ hlam0).le]; field_simp
  have hlt : x₂ < x₁ := by
    by_contra hle0
    have hle := not_lt.1 hle0
    have hs : Real.sqrt (x₁ / lam) ≤ Real.sqrt (x₂ / lam) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hlam0.le)
    generalize Real.sqrt (x₁ / lam) = s₁ at hs₁p hx1 G1 G2 hs
    generalize Real.sqrt (x₂ / lam) = s₂ at hs₂p hx2 G1 G2 hs
    have hQr : Pd2 / r * r = Pd2 := by field_simp
    have hPr : Pm / r * r = Pm := by field_simp
    have hdiff : lam * ((Pm / r - Pd1 / r - Pd2 / r) * s₂) + lam * (Pd2 / r) * (s₂ - s₁) =
        (Bm - Pm / r * r + Pd2 / r * r) + 2 * r * (s₁ - s₂) + lam * (s₁ ^ 2 - s₂ ^ 2) := by
      linear_combination G1 - G2 - hx1 + hx2
    rw [hPr, hQr, show Pm / r - Pd1 / r - Pd2 / r = (Pm - Pd1 - Pd2) / r by ring] at hdiff
    have hβp : 0 < (Pm - Pd1 - Pd2) / r := div_pos (by linarith) hr
    have eq2 : Pd2 + Pd2 / r * (lam * s₁) = 2 * s₂ * r + 2 * (lam * s₁ * s₂) + lam * s₂ ^ 2 := by
      linear_combination G2 - hQr - hx2
    generalize (Pm - Pd1 - Pd2) / r = β at hdiff hlam hβp
    have t1 : 0 ≤ lam * (Pd2 / r) * (s₂ - s₁) :=
      mul_nonneg (mul_nonneg hlam0.le (div_pos hQ hr).le) (by linarith)
    have t2 : 2 * r * (s₁ - s₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have t3 : lam * (s₁ ^ 2 - s₂ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.2 (pow_le_pow_left₀ hs₁p.le hs 2))
    have hA : lam * (β * s₂) ≤ Bm + Pd2 - Pm := by linarith
    have t4 : 0 ≤ Pd2 / r * (lam * s₁) := mul_nonneg (div_pos hQ hr).le (mul_pos hlam0 hs₁p).le
    have t5 : lam * s₁ * s₂ ≤ lam * s₂ * s₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hlam0.le) hs₂p.le
    have hB : Pd2 ≤ 2 * s₂ * r + 3 * lam * s₂ ^ 2 := by linarith
    have hX0 : 0 < lam * (β * s₂) := mul_pos hlam0 (mul_pos hβp hs₂p)
    have hC : lam * β ^ 2 * Pd2 ≤ 2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hlam0.le (sq_nonneg β))
      have e : lam * β ^ 2 * (2 * s₂ * r + 3 * lam * s₂ ^ 2) =
          2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 := by ring
      linarith
    have hD : 2 * r * β * (lam * (β * s₂)) + 3 * (lam * (β * s₂)) ^ 2 ≤
        2 * r * β * (Bm + Pd2 - Pm) + 3 * (Bm + Pd2 - Pm) ^ 2 := by
      have h1 : (lam * (β * s₂)) ^ 2 ≤ (Bm + Pd2 - Pm) ^ 2 := pow_le_pow_left₀ hX0.le hA 2
      have h2 : 2 * r * β * (lam * (β * s₂)) ≤ 2 * r * β * (Bm + Pd2 - Pm) :=
        mul_le_mul_of_nonneg_left hA (mul_pos (mul_pos two_pos hr) hβp).le
      linarith
    linarith
  refine ⟨hlt, ?_⟩
  have hnn := pr_sqrt_family_nonneg hlam0
  have hh : prSqrtFamily lam x₂ < prSqrtFamily lam x₁ := by
    unfold prSqrtFamily
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_pos hx₂ hlam0).le
      (div_lt_div_of_pos_right hlt hlam0)) hlam0
  have h2 := hnn x₂
  rw [pr_first_prob (by linarith), lt_div_iff₀ (by linarith)]
  linarith

/-- **Footnote 13** (Tirole, p. 397), "very fast innovation", for the concrete `h = √·`: in the
`λ`-race with `Πᵈ(c̲,c̄) > 0`, for every level `M` and every `λ > (2rM + 2M²)/Πᵈ(c̲,c̄)`,
at every Nash equilibrium in which the entrant does research (`x₂* > 0`) the total discovery
hazard `λh(x₁*/λ) + λh(x₂*/λ)` exceeds `M`: the hazard tends to infinity with `λ`, and the
expected discovery date `1/(h₁ + h₂)` to zero. Only the entrant's first-order condition is
used, so this holds in the drastic and nondrastic cases alike. -/
theorem footnote_10_13_fast {r Bm Pm Pd1 Pd2 lam M : ℝ} (hr : 0 < r) (hQ : 0 < Pd2)
    (hlam0 : 0 < lam) (hlam : 2 * r * M + 2 * M ^ 2 < lam * Pd2) {x₁ x₂ : ℝ}
    (hx₂ : 0 < x₂) (hN : prIsNash (prSqrtFamily lam) r Bm Pm Pd1 Pd2 x₁ x₂) :
    M < prSqrtFamily lam x₁ + prSqrtFamily lam x₂ := by
  have G2 := pr_sqrt_family_foc₂ hr hlam0 hx₂ hN
  have hs₂p : 0 < Real.sqrt (x₂ / lam) := Real.sqrt_pos.2 (div_pos hx₂ hlam0)
  have hs₁p : 0 ≤ Real.sqrt (x₁ / lam) := Real.sqrt_nonneg _
  have hx2 : x₂ = lam * Real.sqrt (x₂ / lam) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx₂ hlam0).le]; field_simp
  unfold prSqrtFamily
  generalize Real.sqrt (x₁ / lam) = s₁ at hs₁p G2 ⊢
  generalize Real.sqrt (x₂ / lam) = s₂ at hs₂p hx2 G2 ⊢
  by_contra hle0
  have hle := not_lt.1 hle0
  have hQr : Pd2 / r * r = Pd2 := by field_simp
  have eq2 : Pd2 + Pd2 / r * (lam * s₁) = 2 * s₂ * r + 2 * (lam * s₁ * s₂) + lam * s₂ ^ 2 := by
    linear_combination G2 - hQr - hx2
  have t1 : 0 ≤ Pd2 / r * (lam * s₁) := mul_nonneg (div_pos hQ hr).le (mul_nonneg hlam0.le hs₁p)
  have t2 : 0 ≤ s₁ * r := mul_nonneg hs₁p hr.le
  have t3 : 0 ≤ lam * s₁ ^ 2 := mul_nonneg hlam0.le (sq_nonneg s₁)
  have t4 : 0 ≤ lam * s₁ * s₂ := mul_nonneg (mul_nonneg hlam0.le hs₁p) hs₂p.le
  have t5 : 0 ≤ lam * s₂ ^ 2 := mul_nonneg hlam0.le (sq_nonneg s₂)
  have hB : Pd2 ≤ 2 * (s₁ + s₂) * (r + (lam * s₁ + lam * s₂)) := by linarith
  have hH0 : 0 ≤ lam * s₁ + lam * s₂ :=
    add_nonneg (mul_nonneg hlam0.le hs₁p) (mul_pos hlam0 hs₂p).le
  have hC : lam * Pd2 ≤ 2 * (lam * s₁ + lam * s₂) * (r + (lam * s₁ + lam * s₂)) := by
    have h1 := mul_le_mul_of_nonneg_left hB hlam0.le
    have e : lam * (2 * (s₁ + s₂) * (r + (lam * s₁ + lam * s₂))) =
        2 * (lam * s₁ + lam * s₂) * (r + (lam * s₁ + lam * s₂)) := by ring
    linarith
  have h1 : (lam * s₁ + lam * s₂) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hH0 hle 2
  have h2 : r * (lam * s₁ + lam * s₂) ≤ r * M := mul_le_mul_of_nonneg_left hle hr.le
  nlinarith

/-- **Claim** (Tirole, p. 396) and **footnote 13**, an instance of the `λ`-race with `h = √·`:
`λ = 1/2`, `r = 1`, `Πᵐ(c̄) = 2`, `Πᵐ(c̲) = 7`, `Πᵈ(c̄,c̲) = 1`, `Πᵈ(c̲,c̄) = 9/4` (strict
efficiency effect `1 + 9/4 < 7`): `(x₁*, x₂*) = (2, 1/2)` is a Nash equilibrium (global best
responses), `λ` exceeds the threshold of `claim_10_2_i` and `x₁* > x₂*`. -/
theorem claim_10_2_i_instance :
    prIsNash (prSqrtFamily (1 / 2)) 1 2 7 1 (9 / 4) 2 (1 / 2) ∧ (1 : ℝ) + 9 / 4 < 7 ∧
      2 * 1 * ((7 - 1 - 9 / 4) / 1) * (2 + 9 / 4 - 7) + 3 * (2 + 9 / 4 - 7) ^ 2 <
        (1 / 2 : ℝ) * ((7 - 1 - 9 / 4) / 1) ^ 2 * (9 / 4) ∧ (1 / 2 : ℝ) < 2 := by
  have e1 : prSqrtFamily (1 / 2) 2 = 1 := by
    unfold prSqrtFamily
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have e2 : prSqrtFamily (1 / 2) (1 / 2) = 1 / 2 := by
    unfold prSqrtFamily
    rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one]
    norm_num
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hnn := pr_sqrt_family_nonneg hl
  have hD : ∀ y z, 0 < 1 + prSqrtFamily (1 / 2) y + prSqrtFamily (1 / 2) z := fun y z => by
    linarith [hnn y, hnn z]
  have d1 : 1 / (2 * Real.sqrt (2 / (1 / 2))) = (1 : ℝ) / 4 := by
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have d2 : 1 / (2 * Real.sqrt ((1 / 2) / (1 / 2))) = (1 : ℝ) / 2 := by
    rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, fun y hy => ?_, fun y hy => ?_⟩, by norm_num, by norm_num,
    by norm_num⟩
  · rw [pr_V1_eq_W _ _ _ (hD y _), pr_V1_eq_W _ _ _ (hD 2 _)]
    have htan := fun z (hz : (0 : ℝ) ≤ z) => pr_sqrt_family_tangent hl (x := 2) two_pos hz
    rw [d1] at htan
    refine pr_global_br (d := 1 / 4) (fun y _ => by linarith [hnn y]) zero_le_two
      htan (by norm_num) ?_ y hy
    unfold prW
    rw [e1, e2]
    norm_num
  · rw [pr_V2_eq_W _ (hD 2 y), pr_V2_eq_W _ (hD 2 _)]
    have htan := fun z (hz : (0 : ℝ) ≤ z) => pr_sqrt_family_tangent hl (x := 1 / 2) hl hz
    rw [d2] at htan
    refine pr_global_br (d := 1 / 2) (fun y _ => by linarith [hnn y]) hl.le
      htan (by norm_num) ?_ y hy
    unfold prW
    rw [e1, e2]
    norm_num

/-! ### Exercise 10.5 (p. 396; Answer pp. 416-417, after Lee and Wilde 1980) -/

/-- The R&D technology of Exercise 10.5 (p. 396): `h(0) = 0`, `h' > 0`, `h'' < 0` (recorded as
`h'` strictly decreasing and continuous on `(0, ∞)`), `h'(0) = +∞`, `h'(+∞) = 0`. -/
structure Ex5Tech (h h' : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  cont : ContinuousOn h (Set.Ici 0)
  hasDeriv : ∀ y, 0 < y → HasDerivAt h (h' y) y
  pos : ∀ y, 0 < y → 0 < h' y
  anti : StrictAntiOn h' (Set.Ioi 0)
  dcont : ContinuousOn h' (Set.Ioi 0)
  lim0 : Filter.Tendsto h' (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  limTop : Filter.Tendsto h' Filter.atTop (nhds 0)

variable {h h' : ℝ → ℝ}

theorem ex5_concave (T : Ex5Tech h h') : StrictConcaveOn ℝ (Set.Ici 0) h := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) T.cont ?_
  rw [interior_Ici]
  intro a ha b hb hab
  rw [(T.hasDeriv a ha).deriv, (T.hasDeriv b hb).deriv]
  exact T.anti ha hb hab

theorem ex5_tan (T : Ex5Tech h h') {x : ℝ} (hx : 0 < x) {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ x) :
    h y < h x + h' x * (y - x) :=
  pr_tangent_strict (ex5_concave T) hx.le (T.hasDeriv x hx) hy hne

/-- `h(y) > y h'(y)` for `y > 0` (concavity and `h(0) = 0`; Answer, p. 416). -/
theorem ex5_h_gt (T : Ex5Tech h h') {y : ℝ} (hy : 0 < y) : h' y * y < h y := by
  have := ex5_tan T hy le_rfl hy.ne
  rw [T.zero] at this
  linarith

theorem ex5_h_strictMono (T : Ex5Tech h h') : StrictMonoOn h (Set.Ici 0) := by
  intro a ha b hb hab
  have hb' : 0 < b := lt_of_le_of_lt (Set.mem_Ici.1 ha) hab
  have h1 := ex5_tan T hb' (Set.mem_Ici.1 ha) hab.ne
  have h2 := T.pos b hb'
  nlinarith

theorem ex5_h_nonneg (T : Ex5Tech h h') {y : ℝ} (hy : 0 ≤ y) : 0 ≤ h y := by
  rcases eq_or_lt_of_le hy with rfl | hy'
  · rw [T.zero]
  · have := ex5_h_gt T hy'
    have := T.pos y hy'
    nlinarith

/-- The left-hand side of (10.4) with `H(x) + r = c`:
`c [h'(y)V − 1] − h(y) + h'(y) y`. -/
def ex5Phi (h h' : ℝ → ℝ) (V c y : ℝ) : ℝ := c * (h' y * V - 1) - h y + h' y * y

/-- Firm 1's expected intertemporal profit in Exercise 10.5 (p. 396): intensity `y`, each of the
`n − 1` rivals `x`; defined as the integral `∫₀^∞ e^{−rt} e^{−[h(y)+(n−1)h(x)]t}(h(y)V − y) dt`
of the Answer (p. 416). -/
noncomputable def ex5Profit (h : ℝ → ℝ) (n : ℕ) (V r x y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-(h y + ((n : ℝ) - 1) * h x) * t) *
    (h y * V - y)

/-- **Exercise 10.5 (i)** (Tirole, p. 396; Answer p. 416), first part. Nobody has discovered by
`t` with probability `e^{−h(y)t} (e^{−h(x)t})^{n−1} = e^{−[h(y)+(n−1)h(x)]t}`, and the firm's
expected intertemporal profit is `(h(y)V − y)/(h(y) + (n − 1)h(x) + r)`. -/
theorem exercise_10_5_i_profit (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x y : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ t, Real.exp (-h y * t) * Real.exp (-h x * t) ^ (n - 1) =
        Real.exp (-(h y + ((n : ℝ) - 1) * h x) * t)) ∧
      ex5Profit h n V r x y = (h y * V - y) / (h y + ((n : ℝ) - 1) * h x + r) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun t => ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hn, Nat.cast_one]
    ring_nf
  · unfold ex5Profit
    have h1 := ex5_h_nonneg T hx
    have h2 := ex5_h_nonneg T hy
    rw [pr_integral (by nlinarith)]
    congr 1
    ring

theorem ex5_profit_eq_W (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x y : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ex5Profit h n V r x y = prW h 0 V (((n : ℝ) - 1) * h x + r) y := by
  rw [(exercise_10_5_i_profit T hn hr hx hy).2]
  unfold prW
  congr 1 <;> ring

/-- **Equation (10.4)** (Tirole, Answer to Exercise 10.5, p. 416). With `c = H(x) + r`, the
derivative of the profit `W(y) = (h(y)V − y)/(h(y) + c)` is the left-hand side of (10.4) divided
by `(h(y) + c)²`; so the first-order condition `W'(y) = 0` is (10.4):
`[H(x) + r][h'(y)V − 1] − h(y) + h'(y)y = 0`. -/
theorem eq_10_4 (T : Ex5Tech h h') {V c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (prW h 0 V c) (ex5Phi h h' V c y / (c + h y) ^ 2) y ∧
      (ex5Phi h h' V c y = 0 ↔ h' y * (V - prW h 0 V c y) = 1) := by
  have hD : 0 < c + h y := by linarith [ex5_h_nonneg T hy.le]
  have hnum : prNum h 0 V c (h' y) y = ex5Phi h h' V c y := by
    unfold prNum ex5Phi; ring
  refine ⟨?_, ?_⟩
  · rw [← hnum]
    exact pr_W_hasDerivAt (T.hasDeriv y hy) hD.ne'
  · rw [← hnum]
    exact pr_foc_iff hD

/-- The left-hand side of (10.4) is strictly decreasing in `y` (Answer, p. 416: what is true in
place of "the objective function is strictly concave"). -/
theorem ex5_phi_anti (T : Ex5Tech h h') {V c : ℝ} (hc : 0 < c) (hV : 0 ≤ V) :
    StrictAntiOn (ex5Phi h h' V c) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁' : 0 < y₁ := hy₁
  have hy₂' : 0 < y₂ := hy₂
  have ht := ex5_tan T hy₂' hy₁'.le hlt.ne
  have ha := T.anti hy₁ hy₂ hlt
  have hk : 0 < (h' y₁ - h' y₂) * (c * V + y₁) := mul_pos (by linarith) (by nlinarith)
  unfold ex5Phi
  nlinarith

/-- A root of (10.4) is the unique global maximiser of the profit over `y ≥ 0`. -/
theorem ex5_root_max (T : Ex5Tech h h') {V c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (h0 : ex5Phi h h' V c y = 0) :
    ∀ z, 0 ≤ z → z ≠ y → prW h 0 V c z < prW h 0 V c y :=
  pr_global_br_strict (fun z hz => by linarith [ex5_h_nonneg T hz]) hy.le
    (fun z hz hne => ex5_tan T hy hz hne) (T.pos y hy) ((eq_10_4 T hc hy).2.1 h0)

/-- `h'` is arbitrarily large near `0` and arbitrarily small near `∞`. -/
theorem ex5_bounds (T : Ex5Tech h h') (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ a, 0 < a ∧ a < 1 ∧ M < h' a) ∧ ∃ b, 1 < b ∧ h' b < ε := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha1, ha2⟩ :=
      ((T.lim0.eventually_gt_atTop M).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨a, ha2.1, ha2.2, ha1⟩
  · obtain ⟨b, hb1, hb2⟩ :=
      ((T.limTop.eventually_lt_const hε).and (Filter.eventually_gt_atTop 1)).exists
    exact ⟨b, hb2, hb1⟩

/-- Intermediate value step: a function continuous on `(0, ∞)`, positive at `a` and negative at
`b > a > 0`, has a root in `(0, ∞)`. -/
theorem ex5_ivt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hfa : 0 < f a) (hfb : f b < 0) : ∃ y, 0 < y ∧ f y = 0 := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le ha hz.1
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hab (hf.mono hsub) ⟨hfb.le, hfa.le⟩
  exact ⟨y, hsub hy, hfy⟩

theorem ex5_phi_cont (T : Ex5Tech h h') (V : ℝ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Set.Ioi 0)) :
    ContinuousOn (fun y => ex5Phi h h' V (c y) y) (Set.Ioi 0) := by
  unfold ex5Phi
  have h1 : ContinuousOn h (Set.Ioi 0) := T.cont.mono Set.Ioi_subset_Ici_self
  exact ((hc.mul ((T.dcont.mul continuousOn_const).sub continuousOn_const)).sub h1).add
    (T.dcont.mul continuousOn_id)

/-- Existence of a root of (10.4) for every `c = H(x) + r > 0`. -/
theorem ex5_root_exists (T : Ex5Tech h h') {V c : ℝ} (hc : 0 < c) (hV : 0 < V) :
    ∃ y, 0 < y ∧ ex5Phi h h' V c y = 0 := by
  obtain ⟨⟨a, ha0, ha1, haM⟩, b, hb1, hbε⟩ :=
    ex5_bounds T ((c + h 1) / (c * V)) (ε := 1 / V) (by positivity)
  have hcV : 0 < c * V := mul_pos hc hV
  refine ex5_ivt (b := b) (ex5_phi_cont T V continuousOn_const) ha0 (by linarith) ?_ ?_
  · have hh : h a < h 1 := ex5_h_strictMono T (Set.mem_Ici.2 ha0.le) (Set.mem_Ici.2 zero_le_one) ha1
    have hpa := T.pos a ha0
    rw [div_lt_iff₀ hcV] at haM
    unfold ex5Phi
    nlinarith
  · have hb0 : 0 < b := by linarith
    have hg := ex5_h_gt T hb0
    rw [lt_div_iff₀ hV] at hbε
    unfold ex5Phi
    nlinarith

/-- Two roots of (10.4) for `0 < c₁ < c₂` are ordered: the best response increases with
`H(x) + r` (Answer, p. 416: `dR/dH > 0`). -/
theorem ex5_root_mono (T : Ex5Tech h h') {V c₁ c₂ y₁ y₂ : ℝ} (hV : 0 ≤ V) (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (h₁ : ex5Phi h h' V c₁ y₁ = 0)
    (h₂ : ex5Phi h h' V c₂ y₂ = 0) : y₁ < y₂ := by
  have hg := ex5_h_gt T hy₁
  have hpos : 0 < h' y₁ * V - 1 := by
    unfold ex5Phi at h₁
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  have hphi : 0 < ex5Phi h h' V c₂ y₁ := by
    have : ex5Phi h h' V c₂ y₁ = ex5Phi h h' V c₁ y₁ + (c₂ - c₁) * (h' y₁ * V - 1) := by
      unfold ex5Phi; ring
    rw [this, h₁]
    nlinarith
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
  · rw [heq] at h₂; linarith
  · have := ex5_phi_anti T (by linarith : 0 < c₂) hV (Set.mem_Ioi.2 hy₂) (Set.mem_Ioi.2 hy₁) hlt
    linarith

/-- `y` is a best response, in Exercise 10.5, to rivals' common intensity `x`. -/
def ex5IsBR (h : ℝ → ℝ) (n : ℕ) (V r x y : ℝ) : Prop :=
  0 ≤ y ∧ ∀ z, 0 ≤ z → ex5Profit h n V r x z ≤ ex5Profit h n V r x y

theorem ex5_isBR_iff (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) (y : ℝ) :
    ex5IsBR h n V r x y ↔ 0 < y ∧ ex5Phi h h' V (((n : ℝ) - 1) * h x + r) y = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c := ((n : ℝ) - 1) * h x + r with hcdef
  have hc : 0 < c := by nlinarith [ex5_h_nonneg T hx]
  have hW : ∀ z, 0 ≤ z → ex5Profit h n V r x z = prW h 0 V c z :=
    fun z hz => ex5_profit_eq_W T hn hr hx hz
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  have hmax := ex5_root_max T hc hy₀ hroot
  constructor
  · rintro ⟨hy, hbr⟩
    by_cases hne : y = y₀
    · rw [hne]; exact ⟨hy₀, hroot⟩
    · have h1 := hmax y hy hne
      have h2 := hbr y₀ hy₀.le
      rw [hW y hy, hW y₀ hy₀.le] at h2
      linarith
  · rintro ⟨hy, hroot'⟩
    refine ⟨hy.le, fun z hz => ?_⟩
    rw [hW z hz, hW y hy.le]
    by_cases hne : z = y
    · rw [hne]
    · exact (ex5_root_max T hc hy hroot' z hz hne).le

/-- **Exercise 10.5 (i)** (Tirole, p. 396; Answer p. 416), the reaction curve. For every rivals'
intensity `x ≥ 0` there is exactly one best response `R(x)`; it is interior and it is the
unique root of (10.4). -/
theorem exercise_10_5_i (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) :
    (∃! y, ex5IsBR h n V r x y) ∧
      ∀ y, ex5IsBR h n V r x y ↔ 0 < y ∧ ex5Phi h h' V (((n : ℝ) - 1) * h x + r) y = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) * h x + r := by nlinarith [ex5_h_nonneg T hx]
  have hiff := ex5_isBR_iff T hn hV hr hx
  refine ⟨?_, hiff⟩
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  refine ⟨y₀, (hiff y₀).2 ⟨hy₀, hroot⟩, fun y hy => ?_⟩
  obtain ⟨hy', hr'⟩ := (hiff y).1 hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := ex5_phi_anti T hc hV.le (Set.mem_Ioi.2 hy') (Set.mem_Ioi.2 hy₀) hlt
    linarith
  · have := ex5_phi_anti T hc hV.le (Set.mem_Ioi.2 hy₀) (Set.mem_Ioi.2 hy') hgt
    linarith

/-- **Exercise 10.5 (i)** (Tirole, p. 396), the reaction curve is upward sloping: for `n ≥ 2`
and `0 ≤ x₁ < x₂`, `R(x₁) < R(x₂)`. Interpretation (Answer): when rivals raise their research
intensity (or, `answer_10_5_more_rivals`, become more numerous), the firm speeds up. -/
theorem exercise_10_5_i_slope (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r x₁ x₂ y₁ y₂ : ℝ}
    (hV : 0 < V) (hr : 0 < r) (hx₁ : 0 ≤ x₁) (hlt : x₁ < x₂) (h₁ : ex5IsBR h n V r x₁ y₁)
    (h₂ : ex5IsBR h n V r x₂ y₂) : y₁ < y₂ := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hy₁, e₁⟩ := (ex5_isBR_iff T hn1 hV hr hx₁ y₁).1 h₁
  obtain ⟨hy₂, e₂⟩ := (ex5_isBR_iff T hn1 hV hr (by linarith) y₂).1 h₂
  have hh : h x₁ < h x₂ :=
    ex5_h_strictMono T (Set.mem_Ici.2 hx₁) (Set.mem_Ici.2 (by linarith)) hlt
  exact ex5_root_mono T hV.le (by nlinarith [ex5_h_nonneg T hx₁]) (by nlinarith) hy₁ hy₂ e₁ e₂

/-- **Answer to Exercise 10.5 (i)** (p. 416): "when the number of rivals increases ... firm 1
speeds up": for rivals' intensity `x > 0` and `1 ≤ n₁ < n₂`, the best response to `x` with `n₂`
firms strictly exceeds the one with `n₁` firms. -/
theorem answer_10_5_more_rivals (T : Ex5Tech h h') {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    {V r x y₁ y₂ : ℝ} (hV : 0 < V) (hr : 0 < r) (hx : 0 < x) (h₁ : ex5IsBR h n₁ V r x y₁)
    (h₂ : ex5IsBR h n₂ V r x y₂) : y₁ < y₂ := by
  have hn' : (n₁ : ℝ) < n₂ := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  obtain ⟨hy₁, e₁⟩ := (ex5_isBR_iff T hn₁ hV hr hx.le y₁).1 h₁
  obtain ⟨hy₂, e₂⟩ := (ex5_isBR_iff T (by omega) hV hr hx.le y₂).1 h₂
  have hhx : 0 < h x := by
    have := ex5_h_gt T hx; have := T.pos x hx; nlinarith
  exact ex5_root_mono T hV.le (by nlinarith) (by nlinarith) hy₁ hy₂ e₁ e₂

/-- **Correction to the Answer to Exercise 10.5** (p. 416), the true part of "(The objective
function is strictly concave.)": the profit is strictly quasi-concave, its derivative being
positive below the best response `R` and negative above it. -/
theorem answer_10_5_quasiconcave (T : Ex5Tech h h') {V c R : ℝ} (hV : 0 ≤ V) (hc : 0 < c)
    (hR : 0 < R) (h0 : ex5Phi h h' V c R = 0) {y : ℝ} (hy : 0 < y) :
    (y < R → 0 < ex5Phi h h' V c y / (c + h y) ^ 2) ∧
      (R < y → ex5Phi h h' V c y / (c + h y) ^ 2 < 0) := by
  have hD : 0 < (c + h y) ^ 2 := by have := ex5_h_nonneg T hy.le; positivity
  refine ⟨fun hlt => div_pos ?_ hD, fun hlt => div_neg_of_neg_of_pos ?_ hD⟩
  · have := ex5_phi_anti T hc hV (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hR) hlt; linarith
  · have := ex5_phi_anti T hc hV (Set.mem_Ioi.2 hR) (Set.mem_Ioi.2 hy) hlt; linarith

/-- The square-root technology `h(x) = √x`, `h'(x) = 1/(2√x)` satisfies all the assumptions of
Exercise 10.5. -/
theorem ex5_sqrt_tech : Ex5Tech Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) := by
  refine ⟨Real.sqrt_zero, Real.continuous_sqrt.continuousOn, fun y hy => pr_sqrt_hasDerivAt hy,
    fun y hy => by have := Real.sqrt_pos.2 hy; positivity, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
    have h2 := Real.sqrt_pos.2 (show (0 : ℝ) < a from ha)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro y hy
    have h2 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 (show (0 : ℝ) < y from hy)).ne'
    exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.const_mul 2)
      (by positivity)).continuousWithinAt
  · have h1 : Filter.Tendsto (fun y => 2 * Real.sqrt y) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((Real.continuous_sqrt.const_mul 2).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos two_pos (Real.sqrt_pos.2 hy)
    exact (tendsto_inv_nhdsGT_zero.comp h1).congr fun y => by simp [one_div]
  · have h1 : Filter.Tendsto (fun y => 2 * Real.sqrt y) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.const_mul_atTop two_pos
    exact (tendsto_inv_atTop_zero.comp h1).congr fun y => by simp [one_div]

/-- **Correction to the Answer to Exercise 10.5** (p. 416): the profit need not be concave.
With `h = √·`, `V = 1`, `n = 2`, `r = 1/2`, rivals at `x = 1/4` (so `H(x) + r = 1`), the
profit `(√y − y)/(√y + 1)` violates concavity at `y = 1, 49` and their midpoint `25`. -/
theorem answer_10_5_not_concave :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun y => ex5Profit Real.sqrt 2 1 (1 / 2) (1 / 4) y) := by
  intro hconc
  have hs : ∀ a : ℝ, 0 ≤ a → Real.sqrt (a ^ 2) = a := fun a ha => Real.sqrt_sq ha
  have hW : ∀ y, 0 ≤ y → ex5Profit Real.sqrt 2 1 (1 / 2) (1 / 4) y =
      (Real.sqrt y * 1 - y) / (Real.sqrt y + 1) := by
    intro y hy
    rw [(exercise_10_5_i_profit ex5_sqrt_tech (n := 2) (by norm_num) (V := 1) (by norm_num)
      (by norm_num) hy).2]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, hs _ (by norm_num)]
    congr 1
    norm_num
    ring
  have h := hconc.2 (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 49)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  rw [hW 1 (by norm_num), hW 49 (by norm_num), show (1 / 2 : ℝ) * 1 + 1 / 2 * 49 = 25 by norm_num,
    hW 25 (by norm_num), Real.sqrt_one, show (49 : ℝ) = 7 ^ 2 by norm_num, hs 7 (by norm_num),
    show (25 : ℝ) = 5 ^ 2 by norm_num, hs 5 (by norm_num)] at h
  norm_num at h

/-! #### Exercise 10.5 (ii): the symmetric equilibrium -/

/-- The left-hand side of (10.5): `[(n − 1)h(x) + r][h'(x)V − 1] − h(x) + h'(x)x`. -/
def ex5Psi (h h' : ℝ → ℝ) (n : ℕ) (V r x : ℝ) : ℝ := ex5Phi h h' V (((n : ℝ) - 1) * h x + r) x

/-- **Equation (10.5)** (Tirole, Answer to Exercise 10.5 (ii), p. 416). `x` is a symmetric Nash
equilibrium intensity (`x = R(x)`: a best response when all rivals play `x`) iff `x > 0` and
`[(n − 1)h(x) + r][h'(x)V − 1] − h(x) + h'(x)x = 0`. -/
theorem eq_10_5 (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hV : 0 < V)
    (hr : 0 < r) (hx : 0 ≤ x) : ex5IsBR h n V r x x ↔ 0 < x ∧ ex5Psi h h' n V r x = 0 :=
  ex5_isBR_iff T hn hV hr hx x

/-- **Exercise 10.5 (ii)** (Tirole, p. 396; Answer p. 416), existence: the left-hand side of
(10.5) is positive near `0` (`h'(0) = +∞`) and negative for large `x` (`h'(∞) = 0`), so a
symmetric Nash equilibrium exists. -/
theorem exercise_10_5_ii_exists (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r : ℝ}
    (hV : 0 < V) (hr : 0 < r) : ∃ x, 0 < x ∧ ex5IsBR h n V r x x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrV : 0 < r * V := mul_pos hr hV
  obtain ⟨⟨a, ha0, ha1, haM⟩, b, hb1, hbε⟩ :=
    ex5_bounds T ((n * h 1 + r) / (r * V)) (ε := 1 / V) (by positivity)
  have hcont : ContinuousOn (fun y => ((n : ℝ) - 1) * h y + r) (Set.Ioi 0) :=
    (continuousOn_const.mul (T.cont.mono Set.Ioi_subset_Ici_self)).add continuousOn_const
  obtain ⟨x, hx, hroot⟩ : ∃ x, 0 < x ∧ ex5Psi h h' n V r x = 0 := by
    refine ex5_ivt (b := b) (ex5_phi_cont T V hcont) ha0 (by linarith) ?_ ?_
    · have hh : h a < h 1 :=
        ex5_h_strictMono T (Set.mem_Ici.2 ha0.le) (Set.mem_Ici.2 zero_le_one) ha1
      have hpa := T.pos a ha0
      have hha := ex5_h_nonneg T ha0.le
      rw [div_lt_iff₀ hrV] at haM
      change 0 < ex5Phi h h' V (((n : ℝ) - 1) * h a + r) a
      unfold ex5Phi
      have h3 : 0 ≤ ((n : ℝ) - 1) * h a * (h' a * V) := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
      nlinarith
    · have hb0 : 0 < b := by linarith
      have hg := ex5_h_gt T hb0
      have hhb := ex5_h_nonneg T hb0.le
      rw [lt_div_iff₀ hV] at hbε
      change ex5Phi h h' V (((n : ℝ) - 1) * h b + r) b < 0
      unfold ex5Phi
      have hc : 0 < ((n : ℝ) - 1) * h b + r := by nlinarith
      nlinarith
  exact ⟨x, hx, (eq_10_5 T hn hV hr hx.le).2 ⟨hx, hroot⟩⟩

/-- **Exercise 10.5 (ii)** (Tirole, Answer p. 416), uniqueness under Lee and Wilde's stability
condition (the left-hand side of (10.5) decreases with `x`). -/
theorem exercise_10_5_ii_unique (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r : ℝ}
    (hV : 0 < V) (hr : 0 < r) (hstab : StrictAntiOn (ex5Psi h h' n V r) (Set.Ioi 0))
    {x₁ x₂ : ℝ} (h₁ : ex5IsBR h n V r x₁ x₁) (h₂ : ex5IsBR h n V r x₂ x₂) : x₁ = x₂ := by
  obtain ⟨hx₁, e₁⟩ := (eq_10_5 T hn hV hr h₁.1).1 h₁
  obtain ⟨hx₂, e₂⟩ := (eq_10_5 T hn hV hr h₂.1).1 h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hstab (Set.mem_Ioi.2 hx₁) (Set.mem_Ioi.2 hx₂) hlt; linarith
  · have := hstab (Set.mem_Ioi.2 hx₂) (Set.mem_Ioi.2 hx₁) hgt; linarith

/-- **Exercise 10.5 (ii)** (Tirole, Answer p. 416), `dx*/dn > 0`: with the stability condition
for `n₂`, the symmetric equilibrium intensity strictly increases with the number of firms. -/
theorem exercise_10_5_ii_statics (T : Ex5Tech h h') {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂)
    {V r : ℝ} (hV : 0 < V) (hr : 0 < r) (hstab : StrictAntiOn (ex5Psi h h' n₂ V r) (Set.Ioi 0))
    {x₁ x₂ : ℝ} (h₁ : ex5IsBR h n₁ V r x₁ x₁) (h₂ : ex5IsBR h n₂ V r x₂ x₂) : x₁ < x₂ := by
  have hn' : (n₁ : ℝ) < n₂ := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  obtain ⟨hx₁, e₁⟩ := (eq_10_5 T hn₁ hV hr h₁.1).1 h₁
  obtain ⟨hx₂, e₂⟩ := (eq_10_5 T (by omega) hV hr h₂.1).1 h₂
  have hg := ex5_h_gt T hx₁
  have hpx := T.pos x₁ hx₁
  have hhx : 0 < h x₁ := by nlinarith
  unfold ex5Psi ex5Phi at e₁
  have hpos : 0 < h' x₁ * V - 1 := by
    by_contra hle
    have hle' := not_lt.1 hle
    have : 0 < ((n₁ : ℝ) - 1) * h x₁ + r := by nlinarith
    nlinarith
  have hpsi : 0 < ex5Psi h h' n₂ V r x₁ := by
    unfold ex5Psi ex5Phi
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < n₂ - n₁) hhx) hpos]
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
  · rw [heq] at e₂; linarith
  · have := hstab (Set.mem_Ioi.2 hx₂) (Set.mem_Ioi.2 hx₁) hlt; linarith

/-- Expected social surplus when each of the `n` labs spends `x` and the patent is worth `V`
to society: `∫₀^∞ e^{−rt} e^{−nh(x)t}(nh(x)V − nx) dt`. -/
noncomputable def ex5Welfare (h : ℝ → ℝ) (n : ℕ) (V r x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t) * Real.exp (-((n : ℝ) * h x) * t) *
    ((n : ℝ) * h x * V - n * x)

theorem ex5_welfare_eq (T : Ex5Tech h h') {n : ℕ} (hn : 1 ≤ n) {V r x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) : ex5Welfare h n V r x = prW h 0 V (r / n) x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := ex5_h_nonneg T hx
  unfold ex5Welfare prW
  rw [pr_integral (by positivity)]
  field_simp
  ring

/-- **Exercise 10.5 (ii)** (Tirole, p. 396; Answer p. 416), socially too much R&D. If `V` is
also the social value of the patent and `n ≥ 2`, the planner's per-lab intensity (maximising
the expected social surplus over common intensities `x ≥ 0`) exists and is strictly below the
symmetric equilibrium intensity `x*`. -/
theorem exercise_10_5_ii (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r : ℝ} (hV : 0 < V)
    (hr : 0 < r) :
    (∃ xs, 0 ≤ xs ∧ ∀ x, 0 ≤ x → ex5Welfare h n V r x ≤ ex5Welfare h n V r xs) ∧
      ∀ xs xe, 0 ≤ xs → (∀ x, 0 ≤ x → ex5Welfare h n V r x ≤ ex5Welfare h n V r xs) →
        ex5IsBR h n V r xe xe → xs < xe := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < r / n := by positivity
  obtain ⟨y₀, hy₀, hroot⟩ := ex5_root_exists T hc hV
  have hmax := ex5_root_max T hc hy₀ hroot
  refine ⟨⟨y₀, hy₀.le, fun x hx => ?_⟩, fun xs xe hxs hopt he => ?_⟩
  · rw [ex5_welfare_eq T hn1 hr hx, ex5_welfare_eq T hn1 hr hy₀.le]
    by_cases hne : x = y₀
    · rw [hne]
    · exact (hmax x hx hne).le
  · -- the planner's optimum is the root of (10.4) with `c = r/n`
    have hxs_eq : xs = y₀ := by
      by_contra hne
      have h1 := hmax xs hxs hne
      have h2 := hopt y₀ hy₀.le
      rw [ex5_welfare_eq T hn1 hr hxs, ex5_welfare_eq T hn1 hr hy₀.le] at h2
      linarith
    obtain ⟨hxe, e⟩ := (eq_10_5 T hn1 hV hr he.1).1 he
    have hhx := ex5_h_nonneg T hxe.le
    have hlt : r / n < ((n : ℝ) - 1) * h xe + r := by
      have : r / n < r := div_lt_self hr (by linarith)
      nlinarith
    rw [hxs_eq]
    exact ex5_root_mono T hV.le hc hlt hy₀ hxe hroot e

/-- **Answer to Exercise 10.5** (p. 417), the basic externality. At a symmetric equilibrium
`x* > 0`: lowering one's own expenditure has a zero first-order effect on one's own profit
(the derivative of the own profit vanishes), while a rival's expenditure `z` lowers the firm's
profit `(h(x*)V − x*)/(h(x*) + (n − 2)h(x*) + h(z) + r)` to the first order (negative
derivative at `z = x*`). -/
theorem answer_10_5_externality (T : Ex5Tech h h') {n : ℕ} (hn : 2 ≤ n) {V r x : ℝ}
    (hV : 0 < V) (hr : 0 < r) (he : ex5IsBR h n V r x x) :
    HasDerivAt (prW h 0 V (((n : ℝ) - 1) * h x + r)) 0 x ∧
      ∃ dz, dz < 0 ∧ HasDerivAt
        (fun z => (h x * V - x) / (h x + (((n : ℝ) - 2) * h x + h z + r))) dz x := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hx, e⟩ := (eq_10_5 T hn1 hV hr he.1).1 he
  have hhx := ex5_h_nonneg T hx.le
  set c := ((n : ℝ) - 1) * h x + r with hcdef
  have hc : 0 < c := by nlinarith
  have e' : ex5Phi h h' V c x = 0 := e
  refine ⟨?_, ?_⟩
  · have := (eq_10_4 (V := V) T hc hx).1
    rw [e', zero_div] at this
    exact this
  · -- the equilibrium profit is positive: it beats `y = 0`
    have hprof : 0 < h x * V - x := by
      have h1 := ex5_root_max T hc hx e' 0 le_rfl hx.ne
      unfold prW at h1
      rw [T.zero] at h1
      have hD : 0 < c + h x := by linarith
      rw [show (0 - 0 + V * 0) / (c + 0) = (0 : ℝ) by ring, lt_div_iff₀ hD] at h1
      linarith
    have hK : 0 < h x + (((n : ℝ) - 2) * h x + h x + r) := by nlinarith
    have hd := ((T.hasDeriv x hx).const_add (((n : ℝ) - 2) * h x)).add_const r
    have hd2 := hd.const_add (h x)
    have hq := (hasDerivAt_const x (h x * V - x)).div hd2 (by linarith)
    refine ⟨_, ?_, hq.congr_deriv rfl⟩
    have hp := T.pos x hx
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity

/-- The stability condition holds for `h = √·`: for `n ≥ 1`, `V, r > 0` the left-hand side of
(10.5) is strictly decreasing, so the symmetric equilibrium is unique. -/
theorem exercise_10_5_ii_sqrt_stable {n : ℕ} (hn : 1 ≤ n) {V r : ℝ} (hV : 0 < V) (hr : 0 < r) :
    StrictAntiOn (ex5Psi Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) n V r) (Set.Ioi 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ x, 0 < x → ex5Psi Real.sqrt (fun y => 1 / (2 * Real.sqrt y)) n V r x =
      ((n : ℝ) - 1) * V / 2 - ((n : ℝ) - 1) * Real.sqrt x + r * V / (2 * Real.sqrt x) - r -
        Real.sqrt x / 2 := by
    intro x hx
    have hu := Real.sqrt_pos.2 hx
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    unfold ex5Psi ex5Phi
    field_simp
    linear_combination (-1 : ℝ) * hsq
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 0 < x₁ := hx₁
  have hx₂' : 0 < x₂ := hx₂
  rw [key x₁ hx₁', key x₂ hx₂']
  have hu₁ := Real.sqrt_pos.2 hx₁'
  have hu : Real.sqrt x₁ < Real.sqrt x₂ := Real.sqrt_lt_sqrt hx₁'.le hlt
  have hinv : r * V / (2 * Real.sqrt x₂) < r * V / (2 * Real.sqrt x₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  nlinarith

end TIO.ResearchDevelopment
