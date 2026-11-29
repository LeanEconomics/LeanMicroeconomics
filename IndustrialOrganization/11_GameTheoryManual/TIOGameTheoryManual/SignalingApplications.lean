/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.PerfectBayesianTwo
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Warranty as a signal of quality (§11.5.3) and signal jamming (§11.5.4)

Tirole, §11.5.3-§11.5.4 with equations (11.7)-(11.14) and footnotes 24-27 (pp. 441-444).

* **Warranty** (`WarrParams`): the seller knows the probability `q` (Tirole's `Π`) that the
  product works, `q ∈ [Π̲, Π̄]`; a contract `c = (p, g)` (price, indemnity) gives the buyer
  `μ u(I₁ − p) + (1 − μ) u(I₂ − p + g)` at posterior mean `μ` (`warrEU`; it depends on the
  beliefs only through their mean, `warrEU_mean`) and the seller `p − (1 − q)g`. Complete
  information: a contract is Pareto optimal iff it insures fully, `g = g₀ = I₁ − I₂`
  (`claim_11_5_m`); under `g₀` the buyer does not care about `q` (`footnote_11_24`) and accepts
  iff `p ≤ p₀` (`claim_11_5_n`); `c₀ = (p₀, g₀)` is Pareto optimal for every `q`
  (`claim_11_5_o`) and a contract the seller prefers to `c₀` gives the buyer negative surplus
  (`claim_11_5_o_negative`). PBE (`IsWarrPBE`): (11.7)-(11.10) (`eq_11_7` .. `eq_11_10`), their
  contradiction (`claim_11_5_p`), so in every PBE every type offers `c₀` and it is accepted
  (`claim_11_5_p_pbe`, including `d(c₀) = 1`, which Tirole assumes).
* **Correction**: the printed supporting beliefs ("worst" seller `Π̲` after every `c ≠ c₀`) do
  not support pooling: an over-insurance contract `g > g₀` is accepted and profitable for
  better types (`claim_11_5_q_printed_false`, on `warrExample`). They do deter every
  `g ≤ g₀` (`footnote_11_25`). Beliefs `Π̲` for `g < g₀` and `Π̄` for `g > g₀` support the
  pooling PBE (`claim_11_5_q`); off-path beliefs are not unique (`claim_11_5_u_beliefs`).
* **Signal jamming** (`SJParams`, `IsSJEq`): firm 1 preys (`T`) with probability `y`, firm 2
  exits after observing `L` with probability `z`. S is an equilibrium action iff `c ≥ αg`
  (`eq_11_11`); T is an equilibrium action iff `c ≤ αg` and `αH + (1 − α)L ≤ 0` (`eq_11_12`;
  Tirole's strict version fails at the boundaries, `eq_11_12_printed_false`); mixed
  equilibrium (11.13)-(11.14) (`eq_11_13`, `claim_11_5_s`, `eq_11_14`); no pure equilibrium
  when (11.11) fails and (11.12) holds strictly (`claim_11_5_r`); existence for all parameters
  and uniqueness off the boundaries (`claim_11_5_t`, with the region results
  `claim_11_5_t_S`, `claim_11_5_t_T`, `claim_11_5_t_mixed`), non-uniqueness on them
  (`claim_11_5_t_not_unique_c`, `claim_11_5_t_not_unique_num`).
* **Footnote 27**: predation always has positive probability, but in a pooling equilibrium of
  the reputation game the belief after accommodation is not pinned down by Bayes' rule
  (`footnote_11_27_predation_leeway`); signal jamming: profit `L` always has positive
  probability (`footnote_11_27_sj`).
Departures (see the corrections file): Bayes consistency for a general prior over types is
imposed as "the posterior mean after an equilibrium contract lies between two types who offer
it, and equals the prior mean under pooling" (`WarrBayes`; every finite-support Bayes update
satisfies it, `warrBayes_of_weights`); `u` is assumed strictly increasing and types interior,
`0 < Π̲ ≤ Π̄ < 1` (at `Π = 1` the uniqueness fails, `warr_type_one`).
-/

namespace TIO.GameTheoryManual

/-! ### §11.5.3 Warranty as a signal of quality -/

/-- **§11.5.3** (Tirole, pp. 441-442). The warranty model: buyer's utility `u` strictly concave
and strictly increasing; gross values `I₁ > I₂` of a working and a defective product;
reservation utility `ū = u(I₁ − p₀)`; types `q ∈ [Π̲, Π̄]` with `0 < Π̲ ≤ Π̄ < 1` and prior
mean `mean`; Tirole's assumption `p₀ − (1 − Π̲)g₀ > 0`. -/
structure WarrParams where
  /-- The buyer's utility of money. -/
  u : ℝ → ℝ
  /-- Gross value of a working product. -/
  I1 : ℝ
  /-- Gross value of a defective product. -/
  I2 : ℝ
  /-- Reservation utility `ū`. -/
  ub : ℝ
  /-- The full-insurance price `p₀`. -/
  p0 : ℝ
  /-- Lowest type `Π̲`. -/
  Pl : ℝ
  /-- Highest type `Π̄`. -/
  Ph : ℝ
  /-- The prior mean of the type. -/
  mean : ℝ
  hconc : StrictConcaveOn ℝ Set.univ u
  hmono : StrictMono u
  hI : I2 < I1
  hp0 : u (I1 - p0) = ub
  hPl : 0 < Pl
  hPlh : Pl ≤ Ph
  hPh : Ph < 1
  hmean : mean ∈ Set.Icc Pl Ph
  hprof : 0 < p0 - (1 - Pl) * (I1 - I2)

/-- Full-insurance indemnity `g₀ = I₁ − I₂`. -/
def WarrParams.g0 (W : WarrParams) : ℝ := W.I1 - W.I2

/-- The full-insurance contract `c₀ = (p₀, g₀)`. -/
def WarrParams.c0 (W : WarrParams) : ℝ × ℝ := (W.p0, W.g0)

/-- The buyer's expected utility from contract `c = (p, g)` when the posterior mean of the
type is `μ`: `μ u(I₁ − p) + (1 − μ) u(I₂ − p + g)`. -/
def warrEU (W : WarrParams) (μ : ℝ) (c : ℝ × ℝ) : ℝ :=
  μ * W.u (W.I1 - c.1) + (1 - μ) * W.u (W.I2 - c.1 + c.2)

/-- The type-`q` seller's expected profit `p − (1 − q)g` from an accepted contract. -/
def warrProfit (q : ℝ) (c : ℝ × ℝ) : ℝ := c.1 - (1 - q) * c.2

/-- The type-`q` seller's payoff from offering `c` given the buyer's decision rule `d`. -/
def warrPayoff (d : ℝ × ℝ → Bool) (q : ℝ) (c : ℝ × ℝ) : ℝ :=
  if d c = true then warrProfit q c else 0

/-- **Bayes consistency** (Tirole, p. 442) for a general prior: posterior means lie in the
type interval; after an equilibrium contract the posterior mean lies between two types who
offer it (it is a weighted average of them, see `warrBayes_of_weights`); under pooling it is
the prior mean. -/
def WarrBayes (W : WarrParams) (cs : ℝ → ℝ × ℝ) (μ : ℝ × ℝ → ℝ) : Prop :=
  (∀ c, μ c ∈ Set.Icc W.Pl W.Ph) ∧
    (∀ q ∈ Set.Icc W.Pl W.Ph, ∃ a ∈ Set.Icc W.Pl W.Ph, ∃ b ∈ Set.Icc W.Pl W.Ph,
      cs a = cs q ∧ cs b = cs q ∧ a ≤ μ (cs q) ∧ μ (cs q) ≤ b) ∧
    ∀ c, (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = c) → μ c = W.mean

/-- **Perfect Bayesian equilibrium of the warranty game** (Tirole, p. 442): `c(Π)` maximises
type `Π`'s expected profit given `d(·)`; `μ(c)` is consistent with `c(·)`; `d(c)` maximises
the buyer's expected utility given `μ(c)`. -/
def IsWarrPBE (W : WarrParams) (cs : ℝ → ℝ × ℝ) (d : ℝ × ℝ → Bool) (μ : ℝ × ℝ → ℝ) : Prop :=
  (∀ q ∈ Set.Icc W.Pl W.Ph, ∀ c, warrPayoff d q c ≤ warrPayoff d q (cs q)) ∧
    WarrBayes W cs μ ∧ (∀ c, d c = true → W.ub ≤ warrEU W (μ c) c) ∧
    ∀ c, d c = false → warrEU W (μ c) c ≤ W.ub

/-- **Model** (Tirole, p. 442). The buyer's expected utility under a (finite-support) belief
over types depends on the belief only through its mean: averaging `warrEU` over types with
weights `w` gives `warrEU` at the mean type. -/
theorem warrEU_mean {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (W : WarrParams) (c : ℝ × ℝ) :
    ∑ i ∈ s, w i * warrEU W (t i) c = warrEU W (∑ i ∈ s, w i * t i) c := by
  unfold warrEU
  set A := W.u (W.I1 - c.1)
  set B := W.u (W.I2 - c.1 + c.2)
  have h : ∀ i, w i * (t i * A + (1 - t i) * B) = w i * t i * (A - B) + w i * B := by
    intro i; ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw]
  ring

/-- **Bayes' rule as a weighted average** (Tirole, p. 442). A posterior mean `∑ wᵢ tᵢ`
(weights `wᵢ ≥ 0` summing to `1`) of types `tᵢ` that all lie in a set `S` lies between two
elements of `S`: this is the condition imposed in `WarrBayes`. -/
theorem warrBayes_of_weights {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (S : Set ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (ht : ∀ i ∈ s, t i ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ ∑ i ∈ s, w i * t i ∧ ∑ i ∈ s, w i * t i ≤ b := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hw
    exact zero_ne_one hw
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image t hne
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image t hne
  refine ⟨t i, ht i hi, t j, ht j hj, ?_, ?_⟩
  · calc t i = ∑ k ∈ s, w k * t i := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ ∑ k ∈ s, w k * t k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (hw0 k hk)
  · calc ∑ k ∈ s, w k * t k ≤ ∑ k ∈ s, w k * t j :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hw0 k hk)
      _ = t j := by rw [← Finset.sum_mul, hw, one_mul]

/-- `g₀ > 0`. -/
theorem warr_g0_pos (W : WarrParams) : 0 < W.g0 := by
  simp only [WarrParams.g0]; linarith [W.hI]

/-- The certainty equivalent identity:
`μ(I₁ − p) + (1 − μ)(I₂ − p + g) = I₁ − p − (1 − μ)(g₀ − g)`. -/
theorem warr_cert (W : WarrParams) (μ : ℝ) (c : ℝ × ℝ) :
    μ * (W.I1 - c.1) + (1 - μ) * (W.I2 - c.1 + c.2) =
      W.I1 - c.1 - (1 - μ) * (W.g0 - c.2) := by
  simp only [WarrParams.g0]; ring

/-- Jensen's inequality for the buyer's expected utility. -/
theorem warr_jensen (W : WarrParams) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (c : ℝ × ℝ) :
    warrEU W μ c ≤ W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
  rw [← warr_cert]
  have := W.hconc.concaveOn.2 (Set.mem_univ (W.I1 - c.1)) (Set.mem_univ (W.I2 - c.1 + c.2))
    h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at this
  exact this

/-- Strict Jensen's inequality for the buyer's expected utility when `g ≠ g₀` and
`μ ∈ (0, 1)`. -/
theorem warr_jensen_strict (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hg : c.2 ≠ W.g0) : warrEU W μ c < W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
  rw [← warr_cert]
  have hne : W.I1 - c.1 ≠ W.I2 - c.1 + c.2 := by
    intro h; apply hg; simp only [WarrParams.g0]; linarith
  have := W.hconc.2 (Set.mem_univ (W.I1 - c.1)) (Set.mem_univ (W.I2 - c.1 + c.2)) hne
    h0 (sub_pos.2 h1) (by ring)
  simp only [smul_eq_mul] at this
  exact this

/-- If a buyer with posterior mean `μ ∈ [0, 1]` accepts `c`, then `p − p₀ ≤ (1 − μ)(g − g₀)`. -/
theorem warr_accept_bound (W : WarrParams) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {c : ℝ × ℝ}
    (h : W.ub ≤ warrEU W μ c) : c.1 - W.p0 ≤ (1 - μ) * (c.2 - W.g0) := by
  have hj := warr_jensen W h0 h1 c
  have hu : W.u (W.I1 - W.p0) ≤ W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
    rw [W.hp0]; linarith
  have := W.hmono.le_iff_le.1 hu
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- Strict version of `warr_accept_bound` when `g ≠ g₀`, `μ ∈ (0, 1)`. -/
theorem warr_accept_bound_strict (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    {c : ℝ × ℝ} (hg : c.2 ≠ W.g0) (h : W.ub ≤ warrEU W μ c) :
    c.1 - W.p0 < (1 - μ) * (c.2 - W.g0) := by
  have hj := warr_jensen_strict W h0 h1 hg
  have hu : W.u (W.I1 - W.p0) < W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
    rw [W.hp0]; linarith
  have := W.hmono.lt_iff_lt.1 hu
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- **Footnote 24** (Tirole, p. 442). Under full insurance `g₀` the buyer's utility is
`u(I₁ − p)` in both states, whatever his beliefs `μ` about the type. -/
theorem footnote_11_24 (W : WarrParams) (μ p : ℝ) : warrEU W μ (p, W.g0) = W.u (W.I1 - p) := by
  have e : W.I2 - p + W.g0 = W.I1 - p := by simp only [WarrParams.g0]; ring
  simp only [warrEU, e]
  ring

/-- **Claim, point (2)** (Tirole, p. 442). With indemnity `g₀` the buyer accepts exactly the
prices `p ≤ p₀`, whatever his beliefs; `u(I₁ − p₀) = u(I₂ − p₀ + g₀) = ū`; under `c₀` the buyer
obtains zero surplus for every belief. -/
theorem claim_11_5_n (W : WarrParams) (μ p : ℝ) :
    (W.ub ≤ warrEU W μ (p, W.g0) ↔ p ≤ W.p0) ∧
      W.u (W.I1 - W.p0) = W.u (W.I2 - W.p0 + W.g0) ∧ W.u (W.I2 - W.p0 + W.g0) = W.ub ∧
      warrEU W μ W.c0 = W.ub := by
  have e : W.I2 - W.p0 + W.g0 = W.I1 - W.p0 := by simp only [WarrParams.g0]; ring
  refine ⟨?_, by rw [e], by rw [e, W.hp0], ?_⟩
  · rw [footnote_11_24, ← W.hp0, W.hmono.le_iff_le]
    constructor <;> intro h <;> linarith
  · rw [WarrParams.c0, footnote_11_24, W.hp0]

/-- Pareto optimality under complete information (type `q` known): no contract makes both
parties weakly better off and one strictly. -/
def WarrParetoOpt (W : WarrParams) (q : ℝ) (c : ℝ × ℝ) : Prop :=
  ¬ ∃ c' : ℝ × ℝ, warrEU W q c ≤ warrEU W q c' ∧ warrProfit q c ≤ warrProfit q c' ∧
    (warrEU W q c < warrEU W q c' ∨ warrProfit q c < warrProfit q c')

/-- **Claim, point (1)** (Tirole, p. 442). Under complete information (`q ∈ (0, 1)` known) a
contract is Pareto optimal iff it insures the buyer completely: `g = g₀ = I₁ − I₂`. -/
theorem claim_11_5_m (W : WarrParams) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ × ℝ) :
    WarrParetoOpt W q c ↔ c.2 = W.g0 := by
  constructor
  · intro hP
    by_contra hg
    apply hP
    refine ⟨(c.1 + (1 - q) * (W.g0 - c.2), W.g0), ?_, ?_, Or.inl ?_⟩
    · have := warr_jensen_strict W hq.1 hq.2 hg
      rw [footnote_11_24]
      have e : W.I1 - (c.1 + (1 - q) * (W.g0 - c.2)) = W.I1 - c.1 - (1 - q) * (W.g0 - c.2) := by
        ring
      rw [e]; exact this.le
    · simp only [warrProfit]; ring_nf; rfl
    · have := warr_jensen_strict W hq.1 hq.2 hg
      rw [footnote_11_24]
      have e : W.I1 - (c.1 + (1 - q) * (W.g0 - c.2)) = W.I1 - c.1 - (1 - q) * (W.g0 - c.2) := by
        ring
      rw [e]; exact this
  · intro hg
    rintro ⟨c', hU, hV, hor⟩
    have hc : c = (c.1, W.g0) := Prod.ext rfl hg
    have hj := warr_jensen W hq.1.le hq.2.le c'
    rw [hc, footnote_11_24] at hU hor
    rw [hc] at hV
    simp only [warrProfit] at hV hor
    have e : (1 - q) * (W.g0 - c'.2) = (1 - q) * W.g0 - (1 - q) * c'.2 := by ring
    rcases hor with h | h
    · have := W.hmono.lt_iff_lt.1 (lt_of_lt_of_le h hj)
      linarith
    · have := W.hmono.le_iff_le.1 (le_trans hU hj)
      linarith

/-- **Claim, point (3)** (Tirole, p. 442). The full-insurance contract `c₀` is Pareto optimal
for every type `q ∈ (0, 1)`. -/
theorem claim_11_5_o (W : WarrParams) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    WarrParetoOpt W q W.c0 :=
  (claim_11_5_m W hq W.c0).2 rfl

/-- **Claim, point (3)** (Tirole, p. 442): "a rational buyer should be suspicious". At any
posterior mean `μ ∈ (0, 1)`, a contract `c ≠ c₀` that the seller (at `μ`) weakly prefers to
`c₀` gives the buyer strictly negative surplus. -/
theorem claim_11_5_o_negative (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    {c : ℝ × ℝ} (hc : c ≠ W.c0) (h8 : warrProfit μ W.c0 ≤ warrProfit μ c) :
    warrEU W μ c < W.ub := by
  simp only [warrProfit, WarrParams.c0] at h8
  by_contra hn
  have hacc : W.ub ≤ warrEU W μ c := not_lt.1 hn
  by_cases hg : c.2 = W.g0
  · have hp : c.1 ≠ W.p0 := fun hp => hc (Prod.ext hp hg)
    have hb := warr_accept_bound W h0.le h1.le hacc
    rw [hg, sub_self, mul_zero] at hb
    rw [hg] at h8
    exact hp (by linarith)
  · have hb := warr_accept_bound_strict W h0 h1 hg hacc
    have e : (1 - μ) * (c.2 - W.g0) = (1 - μ) * c.2 - (1 - μ) * W.g0 := by ring
    linarith

/-- In every PBE each type's equilibrium contract is accepted and earns at least the profit of
`c₀`: offers `(p₀ − ε, g₀)` are accepted whatever the beliefs. -/
theorem warrPBE_accept {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → ℝ} (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    d (cs q) = true ∧ warrProfit q W.c0 ≤ warrProfit q (cs q) := by
  obtain ⟨hS, -, -, hB0⟩ := h
  have hg0 := warr_g0_pos W
  have hpos : 0 < warrProfit q W.c0 := by
    simp only [warrProfit, WarrParams.c0]
    have := W.hprof
    have : (1 - q) * W.g0 ≤ (1 - W.Pl) * W.g0 :=
      mul_le_mul_of_nonneg_right (by linarith [hq.1]) hg0.le
    simp only [WarrParams.g0] at *
    linarith
  have hge : warrProfit q W.c0 ≤ warrPayoff d q (cs q) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hd : d (W.p0 - ε, W.g0) = true := by
      by_contra hn
      have h1 := hB0 _ (Bool.eq_false_iff.2 hn)
      rw [footnote_11_24] at h1
      have : W.u (W.I1 - W.p0) < W.u (W.I1 - (W.p0 - ε)) := W.hmono (by linarith)
      linarith [W.hp0]
    have := hS q hq (W.p0 - ε, W.g0)
    have hp : warrPayoff d q (W.p0 - ε, W.g0) = W.p0 - ε - (1 - q) * W.g0 := by
      simp [warrPayoff, hd, warrProfit]
    simp only [warrProfit, WarrParams.c0]
    linarith
  have hd : d (cs q) = true := by
    by_contra hn
    have : warrPayoff d q (cs q) = 0 := by simp [warrPayoff, hn]
    linarith
  refine ⟨hd, ?_⟩
  simpa [warrPayoff, hd] using hge

/-- **Equation (11.7)** (Tirole, p. 442). In a PBE the contract `c = (p, g)` offered by type
`Π` gives it at least the profit of `c₀`: `p − (1 − Π)g ≥ p₀ − (1 − Π)g₀`. -/
theorem eq_11_7 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    W.p0 - (1 - q) * W.g0 ≤ (cs q).1 - (1 - q) * (cs q).2 :=
  (warrPBE_accept h hq).2

/-- **Equation (11.8)** (Tirole, p. 442). Averaging (11.7) over the types offering `c`:
`p − [1 − μ(c)]g ≥ p₀ − [1 − μ(c)]g₀`. -/
theorem eq_11_8 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    W.p0 - (1 - μ (cs q)) * W.g0 ≤ (cs q).1 - (1 - μ (cs q)) * (cs q).2 := by
  obtain ⟨a, ha, b, hb, hca, hcb, hab1, hab2⟩ := h.2.1.2.1 q hq
  have h7a := eq_11_7 h ha
  have h7b := eq_11_7 h hb
  rw [hca] at h7a
  rw [hcb] at h7b
  rcases le_total W.g0 (cs q).2 with hg | hg
  · nlinarith [mul_nonneg (sub_nonneg.2 hab1) (sub_nonneg.2 hg)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hab2) (sub_nonneg.2 hg)]

/-- **Equation (11.9)** (Tirole, p. 442). An accepted contract gives the buyer nonnegative
surplus: `μ(c)u(I₁ − p) + [1 − μ(c)]u(I₂ − p + g) ≥ ū = u(I₁ − p₀)`. -/
theorem eq_11_9 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {c : ℝ × ℝ} (hd : d c = true) :
    W.u (W.I1 - W.p0) ≤ warrEU W (μ c) c := by
  rw [W.hp0]; exact h.2.2.1 c hd

/-- **Equation (11.10)** (Tirole, p. 442). From (11.9) by Jensen's inequality (strict
concavity): `μ(I₁ − p) + (1 − μ)(I₂ − p + g) > I₁ − p₀`, when `g ≠ g₀` and `μ ∈ (0, 1)`. -/
theorem eq_11_10 (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hg : c.2 ≠ W.g0) (h9 : W.u (W.I1 - W.p0) ≤ warrEU W μ c) :
    W.I1 - W.p0 < μ * (W.I1 - c.1) + (1 - μ) * (W.I2 - c.1 + c.2) := by
  rw [W.hp0] at h9
  have := warr_accept_bound_strict W h0 h1 hg h9
  rw [warr_cert]
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- **Claim** (Tirole, p. 442). (11.8) and (11.10) are contradictory (using `g₀ = I₁ − I₂`):
no contract `c ≠ c₀` satisfies (11.8) and (11.9) at a posterior mean `μ ∈ (0, 1)`. (When
`g = g₀`, (11.10) is not available; then (11.8)-(11.9) force `p = p₀`.) -/
theorem claim_11_5_p (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hc : c ≠ W.c0) (h8 : W.p0 - (1 - μ) * W.g0 ≤ c.1 - (1 - μ) * c.2)
    (h9 : W.ub ≤ warrEU W μ c) : False := by
  have := claim_11_5_o_negative W h0 h1 hc (by simpa [warrProfit, WarrParams.c0] using h8)
  linarith

/-- **Claim** (Tirole, p. 442). In every PBE every type offers `c₀` and the buyer accepts it
(`d(c₀) = 1`, which Tirole takes as given, is derived). -/
theorem claim_11_5_p_pbe {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → ℝ} (h : IsWarrPBE W cs d μ) :
    (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0) ∧ d W.c0 = true := by
  have hall : ∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0 := by
    intro q hq
    by_contra hc
    have hm := h.2.1.1 (cs q)
    have h0 : 0 < μ (cs q) := lt_of_lt_of_le W.hPl hm.1
    have h1 : μ (cs q) < 1 := lt_of_le_of_lt hm.2 W.hPh
    exact claim_11_5_p W h0 h1 hc (eq_11_8 h hq) (h.2.2.1 _ (warrPBE_accept h hq).1)
  refine ⟨hall, ?_⟩
  have hq : W.Pl ∈ Set.Icc W.Pl W.Ph := ⟨le_refl _, W.hPlh⟩
  have := (warrPBE_accept h hq).1
  rwa [hall W.Pl hq] at this

/-- Corrected supporting beliefs: the prior mean after `c₀`, the worst type `Π̲` after an
under-insurance contract `g < g₀`, the best type `Π̄` after an over-insurance contract
`g > g₀`, and `b` after `(p, g₀)`, `p ≠ p₀`. -/
noncomputable def warrBeliefs (W : WarrParams) (b : ℝ) (c : ℝ × ℝ) : ℝ :=
  if c = W.c0 then W.mean else if c.2 < W.g0 then W.Pl else if W.g0 < c.2 then W.Ph else b

/-- Tirole's printed supporting beliefs: the prior mean after `c₀` and the "worst" seller
`Π̲` after every other contract. -/
noncomputable def warrWorst (W : WarrParams) (c : ℝ × ℝ) : ℝ :=
  if c = W.c0 then W.mean else W.Pl

/-- The buyer's decision rule: accept iff the expected utility at the belief is at least `ū`. -/
noncomputable def warrDecide (W : WarrParams) (μ : ℝ × ℝ → ℝ) (c : ℝ × ℝ) : Bool :=
  decide (W.ub ≤ warrEU W (μ c) c)

theorem warrBeliefs_mem (W : WarrParams) {b : ℝ} (hb : b ∈ Set.Icc W.Pl W.Ph) (c : ℝ × ℝ) :
    warrBeliefs W b c ∈ Set.Icc W.Pl W.Ph := by
  unfold warrBeliefs
  split_ifs
  · exact W.hmean
  · exact ⟨le_refl _, W.hPlh⟩
  · exact ⟨W.hPlh, le_refl _⟩
  · exact hb

theorem warrBeliefs_sign (W : WarrParams) (b : ℝ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph)
    (c : ℝ × ℝ) : (q - warrBeliefs W b c) * (c.2 - W.g0) ≤ 0 := by
  unfold warrBeliefs
  split_ifs with h1 h2 h3
  · rw [h1]; simp [WarrParams.c0]
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hq.1]) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hq.2]) (by linarith)
  · have : c.2 = W.g0 := le_antisymm (not_lt.1 h3) (not_lt.1 h2)
    rw [this]; simp

/-- The buyer's rule `warrDecide` is optimal given any beliefs. -/
theorem warrDecide_opt (W : WarrParams) (μ : ℝ × ℝ → ℝ) :
    (∀ c, warrDecide W μ c = true → W.ub ≤ warrEU W (μ c) c) ∧
      ∀ c, warrDecide W μ c = false → warrEU W (μ c) c ≤ W.ub := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩
  · simpa [warrDecide] using h
  · simp only [warrDecide, decide_eq_false_iff_not, not_le] at h
    exact h.le

theorem warrDecide_c0 (W : WarrParams) (μ : ℝ × ℝ → ℝ) : warrDecide W μ W.c0 = true := by
  simp only [warrDecide, decide_eq_true_eq]
  rw [(claim_11_5_n W (μ W.c0) W.p0).2.2.2]

/-- **Claim** (Tirole, pp. 442-443), corrected. Pooling on `c₀` with the beliefs
`warrBeliefs` (`Π̲` after `g < g₀`, `Π̄` after `g > g₀`, any `b ∈ [Π̲, Π̄]` after `(p, g₀)`)
and the buyer accepting iff his expected utility is at least `ū` is a PBE. -/
theorem claim_11_5_q (W : WarrParams) {b : ℝ} (hb : b ∈ Set.Icc W.Pl W.Ph) :
    IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W b)) (warrBeliefs W b) := by
  refine ⟨fun q hq c => ?_, ⟨warrBeliefs_mem W hb, fun q _ => ?_, fun c hc => ?_⟩,
    warrDecide_opt W _⟩
  · have hg0 := warr_g0_pos W
    have hpos : 0 < warrProfit q W.c0 := by
      simp only [warrProfit, WarrParams.c0]
      have := W.hprof
      have : (1 - q) * W.g0 ≤ (1 - W.Pl) * W.g0 :=
        mul_le_mul_of_nonneg_right (by linarith [hq.1]) hg0.le
      simp only [WarrParams.g0] at *
      linarith
    simp only [warrPayoff, warrDecide_c0, ↓reduceIte]
    by_cases hd : warrDecide W (warrBeliefs W b) c = true
    · simp only [hd, ↓reduceIte]
      have hacc := (warrDecide_opt W _).1 c hd
      have hm := warrBeliefs_mem W hb c
      have hbd := warr_accept_bound W (le_trans W.hPl.le hm.1) (le_trans hm.2 W.hPh.le) hacc
      have hs := warrBeliefs_sign W b hq c
      simp only [warrProfit, WarrParams.c0]
      nlinarith
    · simp only [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hpos.le
  · exact ⟨W.Pl, ⟨le_refl _, W.hPlh⟩, W.Ph, ⟨W.hPlh, le_refl _⟩, rfl, rfl,
      by simpa [warrBeliefs] using W.hmean.1, by simpa [warrBeliefs] using W.hmean.2⟩
  · have h0 := hc W.Pl ⟨le_refl _, W.hPlh⟩
    rw [← h0]
    simp [warrBeliefs]

/-- **Footnote 25 / Claim** (Tirole, p. 443), the part that is true. With the "worst" belief
`Π̲`, an accepted contract `c ≠ c₀` with `g ≤ g₀` gives every type `q ≥ Π̲` strictly less
profit than `c₀`. -/
theorem footnote_11_25 (W : WarrParams) {q : ℝ} (hq : W.Pl ≤ q) {c : ℝ × ℝ} (hc : c ≠ W.c0)
    (hg : c.2 ≤ W.g0) (hacc : W.ub ≤ warrEU W W.Pl c) : warrProfit q c < warrProfit q W.c0 := by
  simp only [warrProfit, WarrParams.c0]
  have h1 : W.Pl < 1 := lt_of_le_of_lt W.hPlh W.hPh
  rcases lt_or_eq_of_le hg with hlt | heq
  · have hb := warr_accept_bound_strict W W.hPl h1 hlt.ne hacc
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hlt.le)]
  · have hp : c.1 ≠ W.p0 := fun hp => hc (Prod.ext hp heq)
    have hb := warr_accept_bound W W.hPl.le h1.le hacc
    rw [heq, sub_self, mul_zero] at hb
    rw [heq]
    have : c.1 < W.p0 := lt_of_le_of_ne (by linarith) hp
    linarith

/-- A concrete warranty model: `u(x) = −e^{−x}`, `I₁ = 2`, `I₂ = 1`, `p₀ = 2`, `ū = −1`,
types in `[1/2, 4/5]` with prior mean `13/20`. -/
noncomputable def warrExample : WarrParams where
  u := fun x => -Real.exp (-x)
  I1 := 2
  I2 := 1
  ub := -1
  p0 := 2
  Pl := 1 / 2
  Ph := 4 / 5
  mean := 13 / 20
  hconc := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (fun h => hxy (neg_inj.1 h)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : a * -x + b * -y = -(a * x + b * y) := by ring
    rw [e] at this
    linarith
  hmono := fun x y h => by
    simp only [neg_lt_neg_iff]
    exact Real.exp_lt_exp.2 (by linarith)
  hI := by norm_num
  hp0 := by norm_num
  hPl := by norm_num
  hPlh := by norm_num
  hPh := by norm_num
  hmean := by norm_num
  hprof := by norm_num

/-- **Claim** (Tirole, pp. 442-443) as printed is false. In `warrExample`, with the printed
beliefs (the "worst" seller `Π̲` after every `c ≠ c₀`) pooling on `c₀` is not a PBE: the
over-insurance contract `(2 + log(4/3), 2)` (`g = 2 > g₀ = 1`) is accepted at belief `Π̲`
and gives type `Π̄ = 4/5` profit `8/5 + log(4/3) > 9/5`, the profit of `c₀`. -/
theorem claim_11_5_q_printed_false :
    ¬ IsWarrPBE warrExample (fun _ => warrExample.c0)
      (warrDecide warrExample (warrWorst warrExample)) (warrWorst warrExample) := by
  intro h
  set c : ℝ × ℝ := (2 + Real.log (4 / 3), 2) with hcdef
  have hcne : c ≠ warrExample.c0 := by
    intro hc
    have := congrArg Prod.snd hc
    norm_num [hcdef, WarrParams.c0, WarrParams.g0, warrExample] at this
  have hlog : (1 : ℝ) / 5 < Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at this ⊢
    linarith
  have he1 : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hacc : warrDecide warrExample (warrWorst warrExample) c = true := by
    simp only [warrDecide, decide_eq_true_eq, warrWorst, hcne, ↓reduceIte, warrEU]
    simp only [warrExample, hcdef]
    have ea : -(2 - (2 + Real.log (4 / 3))) = Real.log (4 / 3) := by ring
    have eb : -(1 - (2 + Real.log (4 / 3)) + 2) = Real.log (4 / 3) + -1 := by ring
    rw [ea, eb, Real.exp_add, Real.exp_log (by norm_num)]
    nlinarith
  have := h.1 (4 / 5) ⟨by simp [warrExample]; norm_num, by simp [warrExample]⟩ c
  simp only [warrPayoff, hacc, warrDecide_c0, ↓reduceIte, warrProfit] at this
  simp only [hcdef, WarrParams.c0, WarrParams.g0, warrExample] at this
  linarith

/-- At type `Π = 1` the uniqueness argument fails: `(p₀, g)` gives the seller the same profit
and the buyer (believing `Π = 1`) the same utility as `c₀`, for every `g`. Hence the interior
assumption `Π̄ < 1`. -/
theorem warr_type_one (W : WarrParams) (g : ℝ) :
    warrProfit 1 (W.p0, g) = warrProfit 1 W.c0 ∧ warrEU W 1 (W.p0, g) = W.ub := by
  refine ⟨by simp [warrProfit, WarrParams.c0], ?_⟩
  simp [warrEU, W.hp0]

/-- **Claim** (Tirole, p. 444) for the warranty game: a PBE exists and every PBE has the same
outcome (every type offers `c₀`, which is accepted). -/
theorem claim_11_5_u (W : WarrParams) :
    (∃ cs d μ, IsWarrPBE W cs d μ) ∧
      ∀ cs d μ, IsWarrPBE W cs d μ → (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0) ∧ d W.c0 = true :=
  ⟨⟨_, _, _, claim_11_5_q W W.hmean⟩, fun _ _ _ h => claim_11_5_p_pbe h⟩

/-- **Claim** (Tirole, p. 444), imprecise for the warranty game: the equilibrium is unique only
in its outcome. When `Π̲ < Π̄` two PBEs differ in their off-path beliefs, after
`(p₀ + 1, g₀)`. -/
theorem claim_11_5_u_beliefs (W : WarrParams) (hlt : W.Pl < W.Ph) :
    IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W W.Pl)) (warrBeliefs W W.Pl) ∧
      IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W W.Ph)) (warrBeliefs W W.Ph) ∧
      warrBeliefs W W.Pl (W.p0 + 1, W.g0) ≠ warrBeliefs W W.Ph (W.p0 + 1, W.g0) := by
  refine ⟨claim_11_5_q W ⟨le_refl _, W.hPlh⟩, claim_11_5_q W ⟨W.hPlh, le_refl _⟩, ?_⟩
  have hne : (W.p0 + 1, W.g0) ≠ W.c0 := by
    intro h
    have := congrArg Prod.fst h
    simp [WarrParams.c0] at this
  simp only [warrBeliefs, hne, lt_irrefl, ↓reduceIte]
  exact hlt.ne

/-- `warrExample` has `Π̲ < Π̄`. -/
theorem warrExample_lt : warrExample.Pl < warrExample.Ph := by
  simp only [warrExample]; norm_num

/-! ### §11.5.4 Signal jamming -/

/-- **§11.5.4** (Tirole, p. 443). Signal-jamming parameters: firm 2's profit levels
`H > 0 > L`, prior `α ∈ (0, 1)` on `H`, predation cost `c > 0`, firm 1's discounted gain
from monopoly `g > c`. -/
structure SJParams where
  /-- Firm 2's high profit. -/
  H : ℝ
  /-- Firm 2's low profit. -/
  L : ℝ
  /-- Prior probability of `H`. -/
  α : ℝ
  /-- Cost of preying. -/
  c : ℝ
  /-- Firm 1's discounted second-period gain from monopoly. -/
  g : ℝ
  hH : 0 < H
  hL : L < 0
  hα0 : 0 < α
  hα1 : α < 1
  hc : 0 < c
  hcg : c < g

/-- Firm 1's payoff from `S` when firm 2 exits with probability `z` after observing `L`
(only the `L` type observes `L`): `(1 − α) z g` (first-period profit normalised to `0`). -/
def sjPayS (P : SJParams) (z : ℝ) : ℝ := (1 - P.α) * z * P.g

/-- Firm 1's payoff from `T`: both types observe `L`; `−c + z g`. -/
def sjPayT (P : SJParams) (z : ℝ) : ℝ := -P.c + z * P.g

/-- Firm 2's posterior `η` that it is of type `H` after observing `L` when firm 1 preys with
probability `y`: `αy/(αy + (1 − α))`. -/
noncomputable def sjPost (P : SJParams) (y : ℝ) : ℝ := P.α * y / (P.α * y + (1 - P.α))

/-- Firm 2's expected second-period profit from staying after observing `L`:
`ηH + (1 − η)L` (exiting gives `0`). -/
noncomputable def sjStayL (P : SJParams) (y : ℝ) : ℝ :=
  sjPost P y * P.H + (1 - sjPost P y) * P.L

/-- The numerator `αyH + (1 − α)L` of `sjStayL`. -/
def sjNum (P : SJParams) (y : ℝ) : ℝ := P.α * y * P.H + (1 - P.α) * P.L

/-- **Perfect Bayesian equilibrium of the signal-jamming game** (Tirole, pp. 443-444): firm 1
preys with probability `y`, firm 2 exits after `L` with probability `z`; each mixes only
between best responses; firm 2's belief after `L` is Bayes' `η` (profit `L` always has positive
probability); after `H` firm 2 stays (`sj_stays_after_H`). -/
def IsSJEq (P : SJParams) (y z : ℝ) : Prop :=
  y ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < y → sjPayS P z ≤ sjPayT P z) ∧
    (y < 1 → sjPayT P z ≤ sjPayS P z) ∧ (0 < z → sjStayL P y ≤ 0) ∧ (z < 1 → 0 ≤ sjStayL P y)

/-- **Model** (Tirole, p. 443). After observing `H` (probability `α(1 − y) > 0` when `y < 1`,
all of it from type `H`), firm 2's posterior on `H` is `1` and staying gives `H > 0`. -/
theorem sj_stays_after_H (P : SJParams) {y : ℝ} (hy : y < 1) :
    P.α * (1 - y) / (P.α * (1 - y)) = 1 ∧ 0 < P.H := by
  refine ⟨div_self (mul_pos P.hα0 (by linarith)).ne', P.hH⟩

theorem sj_den_pos (P : SJParams) {y : ℝ} (hy : 0 ≤ y) : 0 < P.α * y + (1 - P.α) := by
  have := mul_nonneg P.hα0.le hy
  linarith [P.hα1]

theorem sjStayL_eq (P : SJParams) {y : ℝ} (hy : 0 ≤ y) :
    sjStayL P y = sjNum P y / (P.α * y + (1 - P.α)) := by
  have hd := (sj_den_pos P hy).ne'
  unfold sjStayL sjPost sjNum
  field_simp
  ring

theorem sj_gain (P : SJParams) (z : ℝ) : sjPayT P z - sjPayS P z = P.α * z * P.g - P.c := by
  unfold sjPayT sjPayS; ring

/-- Equilibrium conditions in numerator form. -/
theorem sjEq_iff (P : SJParams) (y z : ℝ) :
    IsSJEq P y z ↔ y ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < y → P.c ≤ P.α * z * P.g) ∧ (y < 1 → P.α * z * P.g ≤ P.c) ∧
      (0 < z → sjNum P y ≤ 0) ∧ (z < 1 → 0 ≤ sjNum P y) := by
  have hg := sj_gain P z
  constructor
  · rintro ⟨hy, hz, h1, h2, h3, h4⟩
    have hd := sj_den_pos P hy.1
    refine ⟨hy, hz, fun h => by linarith [h1 h], fun h => by linarith [h2 h], fun h => ?_,
      fun h => ?_⟩
    · have := h3 h
      rw [sjStayL_eq P hy.1, div_le_iff₀ hd, zero_mul] at this
      exact this
    · have := h4 h
      rw [sjStayL_eq P hy.1, le_div_iff₀ hd, zero_mul] at this
      exact this
  · rintro ⟨hy, hz, h1, h2, h3, h4⟩
    have hd := sj_den_pos P hy.1
    refine ⟨hy, hz, fun h => by linarith [h1 h], fun h => by linarith [h2 h], fun h => ?_,
      fun h => ?_⟩
    · rw [sjStayL_eq P hy.1, div_le_iff₀ hd, zero_mul]; exact h3 h
    · rw [sjStayL_eq P hy.1, le_div_iff₀ hd, zero_mul]; exact h4 h

theorem sjNum_zero (P : SJParams) : sjNum P 0 < 0 := by
  have : sjNum P 0 = (1 - P.α) * P.L := by unfold sjNum; ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by linarith [P.hα1]) P.hL

theorem sjNum_one (P : SJParams) : sjNum P 1 = P.α * P.H + (1 - P.α) * P.L := by
  unfold sjNum; ring

theorem sjNum_le_one (P : SJParams) {y : ℝ} (hy : y ≤ 1) : sjNum P y ≤ sjNum P 1 := by
  unfold sjNum
  nlinarith [mul_pos P.hα0 P.hH]

theorem sj_agz_le (P : SJParams) {z : ℝ} (hz : z ≤ 1) : P.α * z * P.g ≤ P.α * P.g := by
  have hag : 0 ≤ P.α * P.g := mul_nonneg P.hα0.le (by linarith [P.hc, P.hcg])
  nlinarith

/-- In an equilibrium with `y = 0`, firm 2 exits after `L` for sure. -/
theorem eq_11_11_exit {P : SJParams} {z : ℝ} (h : IsSJEq P 0 z) : z = 1 := by
  obtain ⟨-, hz, -, -, -, h4⟩ := (sjEq_iff P 0 z).1 h
  by_contra hne
  have := h4 (lt_of_le_of_ne hz.2 hne)
  linarith [sjNum_zero P]

/-- **Equation (11.11)** (Tirole, p. 443). `S` is an equilibrium action iff `c ≥ αg`; then
`S` with the exit rule "exit iff first-period profit is `L`" (`z = 1`) is a PBE. -/
theorem eq_11_11 (P : SJParams) :
    ((∃ z, IsSJEq P 0 z) ↔ P.α * P.g ≤ P.c) ∧ (P.α * P.g ≤ P.c → IsSJEq P 0 1) := by
  have hconv : P.α * P.g ≤ P.c → IsSJEq P 0 1 := by
    intro h
    refine (sjEq_iff P 0 1).2 ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩,
      fun h' => absurd h' (lt_irrefl _), fun _ => by linarith, fun _ => (sjNum_zero P).le,
      fun h' => absurd h' (lt_irrefl _)⟩
  refine ⟨⟨fun ⟨z, hz⟩ => ?_, fun h => ⟨1, hconv h⟩⟩, hconv⟩
  have h1 := eq_11_11_exit hz
  subst h1
  have := ((sjEq_iff P 0 1).1 hz).2.2.2.1 zero_lt_one
  linarith

/-- **Equation (11.12)** (Tirole, p. 443), precise. `T` is an equilibrium action iff
`c ≤ αg` and `αH + (1 − α)L ≤ 0`. -/
theorem eq_11_12 (P : SJParams) :
    (∃ z, IsSJEq P 1 z) ↔ P.c ≤ P.α * P.g ∧ P.α * P.H + (1 - P.α) * P.L ≤ 0 := by
  rw [← sjNum_one]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨-, hz01, h1, -, h3, h4⟩ := (sjEq_iff P 1 z).1 hz
    have hc1 := h1 zero_lt_one
    refine ⟨le_trans hc1 (sj_agz_le P hz01.2), ?_⟩
    by_contra hn
    have hz0 : z = 0 := by
      by_contra hne
      have := h3 (lt_of_le_of_ne hz01.1 (Ne.symm hne))
      linarith
    rw [hz0] at hc1
    linarith [P.hc]
  · rintro ⟨h1, h2⟩
    exact ⟨1, (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun h => absurd h (lt_irrefl _), fun _ => h2,
      fun h => absurd h (lt_irrefl _)⟩⟩

/-- **Equation (11.12)** (Tirole, p. 443): if (11.12) holds strictly, `T` is not an equilibrium
action. -/
theorem eq_11_12_satisfied (P : SJParams) (h : 0 < P.α * P.H + (1 - P.α) * P.L) (z : ℝ) :
    ¬ IsSJEq P 1 z := fun hz => by
  have := ((eq_11_12 P).1 ⟨z, hz⟩).2
  linarith

/-- **Equation (11.12)** (Tirole, p. 443): if (11.12) is violated, `T` is an equilibrium action
iff `c ≤ αg`. -/
theorem eq_11_12_violated (P : SJParams) (h : P.α * P.H + (1 - P.α) * P.L < 0) :
    (∃ z, IsSJEq P 1 z) ↔ P.c ≤ P.α * P.g := by
  rw [eq_11_12]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h.le⟩⟩

/-- A signal-jamming game with (11.12) holding with equality: `H = 1`, `L = −1`, `α = 1/2`,
`c = 1/4`, `g = 1`. -/
noncomputable def sjEx1 : SJParams where
  H := 1
  L := -1
  α := 1 / 2
  c := 1 / 4
  g := 1
  hH := by norm_num
  hL := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hc := by norm_num
  hcg := by norm_num

/-- A signal-jamming game with (11.11) holding with equality: `H = 1`, `L = −2`, `α = 1/2`,
`c = 1/2`, `g = 1`. -/
noncomputable def sjEx2 : SJParams where
  H := 1
  L := -2
  α := 1 / 2
  c := 1 / 2
  g := 1
  hH := by norm_num
  hL := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hc := by norm_num
  hcg := by norm_num

/-- **Equation (11.12)** (Tirole, p. 443): "`T` is an equilibrium action iff both 11.11 and
11.12 are violated" is false at the boundaries. In `sjEx1`, (11.12) holds (with equality) and
`T` is an equilibrium action; in `sjEx2`, (11.11) holds (with equality) and `T` is an
equilibrium action. -/
theorem eq_11_12_printed_false :
    IsSJEq sjEx1 1 1 ∧ 0 ≤ sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L ∧
      IsSJEq sjEx2 1 1 ∧ sjEx2.α * sjEx2.g ≤ sjEx2.c := by
  refine ⟨(sjEq_iff _ 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩,
    ?_, (sjEq_iff _ 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩,
    ?_⟩ <;> simp [sjEx1, sjEx2, sjNum] <;> norm_num

/-- **Claim** (Tirole, p. 443), precise. When (11.11) is violated and (11.12) holds strictly,
there is no pure-strategy equilibrium: in every equilibrium both firms randomise. -/
theorem claim_11_5_r (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 < P.α * P.H + (1 - P.α) * P.L) {y z : ℝ} (h : IsSJEq P y z) :
    0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    have := (eq_11_11 P).1.1 ⟨z, h⟩
    linarith
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact eq_11_12_satisfied P h12 z h
  obtain ⟨hy, hz, h1, h2, -, -⟩ := (sjEq_iff P y z).1 h
  have hy0' : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have hy1' : y < 1 := lt_of_le_of_ne hy.2 hy1
  have hc := le_antisymm (h2 hy1') (h1 hy0')
  refine ⟨hy0', hy1', ?_, ?_⟩
  · by_contra hn
    have : z = 0 := le_antisymm (not_lt.1 hn) hz.1
    rw [this] at hc
    linarith [P.hc]
  · by_contra hn
    have : z = 1 := le_antisymm hz.2 (not_lt.1 hn)
    rw [this] at hc
    linarith

/-- **Claim** (Tirole, p. 443): the strict inequality is needed. In `sjEx1` (11.11) is violated
and (11.12) holds with equality, and `(T, exit)` is a pure-strategy equilibrium. -/
theorem claim_11_5_r_boundary :
    sjEx1.c < sjEx1.α * sjEx1.g ∧ sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L = 0 ∧
      IsSJEq sjEx1 1 1 := by
  refine ⟨by simp [sjEx1]; norm_num, by simp [sjEx1]; norm_num, eq_11_12_printed_false.1⟩

/-- **Equation (11.13)** (Tirole, p. 444). If firm 1 randomises it is indifferent:
`c = αzg`. -/
theorem eq_11_13 {P : SJParams} {y z : ℝ} (h : IsSJEq P y z) (hy0 : 0 < y) (hy1 : y < 1) :
    P.c = P.α * z * P.g := by
  obtain ⟨-, -, h1, h2, -, -⟩ := (sjEq_iff P y z).1 h
  exact le_antisymm (h1 hy0) (h2 hy1)

/-- **Equation (11.13)** (Tirole, p. 444). Since (11.11) is violated, (11.13) defines a unique
`z = c/(αg) ∈ (0, 1)`. -/
theorem eq_11_13_unique {P : SJParams} (h11 : P.c < P.α * P.g) {y z : ℝ} (h : IsSJEq P y z)
    (hy0 : 0 < y) (hy1 : y < 1) :
    z = P.c / (P.α * P.g) ∧ 0 < z ∧ z < 1 := by
  have hc := eq_11_13 h hy0 hy1
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  have hz : z = P.c / (P.α * P.g) := by
    rw [eq_div_iff hag.ne']; linear_combination -hc
  refine ⟨hz, ?_, ?_⟩
  · rw [hz]; exact div_pos P.hc hag
  · rw [hz, div_lt_one hag]; exact h11

/-- **Claim** (Tirole, p. 444). Bayes' rule: `Pr(L | H) = y`, `Pr(L | L) = 1`, so
`η (αy + (1 − α)) = αy`; and when firm 2 randomises it is indifferent: `ηH + (1 − η)L = 0`. -/
theorem claim_11_5_s (P : SJParams) {y z : ℝ} (hy : 0 ≤ y) :
    sjPost P y * (P.α * y + (1 - P.α)) = P.α * y ∧
      (IsSJEq P y z → 0 < z → z < 1 → sjPost P y * P.H + (1 - sjPost P y) * P.L = 0) := by
  refine ⟨?_, fun h hz0 hz1 => ?_⟩
  · unfold sjPost; field_simp [(sj_den_pos P hy).ne']
  · obtain ⟨-, -, -, -, h3, h4⟩ := h
    exact le_antisymm (h3 hz0) (h4 hz1)

/-- **Equation (11.14)** (Tirole, p. 444). Firm 2's indifference: `αyH + (1 − α)L = 0`. -/
theorem eq_11_14 {P : SJParams} {y z : ℝ} (h : IsSJEq P y z) (hz0 : 0 < z) (hz1 : z < 1) :
    P.α * y * P.H + (1 - P.α) * P.L = 0 := by
  obtain ⟨-, -, -, -, h3, h4⟩ := (sjEq_iff P y z).1 h
  exact le_antisymm (h3 hz0) (h4 hz1)

/-- The solution `y* = −(1 − α)L/(αH)` of (11.14). -/
noncomputable def sjYstar (P : SJParams) : ℝ := -(1 - P.α) * P.L / (P.α * P.H)

/-- **Equation (11.14)** (Tirole, p. 444). Because (11.12) holds, (11.14) defines a unique
`y = y* ∈ (0, 1]`. -/
theorem eq_11_14_unique (P : SJParams) (h12 : 0 ≤ P.α * P.H + (1 - P.α) * P.L) :
    (∀ y, P.α * y * P.H + (1 - P.α) * P.L = 0 ↔ y = sjYstar P) ∧
      0 < sjYstar P ∧ sjYstar P ≤ 1 := by
  have hah : 0 < P.α * P.H := mul_pos P.hα0 P.hH
  have hnum : 0 < -(1 - P.α) * P.L := by
    have := mul_neg_of_pos_of_neg (by linarith [P.hα1] : 0 < 1 - P.α) P.hL
    linarith
  refine ⟨fun y => ?_, div_pos hnum hah, ?_⟩
  · unfold sjYstar
    rw [eq_div_iff hah.ne']
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · unfold sjYstar
    rw [div_le_one hah]
    linarith

/-- **Claim** (Tirole, p. 444), region `c > αg`: the unique equilibrium is `S` with exit after
`L`. -/
theorem claim_11_5_t_S (P : SJParams) (h11 : P.α * P.g < P.c) (y z : ℝ) :
    IsSJEq P y z ↔ y = 0 ∧ z = 1 := by
  constructor
  · intro h
    obtain ⟨hy, hz, h1, -, -, -⟩ := (sjEq_iff P y z).1 h
    have hy0 : y = 0 := by
      by_contra hne
      have := h1 (lt_of_le_of_ne hy.1 (Ne.symm hne))
      linarith [sj_agz_le P hz.2]
    subst hy0
    exact ⟨rfl, eq_11_11_exit h⟩
  · rintro ⟨rfl, rfl⟩
    exact (eq_11_11 P).2 h11.le

/-- **Claim** (Tirole, p. 444), region `c < αg`, `αH + (1 − α)L < 0`: the unique equilibrium
is `T` with exit after `L`. -/
theorem claim_11_5_t_T (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L < 0) (y z : ℝ) : IsSJEq P y z ↔ y = 1 ∧ z = 1 := by
  rw [← sjNum_one] at h12
  constructor
  · intro h
    obtain ⟨hy, hz, -, h2, -, h4⟩ := (sjEq_iff P y z).1 h
    have hz1 : z = 1 := by
      by_contra hne
      have := h4 (lt_of_le_of_ne hz.2 hne)
      linarith [sjNum_le_one P hy.2]
    subst hz1
    refine ⟨?_, rfl⟩
    by_contra hne
    have := h2 (lt_of_le_of_ne hy.2 hne)
    linarith
  · rintro ⟨rfl, rfl⟩
    exact (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun h => absurd h (lt_irrefl _), fun _ => h12.le,
      fun h => absurd h (lt_irrefl _)⟩

/-- **Claim** (Tirole, p. 444): the mixed equilibrium `(y*, c/(αg))` exists when (11.11) is
violated and (11.12) holds. -/
theorem claim_11_5_t_mixed_exists (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 ≤ P.α * P.H + (1 - P.α) * P.L) :
    IsSJEq P (sjYstar P) (P.c / (P.α * P.g)) := by
  obtain ⟨hiff, hy0, hy1⟩ := eq_11_14_unique P h12
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  have hz0 : 0 < P.c / (P.α * P.g) := div_pos P.hc hag
  have hz1 : P.c / (P.α * P.g) < 1 := by rw [div_lt_one hag]; exact h11
  have hnum : sjNum P (sjYstar P) = 0 := (hiff _).2 rfl
  have hcz : P.α * (P.c / (P.α * P.g)) * P.g = P.c := by
    rw [show P.α * (P.c / (P.α * P.g)) * P.g = P.c * ((P.α * P.g) / (P.α * P.g)) by ring,
      div_self hag.ne', mul_one]
  refine (sjEq_iff P _ _).2 ⟨⟨hy0.le, hy1⟩, ⟨hz0.le, hz1.le⟩, fun _ => hcz.ge,
    fun _ => hcz.le, fun _ => hnum.le, fun _ => hnum.ge⟩

/-- **Claim** (Tirole, p. 444), region `c < αg`, `αH + (1 − α)L > 0`: the unique equilibrium is
the mixed one, `y = y*`, `z = c/(αg)`. -/
theorem claim_11_5_t_mixed (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 < P.α * P.H + (1 - P.α) * P.L) (y z : ℝ) :
    IsSJEq P y z ↔ y = sjYstar P ∧ z = P.c / (P.α * P.g) := by
  constructor
  · intro h
    obtain ⟨hy0, hy1, hz0, hz1⟩ := claim_11_5_r P h11 h12 h
    exact ⟨((eq_11_14_unique P h12.le).1 y).1 (eq_11_14 h hz0 hz1),
      (eq_11_13_unique h11 h hy0 hy1).1⟩
  · rintro ⟨rfl, rfl⟩
    exact claim_11_5_t_mixed_exists P h11 h12.le

/-- **Claim** (Tirole, p. 444): an equilibrium exists for all parameters (`S` if `c ≥ αg`;
otherwise `T` if `αH + (1 − α)L ≤ 0`, the mixed equilibrium if not). -/
theorem sj_exists (P : SJParams) : ∃ y z, IsSJEq P y z := by
  by_cases h11 : P.α * P.g ≤ P.c
  · exact ⟨0, 1, (eq_11_11 P).2 h11⟩
  · have h11 := not_le.1 h11
    by_cases h12 : P.α * P.H + (1 - P.α) * P.L ≤ 0
    · obtain ⟨z, hz⟩ := (eq_11_12 P).2 ⟨h11.le, h12⟩
      exact ⟨1, z, hz⟩
    · have h12 := not_le.1 h12
      exact ⟨_, _, claim_11_5_t_mixed_exists P h11 h12.le⟩

/-- **Claim** (Tirole, p. 444), precise: "there exists a unique equilibrium in this game". It
holds away from the boundaries `c = αg` and `αH + (1 − α)L = 0`. -/
theorem claim_11_5_t (P : SJParams) (h11 : P.c ≠ P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L ≠ 0) : ∃! yz : ℝ × ℝ, IsSJEq P yz.1 yz.2 := by
  rcases lt_or_gt_of_ne h11 with h11 | h11
  · rcases lt_or_gt_of_ne h12 with h12 | h12
    · refine ⟨(1, 1), (claim_11_5_t_T P h11 h12 1 1).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
      obtain ⟨e1, e2⟩ := (claim_11_5_t_T P h11 h12 yz.1 yz.2).1 h
      exact Prod.ext e1 e2
    · refine ⟨(sjYstar P, P.c / (P.α * P.g)),
        (claim_11_5_t_mixed P h11 h12 _ _).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
      obtain ⟨e1, e2⟩ := (claim_11_5_t_mixed P h11 h12 yz.1 yz.2).1 h
      exact Prod.ext e1 e2
  · refine ⟨(0, 1), (claim_11_5_t_S P h11 0 1).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
    obtain ⟨e1, e2⟩ := (claim_11_5_t_S P h11 yz.1 yz.2).1 h
    exact Prod.ext e1 e2

/-- **Claim** (Tirole, p. 444): uniqueness fails at `c = αg`: `S` (with exit) and an
equilibrium with predation probability `y > 0` (with exit) both exist. -/
theorem claim_11_5_t_not_unique_c (P : SJParams) (h11 : P.c = P.α * P.g) :
    IsSJEq P 0 1 ∧ ∃ y, 0 < y ∧ IsSJEq P y 1 := by
  refine ⟨(eq_11_11 P).2 h11.ge, ?_⟩
  by_cases h12 : P.α * P.H + (1 - P.α) * P.L ≤ 0
  · rw [← sjNum_one] at h12
    exact ⟨1, zero_lt_one, (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩,
      ⟨zero_le_one, le_refl _⟩, fun _ => by linarith, fun h => absurd h (lt_irrefl _),
      fun _ => h12, fun h => absurd h (lt_irrefl _)⟩⟩
  · have h12 := not_le.1 h12
    obtain ⟨hiff, hy0, hy1⟩ := eq_11_14_unique P h12.le
    have hnum : sjNum P (sjYstar P) = 0 := (hiff _).2 rfl
    exact ⟨sjYstar P, hy0, (sjEq_iff P _ 1).2 ⟨⟨hy0.le, hy1⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun _ => by linarith, fun _ => hnum.le,
      fun h => absurd h (lt_irrefl _)⟩⟩

/-- **Claim** (Tirole, p. 444): uniqueness fails when `αH + (1 − α)L = 0` (and `c < αg`): `T`
with every exit probability `z ∈ [c/(αg), 1]` is an equilibrium (a continuum). -/
theorem claim_11_5_t_not_unique_num (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L = 0) {z : ℝ}
    (hz : z ∈ Set.Icc (P.c / (P.α * P.g)) 1) : IsSJEq P 1 z := by
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  rw [← sjNum_one] at h12
  have hz0 : 0 ≤ z := le_trans (div_pos P.hc hag).le hz.1
  have hcz : P.c ≤ P.α * z * P.g := by
    have := hz.1
    rw [div_le_iff₀ hag] at this
    linarith
  exact (sjEq_iff P 1 z).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨hz0, hz.2⟩, fun _ => hcz,
    fun h => absurd h (lt_irrefl _), fun _ => h12.le, fun _ => h12.ge⟩

/-- `sjEx1` satisfies the hypotheses of `claim_11_5_t_not_unique_num`, and `c/(αg) = 1/2 < 1`. -/
theorem sjEx1_boundary : sjEx1.c < sjEx1.α * sjEx1.g ∧
    sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L = 0 ∧ sjEx1.c / (sjEx1.α * sjEx1.g) < 1 := by
  simp [sjEx1]; norm_num

/-! ### Footnote 27 -/

/-- **Footnote 27** (Tirole, p. 444), signal jamming: whatever firm 1 does, profit `L` has
probability `αy + (1 − α) ≥ 1 − α > 0`, so Bayes' rule always applies after `L`. -/
theorem footnote_11_27_sj (P : SJParams) {y : ℝ} (hy : 0 ≤ y) :
    1 - P.α ≤ P.α * y + (1 - P.α) ∧ 0 < P.α * y + (1 - P.α) :=
  ⟨by nlinarith [P.hα0], sj_den_pos P hy⟩

/-- **Footnote 27** (Tirole, p. 444), warranty: the Pareto-optimal contract under complete
information, `c₀`, is the same for all types. -/
theorem footnote_11_27_warranty (W : WarrParams) :
    ∀ q ∈ Set.Icc W.Pl W.Ph, WarrParetoOpt W q W.c0 := fun _ hq =>
  claim_11_5_o W ⟨lt_of_lt_of_le W.hPl hq.1, lt_of_le_of_lt hq.2 W.hPh⟩

/-- **Footnote 27** (Tirole, p. 444), predation game: since the crazy type always preys,
predation has probability `p₁σ + (1 − p₁) > 0`. -/
theorem footnote_11_27_predation (R : RepParams) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < R.p1 * σ + (1 - R.p1) := by
  have := mul_nonneg R.hp0.le hσ
  linarith [R.hp1]

/-- A reputation game with a pooling equilibrium: `D₁ = 1`, `P₁ = 0`, `M₁ = 3`, `D₂ = 1`,
`P₂ = −1`, `δ = 1`, `p₁ = 1/2`. -/
noncomputable def repPool : RepParams where
  D1 := 1
  P1 := 0
  M1 := 3
  D2 := 1
  P2 := -1
  δ := 1
  p1 := 1 / 2
  hD2 := by norm_num
  hP2 := by norm_num
  hD1 := by norm_num
  hM1 := by norm_num
  hδ := by norm_num
  hp0 := by norm_num
  hp1 := by norm_num

/-- **Footnote 27** (Tirole, p. 444), imprecise for the predation game. In a pooling
equilibrium accommodation has probability `0`, and Bayes' rule does not pin down the belief
after it: in `repPool` every `μ_A ∈ [1/2, 1]` gives a pooling PBE (Tirole's "accommodating
always signals sane", `μ_A = 1`, comes from the crazy type's commitment, not from Bayes'
rule). -/
theorem footnote_11_27_predation_leeway {μA : ℝ} (hμ : μA ∈ Set.Icc (1 / 2 : ℝ) 1) :
    IsRepPBE repPool 1 1 0 (1 / 2) μA := by
  refine ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by linarith [hμ.1], hμ.2⟩, fun _ => ?_,
    fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => ?_, ?_, fun h => absurd h (lt_irrefl _)⟩
  · simp only [repAcc, repPrey, repPool]; norm_num
  · simp only [repStay, repPool]; norm_num
  · simp only [repStay, repPool]; linarith [hμ.1]
  · simp only [repPool]; norm_num

end TIO.GameTheoryManual
