/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.SimpleLottery
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Distortion of single probabilities

Gilboa, *Theory of Decision under Uncertainty*, Section 17.3 (pp. 219-222), and the example
of Section 17.2 (pp. 218-219).

A distortion `f` turns a probability `p` into the weight `f p`, and formula (24) evaluates the
prospect `(x₁, p₁; ...; xₙ, pₙ)` by `∑ f(pᵢ) u(xᵢ)` (`distortedValue`).

* An additive distortion is the identity, so (24) is then expected utility.
* Otherwise (24) depends on how the prospect is written, and with edited prospects it violates
  continuity and monotonicity.
* Formula (24) with a function above the diagonal for small probabilities and below it for large
  ones is consistent with the certainty effect of footnote 117 and with Allais's paradox, which
  expected utility excludes.
-/

namespace Gilboa.ChoquetUtility

open Filter Topology Kreps.ChoiceUnderUncertainty

/-- **One pair of options in two descriptions** (Gilboa, pp. 218-219): in terms of final wealth,
gaining 500 or an even chance of 1,000 from 1,000, and losing 500 or an even chance of losing
1,000 from 2,000, are the same two lotteries. -/
theorem claim_17_2_same_options (half : Weight) (h : half.val = 1 / 2) :
    PureLottery (1000 + 500 : ℝ) = PureLottery (2000 - 500 : ℝ) ∧
    Mix half (PureLottery (1000 + 1000 : ℝ)) (PureLottery (1000 + 0)) =
      Mix half (PureLottery (2000 - 1000 : ℝ)) (PureLottery (2000 - 0)) := by
  have hc : Kreps.ChoiceUnderUncertainty.Complement half = half := Subtype.ext (by
    simp only [Kreps.ChoiceUnderUncertainty.Complement, h]
    norm_num)
  constructor
  · norm_num
  · rw [mix_swap, hc]
    norm_num

/-- A **probability distortion** (Gilboa, p. 220): non-decreasing on `[0, 1]`, with `f 0 = 0` and
`f 1 = 1`. Its values on `[0, 1]` lie in `[0, 1]`. -/
structure IsDistortion (f : ℝ → ℝ) : Prop where
  mono : MonotoneOn f (Set.Icc 0 1)
  zero : f 0 = 0
  one : f 1 = 1

theorem IsDistortion.mem_Icc {f : ℝ → ℝ} (h : IsDistortion f) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : f p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.mono ⟨le_rfl, zero_le_one⟩ hp hp.1, h.one ▸ h.mono hp ⟨zero_le_one, le_rfl⟩ hp.2⟩

/-- **Formula (24)** (Gilboa, p. 220): the value `∑ᵢ f(pᵢ) u(xᵢ)` of the prospect
`(x₁, p₁; ...; xₙ, pₙ)`. -/
def distortedValue {n : ℕ} (f u : ℝ → ℝ) (x p : Fin n → ℝ) : ℝ := ∑ i, f (p i) * u (x i)

/-- `f` is **additive** (Gilboa, p. 221): `f (p + q) = f p + f q` for probabilities with
`p + q ≤ 1`. -/
def IsAdditiveDistortion (f : ℝ → ℝ) : Prop :=
  ∀ p q, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → f (p + q) = f p + f q

/-- **Additive distortions are the identity** (Gilboa, p. 221): first `f (1/n) = 1/n`, then
`f (k/n) = k/n`, and by monotonicity `f p = p` for all `p ∈ [0, 1]`. -/
theorem claim_17_3_additive {f : ℝ → ℝ} (h : IsDistortion f) (ha : IsAdditiveDistortion f) :
    (∀ n : ℕ, 1 ≤ n → f (1 / n) = 1 / n) ∧
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → f (k / n) = k / n) ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = p := by
  have h1 : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ n → f (k / n) = k * f (1 / n) := by
    intro n hn k
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    induction k with
    | zero => simp [h.zero]
    | succ k ih =>
      intro hk
      have e : ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n := by
        push_cast
        ring
      rw [e, ha _ _ (by positivity) (by positivity) (by
        rw [← e, div_le_one hn0]
        exact Nat.cast_le.2 hk), ih (by omega)]
      push_cast
      ring
  have h2 : ∀ n : ℕ, 1 ≤ n → f (1 / n) = 1 / n := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h3 := h1 n hn n le_rfl
    rw [div_self hn0, h.one] at h3
    field_simp
    linarith
  have h3 : ∀ k n : ℕ, 1 ≤ n → k ≤ n → f (k / n) = k / n := fun k n hn hk => by
    rw [h1 n hn k hk, h2 n hn]
    ring
  have h4 : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 → f q = q := by
    intro q hq
    have hq0 : 0 ≤ q := by exact_mod_cast hq.1
    have hq1 : q ≤ 1 := by exact_mod_cast hq.2
    have e : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
      have h5 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)]
      rw [← Int.cast_natCast (q.num.toNat), h5]
      exact Rat.cast_def q
    rw [e]
    refine h3 _ _ q.den_pos ?_
    have h6 : (q : ℝ) ≤ 1 := hq.2
    rw [e, div_le_one (Nat.cast_pos.2 q.den_pos)] at h6
    exact_mod_cast h6
  refine ⟨h2, fun k n hk hkn => h3 k n (hk.trans hkn) hkn, fun p hp => ?_⟩
  have hfp := h.mem_Icc hp
  rcases lt_trichotomy (f p) p with hlt | heq | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hfp.1.trans hq1.le, hq2.le.trans hp.2⟩
    have := h.mono hq hp hq2.le
    rw [h4 q hq] at this
    exact absurd this (not_le.2 hq1)
  · exact heq
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.trans hq1.le, hq2.le.trans hfp.2⟩
    have := h.mono hp hq hq1.le
    rw [h4 q hq] at this
    exact absurd this (not_le.2 hq2)

/-- With an additive distortion (24) is expected utility (Gilboa, p. 221). -/
theorem claim_17_3_additive_expected {f : ℝ → ℝ} (h : IsDistortion f)
    (ha : IsAdditiveDistortion f) (u : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : distortedValue f u x p = ∑ i, p i * u (x i) :=
  Finset.sum_congr rfl fun i _ => by rw [(claim_17_3_additive h ha).2.2 _ (hp i)]

/-- **Two representations of one prospect** (Gilboa, p. 221): with `u 0 = 0` the prospect
`(a, p; a, q; 0, 1 - p - q)` has the value `[f p + f q] u a`, and `(a, p + q; 0, 1 - p - q)` has
the value `f (p + q) u a`. For `u a ≠ 0` they are equal only if `f (p + q) = f p + f q`. -/
theorem claim_17_3_representations (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : u 0 = 0) (a p q : ℝ) :
    distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] = (f p + f q) * u a ∧
    distortedValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a ∧
    (u a ≠ 0 → (distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] =
      distortedValue f u ![a, 0] ![p + q, 1 - p - q] ↔ f (p + q) = f p + f q)) := by
  have h1 : distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] = (f p + f q) * u a := by
    simp [distortedValue, Fin.sum_univ_three, hu]
    ring
  have h2 : distortedValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a := by
    simp [distortedValue, Fin.sum_univ_two, hu]
  refine ⟨h1, h2, fun ha => ?_⟩
  rw [h1, h2, mul_left_inj' ha]
  exact eq_comm

/-- **Continuity and monotonicity fail** (Gilboa, p. 222). Let `u 0 = 0`, `u a > 0` and `u` be
continuous at `a`. The prospect `(a + ε, p; a, q; 0, 1 - p - q)` with `ε ≠ 0` needs no editing. As
`ε → 0` its value tends to `[f p + f q] u a`, and not to the value `f (p + q) u a` of the edited
prospect with `ε = 0`. If `f (p + q) > f p + f q`, then for small `ε > 0` the better prospect has
the lower value; if `f (p + q) < f p + f q`, then for small `ε < 0` the worse one has the higher
value. -/
theorem claim_17_3_discontinuity (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : u 0 = 0) {a : ℝ} (ha : 0 < u a)
    (hc : ContinuousAt u a) (p q : ℝ) :
    Tendsto (fun e => distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) (𝓝 0)
      (𝓝 ((f p + f q) * u a)) ∧
    (f p + f q < f (p + q) → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q] <
        distortedValue f u ![a, 0] ![p + q, 1 - p - q]) ∧
    (f (p + q) < f p + f q → ∀ᶠ e in 𝓝[<] (0 : ℝ),
      distortedValue f u ![a, 0] ![p + q, 1 - p - q] <
        distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) := by
  have h1 : ∀ e, distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q] =
      f p * u (a + e) + f q * u a := fun e => by
    simp [distortedValue, Fin.sum_univ_three, hu]
  have h2 := (claim_17_3_representations f hu a p q).2.1
  have h3 : Tendsto (fun e => a + e) (𝓝 0) (𝓝 a) := by
    have : Continuous fun e : ℝ => a + e := by fun_prop
    simpa using this.tendsto 0
  have h4 : Tendsto (fun e => distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) (𝓝 0)
      (𝓝 ((f p + f q) * u a)) := by
    simp only [h1, add_mul]
    exact ((hc.tendsto.comp h3).const_mul (f p)).add tendsto_const_nhds
  refine ⟨h4, fun h => ?_, fun h => ?_⟩
  · rw [h2]
    exact nhdsWithin_le_nhds (h4.eventually (gt_mem_nhds (mul_lt_mul_of_pos_right h ha)))
  · rw [h2]
    exact nhdsWithin_le_nhds (h4.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right h ha)))

/-- **Points of continuity** (Gilboa, p. 222): a non-decreasing `u` has at most countably many
points of discontinuity, so there are points of continuity above and arbitrarily close to any `a`,
and `u > 0` there if `u a > 0`. -/
theorem claim_17_3_continuity_points {u : ℝ → ℝ} (hu : Monotone u) :
    {x | ¬ ContinuousAt u x}.Countable ∧
    ∀ a b : ℝ, a < b → 0 < u a → ∃ x ∈ Set.Ioo a b, ContinuousAt u x ∧ 0 < u x := by
  have h1 := hu.countable_not_continuousAt
  refine ⟨h1, fun a b hab ha => ?_⟩
  by_contra hn
  push Not at hn
  have h2 : Set.Ioo a b ⊆ {x | ¬ ContinuousAt u x} := fun x hx hc =>
    not_lt.2 (hn x hx hc) (ha.trans_le (hu hx.1.le))
  exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab) (h1.mono h2)

/-! ### The certainty effect and Allais's paradox -/

/-- **The certainty effect violates expected utility** (Gilboa, p. 221, footnote 117): no numbers
`u 0`, `u 3000`, `u 4000` make 3,000 for sure better than 4,000 with probability `.8`, and 4,000
with probability `.2` better than 3,000 with probability `.25`. -/
theorem footnote_117_expected_utility (u : ℝ → ℝ) :
    ¬ (∑ i, ![0.8, 0.2] i * u (![4000, 0] i) < u 3000 ∧
      ∑ i, ![0.25, 0.75] i * u (![3000, 0] i) < ∑ i, ![0.2, 0.8] i * u (![4000, 0] i)) := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rintro ⟨h1, h2⟩
  norm_num at h1 h2
  linarith

/-- Allais's choices violate expected utility: 1 million for sure better than (5 million, `.1`;
1 million, `.89`; 0, `.01`), and (5 million, `.1`) better than (1 million, `.11`). -/
theorem claim_17_3_allais_expected_utility (u : ℝ → ℝ) :
    ¬ (∑ i, ![0.1, 0.89, 0.01] i * u (![5000000, 1000000, 0] i) < u 1000000 ∧
      ∑ i, ![0.11, 0.89] i * u (![1000000, 0] i) <
        ∑ i, ![0.1, 0.9] i * u (![5000000, 0] i)) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rintro ⟨h1, h2⟩
  norm_num at h1 h2
  linarith

/-- A distortion that is above the diagonal for small probabilities and below it for large ones:
`1/20 + 3/4 p` for `0 < p < 1`. -/
noncomputable def inverseS (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else 1 / 20 + 3 / 4 * p

/-- A utility with value `0` at `0`, `1` at `a` and `1.3` at `b`, linear between these points. -/
noncomputable def kinkedUtility (a b x : ℝ) : ℝ :=
  if x ≤ a then x / a else 1 + 3 / 10 * ((x - a) / (b - a))

theorem inverseS_isDistortion : IsDistortion inverseS := by
  refine ⟨fun p hp q hq hpq => ?_, by simp [inverseS], by norm_num [inverseS]⟩
  have h1 := hp.1
  have h2 := hq.2
  unfold inverseS
  split_ifs <;> linarith

/-- The shape of the distortion found in the data (Gilboa, p. 220): above the 45 degree line for
small probabilities, below it for large ones. -/
theorem inverseS_shape : (∀ p, 0 < p → p < 1 / 5 → p < inverseS p) ∧
    ∀ p, 1 / 5 < p → p < 1 → inverseS p < p := by
  constructor
  · intro p h0 h1
    simp only [inverseS, not_le.2 h0, not_le.2 (h1.trans (by norm_num : (1 / 5 : ℝ) < 1)),
      ↓reduceIte]
    linarith
  · intro p h0 h1
    simp only [inverseS, not_le.2 ((by norm_num : (0 : ℝ) < 1 / 5).trans h0), not_le.2 h1,
      ↓reduceIte]
    linarith

theorem kinkedUtility_monotone {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Monotone (kinkedUtility a b) := by
  intro x y hxy
  have hd := sub_pos.2 hab
  unfold kinkedUtility
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hxy ha.le
  · have h3 : x / a ≤ 1 := (div_le_one ha).2 h1
    have h4 : 0 ≤ (y - a) / (b - a) := div_nonneg (by linarith [not_le.1 h2]) hd.le
    linarith
  · exact absurd (hxy.trans h2) h1
  · have h3 : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    linarith

/-- **Formula (24) allows the certainty effect and Allais's paradox** (Gilboa, p. 221): the
distortion `inverseS`, which overweights small and underweights large probabilities, gives the
observed choices of both examples with a non-decreasing utility that vanishes at `0`. -/
theorem claim_17_3_explains : IsDistortion inverseS ∧
    (∃ u : ℝ → ℝ, Monotone u ∧ u 0 = 0 ∧
      distortedValue inverseS u ![4000, 0] ![0.8, 0.2] <
        distortedValue inverseS u ![3000] ![1] ∧
      distortedValue inverseS u ![3000, 0] ![0.25, 0.75] <
        distortedValue inverseS u ![4000, 0] ![0.2, 0.8]) ∧
    ∃ u : ℝ → ℝ, Monotone u ∧ u 0 = 0 ∧
      distortedValue inverseS u ![5000000, 1000000, 0] ![0.1, 0.89, 0.01] <
        distortedValue inverseS u ![1000000] ![1] ∧
      distortedValue inverseS u ![1000000, 0] ![0.11, 0.89] <
        distortedValue inverseS u ![5000000, 0] ![0.1, 0.9] := by
  refine ⟨inverseS_isDistortion, ⟨kinkedUtility 3000 4000,
    kinkedUtility_monotone (by norm_num) (by norm_num), by norm_num [kinkedUtility], ?_, ?_⟩,
    ⟨kinkedUtility 1000000 5000000, kinkedUtility_monotone (by norm_num) (by norm_num),
      by norm_num [kinkedUtility], ?_, ?_⟩⟩ <;>
  norm_num [distortedValue, Fin.sum_univ_two, Fin.sum_univ_three, inverseS, kinkedUtility]

end Gilboa.ChoquetUtility
