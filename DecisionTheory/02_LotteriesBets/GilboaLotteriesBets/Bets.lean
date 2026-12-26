/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.StrictPreference
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# De Finetti's theorem: subjective probability from bets

Gilboa, Sections 10.2 and 10.3, pp. 128-132. The axioms D1-D5 on bets, Theorem 4 with the
book's proof, and each step of that proof: the sets `A` and `B`, midpoints, binary rationals,
the segment, separation, and the threshold zero. The steps that use only D1-D3 are proved for
bets in any real topological vector space; `BetsInfinite` uses this for infinitely many states.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty

/-- **Axiom D2**, continuity (Gilboa, p. 129): the bets strictly worse and those strictly better
than a given one form open sets. -/
def BetContinuity {V : Type*} [TopologicalSpace V] (r : V → V → Prop) : Prop :=
  ∀ x, IsOpen {y | Strict r x y} ∧ IsOpen {y | Strict r y x}

/-- **Axiom D3**, additivity (Gilboa, p. 129). -/
def Additivity {V : Type*} [Add V] (r : V → V → Prop) : Prop :=
  ∀ x y z, r x y ↔ r (x + z) (y + z)

/-- **Axiom D4**, monotonicity (Gilboa, p. 129): a bet that pays at least as much in every state
is at least as good. -/
def BetMonotonicity {S : Type*} (r : (S → ℝ) → (S → ℝ) → Prop) : Prop :=
  ∀ x y, (∀ i, y i ≤ x i) → r x y

/-- **Axiom D5**, non-triviality (Gilboa, p. 129). -/
def BetNontriviality {V : Type*} (r : V → V → Prop) : Prop := ∃ x y, Strict r x y

/-- The probability vectors on `n` states (Gilboa, p. 130). -/
def ProbVector (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- **Axioms D1-D5** (Gilboa, p. 129) for bets on `n` states. -/
def DeFinettiAxioms {n : ℕ} (r : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop :=
  Rational r ∧ BetContinuity r ∧ Additivity r ∧ BetMonotonicity r ∧ BetNontriviality r

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : V → V → Prop}

omit [Module ℝ V] in
/-- **Reduction to zero** (Gilboa, p. 130): `x` is at least as good as `y` if and only if `x - y`
is at least as good as the zero bet. -/
theorem claim_10_3_reduction (h3 : Additivity r) (x y : V) : r x y ↔ r (x - y) 0 := by
  rw [h3 x y (-y), add_neg_cancel, sub_eq_add_neg]

/-- **Midpoints** (Gilboa, p. 131). If `x` is at least as good as `y`, the midpoint lies between
them in the preference. Only D1 and D3 are used. -/
theorem claim_10_3_midpoint (h1 : Rational r) (h3 : Additivity r) {x y : V} (hxy : r x y) :
    r x ((1 / 2 : ℝ) • (x + y)) ∧ r ((1 / 2 : ℝ) • (x + y)) y := by
  let z := (1 / 2 : ℝ) • (x + y)
  let d := (1 / 2 : ℝ) • (y - x)
  have hx : x + d = z := by simp only [d, z]; module
  have hz : z + d = y := by simp only [d, z]; module
  have key : r x z ↔ r z y := by
    have h := h3 x z d
    rwa [hx, hz] at h
  have hxz : r x z := by
    by_contra hn
    have h4 := (h1.1 x z).resolve_left hn
    have h5 := (h1.1 z y).resolve_left fun h => hn (key.mpr h)
    exact hn (key.mpr (h1.2 _ _ _ h4 hxy))
  exact ⟨hxz, key.mp hxz⟩

/-- **Binary rational weights** (Gilboa, p. 131), by induction from the midpoint claim. -/
theorem claim_10_3_dyadic (h1 : Rational r) (h3 : Additivity r) {x y : V} (hxy : r x y) (i : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ i →
      r x (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y) ∧
        r (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y) y := by
  induction i with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    interval_cases k
    · simpa using ⟨hxy, complete_refl h1.1 y⟩
    · simpa using ⟨complete_refl h1.1 x, hxy⟩
  | succ i ih =>
    intro k hk
    by_cases h : k ≤ 2 ^ i
    · obtain ⟨h4, h5⟩ := ih k h
      obtain ⟨h6, h7⟩ := claim_10_3_midpoint h1 h3 h5
      have he : ((k : ℝ) / 2 ^ (i + 1)) • x + (1 - (k : ℝ) / 2 ^ (i + 1)) • y =
          (1 / 2 : ℝ) • (((k : ℝ) / 2 ^ i) • x + (1 - (k : ℝ) / 2 ^ i) • y + y) := by
        rw [pow_succ, ← div_div]
        module
      rw [he]
      exact ⟨h1.2 _ _ _ h4 h6, h7⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp h).le
      have hm : m ≤ 2 ^ i := by
        rw [pow_succ] at hk
        omega
      obtain ⟨h4, h5⟩ := ih m hm
      obtain ⟨h6, h7⟩ := claim_10_3_midpoint h1 h3 h4
      have he : (((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1)) • x +
          (1 - ((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1)) • y =
          (1 / 2 : ℝ) • (x + (((m : ℝ) / 2 ^ i) • x + (1 - (m : ℝ) / 2 ^ i) • y)) := by
        have h8 : ((2 ^ i + m : ℕ) : ℝ) / 2 ^ (i + 1) = 1 / 2 + (m : ℝ) / 2 ^ i / 2 := by
          push_cast
          rw [pow_succ]
          field_simp
        rw [h8]
        module
      rw [he]
      exact ⟨h6, h1.2 _ _ _ h7 h5⟩

/-- Binary rationals are dense in the unit interval. -/
theorem bets_exists_dyadic {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ∃ i k : ℕ, k ≤ 2 ^ i ∧ (k : ℝ) / 2 ^ i ∈ U := by
  obtain ⟨e, he, h2⟩ := Metric.isOpen_iff.mp hU t ht
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have h3 := Nat.floor_le (mul_nonneg h0 hp.le)
  have h4 := Nat.lt_floor_add_one (t * 2 ^ i)
  refine ⟨i, ⌊t * 2 ^ i⌋₊, ?_, h2 ?_⟩
  · have h5 : (⌊t * 2 ^ i⌋₊ : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h5
  · have h5 : (⌊t * 2 ^ i⌋₊ : ℝ) / 2 ^ i ≤ t := (div_le_iff₀ hp).mpr h3
    have h6 : t - 1 / 2 ^ i < (⌊t * 2 ^ i⌋₊ : ℝ) / 2 ^ i := by
      rw [lt_div_iff₀ hp, sub_mul, one_div_mul_cancel hp.ne']
      linarith
    rw [one_div_pow] at hi
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **The whole segment** (Gilboa, p. 131). If `x` is at least as good as `y`, every point of the
segment lies between them in the preference: by continuity from the binary rationals. -/
theorem claim_10_3_segment (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) {x y : V}
    (hxy : r x y) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    r x (t • x + (1 - t) • y) ∧ r (t • x + (1 - t) • y) y := by
  have hc : Continuous fun s : ℝ => s • x + (1 - s) • y := by fun_prop
  constructor
  · by_contra hn
    obtain ⟨i, k, hk, h4⟩ := bets_exists_dyadic ((h2 x).2.preimage hc)
      (show t ∈ _ from (proposition_1_9a h1.1 _ _).mpr hn) h0 ht
    exact h4.2 (claim_10_3_dyadic h1 h3 hxy i k hk).1
  · by_contra hn
    obtain ⟨i, k, hk, h4⟩ := bets_exists_dyadic ((h2 y).1.preimage hc)
      (show t ∈ _ from (proposition_1_9a h1.1 _ _).mpr hn) h0 ht
    exact h4.2 (claim_10_3_dyadic h1 h3 hxy i k hk).2

/-- The set `A` of bets at least as good as the zero bet (Gilboa, p. 130). -/
def BetA (r : V → V → Prop) : Set V := {x | r x 0}

/-- The set `B` of bets strictly worse than the zero bet (Gilboa, p. 130). -/
def BetB (r : V → V → Prop) : Set V := {x | Strict r 0 x}

omit [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- **The sets `A` and `B`** (Gilboa, p. 131) are complementary; `A` is closed, `B` is open. -/
theorem claim_10_3_A_B (h1 : Rational r) (h2 : BetContinuity r) :
    BetA r ∩ BetB r = ∅ ∧ BetA r ∪ BetB r = Set.univ ∧ IsClosed (BetA r) ∧ IsOpen (BetB r) := by
  have hc : (BetA r)ᶜ = BetB r := by
    ext x
    exact (proposition_1_9a h1.1 0 x).symm
  refine ⟨?_, ?_, ?_, (h2 0).1⟩
  · rw [← hc]
    exact Set.inter_compl_self _
  · rw [← hc]
    exact Set.union_compl_self _
  · rw [← isOpen_compl_iff, hc]
    exact (h2 0).1

/-- **`A` and `B` are convex** (Gilboa, p. 131). -/
theorem claim_10_3_convex (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) :
    Convex ℝ (BetA r) ∧ Convex ℝ (BetB r) := by
  constructor
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    rcases h1.1 x y with h | h
    · exact h1.2 _ _ _ (claim_10_3_segment h1 h2 h3 h ha (by linarith)).2 hy
    · have h4 := (claim_10_3_segment h1 h2 h3 h hb (by linarith)).2
      rw [sub_sub_cancel, add_comm] at h4
      exact h1.2 _ _ _ h4 hx
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    rcases h1.1 x y with h | h
    · exact strict_weak_trans h1.2 hx (claim_10_3_segment h1 h2 h3 h ha (by linarith)).1
    · have h4 := (claim_10_3_segment h1 h2 h3 h hb (by linarith)).1
      rw [sub_sub_cancel, add_comm] at h4
      exact strict_weak_trans h1.2 hy h4

/-- **Separation** (Gilboa, p. 131). Some continuous linear function `f` and some number `c`
satisfy: `x ∈ A` if and only if `f x ≥ c`, and `x ∈ B` if and only if `f x < c`. -/
theorem claim_10_3_separation (h1 : Rational r) (h2 : BetContinuity r) (h3 : Additivity r) :
    ∃ (f : StrongDual ℝ V) (c : ℝ), (∀ x, x ∈ BetA r ↔ c ≤ f x) ∧ ∀ x, x ∈ BetB r ↔ f x < c := by
  obtain ⟨hd, hu, _, ho⟩ := claim_10_3_A_B h1 h2
  obtain ⟨hA, hB⟩ := claim_10_3_convex h1 h2 h3
  obtain ⟨f, c, h4, h5⟩ := geometric_hahn_banach_open hB ho hA
    (Set.disjoint_iff_inter_eq_empty.mpr (by rwa [Set.inter_comm]))
  have hall (x : V) : x ∈ BetA r ∨ x ∈ BetB r := by
    have : x ∈ BetA r ∪ BetB r := hu ▸ Set.mem_univ x
    exact this
  refine ⟨f, c, fun x => ⟨h5 x, fun h => ?_⟩, fun x => ⟨h4 x, fun h => ?_⟩⟩
  · exact (hall x).resolve_right fun h6 => absurd (h4 x h6) (not_lt.mpr h)
  · exact (hall x).resolve_left fun h6 => absurd (h5 x h6) (not_le.mpr h)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Doubling a bet that is at least as good as zero keeps it so, by additivity. -/
theorem claim_10_3_doubling (h1 : Rational r) (h3 : Additivity r) {x : V} (hx : r x 0) :
    r ((2 : ℝ) • x) 0 := by
  have h4 := (h3 x 0 x).mp hx
  rw [zero_add, ← two_smul ℝ x] at h4
  exact h1.2 _ _ _ h4 hx

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- **The threshold is zero** (Gilboa, p. 131). If a non-zero linear function describes `A` with
threshold `c`, then `c = 0`: otherwise a bet with value `3c/4` would be in `A` and its double
would not. -/
theorem claim_10_3_threshold_zero (h1 : Rational r) (h3 : Additivity r) (f : V →ₗ[ℝ] ℝ) {c : ℝ}
    (hf : f ≠ 0) (hA : ∀ x, x ∈ BetA r ↔ c ≤ f x) : c = 0 := by
  have h0 : c ≤ 0 := by simpa using (hA 0).mp (complete_refl h1.1 0)
  refine le_antisymm h0 (not_lt.mp fun hneg => ?_)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hn
    exact hf (LinearMap.ext fun v => not_not.mp fun h => hn ⟨v, h⟩)
  let x := (3 * c / 4 / f v) • v
  have hx : f x = 3 * c / 4 := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have h4 : x ∈ BetA r := (hA x).mpr (by rw [hx]; linarith)
  have h5 := (hA _).mp (claim_10_3_doubling h1 h3 h4)
  rw [map_smul, hx, smul_eq_mul] at h5
  linarith

/-- **D1-D3 and linear representation** (Gilboa, p. 130), for bets in any real topological vector
space: D1-D3 hold if and only if a continuous linear function represents the preference. -/
theorem claim_10_3_linear :
    (Rational r ∧ BetContinuity r ∧ Additivity r) ↔
      ∃ f : StrongDual ℝ V, ∀ x y, r x y ↔ f y ≤ f x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hB : (BetB r).Nonempty
    · obtain ⟨f, c, h4, h5⟩ := claim_10_3_separation h1 h2 h3
      have hf : (f : V →ₗ[ℝ] ℝ) ≠ 0 := by
        intro h
        obtain ⟨b, hb⟩ := hB
        have hz (x : V) : f x = 0 := DFunLike.congr_fun h x
        have h6 := (h5 b).mp hb
        have h7 := (h4 0).mp (complete_refl h1.1 0)
        rw [hz] at h6 h7
        linarith
      have hc : c = 0 := claim_10_3_threshold_zero h1 h3 (f : V →ₗ[ℝ] ℝ) hf h4
      refine ⟨f, fun x y => ?_⟩
      rw [claim_10_3_reduction h3, ← sub_nonneg, ← map_sub, ← hc]
      exact h4 (x - y)
    · refine ⟨0, fun x y => iff_of_true ?_ le_rfl⟩
      rw [claim_10_3_reduction h3]
      by_contra hn
      exact hB ⟨_, (proposition_1_9a h1.1 _ _).mpr hn⟩
  · rintro ⟨f, hf⟩
    have hs (x y : V) : Strict r x y ↔ f y < f x := by
      rw [Strict, hf, hf, not_le]
      exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
    refine ⟨⟨fun x y => ?_, fun x y z => ?_⟩, fun x => ?_, fun x y z => ?_⟩
    · rw [hf, hf]
      exact le_total _ _
    · rw [hf, hf, hf]
      exact fun h4 h5 => h5.trans h4
    · simp only [hs]
      exact ⟨isOpen_lt f.continuous continuous_const, isOpen_lt continuous_const f.continuous⟩
    · rw [hf, hf, map_add, map_add, add_le_add_iff_right]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Two linear functions that represent the same preference are positive multiples of each other. -/
theorem claim_10_3_linear_unique {f g : V →ₗ[ℝ] ℝ} (hf : ∀ x y, r x y ↔ f y ≤ f x)
    (hg : ∀ x y, r x y ↔ g y ≤ g x) : ∃ a > (0 : ℝ), ∀ x, g x = a * f x := by
  have hfg (x y : V) : f y ≤ f x ↔ g y ≤ g x := (hf x y).symm.trans (hg x y)
  have hz (x : V) (hx : f x = 0) : g x = 0 := by
    have h1 := (hfg x 0).mp (by rw [hx, map_zero])
    have h2 := (hfg 0 x).mp (by rw [hx, map_zero])
    rw [map_zero] at h1 h2
    exact le_antisymm h2 h1
  by_cases h0 : ∃ v, f v ≠ 0
  · obtain ⟨v, hv⟩ := h0
    let e := (f v)⁻¹ • v
    have he : f e = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    have h1 : 0 < g e := by
      have h2 := (hfg 0 e).not.mp (by rw [he, map_zero]; norm_num)
      rw [map_zero, not_le] at h2
      exact h2
    refine ⟨g e, h1, fun x => ?_⟩
    have h2 := hz (x - f x • e) (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    rw [h2, mul_comm]
  · refine ⟨1, one_pos, fun x => ?_⟩
    have h1 : f x = 0 := not_not.mp fun h => h0 ⟨x, h⟩
    rw [hz x h1, h1, mul_zero]

variable {n : ℕ} {s : (Fin n → ℝ) → (Fin n → ℝ) → Prop}

/-- The linear function on bets with coefficients `p`. -/
def BetValue (p : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, p i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The value of the bet that pays one unit in state `i` is `p i`. -/
theorem bets_value_single (p : Fin n → ℝ) (i : Fin n) : BetValue p (Pi.single i 1) = p i := by
  change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i
  simp [Pi.single_apply]

/-- **D1-D3 for bets on `n` states** (Gilboa, p. 130): they hold if and only if there is a vector
`p` with `x ≽ y` exactly when `p x ≥ p y`. The coefficient `p i` is the value of the `i`-th unit
vector. -/
theorem claim_10_3_vector : (Rational s ∧ BetContinuity s ∧ Additivity s) ↔
    ∃ p : Fin n → ℝ, ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i := by
  rw [claim_10_3_linear]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (Pi.single i 1), fun x y => ?_⟩
    have h (x : Fin n → ℝ) : f x = ∑ i, f (Pi.single i 1) * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : Fin n → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    rw [hf, h x, h y]
  · rintro ⟨p, hp⟩
    exact ⟨LinearMap.toContinuousLinearMap (BetValue p), hp⟩

/-- **Monotonicity means non-negative coefficients** (Gilboa, p. 132). -/
theorem claim_10_3_monotone_iff {p : Fin n → ℝ}
    (hp : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) :
    BetMonotonicity s ↔ ∀ i, 0 ≤ p i := by
  constructor
  · intro h i
    have h1 := (hp (Pi.single i 1) 0).mp (h _ _ fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj])
    have h2 := bets_value_single p i
    change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i at h2
    rw [h2] at h1
    simpa using h1
  · intro h x y hxy
    exact (hp x y).mpr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (h i))

/-- **Non-triviality means a non-zero vector** (Gilboa, p. 132). -/
theorem claim_10_3_nontrivial_iff {p : Fin n → ℝ}
    (hp : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) : BetNontriviality s ↔ p ≠ 0 := by
  constructor
  · rintro ⟨x, y, _, h⟩ rfl
    exact h ((hp y x).mpr (by simp))
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have h1 : ∑ j, p j * (p i • Pi.single i 1 : Fin n → ℝ) j = p i * p i := by
      have h2 := map_smul (BetValue p) (p i) (Pi.single i 1)
      rw [bets_value_single] at h2
      exact h2
    have h3 : 0 < p i * p i := mul_self_pos.mpr hi
    refine ⟨p i • Pi.single i 1, 0, (hp _ _).mpr ?_, fun h4 => ?_⟩
    · rw [h1]
      simpa using h3.le
    · have h5 := (hp _ _).mp h4
      rw [h1] at h5
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h5
      linarith

/-- For non-negative coefficients, a non-zero vector is one with a positive sum (Gilboa, p. 132). -/
theorem claim_10_3_positive_sum {p : Fin n → ℝ} (h : ∀ i, 0 ≤ p i) : p ≠ 0 ↔ 0 < ∑ i, p i := by
  rw [Finset.sum_pos_iff_of_nonneg fun i _ => h i, Function.ne_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) (Ne.symm hi)⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi.ne'⟩

/-- **Theorem 4** (de Finetti; Gilboa, p. 130). A relation on the bets on `n` states satisfies
D1-D5 if and only if there is a probability vector `p` such that bets are ranked by their
expected payoff `p x`. -/
theorem theorem_4 (s : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    DeFinettiAxioms s ↔
      ∃ p ∈ ProbVector n, ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨q, hq⟩ := claim_10_3_vector.mp ⟨h1, h2, h3⟩
    have h6 := (claim_10_3_monotone_iff hq).mp h4
    have h7 := (claim_10_3_positive_sum h6).mp ((claim_10_3_nontrivial_iff hq).mp h5)
    refine ⟨fun i => q i / ∑ j, q j, ⟨fun i => div_nonneg (h6 i) h7.le, ?_⟩, fun x y => ?_⟩
    · rw [← Finset.sum_div, div_self h7.ne']
    · have h (x : Fin n → ℝ) : ∑ i, q i / (∑ j, q j) * x i = (∑ i, q i * x i) / ∑ j, q j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
      rw [hq, h x, h y, ge_iff_le, ge_iff_le, div_le_div_iff_of_pos_right h7]
  · rintro ⟨p, hp, hs⟩
    obtain ⟨h1, h2, h3⟩ := claim_10_3_vector.mpr ⟨p, hs⟩
    refine ⟨h1, h2, h3, (claim_10_3_monotone_iff hs).mpr hp.1,
      (claim_10_3_nontrivial_iff hs).mpr ((claim_10_3_positive_sum hp.1).mpr ?_)⟩
    rw [hp.2]
    exact one_pos

/-- **Theorem 4, uniqueness** (Gilboa, p. 130). The probability vector is unique. -/
theorem theorem_4_unique {p q : Fin n → ℝ} (hp : p ∈ ProbVector n)
    (hq : q ∈ ProbVector n)
    (h1 : ∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i)
    (h2 : ∀ x y, s x y ↔ ∑ i, q i * x i ≥ ∑ i, q i * y i) : p = q := by
  obtain ⟨a, _, h⟩ := claim_10_3_linear_unique (f := BetValue p) (g := BetValue q) h1 h2
  have h3 (i : Fin n) : q i = a * p i := by
    have h4 := h (Pi.single i 1)
    rwa [bets_value_single, bets_value_single] at h4
  have h5 : a = 1 := by
    have h6 := hq.2
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, hp.2, mul_one] at h6
    exact h6
  funext i
  rw [h3 i, h5, one_mul]

/-- **Without D5** (Gilboa, p. 130). If D1-D4 hold and D5 fails, the representation still holds, and
the zero vector is the only one that represents the preference. -/
theorem claim_10_2_without_nontriviality (h1 : Rational s) (h2 : BetContinuity s)
    (h3 : Additivity s) (h5 : ¬ BetNontriviality s) (p : Fin n → ℝ) :
    (∀ x y, s x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) ↔ p = 0 := by
  have h (q : Fin n → ℝ) (hq : ∀ x y, s x y ↔ ∑ i, q i * x i ≥ ∑ i, q i * y i) : q = 0 :=
    not_not.mp fun hn => h5 ((claim_10_3_nontrivial_iff hq).mpr hn)
  refine ⟨h p, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ := claim_10_3_vector.mp ⟨h1, h2, h3⟩
  rwa [h q hq] at hq

/-- The axioms D1-D5 hold for the expected payoff with two equally likely states. -/
theorem deFinettiAxioms_instance :
    DeFinettiAxioms fun x y : Fin 2 → ℝ => ∑ i, (1 / 2 : ℝ) * x i ≥ ∑ i, (1 / 2 : ℝ) * y i :=
  (theorem_4 _).mpr ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num⟩, fun _ _ => Iff.rfl⟩

end Gilboa.LotteriesBets
