/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import StrzaleckiFechnerTransitivity.StandardSequences

/-!
# Debreu's theorem

Strzalecki, *Stochastic Choice Theory*, Theorem 3.21 (p. 38) and Appendix A.3.3 (pp. 169-170):
under Richness, `ρ` has a continuous Fechnerian representation iff it satisfies the Quadruple
condition, and the representation is unique up to a positive affine transformation.

The book cites Debreu (1958) for the existence of `v` and for its uniqueness. Both are proved here
with the standard sequences of the preceding module.

* Existence: `v(x) - v(y)` is the limit, as the level `t` decreases to `1/2`, of the number of steps
  from `y` to `x` divided by the number of steps between two fixed alternatives. The limit is taken
  along an ultrafilter, so that no convergence has to be shown.
* Uniqueness: in every representation the number of steps is the utility difference divided by the
  size of a step, rounded down.
* Continuity of `F`: Richness implies that the values of `F` form an interval. One step replaces the
  four cases of the book: `F(d) ≥ q ≥ 1/2` gives `q = ρ(w, y)` directly, and `q < 1/2` follows by
  symmetry.
-/

namespace Strzalecki.FechnerTransitivity

open Filter Topology Strzalecki.RandomUtility

variable {X : Type*} {ρ : SCF X}

/-! ### The number of steps -/

/-- The largest number of steps of level `t` from `y` to `x`. -/
noncomputable def stepCount (ρ : SCF X) (t : ℝ) (x y : X) : ℕ := sSup {n | Steps ρ t n x y}

theorem steps_iff_le_stepCount (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ}
    (ht : 1 / 2 < t) {x y : X} (hxy : 1 / 2 ≤ ρ.binary x y) (n : ℕ) :
    Steps ρ t n x y ↔ n ≤ stepCount ρ t x y := by
  classical
  have h := exists_not_steps hQ hR ht x y
  obtain ⟨N, hN⟩ : ∃ N, Nat.find h = N + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    Nat.find_spec h (h0 ▸ hxy)
  have h1 : ∀ n, Steps ρ t n x y ↔ n ≤ N := fun n => by
    constructor
    · intro h2
      by_contra! h3
      exact Nat.find_spec h (h2.of_le hQ ht.le (by omega))
    · intro h2
      exact not_not.1 (Nat.find_min h (by omega : n < Nat.find h))
  have h2 : {n | Steps ρ t n x y} = Set.Iic N := Set.ext h1
  rw [h1, stepCount, h2, csSup_Iic]

theorem stepCount_congr (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    {x y x' y' : X} (h : ρ.binary x y = ρ.binary x' y') :
    stepCount ρ t x y = stepCount ρ t x' y' := by
  have h1 : {n | Steps ρ t n x y} = {n | Steps ρ t n x' y'} :=
    Set.ext fun n => ⟨fun h2 => h2.congr hQ hR ht.le h, fun h2 => h2.congr hQ hR ht.le h.symm⟩
  rw [stepCount, stepCount, h1]

/-- The number of steps is additive up to one step. -/
theorem stepCount_add (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {t : ℝ} (ht : 1 / 2 < t)
    {x y z : X} (hxy : 1 / 2 ≤ ρ.binary x y) (hyz : 1 / 2 ≤ ρ.binary y z) :
    stepCount ρ t x y + stepCount ρ t y z ≤ stepCount ρ t x z ∧
      stepCount ρ t x z ≤ stepCount ρ t x y + stepCount ρ t y z + 1 := by
  have hxz := hQ.half_le_trans hxy hyz
  constructor
  · rw [← steps_iff_le_stepCount hQ hR ht hxz]
    exact ((steps_iff_le_stepCount hQ hR ht hxy _).2 le_rfl).trans hQ
      ((steps_iff_le_stepCount hQ hR ht hyz _).2 le_rfl)
  · obtain ⟨m, k, hm, hk, h⟩ :=
      ((steps_iff_le_stepCount hQ hR ht hxz _).2 le_rfl).split hQ hxy hyz
    rw [steps_iff_le_stepCount hQ hR ht hyz] at hm
    rw [steps_iff_le_stepCount hQ hR ht hxy] at hk
    omega

/-- The numbers of steps for two pairs are comparable. -/
theorem exists_stepCount_le (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {x y x' y' : X}
    (hxy : 1 / 2 < ρ.binary x y) (h : 1 / 2 ≤ ρ.binary x' y') :
    ∃ n : ℕ, ∀ t > 1 / 2, stepCount ρ t x' y' ≤ n * (stepCount ρ t x y + 1) := by
  obtain ⟨n, hn⟩ := exists_not_steps hQ hR hxy x' y'
  exact ⟨n, fun t ht => steps_le_mul hQ hR (le_of_lt ht)
    (fun j => (steps_iff_le_stepCount hQ hR ht hxy.le j).1) hn _
    ((steps_iff_le_stepCount hQ hR ht h _).2 le_rfl)⟩

/-- The number of steps between two different levels goes to infinity as `t` decreases to `1/2`. -/
theorem tendsto_stepCount (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {x y : X}
    (hxy : 1 / 2 < ρ.binary x y) :
    Tendsto (fun t => (stepCount ρ t x y : ℝ)) (𝓝[>] (1 / 2)) atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨t₀, h1, h2⟩ := exists_level hQ hR k hxy
  filter_upwards [Ioc_mem_nhdsGT h1] with t ht
  exact (steps_iff_le_stepCount hQ hR ht.1 hxy.le k).1 (h2 t ht.2)

/-! ### Existence -/

/-- An additive measure of distance: for `ρ(b, a) > 1/2` there is a function `L ≥ 0` on the pairs
with `ρ(x, y) ≥ 1/2` that is additive, depends only on `ρ(x, y)`, and is positive if
`ρ(x, y) > 1/2`. -/
theorem exists_distance (hQ : QuadrupleCondition ρ) (hR : Richness ρ) {a b : X}
    (hab : 1 / 2 < ρ.binary b a) : ∃ L : X → X → ℝ,
      (∀ x y z, 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y z → L x z = L x y + L y z) ∧
      (∀ x y x' y', 1 / 2 ≤ ρ.binary x y → ρ.binary x y = ρ.binary x' y' → L x y = L x' y') ∧
      ∀ x y, 1 / 2 < ρ.binary x y → 0 < L x y := by
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (1 / 2))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] (1 / 2) := Ultrafilter.of_le _
  have hgt : ∀ᶠ t in (U : Filter ℝ), 1 / 2 < t := hU self_mem_nhdsWithin
  have hinf : Tendsto (fun t => (stepCount ρ t b a : ℝ)) U atTop :=
    (tendsto_stepCount hQ hR hab).mono_left hU
  have hinv : Tendsto (fun t => (1 : ℝ) / stepCount ρ t b a) U (𝓝 0) := by
    simp only [one_div]
    exact hinf.inv_tendsto_atTop
  have hone : ∀ᶠ t in (U : Filter ℝ), (1 : ℝ) ≤ stepCount ρ t b a := hinf.eventually_ge_atTop 1
  have hlim : ∀ x y, ∃ l : ℝ, 1 / 2 ≤ ρ.binary x y →
      Tendsto (fun t => (stepCount ρ t x y : ℝ) / stepCount ρ t b a) U (𝓝 l) := by
    intro x y
    by_cases hxy : 1 / 2 ≤ ρ.binary x y
    swap
    · exact ⟨0, fun h => absurd h hxy⟩
    obtain ⟨n, hn⟩ := exists_stepCount_le hQ hR hab hxy
    have hmem : ∀ᶠ t in (U : Filter ℝ),
        (stepCount ρ t x y : ℝ) / stepCount ρ t b a ∈ Set.Icc (0 : ℝ) (2 * n) := by
      filter_upwards [hgt, hone] with t ht h1
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have h2 : (stepCount ρ t x y : ℝ) ≤ n * (stepCount ρ t b a + 1) := by exact_mod_cast hn t ht
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (U.map fun t => (stepCount ρ t x y : ℝ) / stepCount ρ t b a) hmem
    exact ⟨l, fun _ => hl⟩
  choose L hL using hlim
  refine ⟨L, fun x y z hxy hyz => ?_, fun x y x' y' hxy h => ?_, fun x y hxy => ?_⟩
  · have h1 := ((hL x y hxy).add (hL y z hyz))
    have h2 := h1.add hinv
    rw [add_zero] at h2
    refine tendsto_nhds_unique (hL x z (hQ.half_le_trans hxy hyz))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_)
    · filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t x y : ℝ) + stepCount ρ t y z ≤ stepCount ρ t x z := by
        exact_mod_cast (stepCount_add hQ hR ht hxy hyz).1
      rw [← add_div]
      gcongr
    · filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t x z : ℝ) ≤ stepCount ρ t x y + stepCount ρ t y z + 1 := by
        exact_mod_cast (stepCount_add hQ hR ht hxy hyz).2
      rw [← add_div, ← add_div]
      gcongr
  · refine tendsto_nhds_unique (hL x y hxy) ((hL x' y' (h ▸ hxy)).congr' ?_)
    filter_upwards [hgt] with t ht
    rw [stepCount_congr hQ hR ht h]
  · obtain ⟨n, hn⟩ := exists_stepCount_le hQ hR hxy hab.le
    have h1 := ((hL x y hxy.le).add hinv).const_mul (n : ℝ)
    rw [add_zero] at h1
    have h2 : (1 : ℝ) ≤ n * L x y := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hgt, hone] with t ht h3
      have h4 : (stepCount ρ t b a : ℝ) ≤ n * (stepCount ρ t x y + 1) := by exact_mod_cast hn t ht
      rw [← add_div, ← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      exact h4
    by_contra! h3
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- **Debreu's theorem, existence** (Strzalecki, (A.1), p. 169): with Richness and the Quadruple
condition there is `v` with `ρ(x, y) ≥ ρ(z, w)` iff `v(x) - v(y) ≥ v(z) - v(w)`. -/
theorem claim_A_3_3_debreu (hQ : QuadrupleCondition ρ) (hR : Richness ρ) :
    ∃ v : X → ℝ, DifferenceRep v ρ := by
  classical
  by_cases hne : ∃ a b, 1 / 2 < ρ.binary b a
  swap
  · push Not at hne
    have h1 : ∀ x y, ρ.binary x y = 1 / 2 := fun x y =>
      le_antisymm (hne y x) (by linarith [ρ.binary_add x y, hne x y])
    exact ⟨fun _ => 0, fun x y z w => by simp only [h1, le_refl]⟩
  obtain ⟨a, b, hab⟩ := hne
  obtain ⟨L, hadd, hcongr, hpos⟩ := exists_distance hQ hR hab
  let v : X → ℝ := fun x => if 1 / 2 ≤ ρ.binary x a then L x a else - L a x
  have hge : ∀ x y, ¬ 1 / 2 ≤ ρ.binary x y → 1 / 2 ≤ ρ.binary y x := fun x y h =>
    (half_le_total ρ x y).resolve_left h
  have hv : ∀ x y, 1 / 2 ≤ ρ.binary x y → v x - v y = L x y := by
    intro x y hxy
    by_cases hx : 1 / 2 ≤ ρ.binary x a <;> by_cases hy : 1 / 2 ≤ ρ.binary y a <;>
      simp only [v, hx, hy, ↓reduceIte]
    · linarith [hadd x y a hxy hy]
    · linarith [hadd x a y hx (hge _ _ hy)]
    · exact absurd (hQ.half_le_trans hxy hy) hx
    · linarith [hadd a x y (hge _ _ hx) hxy]
  have hmono : ∀ x y z w, 1 / 2 ≤ ρ.binary z w → ρ.binary z w < ρ.binary x y →
      v z - v w < v x - v y := by
    intro x y z w h1 h2
    obtain ⟨u, hu⟩ := hR y y x (ρ.binary z w) (by rwa [ρ.binary_self]) h2.le
    have hxu : 1 / 2 < ρ.binary x u := by
      by_contra! h3
      have h4 := (hQ.half_le_iff u x y).1 (by linarith [ρ.binary_add x u])
      linarith
    rw [hv z w h1, hv x y (h1.trans h2.le), hadd x u y hxu.le (hu ▸ h1), hcongr z w u y h1 hu.symm]
    linarith [hpos x u hxu]
  have hzero : ∀ x y, 1 / 2 ≤ ρ.binary x y → 0 ≤ v x - v y := by
    intro x y h
    rcases h.eq_or_lt with h1 | h1
    · have h2 := hadd y y y (ρ.binary_self y).ge (ρ.binary_self y).ge
      rw [hv x y h, hcongr x y y y h (h1.symm.trans (ρ.binary_self y).symm)]
      linarith
    · rw [hv x y h]
      exact (hpos x y h1).le
  have hlt : ∀ x y z w, ρ.binary z w < ρ.binary x y → v z - v w < v x - v y := by
    intro x y z w h
    by_cases h1 : 1 / 2 ≤ ρ.binary z w
    · exact hmono x y z w h1 h
    have h1' := hge _ _ h1
    by_cases h2 : 1 / 2 ≤ ρ.binary x y
    · have h3 := hmono w z z z (ρ.binary_self z).ge
        (by rw [ρ.binary_self]; linarith [ρ.binary_add z w, not_le.1 h1])
      linarith [hzero x y h2]
    · have h3 := hmono w z y x (hge _ _ h2) (by rw [binary_swap ρ x y, binary_swap ρ z w]; linarith)
      linarith
  have heq : ∀ x y z w, ρ.binary z w = ρ.binary x y → v z - v w = v x - v y := by
    intro x y z w h
    by_cases h1 : 1 / 2 ≤ ρ.binary z w
    · rw [hv z w h1, hv x y (h ▸ h1), hcongr z w x y h1 h]
    · have h2 := hge _ _ h1
      have h3 : ρ.binary w z = ρ.binary y x := by
        rw [binary_swap ρ z w, h, binary_swap ρ x y]
      have h4 := (hv w z h2).trans ((hcongr w z y x h2 h3).trans (hv y x (h3 ▸ h2)).symm)
      linarith
  refine ⟨v, fun x y z w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h.eq_or_lt with h1 | h1
    · exact (heq x y z w h1).le
    · exact (hlt x y z w h1).le
  · by_contra! h1
    exact absurd (hlt z w x y h1) (not_lt.2 h)

/-! ### Uniqueness -/

/-- **The number of steps in terms of utility**: if `ρ(p, q) > 1/2`, then `n` steps of the level
`ρ(p, q)` lead from `y` to `x` iff `n (v(p) - v(q)) ≤ v(x) - v(y)`. -/
theorem DifferenceRep.steps_iff {v : X → ℝ} (h : DifferenceRep v ρ) (hR : Richness ρ) {p q : X}
    (hpq : 1 / 2 < ρ.binary p q) {n : ℕ} : ∀ {x y : X},
      Steps ρ (ρ.binary p q) n x y ↔ n * (v p - v q) ≤ v x - v y := by
  induction n with
  | zero => intro x y; rw [steps_zero, h.half_le_iff, Nat.cast_zero, zero_mul, sub_nonneg]
  | succ n ih =>
    intro x y
    have hs : 0 < v p - v q := sub_pos.2 (h.half_lt_iff.1 hpq)
    have hn : (0 : ℝ) ≤ n * (v p - v q) := mul_nonneg (Nat.cast_nonneg n) hs.le
    rw [steps_succ, Nat.cast_succ]
    constructor
    · rintro ⟨z, h1, h2⟩
      rw [ih] at h2
      rw [h] at h1
      linarith
    · intro h1
      obtain ⟨z, hz⟩ := hR y y x (ρ.binary p q) (by rw [ρ.binary_self]; exact hpq.le)
        ((h x y p q).2 (by linarith))
      refine ⟨z, hz.ge, ih.2 ?_⟩
      linarith [h.eq_iff.1 hz]

/-- **Debreu's theorem, uniqueness of `v`** (Strzalecki, Theorem 3.21, p. 38), in the ordinal form:
under Richness two representations differ by a positive affine transformation. No continuity is
assumed. -/
theorem claim_A_3_3_debreu_unique {v₁ v₂ : X → ℝ} (h₁ : DifferenceRep v₁ ρ)
    (h₂ : DifferenceRep v₂ ρ) (hR : Richness ρ) :
    ∃ α > 0, ∃ β : ℝ, ∀ x, v₂ x = α * v₁ x + β := by
  have hQ : QuadrupleCondition ρ :=
    claim_3_6_quadruple_necessary (hasFechnerRep_iff.2 ⟨v₁, h₁⟩)
  by_cases hne : ∃ a b, 1 / 2 < ρ.binary b a
  swap
  · push Not at hne
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨1, one_pos, 0, fun x => (hX.false x).elim⟩
    · have h0 : ∀ x, 1 / 2 ≤ ρ.binary x x₀ ∧ 1 / 2 ≤ ρ.binary x₀ x := fun x =>
        ⟨by linarith [ρ.binary_add x x₀, hne x x₀], by linarith [ρ.binary_add x x₀, hne x₀ x]⟩
      refine ⟨1, one_pos, v₂ x₀ - v₁ x₀, fun x => ?_⟩
      linarith [h₁.half_le_iff.1 (h0 x).1, h₁.half_le_iff.1 (h0 x).2, h₂.half_le_iff.1 (h0 x).1,
        h₂.half_le_iff.1 (h0 x).2]
  obtain ⟨a, b, hab⟩ := hne
  have hd₁ : 0 < v₁ b - v₁ a := sub_pos.2 (h₁.half_lt_iff.1 hab)
  have hd₂ : 0 < v₂ b - v₂ a := sub_pos.2 (h₂.half_lt_iff.1 hab)
  -- for small steps the two numbers of steps differ by less than one
  have key : ∀ x c, v₁ c ≤ v₁ x →
      (v₁ x - v₁ c) * (v₂ b - v₂ a) = (v₁ b - v₁ a) * (v₂ x - v₂ c) := by
    intro x c hx
    have hx' : v₂ c ≤ v₂ x := h₂.half_le_iff.1 (h₁.half_le_iff.2 hx)
    by_contra hcon
    have hc := abs_pos.2 (sub_ne_zero.2 hcon)
    have hM : 0 < (v₁ b - v₁ a) + (v₁ x - v₁ c) := by linarith
    -- a step whose size in terms of `v₂` is small
    obtain ⟨k, hk⟩ := exists_nat_gt (((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ b - v₂ a) /
      |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)|)
    obtain ⟨t₀, ht₀, hlev⟩ := exists_level hQ hR k hab
    obtain ⟨p, hp⟩ := hR a a b (min t₀ (ρ.binary b a))
      (by rw [ρ.binary_self]; exact le_min ht₀.le hab.le) (min_le_right _ _)
    have hpa : 1 / 2 < ρ.binary p a := by rw [hp]; exact lt_min ht₀ hab
    have hs₁ : 0 < v₁ p - v₁ a := sub_pos.2 (h₁.half_lt_iff.1 hpa)
    have hs₂ : 0 < v₂ p - v₂ a := sub_pos.2 (h₂.half_lt_iff.1 hpa)
    have hkb := (h₂.steps_iff hR hpa).1 (hlev _ (hp ▸ min_le_left _ _))
    rw [div_lt_iff₀ hc] at hk
    have hsmall : ((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ p - v₂ a) <
        |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)| := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.cast_zero, zero_mul] at hk
        exact absurd hk (not_lt.2 (by positivity))
      · have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 hk0
        have h3 := mul_le_mul_of_nonneg_left hkb hM.le
        by_contra! h4
        have h5 := mul_le_mul_of_nonneg_left h4 hk1.le
        linarith
    -- comparison of the two numbers of steps
    have hcomp : ∀ y c, v₁ c ≤ v₁ y →
        |(v₁ y - v₁ c) * (v₂ p - v₂ a) - (v₂ y - v₂ c) * (v₁ p - v₁ a)| ≤
          (v₁ p - v₁ a) * (v₂ p - v₂ a) := by
      intro y c hy
      have hiff : ∀ n : ℕ, n * (v₁ p - v₁ a) ≤ v₁ y - v₁ c ↔ n * (v₂ p - v₂ a) ≤ v₂ y - v₂ c :=
        fun n => by rw [← h₁.steps_iff hR hpa, h₂.steps_iff hR hpa]
      have hn1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hy) hs₁.le)
      have hn2 := Nat.lt_floor_add_one ((v₁ y - v₁ c) / (v₁ p - v₁ a))
      set n := ⌊(v₁ y - v₁ c) / (v₁ p - v₁ a)⌋₊
      rw [le_div_iff₀ hs₁] at hn1
      rw [div_lt_iff₀ hs₁] at hn2
      have hn3 := (hiff n).1 hn1
      have hn4 : v₂ y - v₂ c < (n + 1) * (v₂ p - v₂ a) := by
        by_contra! h6
        have h7 := (hiff (n + 1)).2 (by push_cast; exact h6)
        push_cast at h7
        linarith
      rw [abs_le]
      constructor <;> nlinarith
    have hx1 := abs_le.1 (hcomp x c hx)
    have hb1 := abs_le.1 (hcomp b a (by linarith))
    have h8 : |(v₁ x - v₁ c) * (v₂ b - v₂ a) - (v₁ b - v₁ a) * (v₂ x - v₂ c)| * (v₁ p - v₁ a) ≤
        ((v₁ b - v₁ a) + (v₁ x - v₁ c)) * (v₂ p - v₂ a) * (v₁ p - v₁ a) := by
      have h9 : 0 ≤ v₁ x - v₁ c := by linarith
      rw [← abs_of_pos hs₁, ← abs_mul, abs_of_pos hs₁, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx1.1 hd₁.le,
        mul_le_mul_of_nonneg_left hx1.2 hd₁.le, mul_le_mul_of_nonneg_left hb1.1 h9,
        mul_le_mul_of_nonneg_left hb1.2 h9]
    exact absurd (le_of_mul_le_mul_right h8 hs₁) (not_le.2 hsmall)
  refine ⟨(v₂ b - v₂ a) / (v₁ b - v₁ a), div_pos hd₂ hd₁,
    v₂ a - (v₂ b - v₂ a) / (v₁ b - v₁ a) * v₁ a, fun x => ?_⟩
  have h1 : (v₁ x - v₁ a) * (v₂ b - v₂ a) = (v₁ b - v₁ a) * (v₂ x - v₂ a) := by
    rcases le_total (v₁ a) (v₁ x) with h | h
    · exact key x a h
    · linarith [key a x h]
  field_simp
  linarith

/-! ### Continuity of `F` -/

/-- **A converse of the intermediate value theorem** (Strzalecki, p. 169): a strictly increasing
function on a subset `D` of the real line whose values form an interval is continuous on `D`. The
set `D` does not have to be an interval. -/
theorem claim_A_3_3_monotone_continuous {F : ℝ → ℝ} {D : Set ℝ} (hF : StrictMonoOn F D)
    (h : (F '' D).OrdConnected) : ContinuousOn F D := by
  intro d hd
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases h1 : ∃ d₁ ∈ D, F d₁ ≤ b
    · obtain ⟨d₁, hd₁, hb₁⟩ := h1
      obtain ⟨q, hq₁, hq₂⟩ := exists_between hb
      obtain ⟨e, he, rfl⟩ := h.out ⟨d₁, hd₁, rfl⟩ ⟨d, hd, rfl⟩ ⟨hb₁.trans hq₁.le, hq₂.le⟩
      have hed : e < d := (hF.lt_iff_lt he hd).1 hq₂
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hed)]
        with t ht het
      exact hq₁.trans (hF he ht het)
    · push Not at h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h1 t ht
  · by_cases h1 : ∃ d₁ ∈ D, b ≤ F d₁
    · obtain ⟨d₁, hd₁, hb₁⟩ := h1
      obtain ⟨q, hq₁, hq₂⟩ := exists_between hb
      obtain ⟨e, he, rfl⟩ := h.out ⟨d, hd, rfl⟩ ⟨d₁, hd₁, rfl⟩ ⟨hq₁.le, hq₂.le.trans hb₁⟩
      have hed : d < e := (hF.lt_iff_lt hd he).1 hq₁
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hed)]
        with t ht het
      exact (hF ht he het).trans hq₂
    · push Not at h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h1 t ht

/-- **Under Richness the binary choice probabilities form an interval** (Strzalecki, pp. 169-170).
The four cases of the book are not needed. -/
theorem claim_A_3_3_interval (hR : Richness ρ) :
    {r | ∃ x y, ρ.binary x y = r}.OrdConnected := by
  have key : ∀ x y q, 1 / 2 ≤ q → q ≤ ρ.binary x y → ∃ x y, ρ.binary x y = q := by
    intro x y q h1 h2
    obtain ⟨w, hw⟩ := hR y y x q (by rwa [ρ.binary_self]) h2
    exact ⟨w, y, hw⟩
  refine ⟨?_⟩
  rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ q ⟨h1, h2⟩
  rcases le_total (1 / 2) q with h | h
  · exact key z w q h h2
  · obtain ⟨a, b, hab⟩ := key y x (1 - q) (by linarith) (by rw [binary_swap ρ x y]; linarith)
    exact ⟨b, a, by rw [binary_swap ρ a b, hab]; ring⟩

/-- **Under Richness the function `F` of every Fechnerian representation is continuous** on its
domain. -/
theorem FechnerRep.continuousOn {v : X → ℝ} {F : ℝ → ℝ} (h : FechnerRep v F ρ)
    (hR : Richness ρ) : ContinuousOn F (utilityDifferences v) := by
  refine claim_A_3_3_monotone_continuous h.strictMonoOn ?_
  convert claim_A_3_3_interval hR using 1
  ext r
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨x, y, h.binary_eq x y⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, ⟨x, y, rfl⟩, (h.binary_eq x y).symm⟩

/-! ### Theorem 3.21 -/

/-- **Theorem 3.21** (Debreu 1958; Strzalecki, p. 38), first part: if `ρ` satisfies Richness, then
it has a continuous Fechnerian representation if and only if it satisfies the Quadruple
condition. -/
theorem theorem_3_21 (hR : Richness ρ) : HasContinuousFechnerRep ρ ↔ QuadrupleCondition ρ := by
  refine ⟨fun h => claim_3_6_quadruple_necessary h.hasFechnerRep, fun hQ => ?_⟩
  obtain ⟨v, hv⟩ := claim_A_3_3_debreu hQ hR
  obtain ⟨F, hF⟩ := hv.exists_fechnerRep
  exact ⟨v, F, hF, hF.continuousOn hR⟩

/-- **Theorem 3.21** (Debreu 1958; Strzalecki, p. 38), second part: if `ρ` satisfies Richness and
`(v₁, F₁)`, `(v₂, F₂)` are Fechnerian representations of `ρ`, then `v₂ = α v₁ + β` for some `α > 0`
and `β`, and `F₂(α t) = F₁(t)` for all `t` in the set `D₁` of differences of `v₁`. The two
representations need not be assumed continuous. -/
theorem theorem_3_21_unique (hR : Richness ρ) {v₁ v₂ : X → ℝ} {F₁ F₂ : ℝ → ℝ}
    (h₁ : FechnerRep v₁ F₁ ρ) (h₂ : FechnerRep v₂ F₂ ρ) : ∃ α > 0, ∃ β : ℝ,
      (∀ x, v₂ x = α * v₁ x + β) ∧ ∀ t ∈ utilityDifferences v₁, F₂ (α * t) = F₁ t := by
  obtain ⟨α, hα, β, h⟩ := claim_A_3_3_debreu_unique h₁.differenceRep h₂.differenceRep hR
  refine ⟨α, hα, β, h, ?_⟩
  rintro _ ⟨x, y, rfl⟩
  rw [← h₁.binary_eq, h₂.binary_eq, h, h]
  congr 1
  ring

end Strzalecki.FechnerTransitivity
