/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import StrzaleckiStochasticRisk.ExpectedUtilityTheory

/-!
# Risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.1.3 (pp. 49-50): risk aversion (Definition 4.6),
Proposition 4.8 (an expected utility preference is risk averse iff the Bernoulli utility is
concave), comparative risk aversion (Definition 4.9) and Proposition 4.10.

The set `S` of monetary prizes is an arbitrary set of real numbers, as in the book, so the mean of a
lottery need not be a prize. Definition 4.6 is therefore read as a condition on the lotteries whose
mean is a prize; with this reading Proposition 4.8 is true for every `S`. Proposition 4.10 is proved
for an arbitrary set of prizes, monetary or not. For intervals see also `proposition_6_C_1` and
`proposition_6_C_2` in the formalisation of Mas-Colell, Whinston and Green.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*} {S : Set ℝ}

/-- **Definition 4.6** (Strzalecki, p. 49). A preference on lotteries with monetary prizes is
**risk averse** if `δ_{p̄} ≽ p` for all lotteries `p` whose mean `p̄` is a prize. It need not be an
expected utility preference. -/
def RiskAverse (R : Lottery S → Lottery S → Prop) : Prop :=
  ∀ (p : Lottery S) (h : mean p ∈ S), R (pointMass ⟨mean p, h⟩) p

/-- **Definition 4.9** (Strzalecki, p. 50). `R₁` is **more risk averse** than `R₂` if
`δ_z ≽₂ p` implies `δ_z ≽₁ p` and `δ_z ≻₂ p` implies `δ_z ≻₁ p`, for all prizes `z` and lotteries
`p`. -/
def MoreRiskAverse (R₁ R₂ : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ (z : Z) (p : Lottery Z), (R₂ (pointMass z) p → R₁ (pointMass z) p) ∧
    (CE.Foundations.StrictPart R₂ (pointMass z) p → CE.Foundations.StrictPart R₁ (pointMass z) p)

/-- **The mean of a lottery need not be a prize**, so that `δ_{p̄}` in Definition 4.6 (Strzalecki,
p. 49) is not always defined: with the prizes `0` and `1` the fair coin has mean `1/2`. -/
theorem claim_4_1_mean_outside : ∃ p : Lottery ({0, 1} : Set ℝ), mean p ∉ ({0, 1} : Set ℝ) := by
  refine ⟨mix ⟨1 / 2, by norm_num, by norm_num⟩ (pointMass ⟨0, by simp⟩)
    (pointMass ⟨1, by simp⟩), ?_⟩
  rw [mean_mix, mean_pointMass, mean_pointMass]
  norm_num

/-- For a convex set of prizes every mean is a prize. -/
theorem mean_mem_of_convex (hS : Convex ℝ S) (p : Lottery S) : mean p ∈ S := by
  have h := hS.sum_mem (t := p.weights.support) (w := fun z => p.weights z)
    (z := fun z => (z : ℝ)) (fun z _ => p.weights_nonneg z) p.total fun z _ => z.2
  simp only [smul_eq_mul] at h
  exact h

/-- Definition 4.7 agrees with the usual definition of a concave function if the set of prizes is
convex. -/
theorem concaveOnPrizes_iff (hS : Convex ℝ S) (u : ℝ → ℝ) :
    ConcaveOnPrizes (fun z : S => u z) ↔ ConcaveOn ℝ S u := by
  constructor
  · intro h
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simp [hab]
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      simp [hab]
    have e : b = 1 - a := by linarith
    subst e
    exact h ⟨x, hx⟩ ⟨y, hy⟩ ⟨a * x + (1 - a) * y, hS hx hy ha hb hab⟩ a ha' (by linarith) rfl
  · intro h x y m a h0 h1 hm
    have h2 := h.2 x.2 y.2 h0.le (sub_pos.2 h1).le (by ring)
    simp only [smul_eq_mul] at h2
    rwa [← hm] at h2

/-- The restriction of a concave function to a smaller set of prizes is concave. -/
theorem concaveOnPrizes_of_concaveOn {T : Set ℝ} (hST : S ⊆ T) {u : ℝ → ℝ}
    (h : ConcaveOn ℝ T u) : ConcaveOnPrizes (fun z : S => u z) := by
  intro x y m a h0 h1 hm
  have h2 := h.2 (hST x.2) (hST y.2) h0.le (sub_pos.2 h1).le (by ring)
  simp only [smul_eq_mul] at h2
  rwa [← hm] at h2

/-- Concavity in the form of slopes: `(u(y) - u(m)) (m - x) ≤ (u(m) - u(x)) (y - m)` for prizes
`x < m < y`. -/
theorem ConcaveOnPrizes.slope {u : S → ℝ} (h : ConcaveOnPrizes u) {x m y : S}
    (h1 : (x : ℝ) < m) (h2 : (m : ℝ) < y) :
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m) := by
  have h3 : (0 : ℝ) < y - x := by linarith
  have h4 := h x y m (((y : ℝ) - m) / (y - x)) (div_pos (by linarith) h3)
    ((div_lt_one h3).2 (by linarith)) (by field_simp; ring)
  have h5 : ((y : ℝ) - m) / (y - x) * u x + (1 - ((y : ℝ) - m) / (y - x)) * u y =
      (((y : ℝ) - m) * u x + ((m : ℝ) - x) * u y) / (y - x) := by
    field_simp
    ring
  rw [h5, div_le_iff₀ h3] at h4
  linarith

/-- Conversely the slope condition gives concavity. -/
theorem concaveOnPrizes_of_slope {u : S → ℝ} (h : ∀ x m y : S, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m)) : ConcaveOnPrizes u := by
  -- the case `x < y`
  have key : ∀ (x y m : S) (a : ℝ), 0 < a → a < 1 → (m : ℝ) = a * x + (1 - a) * y →
      (x : ℝ) < y → a * u x + (1 - a) * u y ≤ u m := by
    intro x y m a h0 h1 hm hxy
    have e1 : (m : ℝ) - x = (1 - a) * (y - x) := by rw [hm]; ring
    have e2 : (y : ℝ) - m = a * (y - x) := by rw [hm]; ring
    have h2 : (0 : ℝ) < y - x := by linarith
    have h3 := h x m y (by have := mul_pos (sub_pos.2 h1) h2; linarith)
      (by have := mul_pos h0 h2; linarith)
    rw [e1, e2] at h3
    have h4 : ((1 - a) * (u y - u m) - a * (u m - u x)) * (y - x) ≤ 0 := by linarith
    have h5 := nonpos_of_mul_nonpos_left h4 h2
    linarith
  intro x y m a h0 h1 hm
  rcases lt_trichotomy (x : ℝ) y with hxy | hxy | hxy
  · exact key x y m a h0 h1 hm hxy
  · have e1 : x = y := Subtype.ext hxy
    have e2 : m = y := Subtype.ext (by rw [hm, hxy]; ring)
    rw [e1, e2]
    linarith
  · have h2 := key y x m (1 - a) (by linarith) (by linarith) (by rw [hm]; ring) hxy
    linarith

/-- **A supporting line** for a concave function on a set of real numbers with gaps: for a point `m`
and finitely many other points there is a line through `(m, φ(m))` that lies above the graph at
these points. Its slope is positive if `φ` is strictly increasing. -/
theorem ConcaveOnPrizes.exists_line {φ : S → ℝ} (h : ConcaveOnPrizes φ) (F : Finset S) (m : S) :
    ∃ c : ℝ, (StrictMono φ → 0 < c) ∧ ∀ v ∈ F, φ v ≤ φ m + c * ((v : ℝ) - m) := by
  classical
  let s : S → ℝ := fun v => (φ v - φ m) / ((v : ℝ) - m)
  have hs : ∀ v : S, (v : ℝ) ≠ m → φ v - φ m = s v * ((v : ℝ) - m) := fun v hv =>
    (div_mul_cancel₀ _ (sub_ne_zero.2 hv)).symm
  have hcmp : ∀ x y : S, (x : ℝ) < m → (m : ℝ) < y → s y ≤ s x := by
    intro x y hx hy
    have h1 := h.slope hx hy
    have e : s x = (φ m - φ x) / ((m : ℝ) - x) := by
      change (φ x - φ m) / ((x : ℝ) - m) = _
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [e]
    exact (div_le_div_iff₀ (sub_pos.2 hy) (sub_pos.2 hx)).2 h1
  have hpos : StrictMono φ → ∀ v : S, (v : ℝ) ≠ m → 0 < s v := by
    intro hm v hv
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hm h1)) (sub_neg.2 h1)
    · exact div_pos (sub_pos.2 (hm h1)) (sub_pos.2 h1)
  by_cases hR : (F.filter fun v : S => (m : ℝ) < v).Nonempty
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ s hR
    have hy' := (Finset.mem_filter.1 hy).2
    refine ⟨s y, fun hm => hpos hm y hy'.ne', fun v hv => ?_⟩
    rcases lt_trichotomy (v : ℝ) m with h1 | h1 | h1
    · have := mul_le_mul_of_nonpos_right (hcmp v y h1 hy') (sub_neg.2 h1).le
      have := hs v h1.ne
      linarith
    · rw [Subtype.ext h1]
      simp
    · have := mul_le_mul_of_nonneg_right (hmax v (Finset.mem_filter.2 ⟨hv, h1⟩))
        (sub_pos.2 h1).le
      have := hs v h1.ne'
      linarith
  · have hR' : ∀ v ∈ F, (v : ℝ) ≤ m := fun v hv => not_lt.1 fun h1 =>
      hR ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩⟩
    by_cases hL : (F.filter fun v : S => (v : ℝ) < m).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ s hL
      have hx' := (Finset.mem_filter.1 hx).2
      refine ⟨s x, fun hm => hpos hm x hx'.ne, fun v hv => ?_⟩
      rcases (hR' v hv).lt_or_eq with h1 | h1
      · have := mul_le_mul_of_nonpos_right (hmin v (Finset.mem_filter.2 ⟨hv, h1⟩))
          (sub_neg.2 h1).le
        have := hs v h1.ne
        linarith
      · rw [Subtype.ext h1]
        simp
    · refine ⟨1, fun _ => one_pos, fun v hv => ?_⟩
      have h1 : (v : ℝ) = m := le_antisymm (hR' v hv) (not_lt.1 fun h1 =>
        hL ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩⟩)
      rw [Subtype.ext h1]
      simp

/-- **Jensen's inequality with a slope**, for a concave function on a set of real numbers with
gaps. -/
theorem ConcaveOnPrizes.jensen {φ : S → ℝ} (h : ConcaveOnPrizes φ) (f : Z → S) (p : Lottery Z)
    (m : S) : ∃ c : ℝ, (StrictMono φ → 0 < c) ∧
      EU (fun z => φ (f z)) p ≤ φ m + c * (EU (fun z => (f z : ℝ)) p - m) := by
  classical
  obtain ⟨c, hc, h1⟩ := h.exists_line (p.weights.support.image f) m
  refine ⟨c, hc, ?_⟩
  have h2 : EU (fun z => φ (f z)) p ≤ EU (fun z => c * (f z : ℝ) + (φ m - c * m)) p :=
    EU_mono fun z hz => by
      have := h1 (f z) (Finset.mem_image_of_mem f hz)
      linarith
  rw [EU_affine] at h2
  linarith

/-- **Proposition 4.8** (Strzalecki, p. 49). Let the preference `R` have an EU representation with
Bernoulli utility `u` on an arbitrary set `S` of real numbers. Then `R` is risk averse iff `u` is
concave. -/
theorem proposition_4_8 {R : Lottery S → Lottery S → Prop} {u : S → ℝ}
    (h : RepresentsPref (EU u) R) : RiskAverse R ↔ ConcaveOnPrizes u := by
  constructor
  · intro hr x y m a h0 h1 hm
    have h2 : mean (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) = m := by
      rw [mean_mix, mean_pointMass, mean_pointMass, hm]
    have h3 := hr (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) (h2 ▸ m.2)
    have h4 : (⟨_, h2 ▸ m.2⟩ : S) = m := Subtype.ext h2
    rw [h4, h, EU_mix, EU_pointMass, EU_pointMass, EU_pointMass] at h3
    exact h3
  · intro hu p hp
    rw [h, EU_pointMass]
    obtain ⟨c, -, h1⟩ := hu.jensen id p ⟨mean p, hp⟩
    have h2 : EU (fun z : S => ((id z : S) : ℝ)) p = mean p := rfl
    rw [h2, sub_self, mul_zero, add_zero] at h1
    exact h1

/-- **Proposition 4.10** (Strzalecki, p. 50). Let `R₁` and `R₂` have EU representations with
Bernoulli utilities `u₁` and `u₂` on an arbitrary set of prizes. Then `R₁` is more risk averse than
`R₂` iff `u₁ = φ ∘ u₂` for a strictly increasing and concave function `φ` on the range of `u₂`. The
range may have gaps, and `φ` is concave in the sense of Definition 4.7. -/
theorem proposition_4_10 {R₁ R₂ : Lottery Z → Lottery Z → Prop} {u₁ u₂ : Z → ℝ}
    (h₁ : RepresentsPref (EU u₁) R₁) (h₂ : RepresentsPref (EU u₂) R₂) :
    MoreRiskAverse R₁ R₂ ↔ ∃ φ : Set.range u₂ → ℝ, StrictMono φ ∧ ConcaveOnPrizes φ ∧
      ∀ z, u₁ z = φ ⟨u₂ z, z, rfl⟩ := by
  constructor
  · intro h
    have hle : ∀ (z : Z) (p : Lottery Z), EU u₂ p ≤ u₂ z → EU u₁ p ≤ u₁ z := by
      intro z p h1
      have h2 := (h z p).1
      rw [h₁, h₂, EU_pointMass, EU_pointMass] at h2
      exact h2 h1
    have hlt : ∀ (z : Z) (p : Lottery Z), EU u₂ p < u₂ z → EU u₁ p < u₁ z := by
      intro z p h1
      have h2 := (h z p).2
      rw [h₁.strict_iff, h₂.strict_iff, EU_pointMass, EU_pointMass] at h2
      exact h2 h1
    have heq : ∀ z z' : Z, u₂ z = u₂ z' → u₁ z = u₁ z' := by
      intro z z' he
      have h1 := hle z (pointMass z')
      have h2 := hle z' (pointMass z)
      rw [EU_pointMass, EU_pointMass] at h1 h2
      exact le_antisymm (h2 he.le) (h1 he.ge)
    have hφ : ∀ z, u₁ (Classical.choose (⟨z, rfl⟩ : u₂ z ∈ Set.range u₂)) = u₁ z := fun z =>
      heq _ _ (Classical.choose_spec (⟨z, rfl⟩ : u₂ z ∈ Set.range u₂))
    refine ⟨fun t => u₁ (Classical.choose t.2), ?_, ?_, fun z => (hφ z).symm⟩
    · rintro ⟨_, z, rfl⟩ ⟨_, z', rfl⟩ hzz
      have h1 := hlt z' (pointMass z)
      rw [EU_pointMass, EU_pointMass] at h1
      dsimp only
      rw [hφ, hφ]
      exact h1 hzz
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ a h0 h1 hm
      dsimp only at hm ⊢
      rw [hφ, hφ, hφ]
      have h2 := hle z (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y))
      rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, EU_pointMass] at h2
      exact h2 hm.ge
  · rintro ⟨φ, hm, hc, hu⟩ z p
    obtain ⟨c, hc0, h1⟩ := hc.jensen (fun x => (⟨u₂ x, x, rfl⟩ : Set.range u₂)) p ⟨u₂ z, z, rfl⟩
    have hc1 := hc0 hm
    have e : EU (fun x => φ ⟨u₂ x, x, rfl⟩) p = EU u₁ p := EU_congr fun x _ => (hu x).symm
    rw [e, ← hu z] at h1
    rw [h₁.strict_iff, h₂.strict_iff, h₁, h₂, EU_pointMass, EU_pointMass]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have := mul_nonpos_of_nonneg_of_nonpos hc1.le (sub_nonpos.2 h2)
      linarith
    · have := mul_neg_of_pos_of_neg hc1 (sub_neg.2 h2)
      linarith

/-- **An instance of Propositions 4.8 and 4.10**: on all of `ℝ` the utility `-exp(-z)` is risk
averse and more risk averse than the linear utility. -/
theorem proposition_4_10_instance :
    ConcaveOnPrizes (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) ∧
      MoreRiskAverse
        (fun p q : Lottery (Set.univ : Set ℝ) =>
          EU (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) q ≤
            EU (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) p)
        (fun p q : Lottery (Set.univ : Set ℝ) => mean q ≤ mean p) := by
  have hc : ∀ x y m a : ℝ, 0 < a → a < 1 → m = a * x + (1 - a) * y →
      a * -Real.exp (-x) + (1 - a) * -Real.exp (-y) ≤ -Real.exp (-m) := by
    intro x y m a h0 h1 hm
    have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) h0.le (sub_pos.2 h1).le
      (by ring)
    simp only [smul_eq_mul] at h
    have e : a * -x + (1 - a) * -y = -m := by rw [hm]; ring
    rw [e] at h
    linarith
  refine ⟨fun x y m a h0 h1 hm => hc x y m a h0 h1 hm, ?_⟩
  refine (proposition_4_10 (u₁ := fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ)))
    (u₂ := fun z : (Set.univ : Set ℝ) => (z : ℝ)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2
    ⟨fun t => -Real.exp (-(t : ℝ)), fun s t hst => ?_, fun x y m a h0 h1 hm =>
      hc x y m a h0 h1 hm, fun _ => rfl⟩
  exact neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg hst))

end Strzalecki.StochasticRisk
