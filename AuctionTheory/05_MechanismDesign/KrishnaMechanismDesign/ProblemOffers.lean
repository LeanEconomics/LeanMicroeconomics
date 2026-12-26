/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.ProblemOptimalAuction

/-!
# Problem 5.5: a nonstandard selling method

Krishna, *Auction Theory*, Problem 5.5 (p. 82). The seller approaches one of two buyers, chosen at
random, with a take-it-or-leave-it offer at the price `p₁`; if it is declined, she offers the object
to the other buyer at the price `p₂`.

* `sequentialOffers p₁ p₂`: the mechanism. A message says whether the buyer accepts if he is
  approached first and if he is approached second.
* `sequentialOffers_dominant`: it is a dominant strategy to accept iff the value is at least the
  price offered.
* `problem_5_5_revenue`: the expected revenue `p₁ (1 - F(p₁)) + F(p₁) p₂ (1 - F(p₂))`.
* `problem_5_5_ab`: for uniform values the optimal prices are `p₁ = 5/8` and `p₂ = 1/2`, and the
  expected revenue is `25/64`.
* `problem_5_5_c`: this is more than in a standard auction without a reserve price, `1/3`, and less
  than in one with the optimal reserve price, `5/12`. The revenue equivalence principle does not
  apply, because the allocation rule differs from that of every second-price auction.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **Problem 5.5** (Krishna, p. 82): the selling method as a mechanism. Buyer `i`'s message is a
pair: whether he accepts `p₁` when he is approached first, and whether he accepts `p₂` when he is
approached second. Each buyer is approached first with probability `1/2`. -/
noncomputable def sequentialOffers (p₁ p₂ : ℝ) : Mechanism fun _ : Fin 2 => Bool × Bool where
  alloc b i := 1 / 2 * (if (b i).1 then 1 else 0) +
    1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then 1 else 0)
  pay b i := 1 / 2 * (if (b i).1 then p₁ else 0) +
    1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then p₂ else 0)

/-- Accept every price that does not exceed the value. -/
noncomputable def acceptBoth (p₁ p₂ : ℝ) : Fin 2 → ℝ → Bool × Bool := fun _ x =>
  (decide (p₁ ≤ x), decide (p₂ ≤ x))

variable {p₁ p₂ : ℝ}

/-- The two buyers never get more than one object. -/
theorem sequentialOffers_feasible (p₁ p₂ : ℝ) (b : Fin 2 → Bool × Bool) :
    (sequentialOffers p₁ p₂).alloc b ∈ saleAlloc (Fin 2) := by
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  refine ⟨fun i => ?_, ?_⟩
  · simp only [sequentialOffers]
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_two, sequentialOffers, h0, h1]
    split_ifs <;> norm_num

theorem sequentialOffers_payoff (b : Fin 2 → Bool × Bool) (i : Fin 2) (x : ℝ) :
    (sequentialOffers p₁ p₂).alloc b i * x - (sequentialOffers p₁ p₂).pay b i =
      1 / 2 * (if (b i).1 then x - p₁ else 0) +
        1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then x - p₂ else 0) := by
  simp only [sequentialOffers]
  split_ifs <;> ring

theorem fin_two_rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

/-- Accepting a price iff it does not exceed the value is optimal whatever the other buyer does. -/
theorem sequentialOffers_dominant (b : Fin 2 → Bool × Bool) (i : Fin 2) (x : ℝ) :
    (sequentialOffers p₁ p₂).alloc b i * x - (sequentialOffers p₁ p₂).pay b i ≤
      (sequentialOffers p₁ p₂).alloc (Function.update b i (acceptBoth p₁ p₂ i x)) i * x -
        (sequentialOffers p₁ p₂).pay (Function.update b i (acceptBoth p₁ p₂ i x)) i := by
  rw [sequentialOffers_payoff, sequentialOffers_payoff, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  have h1 : ∀ (c : Bool) (p : ℝ), (if c then x - p else 0) ≤
      if decide (p ≤ x) then x - p else 0 := fun c p => by
    by_cases h : p ≤ x
    · cases c <;> simp [h]
    · cases c
      · simp [h]
      · simp [h, (not_le.1 h).le]
  refine add_le_add (mul_le_mul_of_nonneg_left (h1 _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  by_cases h : (b i.rev).1 = true
  · simp only [h, ↓reduceIte, le_refl]
  · simp only [h]
    exact h1 _ _

/-- A buyer's expected quantity and payment in terms of what he accepts. -/
theorem integral_sequential (D : ValueDist) (i : Fin 2) (a c p : ℝ) :
    Integrable (fun y : Fin 2 → ℝ => a + c * (if p ≤ y i then 0 else 1))
        (Env.ofDists fun _ => D).prior ∧
      ∫ y, (a + c * (if p ≤ y i then 0 else 1)) ∂(Env.ofDists fun _ : Fin 2 => D).prior =
        a + c * D.F p := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have := (Env.ofDists fun _ : Fin 2 => D).isProbabilityMeasure_prior
  have := D.isProbabilityMeasure_law
  have hm : Measurable fun t : ℝ => if p ≤ t then (0 : ℝ) else 1 :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have h1 : Integrable (fun y : Fin 2 → ℝ => if p ≤ y i then (0 : ℝ) else 1)
      (Env.ofDists fun _ => D).prior :=
    Integrable.of_bound (C := 1) (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by split_ifs <;> simp)
  refine ⟨(integrable_const a).add (h1.const_mul c), ?_⟩
  rw [integral_add (integrable_const a) (h1.const_mul c), integral_const_mul]
  have h2 : ∫ y : Fin 2 → ℝ, (if p ≤ y i then (0 : ℝ) else 1) ∂(Env.ofDists fun _ => D).prior =
      ∫ t, (if p ≤ t then (0 : ℝ) else 1) ∂D.law :=
    integral_comp_eval (μ := (Env.ofDists fun _ : Fin 2 => D).μ) (i := i)
      hm.aestronglyMeasurable
  have h3 : (fun t : ℝ => if p ≤ t then (0 : ℝ) else 1) = (Set.Iio p).indicator fun _ => 1 := by
    funext t
    by_cases h : p ≤ t
    · simp [h]
    · simp [h, not_le.1 h]
  rw [h2, h3, integral_indicator_const _ measurableSet_Iio, D.law_real_Iio]
  simp

/-- Accepting a price iff it does not exceed the value is an equilibrium. -/
theorem sequentialOffers_isEquilibrium (D : ValueDist) (p₁ p₂ : ℝ) :
    (sequentialOffers p₁ p₂).IsEquilibrium (Env.ofDists fun _ => D) (acceptBoth p₁ p₂) := by
  have hint : ∀ i x b, Integrable (fun y : Fin 2 → ℝ => (sequentialOffers p₁ p₂).alloc
      (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i * x - (sequentialOffers p₁ p₂).pay
      (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i)
        (Env.ofDists fun _ => D).prior := fun i x b => by
    refine (integral_sequential D i.rev (1 / 2 * (if b.1 then x - p₁ else 0))
      (1 / 2 * (if b.2 then x - p₂ else 0)) p₁).1.congr
        (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [sequentialOffers_payoff, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
    by_cases h : p₁ ≤ y i.rev <;> simp [acceptBoth, h]
  intro i x _ b
  refine integral_mono (hint i x b) (hint i x _) fun y => ?_
  have h := sequentialOffers_dominant (p₁ := p₁) (p₂ := p₂)
    (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i x
  rwa [Function.update_idem] at h

/-- The probability of getting the object and the expected payment, as functions of the value. -/
theorem sequentialOffers_interim (D : ValueDist) (p₁ p₂ : ℝ) (i : Fin 2) (z : ℝ) :
    ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).q (Env.ofDists fun _ => D) i z =
        1 / 2 * (if p₁ ≤ z then 1 else 0) + 1 / 2 * (if p₂ ≤ z then 1 else 0) * D.F p₁ ∧
      ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).m (Env.ofDists fun _ => D) i z =
        1 / 2 * (if p₁ ≤ z then p₁ else 0) + 1 / 2 * (if p₂ ≤ z then p₂ else 0) * D.F p₁ := by
  constructor
  · rw [← (integral_sequential D i.rev _ _ p₁).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Mechanism.direct, sequentialOffers, acceptBoth, Function.update_self,
      Function.update_of_ne (fin_two_rev_ne i), decide_eq_true_eq]
    split_ifs <;> ring
  · rw [← (integral_sequential D i.rev _ _ p₁).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Mechanism.direct, sequentialOffers, acceptBoth, Function.update_self,
      Function.update_of_ne (fin_two_rev_ne i), decide_eq_true_eq]
    split_ifs <;> ring

/-- **Problem 5.5** (Krishna, p. 82): the expected revenue from the prices `p₁` and `p₂` is
`p₁ (1 - F(p₁)) + F(p₁) p₂ (1 - F(p₂))`, for any distribution of the values. -/
theorem problem_5_5_revenue (D : ValueDist) (p₁ p₂ : ℝ) :
    ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).revenue (Env.ofDists fun _ => D) =
      p₁ * (1 - D.F p₁) + D.F p₁ * (p₂ * (1 - D.F p₂)) := by
  have := D.isProbabilityMeasure_law
  have hp : ∀ p : ℝ, Integrable (fun z => if p ≤ z then p else 0) D.law ∧
      ∫ z, (if p ≤ z then p else 0) ∂D.law = p * (1 - D.F p) := fun p => by
    have h : (fun z : ℝ => if p ≤ z then p else 0) = (Set.Ici p).indicator fun _ => p := by
      funext z; by_cases hz : p ≤ z <;> simp [hz]
    rw [h]
    refine ⟨(integrable_const p).indicator measurableSet_Ici, ?_⟩
    rw [integral_indicator_const _ measurableSet_Ici, D.law_real_Ici, smul_eq_mul, mul_comm]
  have h : ∀ i : Fin 2, ∫ z, ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).m
      (Env.ofDists fun _ => D) i z ∂D.law =
        1 / 2 * (p₁ * (1 - D.F p₁)) + 1 / 2 * (p₂ * (1 - D.F p₂)) * D.F p₁ := fun i => by
    simp only [sequentialOffers_interim]
    rw [integral_add ((hp p₁).1.const_mul _) (((hp p₂).1.const_mul _).mul_const _),
      integral_const_mul, integral_mul_const, integral_const_mul, (hp p₁).2, (hp p₂).2]
  rw [DirectMechanism.revenue, Fin.sum_univ_two]
  refine (congrArg₂ (· + ·) (h 0) (h 1)).trans ?_
  ring

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unif : ValueDist := ValueDist.uniformDist 1 one_pos

theorem unif_F {p : ℝ} : (p ≤ 0 → unif.F p = 0) ∧ (p ∈ Set.Icc 0 1 → unif.F p = p) ∧
    (1 ≤ p → unif.F p = 1) := by
  refine ⟨fun h => unif.F_eq_zero h, fun h => ?_, fun h => unif.F_eq_one ?_⟩
  · rw [ValueDist.uniformDist_F one_pos h, div_one]
  · exact EReal.coe_le_coe_iff.2 h

/-- One offer to a buyer with a uniform value yields at most `1/4`, and only `p = 1/2` yields it. -/
theorem unif_offer (p : ℝ) :
    p * (1 - unif.F p) ≤ 1 / 4 ∧ (p * (1 - unif.F p) = 1 / 4 → p = 1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := unif_F (p := p)
  rcases le_total p 0 with h | h
  · rw [h0 h]
    exact ⟨by linarith, fun h' => by linarith⟩
  · rcases le_total p 1 with h' | h'
    · rw [h1 ⟨h, h'⟩]
      refine ⟨by nlinarith [sq_nonneg (p - 1 / 2)], fun h3 => ?_⟩
      have : (p - 1 / 2) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    · rw [h2 h']
      norm_num

/-- **Problem 5.5.a, b** (Krishna, p. 82): for values uniform on `[0, 1]` the only optimal prices
are `p₁ = 5/8` and `p₂ = 1/2`, among all real numbers, and the expected revenue is then `25/64`. -/
theorem problem_5_5_ab :
    ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
        (Env.ofDists fun _ => unif) = 25 / 64 ∧
      ∀ p₁ p₂ : ℝ, (p₁, p₂) ≠ (5 / 8, 1 / 2) →
        ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).revenue
          (Env.ofDists fun _ => unif) < 25 / 64 := by
  constructor
  · rw [problem_5_5_revenue, unif_F.2.1 (by constructor <;> norm_num),
      unif_F.2.1 (by constructor <;> norm_num)]
    norm_num
  · intro p₁ p₂ hne
    rw [problem_5_5_revenue]
    obtain ⟨h0, h1, h2⟩ := unif_F (p := p₁)
    obtain ⟨g1, g2⟩ := unif_offer p₂
    rcases le_or_gt p₁ 0 with h | h
    · rw [h0 h]; linarith
    · rcases le_total p₁ 1 with h' | h'
      · rw [h1 ⟨h.le, h'⟩]
        have h3 := mul_le_mul_of_nonneg_left g1 h.le
        have h4 := sq_nonneg (p₁ - 5 / 8)
        refine lt_of_le_of_ne (by nlinarith) fun heq => hne ?_
        have h5 : (p₁ - 5 / 8) ^ 2 = 0 := by nlinarith
        have h6 : p₁ = 5 / 8 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]
        have h7 : p₂ * (1 - unif.F p₂) = 1 / 4 := by
          rw [h6] at heq
          linarith
        rw [h6, g2 h7]
      · rw [h2 h']; linarith

theorem dist52_zero : dist52 le_rfl zero_lt_one = fun _ => unif := by
  funext i
  fin_cases i <;> simp [dist52, unif]

/-- For two buyers with values uniform on `[0, 1]`, the expected revenue of a standard auction is
`1/3` without a reserve price and `5/12` with the optimal reserve price `1/2`. -/
theorem standard_auction_uniform :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => unif.law) (fun _ x => x) = 1 / 3 ∧
      (secondPrice (Fin 2) (1 / 2)).expRevenue (fun _ => unif.law) (fun _ x => x) = 5 / 12 ∧
      ∀ r : ℝ, 0 ≤ r →
        (secondPrice (Fin 2) r).expRevenue (fun _ => unif.law) (fun _ x => x) ≤ 5 / 12 := by
  have h : ∀ r : ℝ, 0 ≤ r → (secondPrice (Fin 2) r).expRevenue (fun _ => unif.law)
      (fun _ x => x) = revenue52 0 r := fun r hr => by
    have h1 := problem_5_2_revenue le_rfl zero_lt_one hr
    rwa [dist52_zero] at h1
  have hopt := optimal52_half le_rfl (by norm_num) (by norm_num [poly52])
  have hv : value52 0 = 5 / 12 := by norm_num [value52]
  rw [hv] at hopt
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [h 0 le_rfl]; norm_num [revenue52]
  · rw [h _ (by norm_num)]; exact hopt.2.1
  · rw [h r hr]
    by_cases hr2 : r = 1 / 2
    · rw [hr2, hopt.2.1]
    · exact (hopt.2.2 r hr hr2).le

/-- **Problem 5.5.c** (Krishna, p. 82): with the optimal prices the expected revenue `25/64` is
higher than in a standard auction without a reserve price (`1/3`) and lower than in a standard
auction with the optimal reserve price (`5/12`). The revenue equivalence principle does not apply,
because the allocation rule is different: a buyer with a value `z ≥ 5/8` gets the object with the
probability `13/16`, whatever `z` is, while in a second-price auction with a reserve price `r ≤ z`
he gets it with probability `z`. The object can go to the buyer with the lower value. -/
theorem problem_5_5_c :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => unif.law) (fun _ x => x) <
        ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
          (Env.ofDists fun _ => unif) ∧
      ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
          (Env.ofDists fun _ => unif) <
        (secondPrice (Fin 2) (1 / 2)).expRevenue (fun _ => unif.law) (fun _ x => x) ∧
      (∀ i, ∀ z ∈ Set.Icc (5 / 8 : ℝ) 1,
        ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).q
          (Env.ofDists fun _ => unif) i z = 13 / 16 ∧
        ∀ r, (secondPriceDirect (Fin 2) r).q (Env.ofDists fun _ => unif) i z =
          if r ≤ z then z else 0) ∧
      ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).Q ![3 / 4, 1] 0 =
        1 / 2 := by
  rw [problem_5_5_ab.1, standard_auction_uniform.1, standard_auction_uniform.2.1]
  refine ⟨by norm_num, by norm_num, fun i z hz => ⟨?_, fun r => ?_⟩, ?_⟩
  · have h1 : (1 / 2 : ℝ) ≤ z := by linarith [hz.1]
    rw [(sequentialOffers_interim unif _ _ i z).1, unif_F.2.1 (by constructor <;> norm_num)]
    simp only [hz.1, h1, ↓reduceIte]
    norm_num
  · rw [secondPriceDirect_q, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      unif_F.2.1 ⟨by linarith [hz.1], hz.2⟩]
    simp
  · norm_num [Mechanism.direct, sequentialOffers, acceptBoth, Fin.rev]

end Krishna.MechanismDesign
