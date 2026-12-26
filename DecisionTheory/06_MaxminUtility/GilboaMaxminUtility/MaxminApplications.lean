/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaMaxminUtility.ChoquetComparison
import Mathlib.Data.EReal.Operations

/-!
# Interpretation, variations and an application of maxmin expected utility

Gilboa, *Theory of Decision under Uncertainty*, Sections 18.4, 18.5 and 18.8 (pp. 230-238).

* Two states with the probability of the first one in an interval: Ellsberg's unknown urn with all
  probabilities and with `[.4, .6]` (pp. 230-231). The second set is the core of the capacity of
  the unknown coin of p. 208.
* Second-order probabilities without a non-linearity reduce to one prior (p. 232).
* Maxmin expected utility as the case of a cost function with values `0` and `∞` (p. 232). The
  book calls the cost function concave; it is convex.
* Dow and Werlang's interval of prices without trade (pp. 236-237).
-/

namespace Gilboa.MaxminUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Gilboa.ChoquetUtility Topkis.ConvexGames

/-! ### Two states -/

/-- The probabilities on two states that give the first state a probability in `[a, b]`. -/
def intervalPriors (a b : ℝ) : Set (Fin 2 → ℝ) := {p | IsProbVector p ∧ a ≤ p 0 ∧ p 0 ≤ b}

theorem isProbVector_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : IsProbVector ![x, 1 - x] := by
  constructor
  · intro s
    fin_cases s
    · exact h0
    · exact sub_nonneg.2 h1
  · simp

theorem priorMean_two {p : Fin 2 → ℝ} (hp : IsProbVector p) (φ : Fin 2 → ℝ) :
    priorMean p φ = p 0 * φ 0 + (1 - p 0) * φ 1 := by
  have := hp.total
  rw [Fin.sum_univ_two] at this
  rw [priorMean, Fin.sum_univ_two, ← this]
  ring

theorem intervalPriors_isPriorSet {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) :
    IsPriorSet (intervalPriors a b) ∧ Convex ℝ (intervalPriors a b) := by
  refine ⟨⟨⟨![a, 1 - a], isProbVector_two h0 (hab.trans h1), le_rfl, hab⟩, ?_, fun p hp => hp.1⟩,
    ?_⟩
  · exact isClosed_isProbVector.inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const))
  · rintro p ⟨hp, hp1, hp2⟩ q ⟨hq, hq1, hq2⟩ c d hc hd hcd
    have h2 := mul_le_mul_of_nonneg_left hp1 hc
    have h3 := mul_le_mul_of_nonneg_left hq1 hd
    have h4 := mul_le_mul_of_nonneg_left hp2 hc
    have h5 := mul_le_mul_of_nonneg_left hq2 hd
    have h6 : a = c * a + d * a := by rw [← add_mul, hcd, one_mul]
    have h7 : b = c * b + d * b := by rw [← add_mul, hcd, one_mul]
    refine ⟨isProbVector_combo hp hq hc hd hcd, ?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith

/-- The minimal expected value over an interval of probabilities is attained at an end point. -/
theorem minExp_intervalPriors {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1)
    (φ : Fin 2 → ℝ) : minExp (intervalPriors a b) φ =
      min (a * φ 0 + (1 - a) * φ 1) (b * φ 0 + (1 - b) * φ 1) := by
  obtain ⟨hC, -⟩ := intervalPriors_isPriorSet h0 hab h1
  refine le_antisymm (le_min ?_ ?_) (le_minExp hC.nonempty fun p hp => ?_)
  · have h2 := isProbVector_two h0 (hab.trans h1)
    have h3 := minExp_le hC.prob φ (p := ![a, 1 - a]) ⟨h2, le_rfl, hab⟩
    rwa [priorMean_two h2] at h3
  · have h2 := isProbVector_two (h0.trans hab) h1
    have h3 := minExp_le hC.prob φ (p := ![b, 1 - b]) ⟨h2, hab, le_rfl⟩
    rwa [priorMean_two h2] at h3
  · rw [priorMean_two hp.1]
    rcases le_total (φ 0) (φ 1) with h | h
    · refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hp.2.2) (sub_nonneg.2 h)]
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hp.2.1) (sub_nonneg.2 h)]

/-- The interval `[0, 1]` is the set of all probabilities. -/
theorem intervalPriors_zero_one : intervalPriors 0 1 = {p | IsProbVector p} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h.nonneg 0, isProbVector_le_one h 0⟩⟩

/-! ### Interpretation of the set of priors (Section 18.4) -/

theorem utilityOf_coinBet : utilityOf prizeUtility (coinBet 0) = ![100, 0] ∧
    utilityOf prizeUtility (coinBet 1) = ![0, 100] :=
  ⟨claim_16_4_hedging.2.1, claim_16_4_hedging.1⟩

/-- **All probabilities are possible** (Gilboa, pp. 230-231): with `C₁ = {(p, 1 - p) | 0 ≤ p ≤ 1}`
the bet that pays `100` on red and nothing on black is equivalent to getting nothing for sure. -/
theorem claim_18_4_all_priors (s : Fin 2) :
    maxminValue (intervalPriors 0 1) prizeUtility (coinBet s) = 0 ∧
    maxminValue (intervalPriors 0 1) prizeUtility (constAct (Fin 2) (PureLottery false)) = 0 := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  constructor
  · fin_cases s
    · change minExp _ (utilityOf prizeUtility (coinBet 0)) = 0
      rw [e0, minExp_intervalPriors le_rfl zero_le_one le_rfl]
      simp
    · change minExp _ (utilityOf prizeUtility (coinBet 1)) = 0
      rw [e1, minExp_intervalPriors le_rfl zero_le_one le_rfl]
      simp
  · rw [maxminValue_const (intervalPriors_isPriorSet le_rfl zero_le_one le_rfl).1,
      expectedUtility_pure]
    simp [prizeUtility]

/-- **A smaller set of priors** (Gilboa, p. 231): with `C₂ = {(p, 1 - p) | .4 ≤ p ≤ .6}` the bets
on the two colours are worth `40`. They are strictly better than nothing and strictly worse than
the same bets on an urn with known probabilities `1/2`, and the preference satisfies the axioms of
Theorem 9. -/
theorem claim_18_4_smaller_set (s : Fin 2) :
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility (coinBet s) = 40 ∧
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility
      (constAct (Fin 2) (PureLottery false)) = 0 ∧
    maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility
      (constAct (Fin 2) fairLottery) = 50 ∧
    MaxminAxioms fun f g : Act (Fin 2) Bool =>
      maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility g ≤
        maxminValue (intervalPriors (2 / 5) (3 / 5)) prizeUtility f := by
  obtain ⟨e0, e1⟩ := utilityOf_coinBet
  obtain ⟨h1, h2⟩ := intervalPriors_isPriorSet (a := 2 / 5) (b := 3 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, (theorem_9_instance h1 h2 ⟨true, false, by norm_num [prizeUtility]⟩).2⟩
  · fin_cases s
    · change minExp _ (utilityOf prizeUtility (coinBet 0)) = 40
      rw [e0, minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · change minExp _ (utilityOf prizeUtility (coinBet 1)) = 40
      rw [e1, minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
      norm_num
  · rw [maxminValue_const h1, expectedUtility_pure]
    simp [prizeUtility]
  · rw [maxminValue_const h1, fairLottery_utility]

/-- **The set `C₂` is a core**: it is the core of the capacity of the unknown coin of p. 208, with
`v(H) = v(T) = .4`, which is convex. So the decision maker of p. 231 is the one of p. 208. -/
theorem claim_18_4_core : IsConvexGame coinCapacity ∧
    priorCore coinCapacity = intervalPriors (2 / 5) (3 / 5) := by
  have h0 := claim_16_1_unknown_coin
  have hu : (Finset.univ : Finset (Fin 2)) = {0} ∪ {1} := by decide
  have hsub : ∀ A : Finset (Fin 2), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by decide
  constructor
  · refine isConvexGame_iff.2 ⟨h0.1.empty, fun A B => ?_⟩
    have hc : ∀ A : Finset (Fin 2), coinCapacity A = (2 * (A.card : ℝ) +
        (if A.card = 2 then 1 else 0 : ℕ)) / 5 := by
      intro A
      rcases hsub A with rfl | rfl | rfl | rfl <;> simp [coinCapacity]
      norm_num
    have h1 : ∀ A B : Finset (Fin 2), 2 * A.card + (if A.card = 2 then 1 else 0) +
        (2 * B.card + (if B.card = 2 then 1 else 0)) ≤
        2 * (A ∪ B).card + (if (A ∪ B).card = 2 then 1 else 0) +
        (2 * (A ∩ B).card + (if (A ∩ B).card = 2 then 1 else 0)) := by decide
    have h2 : (2 * (A.card : ℝ) + (if A.card = 2 then 1 else 0 : ℕ)) +
        (2 * (B.card : ℝ) + (if B.card = 2 then 1 else 0 : ℕ)) ≤
        (2 * ((A ∪ B).card : ℝ) + (if (A ∪ B).card = 2 then 1 else 0 : ℕ)) +
        (2 * ((A ∩ B).card : ℝ) + (if (A ∩ B).card = 2 then 1 else 0 : ℕ)) := by
      exact_mod_cast h1 A B
    rw [hc, hc, hc, hc]
    linarith
  · ext p
    refine and_congr_right fun hp => ?_
    have ht := hp.total
    rw [Fin.sum_univ_two] at ht
    constructor
    · intro h
      have h1 := h {0}
      have h2 := h {1}
      rw [h0.2.1, probSet, Finset.sum_singleton] at h1
      rw [h0.2.2.1, probSet, Finset.sum_singleton] at h2
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩ A
      rcases hsub A with rfl | rfl | rfl | rfl
      · rw [h0.1.empty]
        simp [probSet]
      · rw [h0.2.1, probSet, Finset.sum_singleton]
        exact h1
      · rw [h0.2.2.1, probSet, Finset.sum_singleton]
        linarith
      · rw [h0.1.univ, probSet, hp.total]

/-! ### Variations (Section 18.5) -/

variable {S : Type*} [Fintype S]

/-- **A prior over priors without a non-linearity is one prior** (Gilboa, p. 232): the expectation
with respect to second-order probabilities `μ` of the expected values is the expected value for
the average probability. -/
theorem claim_18_5_second_order {J : Type*} [Fintype J] {μ : J → ℝ} (hμ : IsProbVector μ)
    {p : J → S → ℝ} (hp : ∀ j, IsProbVector (p j)) :
    IsProbVector (fun s => ∑ j, μ j * p j s) ∧
      ∀ φ : S → ℝ, ∑ j, μ j * priorMean (p j) φ = priorMean (fun s => ∑ j, μ j * p j s) φ := by
  refine ⟨⟨fun s => Finset.sum_nonneg fun j _ => mul_nonneg (hμ.nonneg j) ((hp j).nonneg s), ?_⟩,
    fun φ => ?_⟩
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hp _).total, mul_one, hμ.total]
  · simp only [priorMean, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring

/-- The value of a function under a cost of probabilities (Gilboa, p. 232, after Maccheroni,
Marinacci and Rustichini): the infimum of `∫ φ dp + c(p)` over all probabilities `p`. The cost is
in `[0, ∞]`. -/
noncomputable def costValue (c : (S → ℝ) → ENNReal) (φ : S → ℝ) : EReal :=
  ⨅ p : {p : S → ℝ // IsProbVector p}, ((priorMean p.1 φ : ℝ) : EReal) + (c p.1 : EReal)

/-- The cost function with the value `0` on `C` and `∞` elsewhere. -/
noncomputable def indicatorCost (C : Set (S → ℝ)) (p : S → ℝ) : ENNReal := by
  classical exact if p ∈ C then 0 else ⊤

omit [Fintype S] in
theorem indicatorCost_values (C : Set (S → ℝ)) (p : S → ℝ) :
    (p ∈ C → indicatorCost C p = 0) ∧ (p ∉ C → indicatorCost C p = ⊤) :=
  ⟨fun h => by simp [indicatorCost, h], fun h => by simp [indicatorCost, h]⟩

/-- **Maxmin expected utility is the case of a cost function with values `0` and `∞`** (Gilboa,
p. 232): the value for such a cost is the minimal expected value over the set of probabilities
with cost `0`, and every set of priors arises in this way. -/
theorem claim_18_5_cost {C : Set (S → ℝ)} (hC : IsPriorSet C) :
    (∀ φ, costValue (indicatorCost C) φ = ((minExp C φ : ℝ) : EReal)) ∧
      ∀ c : (S → ℝ) → ENNReal, (∀ p, IsProbVector p → c p = 0 ∨ c p = ⊤) →
        (∀ p, p ∈ C ↔ IsProbVector p ∧ c p = 0) →
          ∀ φ, costValue c φ = ((minExp C φ : ℝ) : EReal) := by
  have key : ∀ c : (S → ℝ) → ENNReal, (∀ p, IsProbVector p → c p = 0 ∨ c p = ⊤) →
      (∀ p, p ∈ C ↔ IsProbVector p ∧ c p = 0) →
        ∀ φ, costValue c φ = ((minExp C φ : ℝ) : EReal) := by
    intro c h1 h2 φ
    refine le_antisymm ?_ (le_iInf fun p => ?_)
    · obtain ⟨p, hp, e⟩ := hC.exists_minimizer φ
      refine (iInf_le _ ⟨p, hC.prob p hp⟩).trans (le_of_eq ?_)
      simp only [((h2 p).1 hp).2, e, EReal.coe_ennreal_zero, add_zero]
    · rcases h1 p.1 p.2 with h | h
      · rw [h, EReal.coe_ennreal_zero, add_zero, EReal.coe_le_coe_iff]
        exact minExp_le hC.prob φ ((h2 p.1).2 ⟨p.2, h⟩)
      · rw [h, EReal.coe_ennreal_top, EReal.coe_add_top]
        exact le_top
  refine ⟨key _ (fun p _ => ?_) fun p => ?_, key⟩
  · by_cases hp : p ∈ C
    · exact Or.inl ((indicatorCost_values C p).1 hp)
    · exact Or.inr ((indicatorCost_values C p).2 hp)
  · constructor
    · exact fun hp => ⟨hC.prob p hp, (indicatorCost_values C p).1 hp⟩
    · rintro ⟨-, h⟩
      by_contra hp
      rw [(indicatorCost_values C p).2 hp] at h
      exact ENNReal.top_ne_zero h

/-- A cost function is **convex** on the probabilities. -/
def IsConvexCost (c : (S → ℝ) → ENNReal) : Prop :=
  ∀ p q : S → ℝ, IsProbVector p → IsProbVector q → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    c (a • p + b • q) ≤ ENNReal.ofReal a * c p + ENNReal.ofReal b * c q

/-- A cost function is **concave** on the probabilities. -/
def IsConcaveCost (c : (S → ℝ) → ENNReal) : Prop :=
  ∀ p q : S → ℝ, IsProbVector p → IsProbVector q → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    ENNReal.ofReal a * c p + ENNReal.ofReal b * c q ≤ c (a • p + b • q)

/-- **The cost function of maxmin expected utility is convex**: the cost with values `0` on `C`
and `∞` elsewhere is convex if and only if `C` is convex. The draft (p. 232) speaks of a concave
cost function. -/
theorem claim_18_5_cost_convex {C : Set (S → ℝ)} (hC : ∀ p ∈ C, IsProbVector p) :
    IsConvexCost (indicatorCost C) ↔ Convex ℝ C := by
  constructor
  · intro h
    refine convex_iff_forall_pos.2 fun p hp q hq a b ha hb hab => ?_
    have h1 := h p q (hC p hp) (hC q hq) a b ha hb hab
    rw [(indicatorCost_values C p).1 hp, (indicatorCost_values C q).1 hq, mul_zero, mul_zero,
      add_zero] at h1
    by_contra hn
    rw [(indicatorCost_values C _).2 hn] at h1
    exact ENNReal.top_ne_zero (le_antisymm h1 bot_le)
  · intro h p q _ _ a b ha hb hab
    have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
    have hb' : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
    by_cases hp : p ∈ C
    · by_cases hq : q ∈ C
      · rw [(indicatorCost_values C _).1 (h hp hq ha.le hb.le hab)]
        exact bot_le
      · rw [(indicatorCost_values C q).2 hq, ENNReal.mul_top hb', add_top]
        exact le_top
    · rw [(indicatorCost_values C p).2 hp, ENNReal.mul_top ha', top_add]
      exact le_top

/-- **The printed word "concave" is wrong** (Gilboa, p. 232): for the set with the single prior
`(1/2, 1/2)`, which gives expected utility, the cost function is convex and not concave. -/
theorem claim_18_5_concave_printed_false :
    IsConvexCost (indicatorCost {(fun _ => 1 / 2 : Fin 2 → ℝ)}) ∧
      ¬ IsConcaveCost (indicatorCost {(fun _ => 1 / 2 : Fin 2 → ℝ)}) := by
  have hp : IsProbVector (fun _ => 1 / 2 : Fin 2 → ℝ) := ⟨fun _ => by norm_num, by simp⟩
  refine ⟨(claim_18_5_cost_convex fun p h => h ▸ hp).2 (convex_singleton _), fun h => ?_⟩
  have h1 : IsProbVector ![(1 : ℝ), 1 - 1] := isProbVector_two zero_le_one le_rfl
  have h2 : IsProbVector ![(0 : ℝ), 1 - 0] := isProbVector_two le_rfl zero_le_one
  have h3 := h _ _ h1 h2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • ![(1 : ℝ), 1 - 1] + (1 / 2 : ℝ) • ![(0 : ℝ), 1 - 0] =
      fun _ => 1 / 2 := by
    funext s
    fin_cases s <;> simp
  have h4 : ![(1 : ℝ), 1 - 1] ∉ ({fun _ => 1 / 2} : Set (Fin 2 → ℝ)) := fun h => by
    have := congrFun h 0
    norm_num at this
  rw [e, (indicatorCost_values {fun _ => 1 / 2} _).1 (Set.mem_singleton _),
    (indicatorCost_values _ _).2 h4,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne', top_add] at h3
  exact ENNReal.top_ne_zero (le_antisymm h3 bot_le)

/-! ### Prices without trade (Section 18.8) -/

/-- **Dow and Werlang's interval of prices** (Gilboa, pp. 236-237). An agent with linear utility,
the closed set of priors `C` and no initial position wishes to buy one unit of an asset with
payoffs `X` at the price `π` if `X - π` is better than nothing, and wishes to sell if `π - X` is
better than nothing. The agent buys below `J(X)`, sells above `-J(-X)`, and does neither at the
prices in the interval `[J(X), -J(-X)]`, which is not empty. It is a single price exactly if all
priors agree on the expected value of `X`. -/
theorem claim_18_8_no_trade {C : Set (S → ℝ)} (hC : IsPriorSet C) (X : S → ℝ) :
    (∀ price, 0 < minExp C (fun s => X s - price) ↔ price < minExp C X) ∧
    (∀ price, 0 < minExp C (fun s => price - X s) ↔ -minExp C (fun s => -X s) < price) ∧
    (∀ price, (¬ 0 < minExp C (fun s => X s - price) ∧ ¬ 0 < minExp C fun s => price - X s) ↔
      price ∈ Set.Icc (minExp C X) (-minExp C fun s => -X s)) ∧
    minExp C X ≤ -minExp C (fun s => -X s) ∧
    (minExp C X = -minExp C (fun s => -X s) ↔
      ∀ p ∈ C, ∀ q ∈ C, priorMean p X = priorMean q X) := by
  have hneg : ∀ p, priorMean p (fun s => -X s) = -priorMean p X := fun p => by
    simp [priorMean]
  have h1 : ∀ price, 0 < minExp C (fun s => X s - price) ↔ price < minExp C X := fun price => by
    have := minExp_add_const hC X (-price)
    simp only [← sub_eq_add_neg] at this
    rw [this, sub_pos]
  have h2 : ∀ price, 0 < minExp C (fun s => price - X s) ↔
      -minExp C (fun s => -X s) < price := fun price => by
    have := minExp_add_const hC (fun s => -X s) price
    have e : (fun s => -X s + price) = fun s => price - X s := funext fun s => by ring
    rw [e] at this
    rw [this]
    constructor <;> intro h <;> linarith
  have hlow : ∀ p ∈ C, minExp C X ≤ priorMean p X ∧
      priorMean p X ≤ -minExp C fun s => -X s := fun p hp => by
    have h3 := minExp_le hC.prob (fun s => -X s) hp
    rw [hneg] at h3
    exact ⟨minExp_le hC.prob X hp, by linarith⟩
  obtain ⟨p, hp, hpe⟩ := hC.exists_minimizer X
  obtain ⟨q, hq, hqe⟩ := hC.exists_minimizer fun s => -X s
  rw [hneg] at hqe
  refine ⟨h1, h2, fun price => ?_, (hlow p hp).1.trans (hlow p hp).2, fun h a ha b hb => ?_,
    fun h => ?_⟩
  · rw [h1, h2, not_lt, not_lt]
    exact Iff.rfl
  · exact le_antisymm ((hlow a ha).2.trans (h ▸ (hlow b hb).1))
      ((hlow b hb).2.trans (h ▸ (hlow a ha).1))
  · rw [← hpe, ← hqe, neg_neg]
    exact h p hp q hq

/-- **A single prior** (Gilboa, p. 237): a Bayesian agent switches from buying to selling at one
price, the expected value. -/
theorem claim_18_8_single_prior {p : S → ℝ} (hp : IsProbVector p) (X : S → ℝ) (price : ℝ) :
    (0 < minExp {p} (fun s => X s - price) ↔ price < priorMean p X) ∧
      (0 < minExp {p} (fun s => price - X s) ↔ priorMean p X < price) := by
  obtain ⟨h1, h2, -⟩ := claim_18_8_no_trade (singleton_isPriorSet hp).1 X
  refine ⟨by rw [h1, minExp_singleton], ?_⟩
  rw [h2, minExp_singleton]
  have : priorMean p (fun s => -X s) = -priorMean p X := by simp [priorMean]
  rw [this, neg_neg]

/-- **More uncertainty, less trade** (Gilboa, p. 237): with a larger set of priors the interval of
prices without trade is larger. -/
theorem claim_18_8_more_uncertainty {C D : Set (S → ℝ)} (hC : IsPriorSet C) (hD : IsPriorSet D)
    (h : C ⊆ D) (X : S → ℝ) : Set.Icc (minExp C X) (-minExp C fun s => -X s) ⊆
      Set.Icc (minExp D X) (-minExp D fun s => -X s) :=
  Set.Icc_subset_Icc (minExp_anti hC.nonempty hD.prob h X)
    (neg_le_neg (minExp_anti hC.nonempty hD.prob h _))

/-- **The numerical example** (Gilboa, pp. 236-237): for `p ∈ [.4, .6]` and the asset `X` that pays
`1` in the first state and `-1` in the second, both `X` and `-X` are worth `-.2`, and the agent
does not trade at prices between `-.2` and `.2`. -/
theorem claim_18_8_example :
    minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] = -1 / 5 ∧
    minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => -![(1 : ℝ), -1] s) = -1 / 5 ∧
    ∀ price, (¬ 0 < minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => ![1, -1] s - price) ∧
      ¬ 0 < minExp (intervalPriors (2 / 5) (3 / 5)) fun s => price - ![1, -1] s) ↔
        price ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) := by
  have h1 : minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] = -1 / 5 := by
    rw [minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : minExp (intervalPriors (2 / 5) (3 / 5)) (fun s => -![(1 : ℝ), -1] s) = -1 / 5 := by
    rw [minExp_intervalPriors (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, h2, fun price => ?_⟩
  rw [(claim_18_8_no_trade (intervalPriors_isPriorSet (by norm_num) (by norm_num)
    (by norm_num)).1 ![1, -1]).2.2.1 price, h1, h2]
  norm_num

/-- **An uncertain initial position** (Gilboa, p. 237, footnote 132): an agent who holds the asset
of the example does not wish to sell it at the price `-.1` with the single prior `(1/2, 1/2)`, but
strictly prefers to sell it with the larger set of priors `[.4, .6]`. -/
theorem footnote_132 :
    intervalPriors (1 / 2) (1 / 2) ⊆ intervalPriors (2 / 5) (3 / 5) ∧
    -1 / 10 < minExp (intervalPriors (1 / 2) (1 / 2)) ![1, -1] ∧
    minExp (intervalPriors (2 / 5) (3 / 5)) ![1, -1] < -1 / 10 := by
  refine ⟨fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_, ?_⟩
  · rw [minExp_intervalPriors (by norm_num) le_rfl (by norm_num)]
    norm_num
  · rw [claim_18_8_example.1]
    norm_num

end Gilboa.MaxminUtility
