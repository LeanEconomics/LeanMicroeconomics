/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceOrder
import BorgersRobustDesign.FiniteTypes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A mechanism that dominates a fixed price

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem 10.13 (b) (p. 203): bilateral
trade between a seller whose value is known to be zero and a buyer with a value in `[0, 1]`.

* `fixedPriceMechanism`: the object is sold at the price `1/2` if the buyer reports more than `1/2`.
* `priceChoiceMechanism`: the seller chooses the price `2/5` or `1/2`, the buyer reports a value.
* `problem_10_b_interim`: the equilibrium which the problem has in mind. The buyer is truthful, and
  the seller asks for `2/5` if he expects more from this price. It dominates the fixed price for
  *interim* Pareto welfare.
* `problem_10_b_never_expost`: this equilibrium does not dominate the fixed price *ex post*, as the
  problem says. No strategies do in which some type of the seller chooses the price `2/5` with
  positive probability: he loses if the value of the buyer is above `1/2`.
* `problem_10_b`: the statement of the problem is nevertheless true as printed, for an equilibrium
  in which the lower price is never chosen. The buyer buys also if her value is exactly `1/2`, when
  the fixed price mechanism does not sell the object; this is a gain for the seller.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-! ## The model -/

/-- The payoff types: the value of the seller (index `0`) is zero, the value of the buyer (index
`1`) is in `[0, 1]`. -/
def tradeTypes : Fin 2 → Set ℝ := ![{0}, Set.Icc 0 1]

/-- The strategies in the second mechanism: a price for the seller, a report for the buyer. -/
def tradeStrategies : Fin 2 → Set ℝ := ![{2 / 5, 1 / 2}, Set.Icc 0 1]

/-- The outcome if the price is `p` and the buyer reports `r`: trade at the price `p` if `r > p`. -/
noncomputable def tradeOutcome (p r : ℝ) : Bool × (Fin 2 → ℝ) :=
  if p < r then (true, ![-p, p]) else (false, 0)

/-- The utilities without the payments: the value of the object for its owner. -/
noncomputable def tradeUtility (i : Fin 2) (a : Bool) (θ : (i : Fin 2) → tradeTypes i) : ℝ :=
  if i = 0 then (if a = true then 0 else (θ 0 : ℝ)) else if a = true then (θ 1 : ℝ) else 0

theorem tradeTypes_nonempty : ∀ i, Nonempty (tradeTypes i) := by
  intro i
  fin_cases i
  · exact ⟨⟨0, by simp [tradeTypes]⟩⟩
  · exact ⟨⟨0, by simp [tradeTypes]⟩⟩

theorem tradeTypes_seller (θ : (i : Fin 2) → tradeTypes i) : (θ 0 : ℝ) = 0 := by
  have h := (θ 0).2
  simpa [tradeTypes] using h

/-- The value of the buyer as an element of the set of payoff types. -/
def buyerValue (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : tradeTypes 1 :=
  ⟨v, by simp [tradeTypes, h0, h1]⟩

theorem seller_utility (p r : ℝ) (θ : (i : Fin 2) → tradeTypes i) :
    quasiLinear tradeUtility 0 (tradeOutcome p r) θ = if p < r then p else 0 := by
  unfold tradeOutcome
  split_ifs <;> simp [quasiLinear, tradeUtility, tradeTypes_seller]

theorem buyer_utility (p r : ℝ) (θ : (i : Fin 2) → tradeTypes i) :
    quasiLinear tradeUtility 1 (tradeOutcome p r) θ = if p < r then (θ 1 : ℝ) - p else 0 := by
  unfold tradeOutcome
  split_ifs <;> simp [quasiLinear, tradeUtility]

/-- The fixed price mechanism: the buyer reports her type, and buys at the price `1/2` if the report
is above `1/2`. -/
noncomputable def fixedPriceMechanism :
    ReducedMechanism (fun i => tradeTypes i) (Bool × (Fin 2 → ℝ)) :=
  ⟨tradeTypes_nonempty, fun θ => dirac (tradeOutcome (1 / 2) (θ 1))⟩

/-- The mechanism in which the seller chooses the price `2/5` or `1/2`. -/
noncomputable def priceChoiceMechanism :
    Mechanism (fun i => tradeStrategies i) (Bool × (Fin 2 → ℝ)) where
  nonempty i := by
    fin_cases i
    · exact ⟨⟨1 / 2, by simp [tradeStrategies]⟩⟩
    · exact ⟨⟨0, by simp [tradeStrategies]⟩⟩
  outcome s := dirac (tradeOutcome (s 0) (s 1))

/-- The low price `2/5`. -/
noncomputable def lowPrice : tradeStrategies 0 := ⟨2 / 5, by simp [tradeStrategies]⟩

/-- The high price `1/2`. -/
noncomputable def highPrice : tradeStrategies 0 := ⟨1 / 2, by simp [tradeStrategies]⟩

theorem price_cases (p : tradeStrategies 0) : p = lowPrice ∨ p = highPrice := by
  have h := p.2
  simp only [tradeStrategies, Matrix.cons_val_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  exact h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h

variable {T : Fin 2 → Type*} {𝒯 : TypeSpace (fun i => tradeTypes i) T}

/-- Pure strategies in the second mechanism: `f` for the seller and `g` for the buyer. -/
noncomputable def pricePure (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) :
    StrategyProfile T fun i => tradeStrategies i
  | 0 => fun x => dirac (f x)
  | 1 => fun y => dirac (g y)

/-- The value of the buyer at a type vector. -/
def valueAt (𝒯 : TypeSpace (fun i => tradeTypes i) T) (y : T 1) : ℝ := (𝒯.payoffType 1 y : ℝ)

theorem valueAt_mem (y : T 1) : 0 ≤ valueAt 𝒯 y ∧ valueAt 𝒯 y ≤ 1 := by
  have h := (𝒯.payoffType 1 y).2
  simpa [tradeTypes, valueAt] using h

/-- The outcome in the fixed price mechanism if the buyer is truthful. -/
theorem fixedPrice_outcomeAt (τ : (i : Fin 2) → T i) :
    fixedPriceMechanism.outcomeAt (truthfulReduced 𝒯) τ =
      dirac (tradeOutcome (1 / 2) (valueAt 𝒯 (τ 1))) :=
  mixedOutcome_dirac fixedPriceMechanism (𝒯.payoffTypes τ)

/-- The outcome in the second mechanism for pure strategies. -/
theorem priceChoice_outcomeAt (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1)
    (τ : (i : Fin 2) → T i) : priceChoiceMechanism.outcomeAt (pricePure f g) τ =
      dirac (tradeOutcome (f (τ 0)) (g (τ 1))) := by
  let s : (i : Fin 2) → tradeStrategies i := fun i => match i with
    | 0 => f (τ 0)
    | 1 => g (τ 1)
  have h : (pricePure f g).at τ = fun i => dirac (s i) := by
    funext i
    fin_cases i <;> rfl
  rw [Mechanism.outcomeAt, h, mixedOutcome_dirac]
  rfl

theorem combine_seller (x : T 0) (η : Others T 0) :
    combine 0 x η 1 = η ⟨1, by decide⟩ := combine_ne _ _ _ _

theorem combine_buyer (y : T 1) (η : Others T 1) :
    combine 1 y η 0 = η ⟨0, by decide⟩ := combine_ne _ _ _ _

/-- The expected utility of a seller who asks for the price `p`. -/
theorem seller_interim (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) (x : T 0)
    (p : tradeStrategies 0) :
    interimUtility (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) 0 x (dirac p) =
      expect (𝒯.belief 0 x) fun η =>
        if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0 := by
  refine congrArg _ (funext fun η => ?_)
  have h : combine (T := fun i => Lottery (tradeStrategies i)) 0 (dirac p)
      ((pricePure f g).atOthers 0 η) =
      (pricePure (fun _ => p) g).at (combine 0 x η) := by
    funext i
    fin_cases i
    · simp [StrategyProfile.at, pricePure]
    · change combine (T := fun i => Lottery (tradeStrategies i)) 0 (dirac p)
        ((pricePure f g).atOthers 0 η) 1 = dirac (g (combine 0 x η 1))
      rw [combine_ne _ _ _ (by decide), combine_seller]
      rfl
  rw [h]
  change expect (priceChoiceMechanism.outcomeAt (pricePure (fun _ => p) g) (combine 0 x η)) _ = _
  rw [priceChoice_outcomeAt, expect_dirac, seller_utility, combine_seller]

/-- The expected utility of a buyer who reports `r`. -/
theorem buyer_interim (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1) (y : T 1)
    (r : tradeStrategies 1) :
    interimUtility (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) 1 y (dirac r) =
      expect (𝒯.belief 1 y) fun η => if (f (η ⟨0, by decide⟩) : ℝ) < r
        then valueAt 𝒯 y - f (η ⟨0, by decide⟩) else 0 := by
  refine congrArg _ (funext fun η => ?_)
  have h : combine (T := fun i => Lottery (tradeStrategies i)) 1 (dirac r)
      ((pricePure f g).atOthers 1 η) =
      (pricePure f fun _ => r).at (combine 1 y η) := by
    funext i
    fin_cases i
    · change combine (T := fun i => Lottery (tradeStrategies i)) 1 (dirac r)
        ((pricePure f g).atOthers 1 η) 0 = dirac (f (combine 1 y η 0))
      rw [combine_ne _ _ _ (by decide), combine_buyer]
      rfl
    · simp [StrategyProfile.at, pricePure]
  rw [h]
  change expect (priceChoiceMechanism.outcomeAt (pricePure f fun _ => r) (combine 1 y η)) _ = _
  rw [priceChoice_outcomeAt, expect_dirac, buyer_utility, combine_buyer,
    TypeSpace.payoffTypes_apply, combine_same]
  rfl

/-- When pure strategies of the seller and the buyer are an equilibrium. -/
theorem pricePure_equilibrium {f : T 0 → tradeStrategies 0} {g : T 1 → tradeStrategies 1}
    (h0 : ∀ x (p : tradeStrategies 0), expect (𝒯.belief 0 x) (fun η =>
        if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0) ≤
      expect (𝒯.belief 0 x) fun η => if (f x : ℝ) < g (η ⟨1, by decide⟩) then (f x : ℝ) else 0)
    (h1 : ∀ y x (r : tradeStrategies 1), (if (f x : ℝ) < r then valueAt 𝒯 y - f x else 0) ≤
      if (f x : ℝ) < g y then valueAt 𝒯 y - f x else 0) :
    IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i
  fin_cases i
  · intro x p
    refine (seller_interim f g x p).trans_le ((h0 x p).trans_eq (seller_interim f g x _).symm)
  · intro y r
    refine (buyer_interim f g y r).trans_le (le_of_le_of_eq ?_ (buyer_interim f g y _).symm)
    exact expect_mono fun η _ => h1 y _ r

/-! ## The problem as printed -/

/-- **Problem 10.13 (b)** (Börgers, p. 203) as printed, on every type space in which the value
`1/2` of the buyer occurs, in particular on the space of all finite types
(`problem_10_b_finite_types`). The mechanism in which the seller chooses the price has a Bayesian
equilibrium which ex post Pareto dominates the truthful equilibrium of the fixed price mechanism.

In this equilibrium the seller always chooses `1/2`, and the buyer reports `1` if her value is at
least `1/2` and `0` otherwise. For all other values the outcomes are those of the fixed price
mechanism. This is not the equilibrium which the problem has in mind; see
`problem_10_b_interim`. -/
theorem problem_10_b (h : ∃ y, valueAt 𝒯 y = 1 / 2) :
    ∃ σ, IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism σ ∧
      RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism σ
        fixedPriceMechanism (truthfulReduced 𝒯) := by
  classical
  let g : T 1 → tradeStrategies 1 := fun y =>
    if 1 / 2 ≤ valueAt 𝒯 y then ⟨1, by simp [tradeStrategies]⟩ else ⟨0, by simp [tradeStrategies]⟩
  have hg : ∀ y, (g y : ℝ) = if 1 / 2 ≤ valueAt 𝒯 y then 1 else 0 := fun y => by
    simp only [g]; split_ifs <;> rfl
  have hp : (highPrice : ℝ) = 1 / 2 := rfl
  have hw : ∀ τ i, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure (fun _ => highPrice) g)) τ i =
        quasiLinear tradeUtility i (tradeOutcome (1 / 2) (g (τ 1))) (𝒯.payoffTypes τ) := by
    intro τ i
    change expect (priceChoiceMechanism.outcomeAt _ τ) _ = _
    rw [priceChoice_outcomeAt, expect_dirac, hp]
  have hw' : ∀ τ i, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ i =
        quasiLinear tradeUtility i (tradeOutcome (1 / 2) (valueAt 𝒯 (τ 1))) (𝒯.payoffTypes τ) := by
    intro τ i
    change expect (fixedPriceMechanism.outcomeAt _ τ) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac]
  have hle : ∀ τ, exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ ≤
        exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
          (directOf 𝒯 priceChoiceMechanism (pricePure (fun _ => highPrice) g)) τ := by
    intro τ i
    rw [hw, hw', hg]
    fin_cases i
    · simp only [Fin.zero_eta, seller_utility]
      split_ifs <;> linarith
    · have hv : (𝒯.payoffTypes τ 1 : ℝ) = valueAt 𝒯 (τ 1) := rfl
      simp only [Fin.mk_one, buyer_utility, hv]
      split_ifs <;> linarith
  refine ⟨pricePure (fun _ => highPrice) g, pricePure_equilibrium (fun x p => ?_)
    (fun y x r => ?_), hle, ?_⟩
  · refine expect_mono fun η _ => ?_
    rcases price_cases p with rfl | rfl
    · rw [hg, hp, show (lowPrice : ℝ) = 2 / 5 from rfl]
      split_ifs <;> norm_num at *
    · exact le_rfl
  · rw [hg, hp]
    split_ifs <;> linarith
  · obtain ⟨y, hy⟩ := h
    let τ : (i : Fin 2) → T i := combine 1 y fun j => (𝒯.nonempty j).some
    have hτ : τ 1 = y := combine_same _ _ _
    refine ⟨τ, Pi.lt_def.2 ⟨hle τ, 0, ?_⟩⟩
    rw [hw, hw', hg, seller_utility, seller_utility, hτ, hy]
    norm_num

/-- **Problem 10.13 (b)** (Börgers, p. 203) on the space of all finite types. -/
theorem problem_10_b_finite_types :
    ∃ σ, IsBayesianEquilibrium (quasiLinear tradeUtility) (finiteTypes tradeTypes_nonempty)
        priceChoiceMechanism σ ∧
      RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) (finiteTypes tradeTypes_nonempty)
        priceChoiceMechanism σ fixedPriceMechanism
          (truthfulReduced (finiteTypes tradeTypes_nonempty)) := by
  obtain ⟨y, hy⟩ := (finiteTypes_isBeliefComplete (hΘ := tradeTypes_nonempty)).everyPayoffType 1
    (buyerValue (1 / 2) (by norm_num) (by norm_num))
  exact problem_10_b ⟨y, congrArg Subtype.val hy⟩

/-! ## The equilibrium with a truthful buyer -/

/-- **Problem 10.13 (b)** (Börgers, p. 203), corrected: *interim* Pareto dominance. On every type
space with a large variety of certainties, such as the space of all finite types, the second
mechanism has a Bayesian equilibrium in which the buyer reports her value truthfully and the seller
chooses the price from which he expects more. It interim Pareto dominates the truthful equilibrium
of the fixed price mechanism, and some type of the seller chooses the price `2/5`. -/
theorem problem_10_b_interim (hv : 𝒯.LargeVarietyOfCertainties) :
    ∃ (f : T 0 → tradeStrategies 0) (g : T 1 → tradeStrategies 1),
      (∀ y, (g y : ℝ) = valueAt 𝒯 y) ∧ (∃ x, f x = lowPrice) ∧
      IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism (pricePure f g) ∧
      RanksAbove (interimParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism
        (pricePure f g) fixedPriceMechanism (truthfulReduced 𝒯) := by
  classical
  let g : T 1 → tradeStrategies 1 := fun y => ⟨valueAt 𝒯 y, by
    simpa [tradeStrategies] using valueAt_mem (𝒯 := 𝒯) y⟩
  have hg : ∀ y, (g y : ℝ) = valueAt 𝒯 y := fun y => rfl
  -- the expected revenue of the seller from the price `p`
  let V : T 0 → tradeStrategies 0 → ℝ := fun x p => expect (𝒯.belief 0 x) fun η =>
    if (p : ℝ) < g (η ⟨1, by decide⟩) then (p : ℝ) else 0
  let f : T 0 → tradeStrategies 0 := fun x =>
    if V x highPrice < V x lowPrice then lowPrice else highPrice
  have hf : ∀ x p, V x p ≤ V x (f x) := by
    intro x p
    simp only [f]
    split_ifs with h
    · rcases price_cases p with rfl | rfl
      exacts [le_rfl, h.le]
    · rcases price_cases p with rfl | rfl
      exacts [not_lt.1 h, le_rfl]
  have heq : IsBayesianEquilibrium (quasiLinear tradeUtility) 𝒯 priceChoiceMechanism
      (pricePure f g) := by
    refine pricePure_equilibrium hf fun y x r => ?_
    rw [hg]
    split_ifs <;> linarith
  -- a type of the seller who is certain of the value `9/20`
  obtain ⟨x, -, hx⟩ := hv 0 (𝒯.payoffType 0 (𝒯.nonempty 0).some) fun j =>
    if h : j.1 = 1 then h ▸ buyerValue (9 / 20) (by norm_num) (by norm_num)
      else (tradeTypes_nonempty j).some
  have hx' : ∀ η ∈ (𝒯.belief 0 x).weights.support, valueAt 𝒯 (η ⟨1, by decide⟩) = 9 / 20 := by
    intro η hη
    have h1 := congrFun (prob_eq_one_iff.1 hx η hη) ⟨1, by decide⟩
    exact congrArg Subtype.val h1
  have hVx : ∀ p, V x p = if (p : ℝ) < 9 / 20 then (p : ℝ) else 0 := by
    intro p
    rw [← expect_const (𝒯.belief 0 x) (if (p : ℝ) < 9 / 20 then (p : ℝ) else 0)]
    exact expect_congr fun η hη => by rw [hg, hx' η hη]
  have hlow : V x lowPrice = 2 / 5 := by
    rw [hVx, show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
  have hhigh : V x highPrice = 0 := by
    rw [hVx, show (highPrice : ℝ) = 1 / 2 from rfl]; norm_num
  have hfx : f x = lowPrice := by
    simp only [f, hlow, hhigh]; norm_num
  -- interim welfare in the two mechanisms
  have w0 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 0 = V (τ 0) highPrice := by
    intro τ
    refine congrArg _ (funext fun η => ?_)
    change expect (fixedPriceMechanism.outcomeAt _ _) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, seller_utility, combine_seller]
    rfl
  have w1 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 1 = expect (𝒯.belief 1 (τ 1))
        fun _ => if 1 / 2 < valueAt 𝒯 (τ 1) then valueAt 𝒯 (τ 1) - 1 / 2 else 0 := by
    intro τ
    refine congrArg _ (funext fun η => ?_)
    change expect (fixedPriceMechanism.outcomeAt _ _) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, buyer_utility, TypeSpace.payoffTypes_apply,
      combine_same]
    rfl
  have v0 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ 0 = V (τ 0) (f (τ 0)) := by
    intro τ
    rw [interimParetoWelfare_directOf]
    exact seller_interim f g (τ 0) (f (τ 0))
  have v1 : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ 1 = expect (𝒯.belief 1 (τ 1)) fun η =>
        if (f (η ⟨0, by decide⟩) : ℝ) < valueAt 𝒯 (τ 1)
          then valueAt 𝒯 (τ 1) - f (η ⟨0, by decide⟩) else 0 := by
    intro τ
    rw [interimParetoWelfare_directOf]
    exact buyer_interim f g (τ 1) (g (τ 1))
  have hle : ∀ τ, interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ ≤
        interimParetoWelfare (quasiLinear tradeUtility) _ 𝒯
          (directOf 𝒯 priceChoiceMechanism (pricePure f g)) τ := by
    intro τ i
    fin_cases i
    · exact (w0 τ).trans_le ((hf _ _).trans_eq (v0 τ).symm)
    · refine (w1 τ).trans_le (le_of_le_of_eq (expect_mono fun η _ => ?_) (v1 τ).symm)
      have h1 : (f (η ⟨0, by decide⟩) : ℝ) ≤ 1 / 2 := by
        rcases price_cases (f (η ⟨0, by decide⟩)) with h | h <;> rw [h]
        · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
        · exact le_rfl
      split_ifs <;> linarith
  refine ⟨f, g, hg, ⟨x, hfx⟩, heq, hle, ?_⟩
  let τ : (i : Fin 2) → T i := combine 0 x fun j => (𝒯.nonempty j).some
  have hτ : τ 0 = x := combine_same _ _ _
  refine ⟨τ, Pi.lt_def.2 ⟨hle τ, 0, ?_⟩⟩
  rw [w0, v0, hτ, hfx, hlow, hhigh]
  norm_num

/-- **Problem 10.13 (b)** (Börgers, p. 203): why "ex post" must be "interim" for the equilibrium
which the problem has in mind. Let the value `1` of the buyer occur. If some type `x` of the seller
chooses the price `2/5` with positive probability, then the strategies `σ` do not ex post Pareto
dominate the truthful equilibrium of the fixed price mechanism: if the buyer has the value `1`, the
seller gets less than `1/2`. This holds for all strategies `σ`, equilibrium or not. -/
theorem problem_10_b_never_expost (h1 : ∃ y, valueAt 𝒯 y = 1)
    (σ : StrategyProfile T fun i => tradeStrategies i) {x : T 0}
    (hx : lowPrice ∈ (σ 0 x).weights.support) :
    ¬ RanksAbove (exPostParetoWelfare (quasiLinear tradeUtility)) 𝒯 priceChoiceMechanism σ
      fixedPriceMechanism (truthfulReduced 𝒯) := by
  intro h
  obtain ⟨y, hy⟩ := h1
  let τ : (i : Fin 2) → T i := fun i => match i with
    | 0 => x
    | 1 => y
  have h2 := h.1 τ 0
  have h3 : exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 fixedPriceMechanism (truthfulReduced 𝒯)) τ 0 = 1 / 2 := by
    change expect (fixedPriceMechanism.outcomeAt _ τ) _ = _
    rw [fixedPrice_outcomeAt, expect_dirac, seller_utility]
    change (if (1 / 2 : ℝ) < valueAt 𝒯 y then (1 / 2 : ℝ) else 0) = _
    rw [hy]; norm_num
  have h4 : exPostParetoWelfare (quasiLinear tradeUtility) _ 𝒯
      (directOf 𝒯 priceChoiceMechanism σ) τ 0 ≤ expect (σ 0 x) fun p => (p : ℝ) := by
    change expect (priceChoiceMechanism.mixedOutcome (σ.at τ)) _ ≤ _
    rw [← combine_self 0 (σ.at τ), Mechanism.mixedOutcome, expect_bind,
      expect_independent_combine]
    refine expect_mono fun p _ => ?_
    refine (expect_mono (g := fun _ => (p : ℝ)) fun η _ => ?_).trans_eq (expect_const _ _)
    simp only [priceChoiceMechanism, expect_dirac, seller_utility, combine_same]
    have : (0 : ℝ) ≤ p := by
      rcases price_cases p with rfl | rfl
      · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
      · rw [show (highPrice : ℝ) = 1 / 2 from rfl]; norm_num
    split_ifs
    exacts [le_rfl, this]
  have h5 : expect (σ 0 x) (fun p => (p : ℝ)) < 1 / 2 := by
    rw [← expect_const (σ 0 x) (1 / 2)]
    refine expect_lt (fun p _ => ?_) hx ?_
    · rcases price_cases p with rfl | rfl
      · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
      · exact le_rfl
    · rw [show (lowPrice : ℝ) = 2 / 5 from rfl]; norm_num
  rw [h3] at h2
  linarith

end Borgers.RobustDesign
