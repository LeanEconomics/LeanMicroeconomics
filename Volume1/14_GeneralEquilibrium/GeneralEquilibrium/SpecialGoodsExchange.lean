/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExchangeWelfare
import GeneralEquilibrium.PriceProperties

/-!
# Consumers interested in different goods

Kreps I, Problem 14.1(b), p. 355. Each consumer owns ten units of each good and
cares only about the good with her own index. The unique efficient and core
allocation gives each consumer twenty units of her desired good. Equilibrium
prices are exactly the strictly positive multiples of `(1,1)`.
-/

namespace Kreps.GeneralEquilibrium

/-- The literal two-household special-good economy in Problem 14.1(b). -/
noncomputable def specialGoodsEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun h y => y h
  endowment := fun _ _ => 10
  endowment_mem := fun _ _ => by norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The southeast-corner allocation: all of each good goes to its interested consumer. -/
def specialGoodsAllocation (h i : Fin 2) : ℝ := if h = i then 20 else 0

/-- Alice's coordinates parameterize the literal twenty-by-twenty Edgeworth box. -/
def specialGoodsBoxAllocation (q : Fin 2 → ℝ) (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then q else fun i => 20 - q i

/-- Every point of the closed box gives a nonnegative no-waste allocation. -/
theorem specialGoods_box (q : Fin 2 → ℝ) :
    SociallyFeasible specialGoodsEconomy (specialGoodsBoxAllocation q) ↔
      q ∈ Set.Icc 0 (fun _ => 20) := by
  constructor
  · intro hx
    constructor
    · intro i
      simpa [specialGoodsEconomy, specialGoodsBoxAllocation] using hx.1 0 i
    · intro i
      have hh := hx.1 1 i
      change 0 ≤ specialGoodsBoxAllocation q 1 i at hh
      simp only [specialGoodsBoxAllocation, one_ne_zero, ite_false] at hh
      linarith
  · intro hq
    refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
    · intro h i
      change 0 ≤ specialGoodsBoxAllocation q h i
      fin_cases h
      · exact hq.1 i
      · exact sub_nonneg.mpr (hq.2 i)
    · intro i
      norm_num [specialGoodsEconomy, specialGoodsBoxAllocation, Fin.sum_univ_two]

/-- In the box Alice has vertical indifference lines and Bob horizontal ones:
their utilities at Alice's box coordinate `q` are exactly `q₁` and `20-q₂`. -/
theorem specialGoods_box_utilities (q : Fin 2 → ℝ) :
    specialGoodsEconomy.utility 0 (specialGoodsBoxAllocation q 0) = q 0 ∧
      specialGoodsEconomy.utility 1 (specialGoodsBoxAllocation q 1) = 20 - q 1 := by
  simp [specialGoodsEconomy, specialGoodsBoxAllocation]

/-- The southeast-corner allocation uses precisely the available quantities. -/
theorem specialGoods_feasible : SociallyFeasible specialGoodsEconomy specialGoodsAllocation := by
  refine ⟨fun h i => ?_, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  · dsimp [specialGoodsEconomy, specialGoodsAllocation]
    split_ifs <;> norm_num
  · fin_cases i <;> norm_num [specialGoodsAllocation, specialGoodsEconomy, Fin.sum_univ_two]

/-- No feasible allocation gives any consumer more than twenty of her desired good. -/
theorem specialGoods_feasible_bound {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible specialGoodsEconomy x) (h : Fin 2) : x h h ≤ 20 := by
  obtain ⟨hm, z, hz, hc⟩ := hx
  have hc' := hc h
  norm_num [specialGoodsEconomy, Fin.sum_univ_two] at hc'
  fin_cases h
  · have hn := hm 1 0
    change 0 ≤ x 1 0 at hn
    change x 0 0 + x 1 0 ≤ 20 at hc'
    change x 0 0 ≤ 20
    linarith
  · have hn := hm 0 1
    change 0 ≤ x 0 1 at hn
    change x 0 1 + x 1 1 ≤ 20 at hc'
    change x 1 1 ≤ 20
    linarith

/-- If both consumers attain twenty, feasibility fixes every coordinate of the allocation. -/
theorem specialGoods_allocation_of_diagonal {x : Fin 2 → Fin 2 → ℝ}
    (hx : SociallyFeasible specialGoodsEconomy x) (hd : ∀ h, x h h = 20) :
    x = specialGoodsAllocation := by
  obtain ⟨hm, z, hz, hc⟩ := hx
  have h0 := hc 0
  have h1 := hc 1
  simp [specialGoodsEconomy, Fin.sum_univ_two] at h0 h1
  have hn01 : 0 ≤ x 0 1 := hm 0 1
  have hn10 : 0 ≤ x 1 0 := hm 1 0
  have hd0 := hd 0
  have hd1 := hd 1
  funext h i
  fin_cases h <;> fin_cases i <;> simp only [specialGoodsAllocation, ite_true, ite_false,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero] <;> linarith

/-- The entire Pareto-efficient set in the pathological Edgeworth box is one corner. -/
theorem specialGoods_efficient_iff (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeEfficient specialGoodsEconomy x ↔ x = specialGoodsAllocation := by
  constructor
  · intro hx
    apply specialGoods_allocation_of_diagonal hx.1
    intro h
    apply le_antisymm (specialGoods_feasible_bound hx.1 h)
    have hh := hx.2 specialGoodsAllocation specialGoods_feasible
      (fun j => by simpa [specialGoodsEconomy, specialGoodsAllocation] using
        specialGoods_feasible_bound hx.1 j) h
    simpa [specialGoodsEconomy, specialGoodsAllocation] using hh
  · rintro rfl
    refine ⟨specialGoods_feasible, fun y hy _ h => ?_⟩
    simpa [specialGoodsEconomy, specialGoodsAllocation] using specialGoods_feasible_bound hy h

/-- A coalition cannot allocate more than twenty units of any good to one member. -/
theorem specialGoods_coalition_bound {S : Finset (Fin 2)} {y : Fin 2 → Fin 2 → ℝ}
    (hy : ExchangeCoalitionFeasible specialGoodsEconomy S y) {h : Fin 2} (hh : h ∈ S) :
    y h h ≤ 20 := by
  have hs : y h h ≤ ∑ j ∈ S, y j h :=
    Finset.single_le_sum (fun j hj => hy.1 j hj h) hh
  have hc := hy.2 h
  have hcard : S.card ≤ 2 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hsum : (∑ j ∈ S, specialGoodsEconomy.endowment j h) ≤ 20 := by
    simp only [specialGoodsEconomy, Finset.sum_const, nsmul_eq_mul]
    have hn : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  exact hs.trans (hc.trans hsum)

/-- The complete core answer to Problem 14.1(b), without a no-disposal restriction. -/
theorem problem_14_1b_core (x : Fin 2 → Fin 2 → ℝ) :
    ExchangeCore specialGoodsEconomy x ↔ x = specialGoodsAllocation := by
  constructor
  · intro hx
    exact (specialGoods_efficient_iff x).mp (exchangeCore_efficient hx)
  · rintro rfl
    refine ⟨specialGoods_feasible, fun S _ y hy _ h hh => ?_⟩
    simpa [specialGoodsEconomy, specialGoodsAllocation] using specialGoods_coalition_bound hy hh

/-- Each household strictly desires its indexed good on the full nonnegative orthant. -/
theorem specialGoods_desirable (h : Fin 2) :
    StrictlyDesirableGood (specialGoodsEconomy.consumption h)
      (specialGoodsEconomy.utility h) h := by
  intro y hy t ht
  constructor
  · intro j
    change 0 ≤ y j + t * (Pi.single h (1 : ℝ) : Fin 2 → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht.le (by by_cases hj : j = h <;> simp [hj]))
  · simpa [specialGoodsEconomy] using lt_add_of_pos_right (y h) ht

/-- The literal economy's equilibrium prices are strictly positive in both goods. -/
theorem specialGoods_prices_positive {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : ∀ i, 0 < p i :=
  fun i => proposition_14_5_part1 he (specialGoods_desirable i)

/-- At an equilibrium each consumer spends all wealth on her one desired good. -/
theorem specialGoods_demand_value {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) (h : Fin 2) :
    p h * x h h = 10 * (p 0 + p 1) := by
  have hp := specialGoods_prices_positive he
  let w := 10 * (p 0 + p 1)
  have hw : 0 < w := mul_pos (by norm_num) (add_pos (hp 0) (hp 1))
  let y : Fin 2 → ℝ := Pi.single h (w / p h)
  have hy : y ∈ specialGoodsEconomy.consumption h := by
    intro i
    dsimp [y]
    by_cases hi : i = h
    · subst i; simpa using (div_pos hw (hp h)).le
    · simp [hi]
  have hwealth : wealth specialGoodsEconomy p z h = w := by
    simp [wealth, specialGoodsEconomy, dotProduct, Fin.sum_univ_two, w]
    ring
  have hb : p ⬝ᵥ y ≤ wealth specialGoodsEconomy p z h := by
    rw [hwealth]
    dsimp [y]
    rw [dotProduct_single, mul_div_cancel₀ _ (hp h).ne']
  have ho := he.consumer_optimal h y hy hb
  change y h ≤ x h h at ho
  simp only [y, Pi.single_eq_same] at ho
  have hlow : w ≤ p h * x h h := by
    have hh := (div_le_iff₀ (hp h)).mp ho
    nlinarith
  have hbudget := he.budget h
  rw [hwealth] at hbudget
  have hupper : p h * x h h ≤ p ⬝ᵥ x h :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i).le (he.consumption_mem h i))
      (Finset.mem_univ h)
  exact le_antisymm (hupper.trans hbudget) hlow

/-- Market clearing forces the two prices to coincide. -/
theorem specialGoods_prices_equal {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : p 0 = p 1 := by
  have hp := specialGoods_prices_positive he
  have h0 := specialGoods_demand_value he 0
  have h1 := specialGoods_demand_value he 1
  have hb0 := specialGoods_feasible_bound he.sociallyFeasible 0
  have hb1 := specialGoods_feasible_bound he.sociallyFeasible 1
  have hm0 := mul_le_mul_of_nonneg_left hb0 (hp 0).le
  have hm1 := mul_le_mul_of_nonneg_left hb1 (hp 1).le
  linarith

/-- Every equilibrium allocation is the southeast corner. -/
theorem specialGoods_equilibrium_allocation {p x z}
    (he : WalrasianEquilibrium specialGoodsEconomy p x z) : x = specialGoodsAllocation := by
  have hp := specialGoods_prices_positive he
  have heq := specialGoods_prices_equal he
  apply specialGoods_allocation_of_diagonal he.sociallyFeasible
  intro h
  have hd := specialGoods_demand_value he h
  have hc : p 0 = p h := by fin_cases h <;> simp [heq]
  rw [← heq, hc] at hd
  have hh : p h * x h h = p h * 20 := by linarith
  exact (mul_left_cancel₀ (hp h).ne' hh)

/-- The complete equilibrium characterization for the literal special-good economy. -/
theorem problem_14_1b_equilibrium (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium specialGoodsEconomy p x z ↔
      0 < p 0 ∧ p 1 = p 0 ∧ x = specialGoodsAllocation := by
  constructor
  · intro he
    exact ⟨specialGoods_prices_positive he 0, (specialGoods_prices_equal he).symm,
      specialGoods_equilibrium_allocation he⟩
  · rintro ⟨hp, heq, rfl⟩
    refine ⟨specialGoods_feasible.1, ?_, ?_, (fun f => nomatch f),
      (fun f => nomatch f), ?_⟩
    · intro h
      fin_cases h <;> simp [wealth, specialGoodsEconomy, specialGoodsAllocation,
        dotProduct, Fin.sum_univ_two, heq] <;> linarith
    · intro h y hy hb
      change y h ≤ specialGoodsAllocation h h
      simp only [specialGoodsAllocation, ite_true]
      have hbudget : p 0 * (y 0 + y 1) ≤ 20 * p 0 := by
        simp only [wealth, specialGoodsEconomy, dotProduct, Fin.sum_univ_two] at hb
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, heq] at hb
        nlinarith
      have hsum : y 0 + y 1 ≤ 20 := by nlinarith
      have hn0 : 0 ≤ y 0 := hy 0
      have hn1 : 0 ≤ y 1 := hy 1
      fin_cases h
      · change y 0 ≤ 20
        linarith
      · change y 1 ≤ 20
        linarith
    · intro i
      fin_cases i <;> norm_num [specialGoodsAllocation, specialGoodsEconomy, Fin.sum_univ_two]

end Kreps.GeneralEquilibrium
