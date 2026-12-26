/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Basics
import TopkisSupermodularFunctions.IncreasingDifferences
import TopkisSupermodularFunctions.LogSupermodular
import TopkisSupermodularGames.GameTools

/-!
# The pricing game with substitute products

Topkis, *Supermodularity and Complementarity*, Section 4.4.1 (pp. 196-197).

Firm `i` sets the price `xᵢ`, the demand for its product is `Dᵢ(x)`, the unit cost is `tᵢ`, and the
payoff is `(xᵢ - tᵢ) Dᵢ(x)`. The set `S ⊆ ℝⁿ` of feasible price vectors is a compact sublattice, not
necessarily a product. `priceRange S i` is the set `Sᵢ` of the prices of firm `i` in `S`.

* `claim_4_4_1_supermodular`: the game is supermodular if each `Dᵢ` is increasing in `xⱼ` and has
  increasing differences in `(xᵢ, xⱼ)` for `j ≠ i`. The conditions are imposed on `×ᵢ Sᵢ`; it is not
  enough to impose them on `S` (`claim_4_4_1_feasible_only_false`).
* `claim_4_4_1_log_supermodular`, `claim_4_4_1_log_parametric`: the log transformation and the
  effect of the unit costs.
* Existence of equilibrium points needs demand that is upper semicontinuous in the own price, which
  the book does not mention.

The entry of firms is in the module `GamePricingEntry`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*}

/-- The payoff function of firm `i` (Topkis, p. 196): `(xᵢ - tᵢ) Dᵢ(x)`. -/
def pricingPayoff (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  (x i - t i) * D i x

/-- **Pricing game with substitute products** (Topkis, p. 196). -/
abbrev pricingGame (S : Set (ι → ℝ)) (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) : Game ι fun _ => ℝ :=
  ⟨S, pricingPayoff D t⟩

/-- The set `Sᵢ` of the prices of firm `i` in a set `S` of price vectors. -/
def priceRange (S : Set (ι → ℝ)) (i : ι) : Set ℝ := (fun x => x i) '' S

/-- A price vector in `S` is in `×ᵢ Sᵢ`. -/
theorem mem_priceRange {S : Set (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ S) :
    x ∈ Set.univ.pi (priceRange S) := fun _ _ => ⟨x, hx, rfl⟩

variable [DecidableEq ι]

/-- For `a ≥ t` on the prices, the payoff `(yᵢ - tᵢ) Dᵢ(yᵢ, x₋ᵢ)` has increasing differences in
`(yᵢ, x₋ᵢ)` on `×ᵢ Tᵢ` (Topkis, p. 196). -/
theorem claim_4_4_1_increasing_differences [Finite ι] {T : ι → Set ℝ} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} {i : ι} (ht : ∀ a ∈ T i, t i ≤ a) (hm : IncreasingInOthers T (D i) i)
    (hd : IncreasingDiffPairs T (D i) i) : IncreasingDiffOthers T (pricingPayoff D t i) i := by
  intro a ha b hb hab x hx z hz hxz
  have h1 := pairwise_increasingDiff hd a ha b hb hab x hx z hz hxz
  have h2 := increasingInOthers_le hm ha hx hz hxz
  simp only [pricingPayoff, Function.update_self]
  have h3 := ht a ha
  nlinarith [mul_nonneg (sub_nonneg.2 (h3.trans hab)) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2)]

/-- A game with prices as strategies is supermodular if `S` is a sublattice and the payoffs have
increasing differences on `×ᵢ Sᵢ`. -/
theorem priceGame_supermodular {S : Set (ι → ℝ)} {f : ι → (ι → ℝ) → ℝ} (hS : IsSublattice S)
    (hd : ∀ i, IncreasingDiffOthers (priceRange S) (f i) i) :
    (Game.mk (X := fun _ : ι => ℝ) S f).IsSupermodular := by
  refine ⟨hS, fun _ _ _ => (example_2_6_2_a _ _).1, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
  simp only [he, he']
  exact hd i a ha b hb hab x' (mem_priceRange hx') z' (mem_priceRange hz')
    fun j hj => by rw [hx1 j hj, hz1 j hj]; exact hxz j hj

/-- **Pricing game** (Topkis, p. 196): let `S` be a sublattice of `×ᵢ [tᵢ, ∞)`, and for all distinct
firms `i` and `j` let `Dᵢ(x)` be increasing in `xⱼ` and have increasing differences in `(xᵢ, xⱼ)`,
on `×ᵢ Sᵢ`. Then the game is supermodular. -/
theorem claim_4_4_1_supermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i) : (pricingGame S D t).IsSupermodular :=
  priceGame_supermodular hS fun i => claim_4_4_1_increasing_differences
    (by rintro _ ⟨x, hx, rfl⟩; exact ht x hx i) (hm i) (hd i)

/-- The payoffs are upper semicontinuous in the own price if the demands are. -/
theorem pricingPayoff_usc {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    ∀ i, ∀ x ∈ (pricingGame S D t).others i,
      UpperSemicontinuousOn (fun y => pricingPayoff D t i (Function.update x i y))
        ((pricingGame S D t).feasible i x) := by
  intro i x hx
  obtain ⟨x', hx', hx1, he⟩ := others_representative hx
  rw [Game.feasible_congr _ fun j hj => (hx1 j hj).symm]
  simp only [he, pricingPayoff, Function.update_self]
  refine usc_mul (by fun_prop) (fun y hy => ?_) (hu i x' hx')
  have := ht _ hy i
  rw [Function.update_self] at this
  linarith

/-- The pricing game has a greatest and a least equilibrium point if `S` is also nonempty and
compact and each demand is upper semicontinuous in the own price. -/
theorem claim_4_4_1_equilibria [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S) (ht : ∀ x ∈ S, ∀ i, t i ≤ x i)
    (hm : ∀ i, IncreasingInOthers (priceRange S) (D i) i)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (D i) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    (pricingGame S D t).HasExtremeEquilibria :=
  (theorem_4_2_1 (claim_4_4_1_supermodular hS ht hm hd) hne hc (pricingPayoff_usc ht hu)).2.2

/-! ### Remarks on the conditions -/

omit [DecidableEq ι] in
/-- Upper and lower bounds on the prices and on the differences between the prices of two products
define a compact sublattice of `ℝⁿ` (Topkis, p. 196, with Example 2.2.7(b)). -/
theorem claim_4_4_1_price_constraints (l u : ι → ℝ) (c : ι → ι → ℝ) :
    IsSublattice {x : ι → ℝ | (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∀ i j, x i - x j ≤ c i j} ∧
      IsCompact {x : ι → ℝ | (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∀ i j, x i - x j ≤ c i j} := by
  refine ⟨⟨fun p hp q hq => ⟨fun i => ⟨le_sup_of_le_left (hp.1 i).1, sup_le (hp.1 i).2 (hq.1 i).2⟩,
    fun i j => ?_⟩, fun p hp q hq => ⟨fun i => ⟨le_inf (hp.1 i).1 (hq.1 i).1,
    inf_le_of_left_le (hp.1 i).2⟩, fun i j => ?_⟩⟩, ?_⟩
  · have h1 : p i ≤ max (p j) (q j) + c i j := by
      linarith [hp.2 i j, le_max_left (p j) (q j)]
    have h2 : q i ≤ max (p j) (q j) + c i j := by
      linarith [hq.2 i j, le_max_right (p j) (q j)]
    have : max (p i) (q i) ≤ max (p j) (q j) + c i j := max_le h1 h2
    change max (p i) (q i) - max (p j) (q j) ≤ c i j
    linarith
  · have h1 : min (p i) (q i) - c i j ≤ p j := by linarith [hp.2 i j, min_le_left (p i) (q i)]
    have h2 : min (p i) (q i) - c i j ≤ q j := by linarith [hq.2 i j, min_le_right (p i) (q i)]
    have : min (p i) (q i) - c i j ≤ min (p j) (q j) := le_min h1 h2
    change min (p i) (q i) - min (p j) (q j) ≤ c i j
    linarith
  · refine (isCompact_univ_pi fun i => isCompact_Icc (a := l i) (b := u i)).of_isClosed_subset ?_
      fun x hx i _ => hx.1 i
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => ?_).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    · exact isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const

/-- A demand function that is a separable function of `x` has increasing differences in `(xᵢ, xⱼ)`
(Topkis, p. 197). -/
theorem claim_4_4_1_separable [Fintype ι] {F : (ι → ℝ) → ℝ} (hF : SeparableOn F Set.univ)
    (T : ι → Set ℝ) (i : ι) : IncreasingDiffPairs T F i := by
  intro j hj w _ a b s u hab hsu _ _ _ _
  obtain ⟨g, hg⟩ := hF
  have h := theorem_2_6_1 (valuationOn_sum_apply g Set.univ).1 hj.symm w hab hsu trivial trivial
    trivial trivial
  simpa only [hg _ trivial] using h

/-- Demand that is affine in the prices, `Dᵢ(x) = αᵢ + βᵢ xᵢ + ∑_{j ≠ i} γᵢⱼ xⱼ` with `γᵢⱼ ≥ 0`,
satisfies the conditions, whatever the sign of `βᵢ`. So the conditions do not exclude a demand that
increases with the own price (Topkis, p. 197). -/
theorem claim_4_4_1_affine [Fintype ι] (α β : ι → ℝ) {γ : ι → ι → ℝ} (hγ : ∀ i j, 0 ≤ γ i j)
    (T : ι → Set ℝ) (i : ι) :
    let D : (ι → ℝ) → ℝ := fun x => α i + β i * x i + ∑ j ∈ Finset.univ.erase i, γ i j * x j
    IncreasingInOthers T D i ∧ IncreasingDiffPairs T D i ∧ Continuous D := by
  intro D
  refine ⟨fun j hj w _ c _ d _ hcd => ?_, fun j hj w _ a b s u _ _ _ _ _ _ => ?_, by fun_prop⟩
  · have h1 : ∀ k, γ i k * Function.update w j c k ≤ γ i k * Function.update w j d k := fun k =>
      mul_le_mul_of_nonneg_left (update_le_update_iff.2 ⟨hcd, fun _ _ => le_rfl⟩ k) (hγ i k)
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase i) => h1 k
    simp only [D, Function.update_of_ne hj.symm]
    linarith
  · have h1 : ∀ a c, ∑ k ∈ Finset.univ.erase i,
        γ i k * Function.update (Function.update w i a) j c k =
        ∑ k ∈ Finset.univ.erase i, γ i k * Function.update w j c k := fun a c =>
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_comm hj.symm, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp only [D, h1, Function.update_of_ne hj.symm, Function.update_self]
    linarith

/-- An instance of the pricing game: two firms, prices in `[1, 4]` that differ by at most `2`, unit
costs `1` and demands `10 - 2 xᵢ + xⱼ`. The set `S` is not a product. -/
theorem claim_4_4_1_instance :
    let S : Set (Fin 2 → ℝ) := {x | (∀ i, 1 ≤ x i ∧ x i ≤ 4) ∧ ∀ i j, x i - x j ≤ 2}
    let D : Fin 2 → (Fin 2 → ℝ) → ℝ :=
      fun i x => 10 + -2 * x i + ∑ j ∈ Finset.univ.erase i, 1 * x j
    (pricingGame S D fun _ => 1).IsSupermodular ∧
      (pricingGame S D fun _ => 1).HasExtremeEquilibria ∧
      ¬ (pricingGame S D fun _ => 1).IsProduct := by
  intro S D
  have hS := claim_4_4_1_price_constraints (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 4) fun _ _ => 2
  have hD := fun i => claim_4_4_1_affine (fun _ : Fin 2 => (10 : ℝ)) (fun _ => -2)
    (γ := fun _ _ => 1) (fun _ _ => zero_le_one) (priceRange S) i
  have ht : ∀ x ∈ S, ∀ i, (1 : ℝ) ≤ x i := fun x hx i => (hx.1 i).1
  have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ S := ⟨fun _ => by norm_num, fun _ _ => by norm_num⟩
  refine ⟨claim_4_4_1_supermodular hS.1 ht (fun i => (hD i).1) fun i => (hD i).2.1,
    claim_4_4_1_equilibria hS.1 ⟨_, h1⟩ hS.2 ht (fun i => (hD i).1) (fun i => (hD i).2.1)
    fun i x _ => ((hD i).2.2.comp (continuous_const.update i
      continuous_id)).continuousOn.upperSemicontinuousOn, fun h => ?_⟩
  have h2 : (![4, 2] : Fin 2 → ℝ) ∈ S :=
    ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, by
      simp only [Fin.forall_fin_two]; norm_num⟩
  have h3 : (![4, 1] : Fin 2 → ℝ) ∈ S := by
    have : (![4, 1] : Fin 2 → ℝ) ∈ (pricingGame S D fun _ => 1).S := by
      rw [h]
      intro i _
      fin_cases i
      · exact ⟨_, h2, rfl⟩
      · exact ⟨_, h1, rfl⟩
    exact this
  have := h3.2 0 1
  norm_num at this

/-- The price vectors of the example in `claim_4_4_1_feasible_only_false`: three firms, prices `2`
or `3`, and firms 2 and 3 have the same price. -/
def feasibleOnlyPrices : Set (Fin 3 → ℝ) :=
  {x | (x 0 = 2 ∨ x 0 = 3) ∧ (x 1 = 2 ∨ x 1 = 3) ∧ x 1 = x 2}

/-- The demands of the example: `D₁(x) = 1 + 4 (3 - x₁)(x₂ - 2)` and `D₂ = D₃ = 1`. -/
def feasibleOnlyDemand (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = 0 then 1 + 4 * (3 - x 0) * (x 1 - 2) else 1

/-- It is not enough to impose the two conditions on the demands at the price vectors in `S`
(Topkis, p. 196). In this example `S` is a finite sublattice, the unit costs are `1`, each `Dᵢ` is
positive on `S` and increasing on `S` in the vector of the other prices, and has increasing
differences in each pair of prices on `S`; the last condition is empty for firm 1, because the price
of firm 2 cannot change alone. The equilibrium points are `(3, 2, 2)` and `(2, 3, 3)`, so there is
no greatest one and the game is not supermodular. -/
theorem claim_4_4_1_feasible_only_false :
    IsSublattice feasibleOnlyPrices ∧ feasibleOnlyPrices.Finite ∧
    (∀ x ∈ feasibleOnlyPrices, ∀ i, 1 ≤ x i ∧ 0 < feasibleOnlyDemand i x) ∧
    (∀ i, ∀ x ∈ feasibleOnlyPrices, ∀ z ∈ feasibleOnlyPrices, x i = z i → x ≤ z →
      feasibleOnlyDemand i x ≤ feasibleOnlyDemand i z) ∧
    (∀ i, IncreasingDiffPiOn (feasibleOnlyDemand i) feasibleOnlyPrices) ∧
    {x | (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x} =
      {![3, 2, 2], ![2, 3, 3]} ∧
    ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).HasExtremeEquilibria ∧
    ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsSupermodular := by
  have hS : IsSublattice feasibleOnlyPrices := by
    refine ⟨fun p hp q hq => ⟨?_, ?_, ?_⟩, fun p hp q hq => ⟨?_, ?_, ?_⟩⟩
    · rcases hp.1 with h | h <;> rcases hq.1 with k | k <;> norm_num [h, k]
    · rcases hp.2.1 with h | h <;> rcases hq.2.1 with k | k <;> norm_num [h, k]
    · simp [hp.2.2, hq.2.2]
    · rcases hp.1 with h | h <;> rcases hq.1 with k | k <;> norm_num [h, k]
    · rcases hp.2.1 with h | h <;> rcases hq.2.1 with k | k <;> norm_num [h, k]
    · simp [hp.2.2, hq.2.2]
  have hext : ∀ (x : Fin 3 → ℝ) (a b c : ℝ), x 0 = a → x 1 = b → x 2 = c → x = ![a, b, c] := by
    rintro x a b c rfl rfl rfl
    funext i
    fin_cases i <;> rfl
  have hfin : feasibleOnlyPrices.Finite := by
    refine (Set.toFinite {![2, 2, 2], ![2, 3, 3], ![3, 2, 2], ![3, 3, 3]}).subset fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hx
    rcases h1 with h | h <;> rcases h2 with k | k <;> rw [k] at h3 <;>
      simp [hext x _ _ _ h k h3.symm]
  have hE : {x | (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x} =
      {![3, 2, 2], ![2, 3, 3]} := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      have h4 := h 0 (5 - x 0) ⟨by rcases h1 with k | k <;> norm_num [k], by simpa using h2,
        by simpa using h3⟩
      simp only [pricingPayoff, feasibleOnlyDemand, ↓reduceIte, Function.update_self, ne_eq,
        one_ne_zero, not_false_eq_true, Function.update_of_ne] at h4
      rcases h1 with h | h <;> rcases h2 with k | k <;> rw [k] at h3 <;>
        rw [h, k] at h4 <;> norm_num at h4
      · exact Or.inr (hext x _ _ _ h k h3.symm)
      · exact Or.inl (hext x _ _ _ h k h3.symm)
    · have key : ∀ x ∈ feasibleOnlyPrices,
          (∀ y, y = 2 ∨ y = 3 → (y - 1) * (1 + 4 * (3 - y) * (x 1 - 2)) ≤
            (x 0 - 1) * (1 + 4 * (3 - x 0) * (x 1 - 2))) →
          (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ => 1).IsEquilibrium x := by
        intro x hx h
        refine ⟨hx, fun i y hy => ?_⟩
        obtain ⟨k1, -, k3⟩ := hy
        fin_cases i
        · simpa [pricingPayoff, feasibleOnlyDemand] using h y (by simpa using k1)
        · have : y = x 1 := by simpa [hx.2.2] using k3
          subst this
          simp
        · have : y = x 2 := by simpa [hx.2.2] using k3.symm
          subst this
          simp
      rintro (rfl | rfl)
      · refine key _ ⟨by simp, by simp, by simp⟩ fun y hy => ?_
        rcases hy with rfl | rfl <;> norm_num
      · refine key _ ⟨by simp, by simp, by simp⟩ fun y hy => ?_
        rcases hy with rfl | rfl <;> norm_num
  have hno : ¬ (pricingGame feasibleOnlyPrices feasibleOnlyDemand fun _ =>
      1).HasExtremeEquilibria := by
    rintro ⟨⟨g, hg⟩, -⟩
    rw [hE] at hg
    have h1 := hg.2 (Or.inl rfl)
    have h2 := hg.2 (Or.inr rfl)
    rcases hg.1 with h | h
    · rw [h] at h2
      have := h2 1
      norm_num at this
    · rw [h] at h1
      have := h1 0
      norm_num at this
  refine ⟨hS, hfin, ?_, ?_, ?_, hE, hno, fun h => hno
    (theorem_4_2_1_finite h ⟨![2, 2, 2], by simp, by simp, by simp⟩ hfin).2.2⟩
  · rintro x ⟨h1, h2, h3⟩ i
    refine ⟨?_, ?_⟩
    · fin_cases i
      · rcases h1 with h | h <;> norm_num [h]
      · rcases h2 with h | h <;> norm_num [h]
      · rcases h2 with h | h <;> rw [h] at h3 <;> norm_num [← h3]
    · rcases h1 with h | h <;> rcases h2 with k | k <;>
        by_cases hi : i = 0 <;> norm_num [feasibleOnlyDemand, h, k, hi]
  · intro i x hx z hz hxz hle
    by_cases hi : i = 0
    · subst hi
      have h1 := hle 1
      simp only [feasibleOnlyDemand, ↓reduceIte, hxz]
      have h2 : 0 ≤ 3 - z 0 := by rcases hz.1 with h | h <;> norm_num [h]
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
    · simp [feasibleOnlyDemand, hi]
  · intro i j k hjk w a b s u hab hsu h1 h2 h3 h4
    by_cases hi : i = 0
    · subst hi
      -- a change of the price of firm 2 or of firm 3 alone leaves `S`
      have key : a = b ∨ s = u := by
        fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk
        · have k1 : s = w 2 := by simpa using h1.2.2
          have k3 : u = w 2 := by simpa using h3.2.2
          exact Or.inr (by linarith)
        · have k1 : w 1 = s := by simpa using h1.2.2
          have k3 : w 1 = u := by simpa using h3.2.2
          exact Or.inr (by linarith)
        · have k1 : a = w 2 := by simpa using h1.2.2
          have k2 : b = w 2 := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : a = s := by simpa using h1.2.2
          have k2 : b = s := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : w 1 = a := by simpa using h1.2.2
          have k2 : w 1 = b := by simpa using h2.2.2
          exact Or.inl (by linarith)
        · have k1 : s = a := by simpa using h1.2.2
          have k2 : s = b := by simpa using h2.2.2
          exact Or.inl (by linarith)
      rcases key with rfl | rfl <;> simp
    · simp [feasibleOnlyDemand, hi]

/-! ### The log transformation -/

/-- The game with the transformed payoffs `log fᵢ(x)` (Topkis, p. 197). -/
noncomputable abbrev logPricingGame (S : Set (ι → ℝ)) (D : ι → (ι → ℝ) → ℝ) (t : ι → ℝ) :
    Game ι fun _ => ℝ := ⟨S, fun i x => Real.log (pricingPayoff D t i x)⟩

omit [DecidableEq ι] in
/-- The formula `log fᵢ(x) = log (xᵢ - tᵢ) + log Dᵢ(x)` (Topkis, p. 197). -/
theorem claim_4_4_1_log_payoff {D : ι → (ι → ℝ) → ℝ} {t x : ι → ℝ} {i : ι} (ht : t i < x i)
    (hD : 0 < D i x) :
    Real.log (pricingPayoff D t i x) = Real.log (x i - t i) + Real.log (D i x) :=
  Real.log_mul (sub_pos.2 ht).ne' hD.ne'

/-- The log transformation does not change the equilibrium points (Topkis, p. 197). -/
theorem claim_4_4_1_log_equilibrium {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ} {t : ι → ℝ}
    (ht : ∀ x ∈ S, ∀ i, t i < x i) (hD : ∀ i, ∀ x ∈ S, 0 < D i x) (x : ι → ℝ) :
    (pricingGame S D t).IsEquilibrium x ↔ (logPricingGame S D t).IsEquilibrium x :=
  equilibrium_transform (G := pricingGame S D t) (H := logPricingGame S D t) rfl
    (fun i p hp q hq => (Real.log_le_log_iff
    (mul_pos (sub_pos.2 (ht p hp i)) (hD i p hp))
    (mul_pos (sub_pos.2 (ht q hq i)) (hD i q hq))).symm) x

/-- The function `log (y - t)` has increasing differences in `(y, t)` for `t < y`
(Lemma 2.6.2(b)). -/
theorem log_sub_increasingDiff {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) (hta : t < a) :
    Real.log (b - s) - Real.log (a - s) ≤ Real.log (b - t) - Real.log (a - t) := by
  have h1 : 0 < a - t := by linarith
  have h2 : 0 < a - s := by linarith
  have h3 : 0 < b - t := by linarith
  have h4 : 0 < b - s := by linarith
  rw [← Real.log_div h4.ne' h2.ne', ← Real.log_div h3.ne' h1.ne']
  refine Real.log_le_log (div_pos h4 h2) ?_
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hst)]

/-- **Pricing game with log demand** (Topkis, p. 197): let `S` be a sublattice of `×ᵢ (tᵢ, ∞)`, and
for all distinct firms `i` and `j` let `Dᵢ(x)` be positive and let `log Dᵢ(x)` have increasing
differences in `(xᵢ, xⱼ)`, on `×ᵢ Sᵢ`. Then the game with the transformed payoffs is supermodular.
The demand need not be increasing in the prices of the other firms. -/
theorem claim_4_4_1_log_supermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i < x i)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i) :
    (logPricingGame S D t).IsSupermodular := by
  refine priceGame_supermodular hS fun i a ha b hb hab x hx z hz hxz => ?_
  have h1 := pairwise_increasingDiff (hd i) a ha b hb hab x hx z hz hxz
  have ht' : ∀ c ∈ priceRange S i, t i < c := by rintro _ ⟨y, hy, rfl⟩; exact ht y hy i
  have key : ∀ w ∈ Set.univ.pi (priceRange S), ∀ c ∈ priceRange S i,
      Real.log (pricingPayoff D t i (Function.update w i c)) =
        Real.log (c - t i) + Real.log (D i (Function.update w i c)) := fun w hw c hc => by
    have := claim_4_4_1_log_payoff (D := D) (t := t) (x := Function.update w i c) (i := i)
      (by simpa using ht' c hc) (hD i _ (box_update hw hc))
    simpa using this
  simp only [key x hx a ha, key x hx b hb, key z hz a ha, key z hz b hb]
  linarith

/-- The pricing game itself is then a quasisupermodular game. -/
theorem claim_4_4_1_log_quasisupermodular [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    {t : ι → ℝ} (hS : IsSublattice S) (ht : ∀ x ∈ S, ∀ i, t i < x i)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i) :
    (pricingGame S D t).IsQuasisupermodular := by
  refine ⟨hS, fun _ _ _ => lemma_2_6_5_a _ _, fun i a ha b hb hab x hx z hz hxz => ?_⟩
  have h1 := (claim_4_4_1_log_supermodular hS ht hD hd).increasingDiff i a ha b hb hab x hx z hz hxz
  have hpos : ∀ w ∈ (pricingGame S D t).others i, ∀ c ∈ priceRange S i,
      0 < pricingPayoff D t i (Function.update w i c) := by
    intro w hw c hc
    obtain ⟨w', hw', -, he⟩ := others_representative hw
    rw [he]
    refine mul_pos ?_ (hD i _ (box_update (mem_priceRange hw') hc))
    obtain ⟨y, hy, rfl⟩ := hc
    simpa using ht y hy i
  have l1 := hpos x hx a ha
  have l2 := hpos x hx b hb
  have l3 := hpos z hz a ha
  have l4 := hpos z hz b hb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (Real.log_le_log_iff l3 l4).1 ?_
    have := (Real.log_le_log_iff l1 l2).2 h
    simp only at h1
    linarith
  · refine (Real.log_lt_log_iff l3 l4).1 ?_
    have := (Real.log_lt_log_iff l1 l2).2 h
    simp only at h1
    linarith

/-- **The effect of the unit costs** (Topkis, p. 197): under the conditions of
`claim_4_4_1_log_supermodular` for each cost vector `t` with `S ⊆ ×ᵢ (tᵢ, ∞)`, and with `S` nonempty
and compact and demand upper semicontinuous in the own price, the greatest (least) equilibrium point
exists and increases with `t`, for the transformed payoffs and for the payoffs of the pricing
game. -/
theorem claim_4_4_1_log_parametric [Finite ι] {S : Set (ι → ℝ)} {D : ι → (ι → ℝ) → ℝ}
    (hS : IsSublattice S) (hne : S.Nonempty) (hc : IsCompact S)
    (hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x)
    (hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i)
    (hu : ∀ i, ∀ x ∈ S, UpperSemicontinuousOn (fun y => D i (Function.update x i y))
      {y | Function.update x i y ∈ S}) :
    (EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      logPricingGame S D t.1) ∧
    EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} => pricingGame S D t.1 := by
  have h1 : EquilibriaMonotone fun t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      logPricingGame S D t.1 := by
    refine theorem_4_2_2_common (fun t => claim_4_4_1_log_supermodular hS t.2 hD hd) hne hc
      (fun t i x hx => usc_log (fun y hy => ?_)
        (pricingPayoff_usc (fun x hx i => (t.2 x hx i).le) hu i x hx)) ?_
    · exact mul_pos (sub_pos.2 (t.2 _ hy i)) (hD i _ (mem_priceRange hy))
    · intro t i x hx a b s u hab hsu ha hb _ _
      obtain ⟨x', hx', -, he⟩ := others_representative hx
      have key : ∀ (r : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i}), ∀ c ∈ priceRange S i,
          Real.log (pricingPayoff D r.1 i (Function.update x i c)) =
            Real.log (c - r.1 i) + Real.log (D i (Function.update x i c)) := by
        rintro r _ ⟨y, hy, rfl⟩
        have := claim_4_4_1_log_payoff (D := D) (t := r.1) (x := Function.update x i (y i)) (i := i)
          (by simpa using r.2 y hy i)
          (hD i _ (by rw [he]; exact box_update (mem_priceRange hx') ⟨y, hy, rfl⟩))
        simpa using this
      have h2 : u.1 i < a := by obtain ⟨y, hy, rfl⟩ := ha.1; exact u.2 y hy i
      have h3 := log_sub_increasingDiff hab (hsu i) h2
      simp only [key s a ha.1, key s b hb.1, key u a ha.1, key u b hb.1]
      linarith
  refine ⟨h1, ?_⟩
  have h2 : ∀ t : {t : ι → ℝ // ∀ x ∈ S, ∀ i, t i < x i},
      {x | (pricingGame S D t.1).IsEquilibrium x} =
        {x | (logPricingGame S D t.1).IsEquilibrium x} :=
    fun t => Set.ext fun x =>
      claim_4_4_1_log_equilibrium t.2 (fun i x hx => hD i x (mem_priceRange hx)) x
  simpa only [EquilibriaMonotone, Game.HasExtremeEquilibria, h2] using h1

/-- For a demand that is differentiable in the own price, `log Dᵢ(x)` has increasing differences in
`(xᵢ, xⱼ)` for each `j ≠ i` if and only if the price elasticity of the demand of firm `i` is a
decreasing function of the price of each other firm (Topkis, p. 197, with Example 2.6.11). The
prices of firm `i` form a convex set of positive numbers with an interior point. -/
theorem claim_4_4_1_elasticity {T : ι → Set ℝ} {D : (ι → ℝ) → ℝ} {i : ι}
    (hT : Convex ℝ (T i)) (hne : (interior (T i)).Nonempty) (hpos : ∀ p ∈ T i, 0 < p)
    (hD : ∀ x ∈ Set.univ.pi T, 0 < D x)
    (hdiff : ∀ x ∈ Set.univ.pi T,
      DifferentiableAt ℝ (fun p => D (Function.update x i p)) (x i)) :
    IncreasingDiffPairs T (fun x => Real.log (D x)) i ↔
      ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, ∀ p ∈ T i, AntitoneOn
        (priceElasticity (fun p c => D (Function.update (Function.update w i p) j c)) p) (T j) := by
  refine forall₂_congr fun j hj => forall₂_congr fun w hw => ?_
  refine (example_2_6_11 (f := fun p c => D (Function.update (Function.update w i p) j c)) hT hne
    hpos (fun p hp c hc => hD _ (box_update (box_update hw hp) hc)) fun p hp c hc => ?_).symm
  have h1 := hdiff _ (box_update (box_update hw hp) hc)
  rw [Function.update_of_ne hj.symm, Function.update_self] at h1
  have h2 : ∀ q, Function.update (Function.update (Function.update w i p) j c) i q =
      Function.update (Function.update w i q) j c := fun q => by
    rw [Function.update_comm hj, Function.update_idem]
  simpa only [h2] using h1

/-- An instance of the log transformation: two firms, prices in `[1, 2]`, and the demands
`exp (-xᵢ + xᵢ xⱼ / 4)`; the unit costs are the vectors with components below `1`. -/
theorem claim_4_4_1_log_instance :
    let S : Set (Fin 2 → ℝ) := {x | ∀ i, 1 ≤ x i ∧ x i ≤ 2}
    let D : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x => Real.exp (-x i + x i * x (1 - i) / 4)
    (∀ t : Fin 2 → ℝ, (∀ i, t i < 1) → (logPricingGame S D t).IsSupermodular) ∧
    EquilibriaMonotone fun t : {t : Fin 2 → ℝ // ∀ x ∈ S, ∀ i, t i < x i} =>
      pricingGame S D t.1 := by
  intro S D
  have hS : IsSublattice S := ⟨fun p hp q hq i =>
      ⟨le_sup_of_le_left (hp i).1, sup_le (hp i).2 (hq i).2⟩, fun p hp q hq i =>
      ⟨le_inf (hp i).1 (hq i).1, inf_le_of_left_le (hp i).2⟩⟩
  have hD : ∀ i, ∀ x ∈ Set.univ.pi (priceRange S), 0 < D i x := fun i x _ => Real.exp_pos _
  have hd : ∀ i, IncreasingDiffPairs (priceRange S) (fun x => Real.log (D i x)) i := by
    intro i j hj w _ a b s u hab hsu _ _ _ _
    have h : (1 - i : Fin 2) = j := by
      fin_cases i <;> fin_cases j <;> simp_all
    subst h
    simp only [D, Real.log_exp, Function.update_self, Function.update_of_ne hj.symm]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hsu)]
  have hc : IsCompact S := by
    have : S = Set.univ.pi fun _ => Set.Icc 1 2 := by
      ext x
      exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨fun t ht => claim_4_4_1_log_supermodular hS
    (fun x hx i => (ht i).trans_le (hx i).1) hD hd, (claim_4_4_1_log_parametric hS
    ⟨fun _ => 1, fun _ => by norm_num⟩ hc hD hd fun i x _ => ?_).2⟩
  have h1 : Continuous fun y => D i (Function.update x i y) := by
    have : Continuous (D i) := by fun_prop
    exact this.comp (continuous_const.update i continuous_id)
  exact h1.continuousOn.upperSemicontinuousOn

end Topkis.SupermodularGames
