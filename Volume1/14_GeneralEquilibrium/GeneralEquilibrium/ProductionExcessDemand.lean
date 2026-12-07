/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ProductionSupply
import GeneralEquilibrium.ProductionAggregationTopology

/-!
# Aggregate excess demand with firms and distributed profits

Kreps I, pp. 346–347. Households use the endogenous wealth of Definition 14.2:
endowment value plus distributed maximized profits. The signed Minkowski sum
subtracts optimal firm netputs. All optimizers, continuity, local compact bounds,
convexity, homogeneity and Walras law are derived from primitive assumptions.
Nonpositive aggregate excess demand is equivalent to the existing equilibrium
definition. Consumer definitions are attributed local copies of Chapter 3;
finite-product/image topology is copied from Chapter 13.

Zero production is an explicit sufficient budget-viability hypothesis. No
strictly positive income is required: the proof includes zero endowments and
zero wealth. This theorem concerns positive prices; it does not extend the
recession-based existence of supply to prices on the boundary of the simplex.
-/

namespace Kreps.GeneralEquilibrium
open Consumer Filter Topology
open scoped NNReal
variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Primitive sufficient hypotheses for production excess demand on the positive-price domain.
Zero production ensures nonnegative household wealth; this assumption is explicit. -/
structure ProductionAggregationHyp (E : Economy H F k) : Prop where
  consumption_orthant : ∀ h, E.consumption h = Set.Ici 0
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  utility_insatiable : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)
  production_closed : ∀ f, IsClosed (E.production f)
  production_convex : ∀ f, Convex ℝ (E.production f)
  production_zero : ∀ f, 0 ∈ E.production f
  production_recession : ∀ f, Production.RecessionProperty (E.production f)

/-- Household wealth includes endowment value and ownership shares of maximized firm profits. -/
noncomputable def profitWealth (E : Economy H F k) (p : Fin k → ℝ) (h : H) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * Production.profit (E.production f) p

/-- The full optimizing household correspondence at profit-funded wealth. -/
def householdChoice (E : Economy H F k) (p : Fin k → ℝ) (h : H) : Set (Fin k → ℝ) :=
  {x | x ∈ E.consumption h ∧ p ⬝ᵥ x ≤ profitWealth E p h ∧
    ∀ y ∈ E.consumption h, p ⬝ᵥ y ≤ profitWealth E p h → E.utility h y ≤ E.utility h x}

/-- The literal signed Minkowski aggregation on pp. 346–347: household net demands minus firms'
optimal netputs. -/
def productionExcessDemand (E : Economy H F k) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {v | ∃ x : H → Fin k → ℝ, ∃ z : F → Fin k → ℝ,
    (∀ h, x h ∈ householdChoice E p h) ∧
    (∀ f, z f ∈ Production.supply (E.production f) p) ∧
    v = (∑ h, (x h - E.endowment h)) - ∑ f, z f}

/-- Every optimal firm profile gives the wealth used in Definition 14.2. -/
theorem profitWealth_eq_wealth (E : Economy H F k) {p : Fin k → ℝ}
    {z : F → Fin k → ℝ} (hz : ∀ f, z f ∈ Production.supply (E.production f) p) (h : H) :
    profitWealth E p h = wealth E p z h := by
  simp only [profitWealth, wealth, Production.profit_eq_of_supply (hz _)]

/-- Nonnegative endowments and feasible zero production ensure affordable household budgets. -/
theorem profitWealth_nonneg {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : 0 ≤ profitWealth E p.val h := by
  have hend : 0 ≤ E.endowment h := by
    have := E.endowment_mem h
    rwa [hE.consumption_orthant] at this
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (p.property j).le (hend j)
  · apply Finset.sum_nonneg
    intro f _
    apply mul_nonneg (E.share_nonneg h f)
    obtain ⟨z, hz⟩ := Production.supply_nonempty (hE.production_closed f)
      (E.production_nonempty f) (hE.production_recession f) p
    rw [Production.profit_eq_of_supply hz]
    simpa only [dotProduct_zero] using hz.2 0 (hE.production_zero f)

/-- Profit-funded income as a nonnegative scalar for the Chapter 3 consumer problem. -/
noncomputable def householdIncome {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : ℝ≥0 := ⟨profitWealth E p.val h, profitWealth_nonneg hE p h⟩

/-- The economy's utility restricted to the same orthant subtype used in Chapter 3. -/
def householdUtility (E : Economy H F k) (h : H) (x : NonnegativeOrthant k) : ℝ :=
  E.utility h x.val

/-- Continuous primitive utilities remain continuous on the orthant subtype. -/
theorem householdUtility_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (householdUtility E h) := by
  have hc := hE.utility_continuous h
  rw [hE.consumption_orthant] at hc
  exact hc.domRestrict

/-- The native household correspondence is exactly the image of Chapter 3 Marshallian demand. -/
theorem householdChoice_eq_image {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) :
    householdChoice E p.val h = Subtype.val ''
      MarshallianDemand (householdUtility E h) p (householdIncome hE p h) := by
  ext x
  constructor
  · intro hx
    have hnon : 0 ≤ x := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hx.1
    refine ⟨⟨x, hnon⟩, ⟨hx.2.1, ?_⟩, rfl⟩
    intro y hy
    exact hx.2.2 y.val (by simpa only [hE.consumption_orthant, Set.mem_Ici] using y.property) hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa only [hE.consumption_orthant, Set.mem_Ici] using x.property, hx.1, ?_⟩
    intro y hy hb
    have hnon : 0 ≤ y := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hy
    exact hx.2 ⟨y, hnon⟩ hb

/-- Continuous utility and nonnegative profit-funded income give actual household optimizers. -/
theorem householdChoice_nonempty {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) (h : H) : (householdChoice E p.val h).Nonempty := by
  rw [householdChoice_eq_image hE]
  exact (proposition_3_1b (householdUtility_continuous hE h) p _).image _

/-- All consumer and firm optimization problems attain solutions, giving nonempty aggregate
excess demand. -/
theorem productionExcessDemand_nonempty {E : Economy H F k}
    (hE : ProductionAggregationHyp E) (p : PositivePrices k) :
    (productionExcessDemand E p.val).Nonempty := by
  choose x hx using householdChoice_nonempty hE p
  choose z hz using fun f => Production.supply_nonempty (hE.production_closed f)
    (E.production_nonempty f) (hE.production_recession f) p
  exact ⟨_, x, z, hx, hz, rfl⟩

/-- Nonpositive aggregate excess demand is equivalent to the original Walrasian equilibrium
definition, with the same endogenous wealth. -/
theorem productionExcessDemand_equilibrium {E : Economy H F k} {p : Fin k → ℝ} :
    (∃ v ∈ productionExcessDemand E p, v ≤ 0) ↔
      ∃ x z, WalrasianEquilibrium E p x z := by
  constructor
  · rintro ⟨v, ⟨x, z, hx, hz, rfl⟩, hv⟩
    refine ⟨x, z, ⟨fun h => (hx h).1, ?_, ?_, fun f => (hz f).1,
      fun f => (hz f).2, ?_⟩⟩
    · intro h
      rw [← profitWealth_eq_wealth E hz]
      exact (hx h).2.1
    · intro h y hy hb
      apply (hx h).2.2 y hy
      rwa [profitWealth_eq_wealth E hz]
    · intro j
      have hh := hv j
      simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, Pi.zero_apply] at hh
      linarith
  · rintro ⟨x, z, he⟩
    have hz : ∀ f, z f ∈ Production.supply (E.production f) p :=
      fun f => ⟨he.production_mem f, he.firm_optimal f⟩
    refine ⟨_, ⟨x, z, ?_, hz, rfl⟩, ?_⟩
    · intro h
      rw [householdChoice, Set.mem_ofPred_eq, profitWealth_eq_wealth E hz]
      exact ⟨he.consumption_mem h, he.budget h, he.consumer_optimal h⟩
    · intro j
      simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, Pi.zero_apply]
      linarith [he.clearing j]

/-- The economy's open-ball local insatiability implies the Chapter 3 closed-ball convention. -/
theorem householdUtility_insatiable {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : LocallyInsatiable (UtilityPref (householdUtility E h)) := by
  intro x ε hε
  have hx : x.val ∈ E.consumption h := by
    simpa only [hE.consumption_orthant, Set.mem_Ici] using x.property
  obtain ⟨y, hy, hd, hu⟩ := hE.utility_insatiable h x.val hx ε hε
  have hy0 : 0 ≤ y := by simpa only [hE.consumption_orthant, Set.mem_Ici] using hy
  exact ⟨⟨y, hy0⟩, hd.le, hu.le, not_le.mpr hu⟩

/-- Local insatiability forces each household to spend all profit-funded wealth. -/
theorem householdChoice_spends {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {h : H} {x : Fin k → ℝ} (hx : x ∈ householdChoice E p.val h) :
    p.val ⬝ᵥ x = profitWealth E p.val h := by
  rw [householdChoice_eq_image hE] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  exact proposition_3_1d (householdUtility_insatiable hE h) p _ hx

/-- Ownership shares summing to one distribute every firm's entire profit. -/
theorem sum_profitWealth (E : Economy H F k) (p : Fin k → ℝ) :
    (∑ h, profitWealth E p h) = (∑ h, p ⬝ᵥ E.endowment h) +
      ∑ f, Production.profit (E.production f) p := by
  simp only [profitWealth, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, E.share_sum, one_mul]

/-- Budget exhaustion and full distribution of profits give the exact aggregate Walras equality. -/
theorem productionExcessDemand_walras {E : Economy H F k}
    (hE : ProductionAggregationHyp E) (p : PositivePrices k)
    {v : Fin k → ℝ} (hv : v ∈ productionExcessDemand E p.val) : p.val ⬝ᵥ v = 0 := by
  obtain ⟨x, z, hx, hz, rfl⟩ := hv
  simp only [dotProduct_sub, dotProduct_sum, Finset.sum_sub_distrib,
    householdChoice_spends hE p (hx _), sum_profitWealth,
    Production.profit_eq_of_supply (hz _)]
  ring

/-- Quasi-concave utility makes the entire optimizing household correspondence convex. -/
theorem householdChoice_convex {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : Fin k → ℝ) (h : H) : Convex ℝ (householdChoice E p h) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hC, hq⟩ := quasiconcaveOn_iff_min_le.mp (hE.utility_quasiconcave h)
  refine ⟨hC hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤
          a * profitWealth E p h + b * profitWealth E p h :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
          (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = profitWealth E p h := by rw [← add_mul, hab, one_mul]
  · intro w hw hbw
    exact (le_min (hx.2.2 w hw hbw) (hy.2.2 w hw hbw)).trans
      (hq hx.1 hy.1 ha hb hab)

/-- Recession hypotheses imply continuous finite profits, hence continuous household wealth. -/
theorem profitWealth_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (fun p : PositivePrices k => profitWealth E p.val h) := by
  apply Continuous.add (by fun_prop)
  apply continuous_finsetSum
  intro f _
  exact (Production.profit_continuous (E.production_nonempty f)
    (hE.production_recession f)).const_mul (E.share h f)

/-- The nonnegative-income parameter varies continuously, including zero wealth. -/
theorem householdIncome_continuous {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : Continuous (fun p : PositivePrices k => householdIncome hE p h) :=
  (profitWealth_continuous hE h).subtype_mk _

/-- Chapter 3 Berge results give a sequentially closed graph and a local compact bound. -/
theorem householdChoice_topology {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (h : H) : SequentialUpper (fun p : PositivePrices k => householdChoice E p.val h) ∧
      LocalCompactBound (fun p : PositivePrices k => householdChoice E p.val h) := by
  let θ : PositivePrices k → PriceIncome k := fun p => (p, householdIncome hE p h)
  have ht : Continuous θ := continuous_id.prodMk (householdIncome_continuous hE h)
  let D := fun p : PositivePrices k =>
    MarshallianDemand (householdUtility E h) p (householdIncome hE p h)
  have hs : SequentialUpper D := by
    intro p x p₀ x₀ hp hx hm
    exact proposition_3_3b (householdUtility_continuous hE h) (θ ∘ p) x (θ p₀) x₀
      (ht.continuousAt.tendsto.comp hp) hx hm
  have hb : LocalCompactBound D := by
    intro p
    obtain ⟨K, hK, hnear⟩ := marshallianDemand_localCompactBound
      (householdUtility_continuous hE h) (θ p)
    exact ⟨K, hK, (ht.tendsto p).eventually hnear⟩
  have he : (fun p : PositivePrices k => householdChoice E p.val h) =
      fun p => Subtype.val '' D p := funext fun p => householdChoice_eq_image hE p h
  rw [he]
  exact ⟨sequentialUpper_image hs hb continuous_subtype_val,
    localCompactBound_image hb continuous_subtype_val⟩

/-- Scaling positive prices scales maximized profits and household wealth by the same factor. -/
theorem profitWealth_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) (h : H) :
    profitWealth E (a • p.val) h = a * profitWealth E p.val h := by
  simp only [profitWealth, smul_dotProduct, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Production.profit_homogeneous (Production.supply_nonempty (hE.production_closed f)
    (E.production_nonempty f) (hE.production_recession f) p) ha]
  ring

/-- The complete household demand set is homogeneous of degree zero. -/
theorem householdChoice_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) (h : H) :
    householdChoice E (a • p.val) h = householdChoice E p.val h := by
  ext x
  simp only [householdChoice, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul,
    profitWealth_scale hE p ha, mul_le_mul_iff_right₀ ha]

/-- The signed aggregate correspondence is homogeneous of degree zero. -/
theorem productionExcessDemand_scale {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) :
    productionExcessDemand E (a • p.val) = productionExcessDemand E p.val := by
  simp only [productionExcessDemand, householdChoice_scale hE p ha,
    Production.supply_homogeneous _ _ ha]

/-- Convex individual optimizing sets give a convex signed aggregate. -/
theorem productionExcessDemand_convex {E : Economy H F k} (hE : ProductionAggregationHyp E)
    (p : Fin k → ℝ) : Convex ℝ (productionExcessDemand E p) := by
  rintro v ⟨x, z, hx, hz, rfl⟩ w ⟨x', z', hx', hz', rfl⟩ a b ha hb hab
  refine ⟨a • x + b • x', a • z + b • z',
    fun h => householdChoice_convex hE p h (hx h) (hx' h) ha hb hab,
    fun f => Production.supply_convex (hE.production_convex f) p
      (hz f) (hz' f) ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  have hb1 : b = 1 - a := by linarith
  rw [hb1]
  module

/-- The finite product of household and firm optimizing correspondences. -/
def optimizingProfiles (E : Economy H F k) (p : Fin k → ℝ) :
    Set ((H → Fin k → ℝ) × (F → Fin k → ℝ)) :=
  {q | (∀ h, q.1 h ∈ householdChoice E p h) ∧
    (∀ f, q.2 f ∈ Production.supply (E.production f) p)}

/-- The signed summation map from optimizing profiles to net market demand. -/
def profileNetDemand (E : Economy H F k)
    (q : (H → Fin k → ℝ) × (F → Fin k → ℝ)) : Fin k → ℝ :=
  (∑ h, (q.1 h - E.endowment h)) - ∑ f, q.2 f

/-- The existential Minkowski definition equals the continuous image of optimizing profiles. -/
theorem productionExcessDemand_image (E : Economy H F k) (p : Fin k → ℝ) :
    productionExcessDemand E p = profileNetDemand E '' optimizingProfiles E p := by
  ext v
  constructor
  · rintro ⟨x, z, hx, hz, he⟩
    exact ⟨(x, z), ⟨hx, hz⟩, he.symm⟩
  · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, he⟩
    exact ⟨x, z, hx, hz, he.symm⟩

/-- Finite products preserve closed graphs and local compact bounds for optimizing profiles. -/
theorem optimizingProfiles_topology {E : Economy H F k} (hE : ProductionAggregationHyp E) :
    SequentialUpper (fun p : PositivePrices k => optimizingProfiles E p.val) ∧
      LocalCompactBound (fun p : PositivePrices k => optimizingProfiles E p.val) := by
  have hsC := sequentialUpper_pi
    (fun h (p : PositivePrices k) => householdChoice E p.val h)
    (fun h => (householdChoice_topology hE h).1)
  have hbC := localCompactBound_pi
    (fun h (p : PositivePrices k) => householdChoice E p.val h)
    (fun h => (householdChoice_topology hE h).2)
  have hsF := sequentialUpper_pi
    (fun f (p : PositivePrices k) => Production.supply (E.production f) p.val)
    (fun f => Production.supply_sequentialUpper (hE.production_closed f))
  have hbF := localCompactBound_pi
    (fun f (p : PositivePrices k) => Production.supply (E.production f) p.val)
    (fun f => Production.supply_localCompactBound (E.production_nonempty f)
      (hE.production_recession f))
  constructor
  · intro p q p₀ q₀ hp hq hm
    exact ⟨hsC p (fun n => (q n).1) p₀ q₀.1 hp
      (continuous_fst.continuousAt.tendsto.comp hq) (fun n => (hm n).1),
      hsF p (fun n => (q n).2) p₀ q₀.2 hp
        (continuous_snd.continuousAt.tendsto.comp hq) (fun n => (hm n).2)⟩
  · intro p
    obtain ⟨C, hC, hnearC⟩ := hbC p
    obtain ⟨Z, hZ, hnearZ⟩ := hbF p
    refine ⟨C ×ˢ Z, hC.prod hZ, ?_⟩
    filter_upwards [hnearC, hnearZ] with q hqC hqZ v hv
    exact ⟨hqC hv.1, hqZ hv.2⟩

/-- Compact-preimage subsequences transfer the closed graph to the aggregate correspondence. -/
theorem productionExcessDemand_topology {E : Economy H F k} (hE : ProductionAggregationHyp E) :
    SequentialUpper (fun p : PositivePrices k => productionExcessDemand E p.val) ∧
      LocalCompactBound (fun p : PositivePrices k => productionExcessDemand E p.val) := by
  have he : (fun p : PositivePrices k => productionExcessDemand E p.val) =
      fun p => profileNetDemand E '' optimizingProfiles E p.val :=
    funext fun p => productionExcessDemand_image E p.val
  rw [he]
  have hc : Continuous (profileNetDemand E) := by unfold profileNetDemand; fun_prop
  have ht := optimizingProfiles_topology hE
  exact ⟨sequentialUpper_image ht.1 ht.2 hc, localCompactBound_image ht.2 hc⟩

/-- The local compact bound also gives Mathlib's open-set upper hemicontinuity. -/
theorem productionExcessDemand_upperHemicontinuous {E : Economy H F k}
    (hE : ProductionAggregationHyp E) :
    UpperHemicontinuous (fun p : PositivePrices k => productionExcessDemand E p.val) := by
  intro p
  obtain ⟨K, hK, hb⟩ := (productionExcessDemand_topology hE).2 p
  exact sequentialUpper_upperHemicontinuousAt (productionExcessDemand_topology hE).1
    hK.isSeqCompact hb

/-- The four properties on p. 347, plus nonemptiness, follow from primitive household and firm
hypotheses. -/
theorem productionExcessDemand_properties {E : Economy H F k}
    (hE : ProductionAggregationHyp E) :
    (∀ p : PositivePrices k, (productionExcessDemand E p.val).Nonempty ∧
      Convex ℝ (productionExcessDemand E p.val) ∧
      ∀ v ∈ productionExcessDemand E p.val, p.val ⬝ᵥ v = 0) ∧
    (∀ (p : PositivePrices k) (a : ℝ), 0 < a →
      productionExcessDemand E (a • p.val) = productionExcessDemand E p.val) ∧
    SequentialUpper (fun p : PositivePrices k => productionExcessDemand E p.val) ∧
    UpperHemicontinuous (fun p : PositivePrices k => productionExcessDemand E p.val) :=
  ⟨fun p => ⟨productionExcessDemand_nonempty hE p,
    productionExcessDemand_convex hE p.val, fun _ => productionExcessDemand_walras hE p⟩,
    fun p a ha => productionExcessDemand_scale hE p (a := a) ha,
    (productionExcessDemand_topology hE).1, productionExcessDemand_upperHemicontinuous hE⟩

end Kreps.GeneralEquilibrium
