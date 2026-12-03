/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.CorrespondenceAggregation
import Aggregation.Antonelli
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Individual and aggregate excess demand

Kreps Definition 13.5, Proposition 13.6 and Problem 13.5, pp. 315–316 and 328.
Consumption remains nonnegative; net trades are unrestricted real commodity vectors.
All results include zero endowments and correspondence-valued consumer demand.
-/

namespace Kreps.Aggregation

open Consumer Filter
open scoped NNReal Pointwise Topology

/-- **Definition 13.5(a)**: net trades obtained by subtracting the endowment from demand. -/
def ExcessDemand {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Set (Fin k → ℝ) :=
  (fun x : NonnegativeOrthant k => x.val - e.val) '' EndowmentDemand u p e

/-- The source's translated-membership formulation of excess demand. -/
theorem mem_excessDemand_iff {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) (z : Fin k → ℝ) :
    z ∈ ExcessDemand u p e ↔ ∃ h : 0 ≤ z + e.val,
      (⟨z + e.val, h⟩ : NonnegativeOrthant k) ∈ EndowmentDemand u p e := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [sub_add_cancel] using ⟨x.property, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨z + e.val, h⟩, hx, add_sub_cancel_right z e.val⟩

/-- Every feasible net trade is bounded below by the negative endowment. -/
theorem excessDemand_lower_bound {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {z : Fin k → ℝ}
    (hz : z ∈ ExcessDemand u p e) : -e.val ≤ z := by
  rcases hz with ⟨x, _, rfl⟩
  intro j
  have hx := x.property j
  change (0 : ℝ) ≤ x.val j at hx
  dsimp
  linarith

/-- **Problem 13.5(a)**: the individual excess-demand set is nonempty. -/
theorem excessDemand_nonempty {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    (ExcessDemand u p e).Nonempty := (proposition_13_4_a hu p e).image _

/-- **Problem 13.5(a,c,d)**: translating optimizers preserves the attained indirect
utility value; its continuity and price homogeneity are Proposition 13.4(c,d). -/
theorem excessDemand_attains_value {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) (p : PositivePrices k) (e : NonnegativeOrthant k) :
    ∃ z ∈ ExcessDemand u p e, ∃ h : 0 ≤ z + e.val,
      EndowmentValue u p e = u ⟨z + e.val, h⟩ := by
  obtain ⟨x, hx, hv⟩ := proposition_13_4_a_value hu p e
  refine ⟨x.val - e.val, ⟨x, hx, rfl⟩, ?_⟩
  simpa only [sub_add_cancel] using ⟨x.property, hv⟩

/-- Quasi-concavity implies the source's ordinal convexity condition. -/
theorem convexPreference_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u) :
    ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u) := by
  intro x y hxy a ha
  have h := hc x y a ha
  rwa [min_eq_right hxy] at h

/-- **Problem 13.5(b)**: convex preferences give convex excess-demand sets. -/
theorem excessDemand_convex {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref u))
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Convex ℝ (ExcessDemand u p e) := by
  have heq : ExcessDemand u p e = (fun x : Fin k → ℝ => x - e.val) ''
      ambientDemand u p (endowmentWealth p e) := by
    simp only [ExcessDemand, ambientDemand, EndowmentDemand, Set.image_image]
  rw [heq]
  simpa only [sub_eq_add_neg, add_comm] using
    (ambientDemand_convex hc p (endowmentWealth p e)).translate (-e.val)

/-- **Problem 13.5(b)** in Proposition 13.4's utility formulation. -/
theorem excessDemand_convex_of_quasiConcave {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hc : QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u)
    (p : PositivePrices k) (e : NonnegativeOrthant k) : Convex ℝ (ExcessDemand u p e) :=
  excessDemand_convex (convexPreference_of_quasiConcave hc) p e

/-- **Problem 13.5(c)**: individual excess demand has a sequentially closed graph. -/
theorem excessDemand_sequentialUpper {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    SequentialUpper (fun θ : EndowmentParameters k => ExcessDemand u θ.1 θ.2) := by
  intro θ z θ₀ z₀ hθ hz hm
  choose x hx hxz using hm
  have hxval : Tendsto (fun n => (x n).val) atTop (𝓝 (z₀ + θ₀.2.val)) := by
    have he := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hθ
    have heq : (fun n => (x n).val) = (fun n => z n + (θ n).2.val) := by
      funext n
      rw [← hxz n, sub_add_cancel]
    rw [heq]
    exact hz.add he
  have hnonneg : 0 ≤ z₀ + θ₀.2.val :=
    isClosed_Ici.mem_of_tendsto hxval (Eventually.of_forall fun n => (x n).property)
  have hxlim : Tendsto x atTop (𝓝 (⟨z₀ + θ₀.2.val, hnonneg⟩ : NonnegativeOrthant k)) :=
    tendsto_subtype_rng.mpr hxval
  refine ⟨⟨z₀ + θ₀.2.val, hnonneg⟩,
    (proposition_13_4_c hu).1 θ x θ₀ _ hθ hxlim hx, ?_⟩
  exact add_sub_cancel_right z₀ θ₀.2.val

/-- **Problem 13.5(c)**: varying both prices and endowments preserves local boundedness. -/
theorem excessDemand_localCompactBound {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : Continuous u) :
    LocalCompactBound (fun θ : EndowmentParameters k => ExcessDemand u θ.1 θ.2) := by
  intro θ
  obtain ⟨K, hK, hlocal⟩ := (proposition_13_4_c hu).2.1 θ
  let F : (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ := fun q => q.1 - q.2
  have hF : Continuous F := continuous_fst.sub continuous_snd
  refine ⟨F '' ((Subtype.val '' K) ×ˢ Metric.closedBall θ.2.val 1),
    ((hK.image continuous_subtype_val).prod (isCompact_closedBall _ _)).image hF, ?_⟩
  have he : ∀ᶠ η : EndowmentParameters k in 𝓝 θ,
      η.2.val ∈ Metric.closedBall θ.2.val 1 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
      (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [hlocal, he] with η hη heη z hz
  rcases hz with ⟨x, hx, rfl⟩
  exact ⟨(x.val, η.2.val), ⟨⟨x, hη hx, rfl⟩, heη⟩, rfl⟩

/-- **Problem 13.5(d)**: net trades are unchanged by a common positive price scaling. -/
theorem excessDemand_homogeneous {k : ℕ} (u : NonnegativeOrthant k → ℝ)
    (p : PositivePrices k) (e : NonnegativeOrthant k) {a : ℝ} (ha : 0 < a) :
    ExcessDemand u (ScalePrices a ha p) e = ExcessDemand u p e := by
  simp only [ExcessDemand, (proposition_13_4_d u p e ha).1]

/-- **Problem 13.5(e)**: a demanded net trade has zero value at current prices. -/
theorem excessDemand_walras {k : ℕ} {u : NonnegativeOrthant k → ℝ}
    (hu : LocallyInsatiable (UtilityPref u)) (p : PositivePrices k)
    (e : NonnegativeOrthant k) {z : Fin k → ℝ} (hz : z ∈ ExcessDemand u p e) :
    ∑ j, p.val j * z j = 0 := by
  rcases hz with ⟨x, hx, rfl⟩
  have h := proposition_13_4_e hu p e hx
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

/-- **Revealed-preference restriction, p. 317**: two individually demanded net trades
cannot both be strictly affordable at the other observation's price. -/
theorem excessDemand_no_mutual_strict_affordability {k : ℕ}
    {u : NonnegativeOrthant k → ℝ} (hu : LocallyInsatiable (UtilityPref u))
    (p q : PositivePrices k) (e : NonnegativeOrthant k) {z z' : Fin k → ℝ}
    (hz : z ∈ ExcessDemand u p e) (hz' : z' ∈ ExcessDemand u q e) :
    ¬ ((∑ j, p.val j * z' j) < 0 ∧ (∑ j, q.val j * z j) < 0) := by
  rcases hz with ⟨x, hx, rfl⟩
  rcases hz' with ⟨y, hy, rfl⟩
  rintro ⟨hp, hq⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp hq
  have hpy : Expenditure p y < Expenditure p e := sub_neg.mp hp
  have hqx : Expenditure q x < Expenditure q e := sub_neg.mp hq
  have hxy : u x ≤ u y := hy.2 x hqx.le
  have hyp : y ∈ EndowmentDemand u p e :=
    ⟨hpy.le, fun w hw => (hx.2 w hw).trans hxy⟩
  exact hpy.ne (proposition_13_4_e hu p e hyp)

/-- **Definition 13.5(b)**: aggregate excess demand is the finite Minkowski sum. -/
def AggregateExcessDemand {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) : Set (Fin k → ℝ) := ∑ i, ExcessDemand (u i) p (e i)

/-- The Minkowski sum is the continuous summation image of the product correspondence. -/
theorem aggregateExcessDemand_image {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) :
    AggregateExcessDemand u e p = (fun z : ι → Fin k → ℝ => ∑ i, z i) ''
      {z | ∀ i, z i ∈ ExcessDemand (u i) p (e i)} := by
  ext z
  simp only [AggregateExcessDemand, Set.mem_finsetSum, Finset.mem_univ, forall_const,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, hz⟩
    exact ⟨g, fun i => hg, hz⟩
  · rintro ⟨g, hg, hz⟩
    exact ⟨g, fun {i} => hg i, hz⟩

/-- **Proposition 13.6**: aggregate excess demand has a sequentially closed graph
and a local compact bound, proved from the primitive continuity of individual utilities. -/
theorem proposition_13_6_continuity {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, Continuous (u i))
    (e : ι → NonnegativeOrthant k) :
    SequentialUpper (AggregateExcessDemand u e) ∧
      LocalCompactBound (AggregateExcessDemand u e) := by
  let A := fun i (p : PositivePrices k) => ExcessDemand (u i) p (e i)
  have hA : ∀ i, SequentialUpper (A i) := fun i =>
    sequentialUpper_comp (f := fun p : PositivePrices k => (p, e i))
      (excessDemand_sequentialUpper (hu i)) (continuous_id.prodMk continuous_const)
  have hB : ∀ i, LocalCompactBound (A i) := fun i =>
    localCompactBound_comp (f := fun p : PositivePrices k => (p, e i))
      (excessDemand_localCompactBound (hu i))
      (continuous_id.prodMk continuous_const)
  have hf : Continuous (fun z : ι → Fin k → ℝ => ∑ i, z i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have heq : AggregateExcessDemand u e = (fun p =>
      (fun z : ι → Fin k → ℝ => ∑ i, z i) '' {z | ∀ i, z i ∈ A i p}) :=
    funext (aggregateExcessDemand_image u e)
  rw [heq]
  exact ⟨sequentialUpper_image (sequentialUpper_pi A hA) (localCompactBound_pi A hB) hf,
    localCompactBound_image (localCompactBound_pi A hB) hf⟩

/-- **Proposition 13.6**: aggregate excess demand is homogeneous of degree zero. -/
theorem proposition_13_6_homogeneous {k : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → NonnegativeOrthant k → ℝ) (e : ι → NonnegativeOrthant k)
    (p : PositivePrices k) {a : ℝ} (ha : 0 < a) :
    AggregateExcessDemand u e (ScalePrices a ha p) = AggregateExcessDemand u e p := by
  exact Finset.sum_congr rfl fun i _ => excessDemand_homogeneous (u i) p (e i) ha

/-- **Proposition 13.6**: each aggregate excess demand obeys Walras' law. -/
theorem proposition_13_6_walras {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ} (hu : ∀ i, LocallyInsatiable (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) {z : Fin k → ℝ}
    (hz : z ∈ AggregateExcessDemand u e p) : ∑ j, p.val j * z j = 0 := by
  rw [aggregateExcessDemand_image] at hz
  rcases hz with ⟨d, hd, rfl⟩
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => excessDemand_walras (hu i) p (e i) (hd i)

/-- **Proposition 13.6**: convex individual preferences give convex aggregate excess demand. -/
theorem proposition_13_6_convex {k : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → NonnegativeOrthant k → ℝ}
    (hc : ∀ i, ConvexPreference (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) (UtilityPref (u i)))
    (e : ι → NonnegativeOrthant k) (p : PositivePrices k) :
    Convex ℝ (AggregateExcessDemand u e p) :=
  convex_sum _ (fun i _ => excessDemand_convex (hc i) p (e i))

end Kreps.Aggregation
