/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CostDuality
import CompetitiveFirms.Consumer.CorrespondenceMaximum
import Mathlib.Topology.Sequences

/-!
# Continuity of input requirements recovered from cost

Kreps, Chapter 9, p. 228, challenge 2. Positive prices are normalized before a
compactness argument; perturbation into the strictly positive orthant handles
boundary price limits. This proves lower hemicontinuity without requiring a
compact input set. The upper conclusion is the sequential closed-graph condition
used in Appendix 4, not the stronger open-set upper hemicontinuity convention.
The final wrapper proves both of the book's sequential continuity conditions.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology

/-- Nonnegative concave degree-one candidate cost is nondecreasing in input prices. -/
theorem candidateCost_monotone_prices {n : ℕ} {C : (Fin n → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p)
    (hc : ConcaveOn ℝ (posPrices n) C) (hh : HD1OnPos C) : MonotoneOnPos C := by
  intro p q hp hpq
  have hq := integ_strictlyPositive_of_le hp hpq
  obtain ⟨x, hx⟩ := ((proposition_9_24_i hC hc hh).2.2.2 q hq).1
  have he : q ⬝ᵥ x = C q := (supportFn_eq_of_mem_argmin hx).symm.trans
    ((proposition_9_24_i hC hc hh).2.2.2 q hq).2
  exact (hx.1.2 p hp).trans ((Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hpq i) (hx.1.1 i)).trans_eq he)

/-- Normalize positive prices onto the compact nonnegative unit simplex. -/
theorem normalized_positive_price {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : StrictlyPositive p) :
    0 < ∑ i, p i ∧ StrictlyPositive ((∑ i, p i)⁻¹ • p) ∧
      (∑ i, ((∑ j, p j)⁻¹ • p) i) = 1 ∧
      (∑ i, p i)⁻¹ • p ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have hsum : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hpos : StrictlyPositive ((∑ i, p i)⁻¹ • p) :=
    fun i => mul_pos (inv_pos.mpr hsum) (hp i)
  have he : (∑ i, ((∑ j, p j)⁻¹ • p) i) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  refine ⟨hsum, hpos, he, fun i => (hpos i).le, fun i => ?_⟩
  have h := Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
  exact h.trans_eq he

/-- Every strictly augmented feasible input stays feasible at sufficiently nearby parameters. -/
theorem recoveredSet_strict_approximation {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {n : ℕ} [NeZero n] (C : P → (Fin n → ℝ) → ℝ)
    (hm : ∀ y, MonotoneOnPos (C y)) (hh : ∀ y, HD1OnPos (C y))
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2))
    {y : P} {x : Fin n → ℝ} (hx : x ∈ recoveredSet (C y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, x + ε • (1 : Fin n → ℝ) ∈ recoveredSet (C y') := by
  classical
  let x' := x + ε • (1 : Fin n → ℝ)
  have hx' : 0 ≤ x' := fun i => add_nonneg (hx.1 i) (by simpa using hε.le)
  by_contra hn
  have hfreq : ∃ᶠ y' in 𝓝 y, x' ∉ recoveredSet (C y') := not_eventually.mp hn
  obtain ⟨ys, hys, hy⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  have hbad : ∀ j, ∃ p : Fin n → ℝ, StrictlyPositive p ∧ p ⬝ᵥ x' < C (ys j) p := by
    intro j
    by_contra h
    push Not at h
    exact hys j ⟨hx', h⟩
  choose p hp hval using hbad
  let r := fun j => (∑ i, p j i)⁻¹ • p j
  have hr := fun j => normalized_positive_price (hp j)
  have hrval : ∀ j, r j ⬝ᵥ x' < C (ys j) (r j) := by
    intro j
    dsimp [r]
    rw [hh _ _ (hp j) _ (inv_pos.mpr (hr j).1), smul_dotProduct, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hval j) (inv_pos.mpr (hr j).1)
  obtain ⟨q, hq, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : Fin n → ℝ) 1)).tendsto_subseq
      (fun j => (hr j).2.2.2)
  have hsumq : ∑ i, q i = 1 := by
    have ht : Tendsto (fun j => ∑ i, r (φ j) i) atTop (𝓝 (∑ i, q i)) :=
      tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hlim
    have he : (fun j => ∑ i, r (φ j) i) = fun _ => (1 : ℝ) :=
      funext fun j => (hr (φ j)).2.2.1
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let s := ∑ i, x i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hx.1 i
  let δ := ε / (2 * (1 + s))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδs : δ * s < ε := by
    have he : δ * (2 * (1 + s)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hqδ : StrictlyPositive (q + δ • (1 : Fin n → ℝ)) := by
    intro i
    change 0 < q i + δ * 1
    exact add_pos_of_nonneg_of_pos (hq.1 i) (by simpa using hδ)
  have hrδ : ∀ j, StrictlyPositive (r j + δ • (1 : Fin n → ℝ)) := by
    intro j i
    change 0 < r j i + δ * 1
    have h := (hr j).2.1 i
    nlinarith
  have hprice : Tendsto (fun j =>
      (⟨r (φ j) + δ • (1 : Fin n → ℝ), hrδ (φ j)⟩ : posPrices n)) atTop
      (𝓝 ⟨q + δ • (1 : Fin n → ℝ), hqδ⟩) := by
    apply tendsto_subtype_rng.mpr
    exact hlim.add_const _
  have hcost : Tendsto (fun j => C (ys (φ j)) (r (φ j) + δ • (1 : Fin n → ℝ)))
      atTop (𝓝 (C y (q + δ • (1 : Fin n → ℝ)))) :=
    hc.continuousAt.tendsto.comp ((hy.comp hφ.tendsto_atTop).prodMk_nhds hprice)
  have hdot : Tendsto (fun j => r (φ j) ⬝ᵥ x') atTop (𝓝 (q ⬝ᵥ x')) :=
    (by fun_prop : Continuous fun r : Fin n → ℝ => r ⬝ᵥ x').continuousAt.tendsto.comp hlim
  have hle : q ⬝ᵥ x' ≤ C y (q + δ • (1 : Fin n → ℝ)) := by
    apply le_of_tendsto_of_tendsto hdot hcost
    exact Eventually.of_forall fun j => (hrval (φ j)).le.trans
      (hm _ _ _ (hr (φ j)).2.1 (fun i => by
        change r (φ j) i ≤ r (φ j) i + δ * 1
        linarith))
  have hub := hx.2 _ hqδ
  have hdotq : q ⬝ᵥ x' = q ⬝ᵥ x + ε := by
    simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_one, hsumq,
      mul_one]
  have hdotx : (q + δ • (1 : Fin n → ℝ)) ⬝ᵥ x = q ⬝ᵥ x + δ * s := by
    simp only [s, add_dotProduct, smul_dotProduct, smul_eq_mul, one_dotProduct]
  rw [hdotq] at hle
  rw [hdotx] at hub
  linarith

/-- Jointly continuous homogeneous monotone costs recover lower hemicontinuous input sets. -/
theorem recoveredSet_lowerHemicontinuous {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {n : ℕ} [NeZero n] (C : P → (Fin n → ℝ) → ℝ)
    (hm : ∀ y, MonotoneOnPos (C y)) (hh : ∀ y, HD1OnPos (C y))
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2)) :
    LowerHemicontinuous (fun y => recoveredSet (C y)) := by
  intro y
  apply lowerHemicontinuousAt_iff.mpr
  intro U hU hhit
  obtain ⟨x, hx, hxU⟩ := hhit
  have hl : Tendsto (fun ε : ℝ => x + ε • (1 : Fin n → ℝ)) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun ε : ℝ => x + ε • (1 : Fin n → ℝ)) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεU⟩ := (hpos.and (hl.eventually (hU.mem_nhds hxU))).exists
  filter_upwards [recoveredSet_strict_approximation C hm hh hc hx hε] with z hz
  exact ⟨x + ε • (1 : Fin n → ℝ), hz, hεU⟩

/-- Jointly continuous costs recover the closed-graph upper condition of Definition A4.2a. -/
theorem recoveredSet_sequentialUpper {P : Type*} [TopologicalSpace P] {n : ℕ}
    (C : P → (Fin n → ℝ) → ℝ)
    (hc : Continuous (fun q : P × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y => recoveredSet (C y)) := by
  intro ys xs y x hy hx hmem
  refine ⟨?_, ?_⟩
  · exact isClosed_Ici.mem_of_tendsto hx (Eventually.of_forall fun j => (hmem j).1)
  · intro p hp
    have hc' : Tendsto (fun j => C (ys j) p) atTop (𝓝 (C y p)) :=
      hc.continuousAt.tendsto.comp
        (hy.prodMk_nhds (tendsto_const_nhds (x := (⟨p, hp⟩ : posPrices n))))
    have hd : Tendsto (fun j => p ⬝ᵥ xs j) atTop (𝓝 (p ⬝ᵥ x)) :=
      (by fun_prop : Continuous fun x : Fin n → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hx
    exact le_of_tendsto_of_tendsto hc' hd (Eventually.of_forall fun j => (hmem j).2 p hp)

/-- In the zero-input dimension, degree-one candidate cost recovers the full singleton space. -/
theorem recoveredSet_zero_goods (C : (Fin 0 → ℝ) → ℝ) (hh : HD1OnPos C) :
    recoveredSet C = Set.univ := by
  have h := hh 0 (fun i => Fin.elim0 i) 2 (by norm_num)
  simp only [smul_zero] at h
  have h0 : C 0 = 0 := by linarith
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro p _
  have hp : p = 0 := Subsingleton.elim _ _
  rw [hp, h0, zero_dotProduct]

/-- Challenge 2, p. 228: recovered requirements satisfy both continuity conditions and nesting. -/
theorem input_challenge_2 {m n : ℕ}
    (C : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hC : ∀ y, StrictlyPositive y → ∀ p, StrictlyPositive p → 0 ≤ C y p)
    (hv : ∀ y, StrictlyPositive y → ConcaveOn ℝ (posPrices n) (C y))
    (hh : ∀ y, StrictlyPositive y → HD1OnPos (C y))
    (hy : ∀ y z, StrictlyPositive y → StrictlyPositive z → y ≤ z →
      ∀ p, StrictlyPositive p → C y p ≤ C z p)
    (hc : Continuous (fun q : posPrices m × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y : posPrices m => recoveredSet (C y.val)) ∧
      LowerHemicontinuous (fun y : posPrices m => recoveredSet (C y.val)) ∧
      ∀ y z : posPrices m, y.val ≤ z.val → recoveredSet (C z.val) ⊆ recoveredSet (C y.val) := by
  by_cases hn : n = 0
  · subst n
    have he : ∀ y : posPrices m, recoveredSet (C y.val) = Set.univ :=
      fun y => recoveredSet_zero_goods _ (hh y y.property)
    refine ⟨recoveredSet_sequentialUpper _ hc, ?_, ?_⟩
    · intro y
      apply lowerHemicontinuousAt_iff.mpr
      intro U _ hhit
      exact Eventually.of_forall fun z => by simpa only [he y, he z] using hhit
    · intro y z _
      rw [he y, he z]
  · let : NeZero n := ⟨hn⟩
    refine ⟨recoveredSet_sequentialUpper _ hc, ?_, ?_⟩
    · exact recoveredSet_lowerHemicontinuous _
        (fun y => candidateCost_monotone_prices (hC y y.property)
          (hv y y.property) (hh y y.property)) (fun y => hh y y.property) hc
    · intro y z hyz x hx
      exact ⟨hx.1, fun p hp => (hy y z y.property z.property hyz p hp).trans (hx.2 p hp)⟩

/-- Challenge 2 in the exact sequential continuity vocabulary of Appendix 4, Definition A4.2. -/
theorem input_challenge_2_book_continuous {m n : ℕ}
    (C : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hC : ∀ y, StrictlyPositive y → ∀ p, StrictlyPositive p → 0 ≤ C y p)
    (hv : ∀ y, StrictlyPositive y → ConcaveOn ℝ (posPrices n) (C y))
    (hh : ∀ y, StrictlyPositive y → HD1OnPos (C y))
    (hy : ∀ y z, StrictlyPositive y → StrictlyPositive z → y ≤ z →
      ∀ p, StrictlyPositive p → C y p ≤ C z p)
    (hc : Continuous (fun q : posPrices m × posPrices n => C q.1 q.2)) :
    Consumer.SequentialUpper (fun y : posPrices m => recoveredSet (C y.val)) ∧
      Consumer.SequentialLower (fun y : posPrices m => recoveredSet (C y.val)) := by
  have h := input_challenge_2 C hC hv hh hy hc
  exact ⟨h.1, fun ys y hy x hx =>
    LowerHemicontinuousAt.exists_seq_tendsto (h.2.1 y) hy hx⟩

end Kreps.CompetitiveFirms
