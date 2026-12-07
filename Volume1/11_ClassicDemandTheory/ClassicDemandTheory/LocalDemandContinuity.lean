/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LocalDemand

/-!
# Continuity of locally unique Marshallian demand

Kreps I, Proposition 3.3 as used in Proposition 11.1, pp. 262–265. The proof pulls
back the established Chapter 3 upper-hemicontinuity theorem through a continuous
price-income map. Clipping is only an auxiliary device outside the local economic
domain; near the positive base point it is exactly the identity.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- Ambient and subtype formulations of the consumer optimum have exactly the same members. -/
theorem walrasianDemand_mem_iff_native (u : (Fin k → ℝ) → ℝ)
    (p : ConsumerDemand.PositivePrices k) (y : ℝ≥0)
    (x : ConsumerDemand.NonnegativeOrthant k) :
    x.val ∈ walrasianDemand u p.val y ↔
      x ∈ ConsumerDemand.MarshallianDemand (fun z => u z.val) p y := by
  constructor
  · intro hx
    exact ⟨hx.1.2, fun z hz => hx.2 z.val ⟨z.property, hz⟩⟩
  · intro hx
    exact ⟨⟨x.property, hx.1⟩, fun z hz => hx.2 ⟨z, hz.1⟩ hz.2⟩

/-- Continuity of primitive utility and local singleton demand imply continuity of the selection. -/
theorem local_demand_continuousAt {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {a : (Fin k → ℝ) × ℝ} (ha : PWDomain a.1 a.2)
    {s : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hs : ∀ᶠ q in 𝓝 a, walrasianDemand u q.1 q.2 = {s q}) : ContinuousAt s a := by
  let φ : ((Fin k → ℝ) × ℝ) → ConsumerDemand.PriceIncome k := fun q =>
    (⟨fun i => max (q.1 i) (a.1 i / 2), fun i =>
      lt_of_lt_of_le (half_pos (ha.1 i)) (le_max_right _ _)⟩, Real.toNNReal q.2)
  have hφ : Continuous φ := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (((continuous_apply i).comp continuous_fst).max continuous_const)
    · exact continuous_real_toNNReal.comp continuous_snd
  have hφeq : ∀ᶠ q in 𝓝 a, (φ q).1.val = q.1 ∧ ((φ q).2 : ℝ) = q.2 := by
    have hprices : ∀ᶠ q in 𝓝 a, ∀ i, a.1 i / 2 < q.1 i := by
      rw [eventually_all]
      intro i
      exact (((continuous_apply i).comp continuous_fst).continuousAt.eventually
        (eventually_gt_nhds (half_lt_self (ha.1 i))))
    have hincome : ∀ᶠ q in 𝓝 a, 0 < q.2 :=
      continuous_snd.continuousAt.eventually (eventually_gt_nhds ha.2)
    filter_upwards [hprices, hincome] with q hq hqy
    refine ⟨funext (fun i => max_eq_left (hq i).le), ?_⟩
    simp only [φ, Real.toNNReal_of_nonneg hqy.le, NNReal.coe_mk]
  have hu' : Continuous (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hu).comp
      (continuous_subtype_val.subtype_mk fun x => x.property)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U : Set (ConsumerDemand.NonnegativeOrthant k) :=
    {x | x.val ∈ Metric.ball (s a) ε}
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hbase : ConsumerDemand.MarshallianDemand (fun x => u x.val) (φ a).1 (φ a).2 ⊆ U := by
    intro x hx
    have hx' := (walrasianDemand_mem_iff_native u (φ a).1 (φ a).2 x).mpr hx
    rw [hφeq.self_of_nhds.1, hφeq.self_of_nhds.2, hs.self_of_nhds] at hx'
    change dist x.val (s a) < ε
    rw [Set.mem_singleton_iff.mp hx', dist_self]
    exact hε
  have hnear := (ConsumerDemand.marshallianDemand_upperHemicontinuous hu').forall_isOpen
    (φ a) U hU hbase
  have hpull := hφ.continuousAt.eventually hnear
  filter_upwards [hpull, hφeq, hs] with q hq heq hsq
  have hx : s q ∈ walrasianDemand u q.1 q.2 := by rw [hsq]; rfl
  have hnative : (⟨s q, hx.1.1⟩ : ConsumerDemand.NonnegativeOrthant k) ∈
      ConsumerDemand.MarshallianDemand (fun x => u x.val) (φ q).1 (φ q).2 := by
    apply (walrasianDemand_mem_iff_native u (φ q).1 (φ q).2 _).mp
    rw [heq.1, heq.2]
    exact hx
  exact hq hnative

end Kreps.ClassicDemandTheory
