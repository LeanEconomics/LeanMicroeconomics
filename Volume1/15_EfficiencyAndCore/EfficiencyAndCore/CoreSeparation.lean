/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ReplicaRounding
import EfficiencyAndCore.WelfareSupport

/-!
# Improving trades and replica coalitions

Kreps I, equations (15.3)–(15.4), pp. 373–377. Each occurrence in a finite convex
combination receives its own block of replica indices. A consumer type may therefore
occur repeatedly with different improving trades; no preference convexity is assumed.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- **Equation (15.3):** net trades from endowment that strictly improve the assigned bundle. -/
def ImprovingTrades (E : Economy H Empty k) (x : H → Fin k → ℝ) (h : H) :
    Set (Fin k → ℝ) :=
  {z | z + E.endowment h ∈ E.consumption h ∧
    E.utility h (x h) < E.utility h (z + E.endowment h)}

/-- **Equation (15.4):** convex hull of all types' improving net trades. -/
def ImprovingHull (E : Economy H Empty k) (x : H → Fin k → ℝ) : Set (Fin k → ℝ) :=
  convexHull ℝ (⋃ h, ImprovingTrades E x h)

/-- A negative convex combination yields a finite replica blocking coalition, even when
different trades in the combination belong to the same consumer type. -/
theorem replica_core_disjoint {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    Disjoint (ImprovingHull E x) {v | ∀ i, v i < 0} := by
  classical
  rw [Set.disjoint_left]
  intro v hv hn
  obtain ⟨K, hK, z, a, hz, _, ha, ha1, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  have htypes : ∀ j, ∃ h, z j ∈ ImprovingTrades E x h :=
    fun j => Set.mem_iUnion.mp (hz ⟨j, rfl⟩)
  choose typ htyp using htypes
  obtain ⟨N, hN, c, hcN, _, ⟨j₀, hj₀⟩, hneg⟩ :=
    exists_rounding a z (fun j => (ha j).le) ha1 hn
  have hsum : ∀ i, (∑ j, (c j : ℝ) • z j) i < 0 := by
    intro i
    simpa [hcomb] using hneg i
  let e : (K × Fin N) ↪ H × Fin (Fintype.card K * N) :=
    ⟨fun q => (typ q.1, finProdFinEquiv (Fintype.equivFin K q.1, q.2)), fun q r h => by
      have he := finProdFinEquiv.injective (congrArg Prod.snd h)
      exact Prod.ext ((Fintype.equivFin K).injective (Prod.ext_iff.mp he).1)
        (Prod.ext_iff.mp he).2⟩
  let T := Finset.univ.filter (fun q : K × Fin N => (q.2 : ℕ) < c q.1)
  let S := T.map e
  let jstar : K × Fin N := (j₀, ⟨0, hN⟩)
  have hjstar : jstar ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hS : e jstar ∈ S := Finset.mem_map_of_mem e hjstar
  let y : H × Fin (Fintype.card K * N) → Fin k → ℝ :=
    fun q => z ((Fintype.equivFin K).symm (finProdFinEquiv.symm q.2).1) + E.endowment q.1
  have hy : ∀ q, y (e q) = z q.1 + E.endowment (typ q.1) := by
    intro q
    change z ((Fintype.equivFin K).symm
      (finProdFinEquiv.symm (finProdFinEquiv (Fintype.equivFin K q.1, q.2))).1) + _ = _
    simp only [Equiv.symm_apply_apply]
    rfl
  have hKN : 1 ≤ Fintype.card K * N :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨j₀⟩) hN
  apply (hx (Fintype.card K * N) hKN).2 S
  refine ⟨⟨e jstar, hS⟩, y, ?_, ?_, e jstar, hS, ?_⟩
  · apply (exchangeCoalitionFeasible_iff _ _ _).mpr
    refine ⟨?_, fun i => ?_⟩
    · intro q hq
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
      rw [hy]
      exact (htyp q.1).1
    · simp only [S, Finset.sum_map, hy, Pi.add_apply, Finset.sum_add_distrib, replica, e]
      have hs := congrFun (sum_replica_filter c hcN z) i
      simp only [Finset.sum_apply] at hs
      change (∑ q ∈ T, z q.1 i) + (∑ q ∈ T, E.endowment (typ q.1) i) ≤
        ∑ q ∈ T, E.endowment (typ q.1) i
      have hle : (∑ q ∈ T, z q.1 i) < 0 := by
        rw [hs]
        simpa only [Finset.sum_apply] using hsum i
      linarith
  · intro q hq
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
    change E.utility (typ q.1) (x (typ q.1)) ≤ E.utility (typ q.1) (y (e q))
    rw [hy]
    exact (htyp q.1).2.le
  · change E.utility (typ jstar.1) (x (typ jstar.1)) <
      E.utility (typ jstar.1) (y (e jstar))
    rw [hy]
    exact (htyp jstar.1).2

end Kreps.EfficiencyAndCore
