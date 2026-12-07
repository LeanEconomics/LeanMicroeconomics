/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.DebreuScarf

/-!
# Strict objections and replica nesting

Kreps I, Problem 15.6, p. 384, and the nesting assertion on p. 372.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- A strict objection improves every member of a nonempty coalition. -/
def StrictBlocks (E : Economy H Empty k) (S : Finset H) (x : H → Fin k → ℝ) : Prop :=
  S.Nonempty ∧ ∃ y, ExchangeCoalitionFeasible E S y ∧
    ∀ h ∈ S, E.utility h (x h) < E.utility h (y h)

/-- Strict objections are also objections under the book's weak-blocking convention. -/
theorem strictBlocks_blocks {E : Economy H Empty k} {S x} (hs : StrictBlocks E S x) :
    Blocks E (fun _ => Empty.elim) S x := by
  obtain ⟨hne, y, hy, hb⟩ := hs
  obtain ⟨h, hh⟩ := hne
  exact ⟨⟨h, hh⟩, y, (exchangeCoalitionFeasible_iff _ _ _).mpr hy,
    fun j hj => (hb j hj).le, h, hh, hb h hh⟩

/-- **Problem 15.6:** a weak objection with one strictly improved consumer receiving a
strictly positive bundle can be replaced by an objection strictly improving every member.
Continuity is needed only for that donor; local insatiability supplies the other gains. -/
theorem problem_15_6 {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {S : Finset H} {x y : H → Fin k → ℝ} (hy : ExchangeCoalitionFeasible E S y)
    (hw : ∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h))
    {j : H} (hj : j ∈ S) (hc : ContinuousOn (E.utility j) (E.consumption j))
    (hb : E.utility j (x j) < E.utility j (y j)) (hpos : ∀ i, 0 < y j i) :
    StrictBlocks E S x := by
  classical
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX j ▸ hc) (hX j ▸ hy.1 j hj) hb
  let v := Function.update y j (a • y j)
  have hvm : ∀ h ∈ S, v h ∈ E.consumption h := by
    intro h hh
    by_cases he : h = j
    · subst h
      simp only [v, Function.update_self]
      rw [hX j]
      exact fun i => mul_nonneg ha0.le (hpos i).le
    · simpa [v, he] using hy.1 h hh
  have hvw : ∀ h ∈ S, E.utility h (x h) ≤ E.utility h (v h) := by
    intro h hh
    by_cases he : h = j
    · subst h; simpa [v] using hau.le
    · simpa [v, he] using hw h hh
  have hslack : ∀ i, (∑ h ∈ S, v h i) < ∑ h ∈ S, E.endowment h i := by
    intro i
    have hvle : ∀ h ∈ S, v h i ≤ y h i := by
      intro h hh
      by_cases he : h = j
      · subst h; simp only [v, Function.update_self, Pi.smul_apply, smul_eq_mul]
        nlinarith [hpos i]
      · simp [v, he]
    have hlt : v j i < y j i := by
      simp only [v, Function.update_self, Pi.smul_apply, smul_eq_mul]
      nlinarith [hpos i]
    exact (Finset.sum_lt_sum hvle ⟨j, hj, hlt⟩).trans_le (hy.2 i)
  have hopen : IsOpen {w : H → Fin k → ℝ |
      ∀ i, (∑ h ∈ S, w h i) < ∑ h ∈ S, E.endowment h i} := by
    have heq : {w : H → Fin k → ℝ | ∀ i, (∑ h ∈ S, w h i) <
        ∑ h ∈ S, E.endowment h i} =
        ⋂ i, {w : H → Fin k → ℝ | (∑ h ∈ S, w h i) <
          ∑ h ∈ S, E.endowment h i} := by ext w; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v hslack
  have hex : ∀ h, ∃ w : Fin k → ℝ, dist w (v h) < ε ∧
      (h ∈ S → w ∈ E.consumption h ∧ E.utility h (v h) < E.utility h w) := by
    intro h
    by_cases hh : h ∈ S
    · obtain ⟨w, hwm, hd, hi⟩ := hu h (v h) (hvm h hh) ε hε
      exact ⟨w, hd, fun _ => ⟨hwm, hi⟩⟩
    · exact ⟨v h, by simpa using hε, fun hm => (hh hm).elim⟩
  choose w hd hw' using hex
  have hs := hball ((dist_pi_lt_iff hε).mpr hd)
  exact ⟨⟨j, hj⟩, w, ⟨fun h hh => (hw' h hh).1, fun i => (hs i).le⟩,
    fun h hh => (hvw h hh).trans_lt (hw' h hh).2⟩

/-- A blocking coalition embeds in any larger replica, with the same consumption and
endowments for every participating consumer. -/
theorem replica_blocking_mono {E : Economy H Empty k} {x : H → Fin k → ℝ}
    {N M : ℕ} (hNM : N ≤ M) {S : Finset (H × Fin N)}
    (hb : Blocks (replica E N) (fun _ => Empty.elim) S (typeAllocation x N)) :
    ∃ T, Blocks (replica E M) (fun _ => Empty.elim) T (typeAllocation x M) := by
  classical
  let e : (H × Fin N) ↪ H × Fin M :=
    ⟨fun q => (q.1, q.2.castLE hNM), fun q r h => Prod.ext (Prod.ext_iff.mp h).1
      (Fin.ext (congrArg (fun q : Fin M => q.val) (Prod.ext_iff.mp h).2))⟩
  obtain ⟨hne, y, hy, hw, j, hj, hstrict⟩ := hb
  have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
  let w := Function.extend e y (fun _ => (0 : Fin k → ℝ))
  have hwe : ∀ q, w (e q) = y q := e.injective.extend_apply _ _
  refine ⟨S.map e, ⟨e j, Finset.mem_map_of_mem e hj⟩, w, ?_, ?_,
    e j, Finset.mem_map_of_mem e hj, ?_⟩
  · apply (exchangeCoalitionFeasible_iff _ _ _).mpr
    refine ⟨?_, fun i => ?_⟩
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      rw [hwe]
      exact hy'.1 q' hq'
    · simp only [Finset.sum_map, hwe]
      exact hy'.2 i
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    change E.utility q'.1 (x q'.1) ≤ E.utility q'.1 (w (e q'))
    rw [hwe]
    exact hw q' hq'
  · change E.utility j.1 (x j.1) < E.utility j.1 (w (e j))
    rw [hwe]
    exact hstrict

/-- Replicating any feasible base allocation preserves feasibility, including zero copies. -/
theorem replica_feasible {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : SociallyFeasible E x) (N : ℕ) :
    SociallyFeasible (replica E N) (typeAllocation x N) := by
  refine ⟨fun i => hx.1 i.1, Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  obtain ⟨z, _, hc⟩ := hx.2
  have hh : ∑ h, x h i ≤ ∑ h, E.endowment h i := by simpa using hc i
  have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  simpa only [Fintype.sum_prod_type, typeAllocation, replica, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hm

/-- The replica cores are nested on feasible base allocations, p. 372. -/
theorem replica_core_antitone {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hxf : SociallyFeasible E x) {N M : ℕ} (hNM : N ≤ M)
    (hx : ExchangeCore (replica E M) (typeAllocation x M)) :
    ExchangeCore (replica E N) (typeAllocation x N) := by
  refine ⟨replica_feasible hxf N, fun S hb => ?_⟩
  obtain ⟨T, hT⟩ := replica_blocking_mono hNM hb
  exact hx.2 T hT

end Kreps.EfficiencyAndCore
