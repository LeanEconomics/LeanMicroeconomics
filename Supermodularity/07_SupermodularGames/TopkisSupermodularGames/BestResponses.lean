/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Topology.Algebra.Order.Archimedean
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularGames.FeasibleConditions

/-!
# Best responses in supermodular games: Lemma 4.2.2

Topkis, *Supermodularity and Complementarity*, pp. 180-181 and the extensions of p. 184.

The strategy spaces `X i` are lattices with a topology for which the order is closed; the book has
`X i = ℝ^{mᵢ}` (`lemma_4_2_2`, all parts for that case). For each part there are up to three forms:

* `lemma_4_2_2_a`, ... for supermodular games with finitely many players;
* names ending in `_feasible`, with the weaker conditions of `FeasibleConditions` at feasible joint
  strategies only; the parts on monotonicity also compare two different games;
* names ending in `_quasi` for quasisupermodular games with an arbitrary set of players. For the
  best joint responses `S` is then a product, and the best joint response correspondence is the
  product of the best response correspondences.

"Increasing in `x₋ᵢ`" is stated for `x` and `z` with `x j ≤ z j` for each `j ≠ i`.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

/-! ### Monotonicity without topology -/

/-- The set `Sᵢ(x₋ᵢ)` is increasing in `x₋ᵢ` and in the feasible set (Topkis, p. 181). -/
theorem claim_4_2_feasible_increasing {G H : Game ι X} (hS : InducedLE G.S H.S) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) :
    InducedLE (G.feasible i x) (H.feasible i z) := by
  intro a ha b hb
  have hp : ∀ j, j ≠ i → Function.update x i a j ≤ Function.update z i b j := fun j hj => by
    simpa [hj] using hxz j hj
  have h := hS ha hb
  rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h
  simpa [Game.feasible] using h

/-- The set `S(x)` is increasing in `x` and in the feasible set (Topkis, p. 181). -/
theorem claim_4_2_responses_increasing {G H : Game ι X} (hS : InducedLE G.S H.S)
    {x z : ∀ i, X i} (hxz : x ≤ z) : InducedLE (G.responses x) (H.responses z) := by
  intro a ha b hb
  have h := hS ha.1 hb.1
  have h' := fun i => claim_4_2_feasible_increasing hS (fun j (_ : j ≠ i) => hxz j) (ha.2 i)
    (hb.2 i)
  exact ⟨⟨h.1, fun i => (h' i).1⟩, ⟨h.2, fun i => (h' i).2⟩⟩

/-- **Lemma 4.2.2(e)** at feasible points, for two games: best responses increase. -/
theorem lemma_4_2_2_e_feasible {G H : Game ι X} (h : G.IsCrossQuasisupermodular H) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) :
    InducedLE (G.bestResponse i x) (H.bestResponse i z) := by
  refine problems_inducedLE (claim_4_2_feasible_increasing h.inducedLE hxz) fun a ha b hb => ?_
  have hp : ∀ j, j ≠ i → Function.update x i a j ≤ Function.update z i b j := fun j hj => by
    simpa [hj] using hxz j hj
  have h1 := h.payoff i _ ha _ hb hp
  rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h1
  simpa using h1

/-- **Lemma 4.2.2(f)** at feasible points, for two games: best joint responses increase. -/
theorem lemma_4_2_2_f_feasible [Fintype ι] {G H : Game ι X} (h : G.IsCrossSupermodular H)
    {x z : ∀ i, X i} (hxz : x ≤ z) :
    InducedLE (G.bestJointResponse x) (H.bestJointResponse z) := by
  refine problems_inducedLE (claim_4_2_responses_increasing h.inducedLE hxz) fun a ha b hb => ?_
  have key : G.jointPayoff a x + H.jointPayoff b z ≤
      G.jointPayoff (a ⊓ b) x + H.jointPayoff (a ⊔ b) z := by
    unfold Game.jointPayoff
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp : ∀ j, j ≠ i → Function.update x i (a i) j ≤ Function.update z i (b i) j :=
      fun j hj => by simpa [hj] using hxz j
    have h1 := h.payoff i _ (ha.2 i) _ (hb.2 i) hp
    rw [Game.inf_eq_update hp, Game.sup_eq_update hp] at h1
    simpa using h1
  exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **Lemma 4.2.2(f)** for the product of the best responses, for two games. -/
theorem lemma_4_2_2_f_product {G H : Game ι X} (h : G.IsCrossQuasisupermodular H)
    {x z : ∀ i, X i} (hxz : x ≤ z) :
    InducedLE (Set.univ.pi fun i => G.bestResponse i x)
      (Set.univ.pi fun i => H.bestResponse i z) := by
  intro a ha b hb
  have h' := fun i => lemma_4_2_2_e_feasible h (fun j (_ : j ≠ i) => hxz j) (ha i trivial)
    (hb i trivial)
  exact ⟨fun i _ => (h' i).1, fun i _ => (h' i).2⟩

/-- **Lemma 4.2.2(g)** at feasible points, for two games: the greatest and the least best responses
increase. -/
theorem lemma_4_2_2_g_feasible {G H : Game ι X} (h : G.IsCrossQuasisupermodular H) {i : ι}
    {x z : ∀ i, X i} (hxz : ∀ j, j ≠ i → x j ≤ z j) {a b : X i} :
    (IsGreatest (G.bestResponse i x) a → IsGreatest (H.bestResponse i z) b → a ≤ b) ∧
      (IsLeast (G.bestResponse i x) a → IsLeast (H.bestResponse i z) b → a ≤ b) :=
  ⟨extremes_greatest_le (lemma_4_2_2_e_feasible h hxz),
    extremes_least_le (lemma_4_2_2_e_feasible h hxz)⟩

/-- **Lemma 4.2.2(h)** at feasible points, for two games: the greatest and the least best joint
responses increase. -/
theorem lemma_4_2_2_h_feasible [Fintype ι] {G H : Game ι X} (h : G.IsCrossSupermodular H)
    {x z a b : ∀ i, X i} (hxz : x ≤ z) :
    (IsGreatest (G.bestJointResponse x) a → IsGreatest (H.bestJointResponse z) b → a ≤ b) ∧
      (IsLeast (G.bestJointResponse x) a → IsLeast (H.bestJointResponse z) b → a ≤ b) :=
  ⟨extremes_greatest_le (lemma_4_2_2_f_feasible h hxz),
    extremes_least_le (lemma_4_2_2_f_feasible h hxz)⟩

/-! ### Compactness -/

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- If `S` is compact, then `Sᵢ(x₋ᵢ)` is compact (Topkis, p. 180). -/
theorem claim_4_2_feasible_compact {G : Game ι X} (hc : IsCompact G.S) (i : ι) (x : ∀ i, X i) :
    IsCompact (G.feasible i x) := by
  have h1 : IsClosed {z : ∀ i, X i | ∀ j, j ≠ i → z j = x j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  have h2 : G.feasible i x = (fun z => z i) '' (G.S ∩ {z | ∀ j, j ≠ i → z j = x j}) := by
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨hy, fun j hj => by simp [hj]⟩, by simp⟩
    · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
      rw [Game.feasible_congr G fun j hj => (hzx j hj).symm]
      exact Game.self_mem_feasible hz i
  rw [h2]
  exact (hc.inter_right h1).image (continuous_apply i)

/-- If `S` is compact, then `S(x)` is compact (Topkis, p. 180). -/
theorem claim_4_2_responses_compact {G : Game ι X} (hc : IsCompact G.S) (x : ∀ i, X i) :
    IsCompact (G.responses x) := by
  have h : G.responses x = G.S ∩ ⋂ i, (fun z : ∀ i, X i => z i) ⁻¹' G.feasible i x := by
    ext y; simp [Game.responses]
  rw [h]
  exact hc.inter_right (isClosed_iInter fun i =>
    (claim_4_2_feasible_compact hc i x).isClosed.preimage (continuous_apply i))

/-- The set of best responses is nonempty and compact. No supermodularity is needed. -/
theorem bestResponse_nonempty_compact {G : Game ι X} (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i}
    (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) :=
  extremes_argmax_compact (claim_4_2_feasible_compact hc i x) hx husc

/-- The set of best joint responses is nonempty and compact. No supermodularity is needed. -/
theorem bestJointResponse_nonempty_compact [Fintype ι] {G : Game ι X} (hc : IsCompact G.S)
    {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) := by
  refine extremes_argmax_compact (claim_4_2_responses_compact hc x)
    ⟨x, Game.self_mem_responses hx⟩ ?_
  refine upperSemicontinuousOn_sum fun i _ => ?_
  exact (husc i).comp (continuous_apply i).continuousOn fun y hy => hy.2 i

/-- The product of the sets of best responses is nonempty and compact. -/
theorem productResponse_nonempty_compact {G : Game ι X} (hc : IsCompact G.S)
    {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) := by
  have h := fun i => bestResponse_nonempty_compact hc (Game.mem_others hx i) (husc i)
  exact ⟨Set.univ_pi_nonempty_iff.2 fun i => (h i).1, isCompact_univ_pi fun i => (h i).2⟩

/-! ### Parts (a) and (c): the sets of best responses -/

/-- **Lemma 4.2.2(a)** at feasible points: the set of best responses is a nonempty compact
sublattice; it is also subcomplete. -/
theorem lemma_4_2_2_a_feasible {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) ∧ IsSubcomplete (G.bestResponse i x) := by
  have h1 := bestResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (G.bestResponse i x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_e_feasible h fun _ _ => le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(a)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_a_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) :=
  let h := lemma_4_2_2_a_feasible hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(a)** (Topkis, p. 180). In a supermodular game with `S` compact and each payoff
function upper semicontinuous in the own strategy, the set `Yᵢ(x₋ᵢ)` of best responses is a nonempty
compact sublattice for each `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2_a {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x) :=
  lemma_4_2_2_a_quasi hG.isQuasisupermodular hc hx husc

/-- **Lemma 4.2.2(c)** at feasible points: there is a greatest and a least best response. -/
theorem lemma_4_2_2_c_feasible {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  let h := lemma_4_2_2_a_feasible h hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-- **Lemma 4.2.2(c)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_c_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  lemma_4_2_2_c_feasible hG.cross hc hx husc

/-- **Lemma 4.2.2(c)** (Topkis, p. 180). There exist a greatest and a least best response for each
player `i` and each `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2_c {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i)
    (husc : UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l :=
  lemma_4_2_2_c_feasible hG.cross.quasi hc hx husc

/-! ### Parts (b) and (d): the sets of best joint responses -/

/-- **Lemma 4.2.2(b)** at feasible points: the set of best joint responses is a nonempty compact
sublattice; it is also subcomplete. -/
theorem lemma_4_2_2_b_feasible [Fintype ι] {G : Game ι X} (h : G.IsCrossSupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x) ∧ IsSubcomplete (G.bestJointResponse x) := by
  have h1 := bestJointResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (G.bestJointResponse x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_f_feasible h le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(b)** for the product of the best responses, at feasible points. -/
theorem lemma_4_2_2_b_product {G : Game ι X} (h : G.IsCrossQuasisupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSublattice (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSubcomplete (Set.univ.pi fun i => G.bestResponse i x) := by
  have h1 := productResponse_nonempty_compact hc hx husc
  have h2 : IsSublattice (Set.univ.pi fun i => G.bestResponse i x) :=
    inducedLE_self_iff.1 (lemma_4_2_2_f_product h le_rfl)
  exact ⟨h1.1, h1.2, h2, topology_isSubcomplete_of_isCompact h2 h1.2⟩

/-- **Lemma 4.2.2(b)** (Topkis, p. 180). The set `Y(x)` of best joint responses is a nonempty
compact sublattice for each `x` in `S`. -/
theorem lemma_4_2_2_b [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x) :=
  let h := lemma_4_2_2_b_feasible hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(b)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). If `S` is a product, then the product of the sets of best responses is the best
joint response correspondence. -/
theorem lemma_4_2_2_b_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (Set.univ.pi fun i => G.bestResponse i x).Nonempty ∧
      IsCompact (Set.univ.pi fun i => G.bestResponse i x) ∧
      IsSublattice (Set.univ.pi fun i => G.bestResponse i x) :=
  let h := lemma_4_2_2_b_product hG.cross hc hx husc
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Lemma 4.2.2(d)** at feasible points: there is a greatest and a least best joint response. -/
theorem lemma_4_2_2_d_feasible [Fintype ι] {G : Game ι X} (h : G.IsCrossSupermodular G)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l :=
  let h := lemma_4_2_2_b_feasible h hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-- **Lemma 4.2.2(d)** (Topkis, p. 180). There exist a greatest and a least best joint response for
each `x` in `S`. -/
theorem lemma_4_2_2_d [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l :=
  lemma_4_2_2_d_feasible hG.cross hc hx husc

/-- **Lemma 4.2.2(d)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_d_quasi {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hc : IsCompact G.S) {x : ∀ i, X i} (hx : x ∈ G.S)
    (husc : ∀ i, UpperSemicontinuousOn (fun y => G.f i (Function.update x i y))
      (G.feasible i x)) :
    (∃ g, IsGreatest (Set.univ.pi fun i => G.bestResponse i x) g) ∧
      ∃ l, IsLeast (Set.univ.pi fun i => G.bestResponse i x) l :=
  let h := lemma_4_2_2_b_product hG.cross hc hx husc
  ⟨h.2.2.2.exists_isGreatest h.1, h.2.2.2.exists_isLeast h.1⟩

/-! ### Parts (e)-(h): monotonicity -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(e)** (Topkis, p. 180). The best response correspondence `Yᵢ(x₋ᵢ)` is increasing in
`x₋ᵢ` on `S₋ᵢ`. Compactness and semicontinuity are not needed. -/
theorem lemma_4_2_2_e {G : Game ι X} (hG : G.IsSupermodular) (i : ι) :
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z) :=
  fun _ _ _ _ hxz => lemma_4_2_2_e_feasible hG.cross.quasi hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(e)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_e_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (i : ι) :
    ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z) :=
  fun _ _ _ _ hxz => lemma_4_2_2_e_feasible hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(f)** (Topkis, p. 180). The best joint response correspondence `Y(x)` is increasing
in `x` on `S`. -/
theorem lemma_4_2_2_f [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular) :
    IncreasingCorrOn G.bestJointResponse G.S :=
  fun _ _ _ _ hxz => lemma_4_2_2_f_feasible hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(f)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_f_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) :
    IncreasingCorrOn (fun x => Set.univ.pi fun i => G.bestResponse i x) G.S :=
  fun _ _ _ _ hxz => lemma_4_2_2_f_product hG.cross hxz

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(g)** for quasisupermodular games with an arbitrary set of players
(Topkis, p. 184). -/
theorem lemma_4_2_2_g_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (i : ι)
    (r : (∀ i, X i) → X i)
    (hr : (∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) :
    (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
      ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => Game.feasible_subset G i x (hr x hx).1.1, fun x hx z hz hxz =>
      (lemma_4_2_2_g_feasible hG.cross hxz).1 (hr x hx) (hr z hz)⟩
  · exact ⟨fun x hx => Game.feasible_subset G i x (hr x hx).1.1, fun x hx z hz hxz =>
      (lemma_4_2_2_g_feasible hG.cross hxz).2 (hr x hx) (hr z hz)⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(g)** (Topkis, p. 180). The greatest (least) best response is an increasing
function from `S₋ᵢ` into `Sᵢ`. The function exists by part (c). -/
theorem lemma_4_2_2_g {G : Game ι X} (hG : G.IsSupermodular) (i : ι) (r : (∀ i, X i) → X i)
    (hr : (∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) :
    (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
      ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z :=
  lemma_4_2_2_g_quasi hG.isQuasisupermodular i r hr

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(h)** (Topkis, p. 180). The greatest (least) best joint response is an increasing
function from `S` into `S`. The function exists by part (d). -/
theorem lemma_4_2_2_h [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (r : (∀ i, X i) → ∀ i, X i)
    (hr : (∀ x ∈ G.S, IsGreatest (G.bestJointResponse x) (r x)) ∨
      ∀ x ∈ G.S, IsLeast (G.bestJointResponse x) (r x)) :
    Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => (hr x hx).1.1.1, (theorem_2_4_3_greatest (lemma_4_2_2_f hG) hr).2⟩
  · exact ⟨fun x hx => (hr x hx).1.1.1, (theorem_2_4_3_least (lemma_4_2_2_f hG) hr).2⟩

/-- If `S` is a product, the product of the sets of best responses is contained in `S`. -/
theorem productResponse_subset {ι : Type*} [DecidableEq ι] {X : ι → Type*} {G : Game ι X}
    (hP : G.IsProduct) (x : ∀ i, X i) : (Set.univ.pi fun i => G.bestResponse i x) ⊆ G.S := by
  intro y hy
  rw [hP]
  exact fun i _ => Game.feasible_subset G i x (hy i trivial).1

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Lemma 4.2.2(h)** for quasisupermodular games with an arbitrary set of players, where `S` is a
product (Topkis, p. 184). -/
theorem lemma_4_2_2_h_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (r : (∀ i, X i) → ∀ i, X i)
    (hr : (∀ x ∈ G.S, IsGreatest (Set.univ.pi fun i => G.bestResponse i x) (r x)) ∨
      ∀ x ∈ G.S, IsLeast (Set.univ.pi fun i => G.bestResponse i x) (r x)) :
    Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S := by
  rcases hr with hr | hr
  · exact ⟨fun x hx => productResponse_subset hP x (hr x hx).1,
      (theorem_2_4_3_greatest (lemma_4_2_2_f_quasi hG) hr).2⟩
  · exact ⟨fun x hx => productResponse_subset hP x (hr x hx).1,
      (theorem_2_4_3_least (lemma_4_2_2_f_quasi hG) hr).2⟩

/-- **Lemma 4.2.2**, all parts, in the book's setting: finitely many players and strategies in
`ℝ^{mᵢ}` (Topkis, p. 180). That the numbers `mᵢ` are finite is not needed, and that `S` is nonempty
is not needed because the statements are for `x` in `S` or `x₋ᵢ` in `S₋ᵢ`. -/
theorem lemma_4_2_2 {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    (∀ i, ∀ x ∈ G.others i, (G.bestResponse i x).Nonempty ∧ IsCompact (G.bestResponse i x) ∧
      IsSublattice (G.bestResponse i x)) ∧
    (∀ x ∈ G.S, (G.bestJointResponse x).Nonempty ∧ IsCompact (G.bestJointResponse x) ∧
      IsSublattice (G.bestJointResponse x)) ∧
    (∀ i, ∀ x ∈ G.others i, (∃ g, IsGreatest (G.bestResponse i x) g) ∧
      ∃ l, IsLeast (G.bestResponse i x) l) ∧
    (∀ x ∈ G.S, (∃ g, IsGreatest (G.bestJointResponse x) g) ∧
      ∃ l, IsLeast (G.bestJointResponse x) l) ∧
    (∀ i, ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) →
      InducedLE (G.bestResponse i x) (G.bestResponse i z)) ∧
    IncreasingCorrOn G.bestJointResponse G.S ∧
    (∀ i, ∀ r : (∀ i, κ i → ℝ) → κ i → ℝ,
      ((∀ x ∈ G.others i, IsGreatest (G.bestResponse i x) (r x)) ∨
        ∀ x ∈ G.others i, IsLeast (G.bestResponse i x) (r x)) →
      (∀ x ∈ G.others i, r x ∈ G.strategies i) ∧
        ∀ x ∈ G.others i, ∀ z ∈ G.others i, (∀ j, j ≠ i → x j ≤ z j) → r x ≤ r z) ∧
    ∀ r : (∀ i, κ i → ℝ) → ∀ i, κ i → ℝ,
      ((∀ x ∈ G.S, IsGreatest (G.bestJointResponse x) (r x)) ∨
        ∀ x ∈ G.S, IsLeast (G.bestJointResponse x) (r x)) →
      Set.MapsTo r G.S G.S ∧ MonotoneOn r G.S :=
  ⟨fun i x hx => lemma_4_2_2_a hG hc hx (husc i x hx),
    fun x hx => lemma_4_2_2_b hG hc hx fun i => husc i x (Game.mem_others hx i),
    fun i x hx => lemma_4_2_2_c hG hc hx (husc i x hx),
    fun x hx => lemma_4_2_2_d hG hc hx fun i => husc i x (Game.mem_others hx i),
    lemma_4_2_2_e hG, lemma_4_2_2_f hG, lemma_4_2_2_g hG, lemma_4_2_2_h hG⟩

/-- **Lemma 4.2.2(a)-(d)** when `S` is finite: no topology on the strategy spaces and no
semicontinuity are needed. The other parts never need them. -/
theorem lemma_4_2_2_finite {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {G : Game ι X} (hG : G.IsSupermodular) (hfin : G.S.Finite) :
    (∀ i, ∀ x ∈ G.others i, (G.bestResponse i x).Nonempty ∧ IsSublattice (G.bestResponse i x) ∧
      (∃ g, IsGreatest (G.bestResponse i x) g) ∧ ∃ l, IsLeast (G.bestResponse i x) l) ∧
    ∀ x ∈ G.S, (G.bestJointResponse x).Nonempty ∧ IsSublattice (G.bestJointResponse x) ∧
      (∃ g, IsGreatest (G.bestJointResponse x) g) ∧ ∃ l, IsLeast (G.bestJointResponse x) l := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  have husc : ∀ i, ∀ x : ∀ i, X i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x) :=
    fun i x => (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  refine ⟨fun i x hx => ?_, fun x hx => ?_⟩
  · have h1 := lemma_4_2_2_a hG hfin.isCompact hx (husc i x)
    exact ⟨h1.1, h1.2.2, lemma_4_2_2_c hG hfin.isCompact hx (husc i x)⟩
  · have h1 := lemma_4_2_2_b hG hfin.isCompact hx fun i => husc i x
    exact ⟨h1.1, h1.2.2, lemma_4_2_2_d hG hfin.isCompact hx fun i => husc i x⟩

end Topkis.SupermodularGames
