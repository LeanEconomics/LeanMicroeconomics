/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import TopkisConvexGames.AdjacentPolyhedra

/-!
# Adjacent extreme points of the core

Topkis, *Supermodularity and Complementarity*, Section 5.2.3 (pp. 233-235).

* `theorem_5_2_12`, `theorem_5_2_12_step`: two extreme points of the core of a convex game are
  adjacent exactly when they differ in two components `i'` and `i''` with `i' ∈ C(y', i'')`, and the
  size of the difference.
* `claim_5_2_adjacent_count`: the adjacent extreme points correspond to the pairs `(i', i'')` with
  `i' ∈ C(y', i'')`. `claim_5_2_adjacent_le`: there are at most `n (n - 1) / 2` of them;
  `claim_5_2_adjacent_le_sharp`: in fact at most `n² / 4` (rounded down), and
  `claim_5_2_adjacent_sharp_attained`: this number is attained for each set of players.
* `claim_5_2_adjacent_strict`: exactly `n - 1` if `f` is strictly supermodular.
* `claim_5_2_exchange_adjacent`: exchanging two consecutive players leads to an adjacent extreme
  point or to the same one.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-! ### Tight sets of points of a line segment -/

/-- If a set is tight for a point strictly between two vectors of the core, then it is tight for
both. -/
theorem isTight_of_openSegment {f : Finset ι → ℝ} {a b z : ι → ℝ} (ha : a ∈ core f)
    (hb : b ∈ core f) (hz : z ∈ openSegment ℝ a b) {S : Finset ι} (hS : IsTight f z S) :
    IsTight f a S := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  have h1 := (mem_core.1 ha).2 S
  have h2 := mul_le_mul_of_nonneg_left ((mem_core.1 hb).2 S) hq.le
  have h3 : p * ∑ i ∈ S, a i + q * ∑ i ∈ S, b i = f S := by
    rw [← hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  have h4 : p * f S + q * f S = f S := by rw [← add_mul, hpq, one_mul]
  refine le_antisymm ?_ h1
  by_contra hlt
  have := mul_lt_mul_of_pos_left (not_le.1 hlt) hp
  linarith

omit [Fintype ι] in
/-- If a set is tight for two vectors, then it is tight for each point of the line segment. -/
theorem isTight_of_segment {f : Finset ι → ℝ} {a b z : ι → ℝ} (hz : z ∈ segment ℝ a b)
    {S : Finset ι} (ha : IsTight f a S) (hb : IsTight f b S) : IsTight f z S := by
  obtain ⟨p, q, _, _, hpq, rfl⟩ := hz
  unfold IsTight at *
  calc ∑ i ∈ S, (p • a + q • b) i = p * ∑ i ∈ S, a i + q * ∑ i ∈ S, b i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    _ = f S := by rw [ha, hb, ← add_mul, hpq, one_mul]

/-! ### The step from an extreme point to an adjacent one -/

/-- The number `ε = f (B(y, i'')) - f (B(y, i'') \ {i'}) - y i'` of Theorem 5.2.12. -/
noncomputable def coverStep [DecidableEq ι] (f : Finset ι → ℝ) (y : ι → ℝ) (i' i'' : ι) : ℝ :=
  f (tightHull f y i'') - f (tightHull f y i'' \ {i'}) - y i'

/-- For `i' ∈ C(y, i'')` the transfer of `coverStep` from `i''` to `i'` leads to an adjacent extreme
point. -/
theorem cover_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) {i' i'' : ι} (hc : i' ∈ tightCovers f y i'') :
    0 < coverStep f y i' i'' ∧
      IsAdjacent (core f) y (transfer y i' i'' (coverStep f y i' i'')) := by
  have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
  have hle : TightLE f y i' i'' := ((claim_5_2_covers_iff hy.1).1 hc).1.1
  obtain ⟨π, j, hj, h1, h2, h3, h4, h5⟩ := claim_5_2_cover_permutation h hy hc
  have hstep : coverStep f y i' i'' = exchangeGain f π j hj := by
    have e1 := ahead_succ π ⟨j, by omega⟩
    have e2 := ahead_succ π ⟨j + 1, hj⟩
    have n1 := notMem_ahead π ⟨j, by omega⟩
    simp only [add_assoc, Nat.reduceAdd] at e1 e2 n1
    rw [h5] at e1 n1
    rw [h4] at e2
    have e3 : tightHull f y i'' = ahead π (j + 2) := by rw [h2, h3]
    have e4 : tightHull f y i'' \ {i'} = insert i'' (ahead π j) := by
      rw [e3, e2, e1, Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hij.symm,
        Finset.erase_insert n1]
    have e5 := greedy_apply f π ⟨j, by omega⟩
    rw [h5, ← h1] at e5
    rw [coverStep, e4, e3, e5, exchangeGain, h4]
    ring
  have hpos : 0 < exchangeGain f π j hj := by
    rw [exchangeGain_pos_iff h π hj, ← h1, h4, h5]; exact hle
  have hz : transfer y i' i'' (coverStep f y i' i'') = greedy f (exchange π j hj) := by
    rw [greedy_exchange_eq_transfer, h4, h5, hstep, ← h1]
  have hzy : ∀ k, transfer y i' i'' (coverStep f y i' i'') k - y k =
      coverStep f y i' i'' * ((if k = i' then 1 else 0) - if k = i'' then 1 else 0) := fun k => by
    simp only [transfer]; ring
  rw [hstep]
  rw [hstep] at hz hzy
  refine ⟨hpos, isAdjacent_of_line hy (hz ▸ greedy_extreme h _) (fun e => ?_)
    fun z hzs a ha b hb hzab => ?_⟩
  · have := congrFun e i'
    rw [transfer_fst hij] at this
    linarith
  have htight : ∀ k ≤ Fintype.card ι, k ≠ j + 1 → ∑ i ∈ ahead π k, a i = ∑ i ∈ ahead π k, y i := by
    intro k hk hkj
    have t1 : IsTight f y (ahead π k) := h1 ▸ isTight_ahead h.empty π hk
    have t2 : IsTight f (transfer y i' i'' (exchangeGain f π j hj)) (ahead π k) := by
      rw [hz, ← ahead_exchange π hj hkj]; exact isTight_ahead h.empty _ hk
    rw [t1]
    exact isTight_of_openSegment ha hb hzab (isTight_of_segment hzs t1 t2)
  have hmem : ∀ k, (i' ∈ ahead π k ↔ j < k) ∧ (i'' ∈ ahead π k ↔ j + 1 < k) := fun k => by
    rw [mem_ahead, mem_ahead, ← h4, ← h5, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hat : a = transfer y i' i'' (∑ i ∈ ahead π (j + 1), a i - ∑ i ∈ ahead π (j + 1), y i) := by
    refine eq_of_sum_ahead_eq (π := π) fun k hk => ?_
    rw [sum_transfer]
    simp only [hmem]
    by_cases hkj : k = j + 1
    · subst hkj; simp
    · rw [htight k hk hkj]
      have : (j < k) = (j + 1 < k) := by apply propext; omega
      simp [this]
  refine ⟨(∑ i ∈ ahead π (j + 1), a i - ∑ i ∈ ahead π (j + 1), y i) / exchangeGain f π j hj, ?_⟩
  funext k
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hzy, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ hpos.ne']
  exact congrFun hat k

/-! ### Theorem 5.2.12 -/

/-- If `y'` and `y''` are adjacent and no set that is tight for both separates `i` and `j`, then
`y''` arises from `y'` by a transfer between `i` and `j`. -/
theorem adjacent_direction [DecidableEq ι] {f : Finset ι → ℝ} {y' y'' : ι → ℝ}
    (hadj : IsAdjacent (core f) y' y'') {i j : ι} (hij : i ≠ j)
    (h1 : ∀ S, IsTight f y' S → IsTight f y'' S → (i ∈ S ↔ j ∈ S)) :
    ∃ t : ℝ, t ≠ 0 ∧ y'' = transfer y' i j t := by
  have hm : (1 / 2 : ℝ) • (y' + y'') ∈ openSegment ℝ y' y'' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hmc : (1 / 2 : ℝ) • (y' + y'') ∈ core f :=
    (core_convex f).openSegment_subset hadj.1.1 hadj.2.1.1 hm
  have ht : ∀ S, IsTight f ((1 / 2 : ℝ) • (y' + y'')) S → (i ∈ S ↔ j ∈ S) := fun S hS =>
    h1 S (isTight_of_openSegment hadj.1.1 hadj.2.1.1 hm hS)
      (isTight_of_openSegment hadj.2.1.1 hadj.1.1 (by rwa [openSegment_symm]) hS)
  obtain ⟨δ, hδ, hz⟩ := core_transfer hmc ((tightLE_iff_forall hmc).2 fun S hS hT =>
    (ht S hT).2 hS)
  obtain ⟨δ', hδ', hz'⟩ := core_transfer hmc ((tightLE_iff_forall hmc).2 fun S hS hT =>
    (ht S hT).1 hS)
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  let d : ι → ℝ := fun k => (if k = i then 1 else 0) - if k = j then 1 else 0
  obtain ⟨c, hc⟩ := isAdjacent_midpoint hadj (v := min δ δ' • d)
    (by have := hz _ hmin.le (min_le_left _ _); exact this)
    (by
      have := hz' _ hmin.le (min_le_right _ _)
      rw [← transfer_neg] at this
      convert this using 1
      funext k
      simp only [transfer, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d]
      ring)
  have hdi : d i = 1 := by simp [d, hij]
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, hdi, zero_mul, mul_one] at this
    exact hmin.ne' this
  refine ⟨min δ δ' / c, div_ne_zero hmin.ne' hc0, ?_⟩
  funext k
  have h2 := congrFun hc k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2
  have h3 : y'' k = y' k + min δ δ' / c * d k := by
    field_simp
    linarith
  exact h3

/-- Adjacent extreme points of the core of a convex game are related as in Theorem 5.2.12. -/
theorem cover_of_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hadj : IsAdjacent (core f) y' y'') :
    ∃ i' i'', i' ∈ tightCovers f y' i'' ∧ y'' = transfer y' i' i'' (coverStep f y' i' i'') := by
  have hm : (1 / 2 : ℝ) • (y' + y'') ∈ openSegment ℝ y' y'' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hmc : (1 / 2 : ℝ) • (y' + y'') ∈ core f :=
    (core_convex f).openSegment_subset hadj.1.1 hadj.2.1.1 hm
  have hsep : ∃ a b, a ≠ b ∧ ∀ S, IsTight f y' S → IsTight f y'' S → (a ∈ S ↔ b ∈ S) := by
    by_contra hno
    have hp : IsPartialOrder ι (TightLE f ((1 / 2 : ℝ) • (y' + y''))) := by
      refine { toIsPreorder := claim_5_2_tightLE_preorder f _, antisymm := fun a b hab hba => ?_ }
      by_contra hne
      rw [tightLE_iff_forall hmc] at hab hba
      refine hno ⟨a, b, hne, fun S h1 h2 => ?_⟩
      have h3 := isTight_of_segment (openSegment_subset_segment ℝ _ _ hm) h1 h2
      exact ⟨fun ha => hba S ha h3, fun hb => hab S hb h3⟩
    have he := (mem_extremePoints.1 (theorem_5_2_9_b h hmc hp)).2 _ hadj.1.1 _ hadj.2.1.1 hm
    exact hadj.2.2.1 (he.1.trans he.2.symm)
  have hpos : ∃ i j t, i ≠ j ∧ 0 < t ∧ y'' = transfer y' i j t ∧
      ∀ S, IsTight f y' S → IsTight f y'' S → (i ∈ S ↔ j ∈ S) := by
    obtain ⟨a, b, hab, hs⟩ := hsep
    obtain ⟨t, ht, he⟩ := adjacent_direction hadj hab hs
    rcases lt_or_gt_of_ne ht with h1 | h1
    · exact ⟨b, a, -t, hab.symm, by linarith, by rw [transfer_neg]; exact he,
        fun S h2 h3 => (hs S h2 h3).symm⟩
    · exact ⟨a, b, t, hab, h1, he, hs⟩
  obtain ⟨i, j, t, hij, ht, he, hs⟩ := hpos
  have hle : TightLE f y' i j := tightLE_of_transfer hadj.1.1 ht (he ▸ hadj.2.1.1)
  have hc : i ∈ tightCovers f y' j := by
    refine (claim_5_2_covers_iff hadj.1.1).2 ⟨⟨hle, hij⟩, ?_⟩
    rintro ⟨k, ⟨hkj, hkj'⟩, hik, hik'⟩
    rw [tightLE_iff_forall hadj.1.1] at hkj hik
    obtain ⟨u, _, hu⟩ := adjacent_direction hadj hik' fun S h1 h2 =>
      ⟨fun hi => hkj S ((hs S h1 h2).1 hi) h1, fun hk => hik S hk h1⟩
    have h3 := congrFun hu j
    rw [transfer_of_ne hij.symm hkj'.symm, he, transfer_snd hij] at h3
    linarith
  refine ⟨i, j, hc, ?_⟩
  obtain ⟨h1, h2⟩ := cover_adjacent h hadj.1 hc
  rw [← transfer_extreme_unique hadj.1.1 hij ht h1 (he ▸ hadj.2.1) h2.2.1]
  exact he

/-- **Theorem 5.2.12**, second part (Topkis, p. 233): if the extreme points `y'` and `y''` of the
core of a convex game differ exactly in the components `i'` and `i''` and `i' ∈ C(y', i'')`, then
`y'' i' = y' i' + ε` and `y'' i'' = y' i'' - ε`, where
`ε = f (B(y', i'')) - f (B(y', i'') \ {i'}) - y' i' > 0`. -/
theorem theorem_5_2_12_step [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ)
    {i' i'' : ι} (hne : y' i' ≠ y'' i') (hoth : ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k)
    (hc : i' ∈ tightCovers f y' i'') {ε : ℝ}
    (hε : ε = f (tightHull f y' i'') - f (tightHull f y' i'' \ {i'}) - y' i') :
    y'' i' = y' i' + ε ∧ y'' i'' = y' i'' - ε ∧ 0 < ε := by
  have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
  obtain ⟨π, j, hj, h1, _, _, h2, h3⟩ := claim_5_2_cover_permutation h hy' hc
  have hlt := (claim_5_2_two_components_permutation h hy' hy'' hne hoth h1 hj h3 h2).1
  have ht := eq_transfer_of_two hy'.1 hy''.1 hij hoth
  obtain ⟨h4, h5⟩ := cover_adjacent h hy' hc
  have h6 := transfer_extreme_unique hy'.1 hij (sub_pos.2 hlt) h4 (ht ▸ hy'') h5.2.1
  have hε' : ε = coverStep f y' i' i'' := hε
  have h7 : y'' = transfer y' i' i'' ε := by rw [hε', ← h6]; exact ht
  exact ⟨by rw [h7, transfer_fst hij], by rw [h7, transfer_snd hij], hε' ▸ h4⟩

/-- **Theorem 5.2.12** (Topkis, p. 233): two extreme points `y'` and `y''` of the core of a convex
game are adjacent if and only if they differ in exactly two components `i'` and `i''` and `i'` is in
`C(y', i'')`. -/
theorem theorem_5_2_12 [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y' y'' : ι → ℝ}
    (hy' : y' ∈ (core f).extremePoints ℝ) (hy'' : y'' ∈ (core f).extremePoints ℝ) :
    IsAdjacent (core f) y' y'' ↔ ∃ i' i'', (y' i' ≠ y'' i' ∧ y' i'' ≠ y'' i'' ∧
      ∀ k, k ≠ i' → k ≠ i'' → y' k = y'' k) ∧ i' ∈ tightCovers f y' i'' := by
  constructor
  · intro hadj
    obtain ⟨i', i'', hc, he⟩ := cover_of_adjacent h hadj
    have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
    have hpos := (cover_adjacent h hy' hc).1
    refine ⟨i', i'', ⟨?_, ?_, fun k h1 h2 => by rw [he, transfer_of_ne h1 h2]⟩, hc⟩
    · rw [he, transfer_fst hij]; linarith
    · rw [he, transfer_snd hij]; linarith
  · rintro ⟨i', i'', ⟨h1, _, h3⟩, hc⟩
    have hij : i' ≠ i'' := (mem_tightCovers.1 hc).1.2
    obtain ⟨h4, _, _⟩ := theorem_5_2_12_step h hy' hy'' h1 h3 hc rfl
    have h5 := eq_transfer_of_two hy'.1 hy''.1 hij h3
    rw [h4, add_sub_cancel_left] at h5
    rw [h5]
    exact (cover_adjacent h hy' hc).2

/-! ### The number of adjacent extreme points -/

/-- A set of pairs that contains no pair together with its reversal has at most `n (n - 1) / 2`
members. -/
theorem card_le_of_asymm {s : Finset (ι × ι)} (hs : ∀ a b, (a, b) ∈ s → (b, a) ∉ s) :
    s.card ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  classical
  have h1 : Disjoint s (s.map (Equiv.prodComm ι ι).toEmbedding) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hba
    simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk] at hba
    exact hs a b hab hba
  have h2 : s ∪ s.map (Equiv.prodComm ι ι).toEmbedding ⊆ Finset.univ.offDiag := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ a, Finset.mem_univ b, fun e => ?_⟩
    simp only at e
    subst e
    have : (a, a) ∈ s := by simpa using hab
    exact hs a a this this
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_map, Finset.offDiag_card, Finset.card_univ]
    at h3
  rw [Nat.le_div_iff_mul_le two_pos, Nat.mul_sub, mul_one]
  omega

/-- The pairs `(i', i'')` with `i' ∈ C(y, i'')`. -/
noncomputable def coverPairs (f : Finset ι → ℝ) (y : ι → ℝ) : Finset (ι × ι) := by
  classical exact Finset.univ.filter fun p => p.1 ∈ tightCovers f y p.2

/-- Membership in `coverPairs`. -/
theorem mem_coverPairs {f : Finset ι → ℝ} {y : ι → ℝ} {a b : ι} :
    (a, b) ∈ coverPairs f y ↔ a ∈ tightCovers f y b := by
  simp [coverPairs]

/-- **Topkis, p. 234**: the extreme points adjacent to a given extreme point `y` of the core of a
convex game correspond to the pairs `(i', i'')` with `i' ∈ C(y, i'')`. -/
theorem claim_5_2_adjacent_count [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    Set.BijOn (fun p : ι × ι => transfer y p.1 p.2 (coverStep f y p.1 p.2)) (coverPairs f y)
        {z | IsAdjacent (core f) y z} ∧
      {z | IsAdjacent (core f) y z}.ncard = (coverPairs f y).card := by
  have hb : Set.BijOn (fun p : ι × ι => transfer y p.1 p.2 (coverStep f y p.1 p.2))
      (coverPairs f y) {z | IsAdjacent (core f) y z} := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun z hz => ?_⟩
    · exact (cover_adjacent h hy (mem_coverPairs.1 hp)).2
    · obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      have h1 := mem_coverPairs.1 hp
      have h2 := mem_coverPairs.1 hq
      have hab : a ≠ b := (mem_tightCovers.1 h1).1.2
      have hcd : c ≠ d := (mem_tightCovers.1 h2).1.2
      have p1 := (cover_adjacent h hy h1).1
      have p2 := (cover_adjacent h hy h2).1
      simp only at hpq
      have e1 := congrFun hpq a
      have e2 := congrFun hpq b
      rw [transfer_fst hab] at e1
      rw [transfer_snd hab] at e2
      have h3 : a = c := by
        by_contra hne
        by_cases had : a = d
        · have e3 : transfer y c d (coverStep f y c d) a = y a - coverStep f y c d := by
            rw [had, transfer_snd hcd]
          linarith
        · rw [transfer_of_ne hne had] at e1; linarith
      have h4 : b = d := by
        by_contra hne
        by_cases hbc : b = c
        · have e3 : transfer y c d (coverStep f y c d) b = y b + coverStep f y c d := by
            rw [hbc, transfer_fst hcd]
          linarith
        · rw [transfer_of_ne hbc hne] at e2; linarith
      rw [h3, h4]
    · obtain ⟨i', i'', hc, he⟩ := cover_of_adjacent h hz
      exact ⟨(i', i''), mem_coverPairs.2 hc, he.symm⟩
  refine ⟨hb, ?_⟩
  rw [← hb.image_eq, hb.injOn.ncard_image, Set.ncard_coe_finset]

/-- **Topkis, p. 234**: an extreme point of the core of a convex game with `n` players has at most
`n (n - 1) / 2` adjacent extreme points. -/
theorem claim_5_2_adjacent_le [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f) {y : ι → ℝ}
    (hy : y ∈ (core f).extremePoints ℝ) :
    {z | IsAdjacent (core f) y z}.ncard ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [(claim_5_2_adjacent_count h hy).2]
  refine card_le_of_asymm fun a b hab hba => ?_
  have h1 := ((claim_5_2_covers_iff hy.1).1 (mem_coverPairs.1 hab)).1
  have h2 := ((claim_5_2_covers_iff hy.1).1 (mem_coverPairs.1 hba)).1
  exact h1.2 ((theorem_5_2_9_a h hy).antisymm _ _ h1.1 h2.1)

/-- The better bound `n² / 4`, rounded down: the pairs with `i' ∈ C(y, i'')` are the edges of a
graph without triangles, so Mantel's theorem applies. For `n ≥ 3` it is smaller than the bound
`n (n - 1) / 2` in the book. -/
theorem claim_5_2_adjacent_le_sharp [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    {z | IsAdjacent (core f) y z}.ncard ≤ Fintype.card ι ^ 2 / 4 := by
  classical
  rw [(claim_5_2_adjacent_count h hy).2]
  have hp := theorem_5_2_9_a h hy
  have hcov : ∀ a b, (a, b) ∈ coverPairs f y ↔ (TightLE f y a b ∧ a ≠ b) ∧
      ¬ ∃ c, (TightLE f y c b ∧ c ≠ b) ∧ TightLE f y a c ∧ a ≠ c := fun a b => by
    rw [mem_coverPairs, claim_5_2_covers_iff hy.1]
  let G : SimpleGraph ι := SimpleGraph.fromRel fun a b => (a, b) ∈ coverPairs f y
  have hG : ∀ a b, G.Adj a b ↔ (a, b) ∈ coverPairs f y ∨ (b, a) ∈ coverPairs f y := fun a b => by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with h1 | h1
    · exact ((hcov _ _).1 h1).1.2
    · exact ((hcov _ _).1 h1).1.2.symm
  have hfree : G.CliqueFree (2 + 1) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.1 hs
    rw [hG, hcov, hcov] at hab hac hbc
    have hanti : ∀ p q, TightLE f y p q → TightLE f y q p → p = q := fun p q => hp.antisymm p q
    have htri : ∀ p q r, (TightLE f y p q ∧ p ≠ q) → (TightLE f y q r ∧ q ≠ r) →
        ((TightLE f y p r ∧ p ≠ r) ∧
          ¬ ∃ c, (TightLE f y c r ∧ c ≠ r) ∧ TightLE f y p c ∧ p ≠ c) → False :=
      fun p q r h1 h2 h3 => h3.2 ⟨q, h2, h1.1, h1.2⟩
    have hcyc : ∀ p q r, (TightLE f y p q ∧ p ≠ q) → (TightLE f y q r ∧ q ≠ r) →
        (TightLE f y r p ∧ r ≠ p) → False :=
      fun p q r h1 h2 h3 => h1.2 (hanti p q h1.1 (h2.1.trans h3.1))
    rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases hbc with h3 | h3
    · exact htri a b c h1.1 h3.1 h2
    · exact htri a c b h2.1 h3.1 h1
    · exact hcyc a b c h1.1 h3.1 h2.1
    · exact htri c a b h2.1 h1.1 h3
    · exact htri b a c h1.1 h2.1 h3
    · exact hcyc b a c h1.1 h2.1 h3.1
    · exact htri b c a h3.1 h2.1 h1
    · exact htri c b a h3.1 h1.1 h2
  have h1 := hfree.card_edgeFinset_le
  have h2 : (coverPairs f y).card ≤ G.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp' => ?_) ?_
    · simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (hG _ _).2 (Or.inl hp')
    · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
      rcases Sym2.eq_iff.1 he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Prod.ext h3 h4
      · simp only at h3 h4
        subst h3 h4
        have e1 := ((hcov _ _).1 hab).1
        have e2 := ((hcov _ _).1 hcd).1
        exact absurd (hp.antisymm _ _ e1.1 e2.1) e1.2
  refine h2.trans (h1.trans ?_)
  rw [SimpleGraph.turanNumber_two]

/-- The number `n² / 4` is attained: for each finite set of players there is a convex game and an
extreme point of its core with so many adjacent extreme points. The tight sets are the sets that
contain all of `A` as soon as they contain a player outside `A`, where `A` has `n / 2` members. -/
theorem claim_5_2_adjacent_sharp_attained (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ f : Finset ι → ℝ, IsConvexGame f ∧ ∃ y ∈ (core f).extremePoints ℝ,
      {z | IsAdjacent (core f) y z}.ncard = Fintype.card ι ^ 2 / 4 := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι / 2) (by rw [Finset.card_univ]; omega)
  let L : Set (Finset ι) := {S | ∀ b ∈ S, b ∉ A → A ⊆ S}
  have hL : IsSublattice L := by
    refine ⟨fun S hS T hT b hb hbA => ?_, fun S hS T hT b hb hbA => ?_⟩
    · rcases Finset.mem_union.1 hb with h1 | h1
      · exact (hS b h1 hbA).trans Finset.subset_union_left
      · exact (hT b h1 hbA).trans Finset.subset_union_right
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hb
      exact Finset.subset_inter (hS b h1 hbA) (hT b h2 hbA)
  obtain ⟨hf, hy, ht⟩ := claim_5_2_tight_converse hL (by intro b hb; simp at hb)
    (fun _ _ _ => Finset.subset_univ A)
  have ht' : ∀ S, IsTight (sublatticeGame L) (fun _ => 1) S ↔ ∀ b ∈ S, b ∉ A → A ⊆ S :=
    fun S => Set.ext_iff.1 ht S
  have hle : ∀ i j, TightLE (sublatticeGame L) (fun _ => 1) i j ↔ i = j ∨ (i ∈ A ∧ j ∉ A) := by
    intro i j
    rw [tightLE_iff_forall hy]
    constructor
    · intro h1
      by_cases hj : j ∈ A
      · refine Or.inl (Finset.mem_singleton.1 (h1 {j} (Finset.mem_singleton_self j)
          ((ht' _).2 fun b hb hbA => ?_)))
        exact absurd (Finset.mem_singleton.1 hb ▸ hj) hbA
      · have := h1 (insert j A) (Finset.mem_insert_self j A)
          ((ht' _).2 fun _ _ _ => Finset.subset_insert j A)
        rcases Finset.mem_insert.1 this with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h2, hj⟩
    · rintro (rfl | ⟨h1, h2⟩) S hS hT
      · exact hS
      · exact (ht' S).1 hT j hS h2 h1
  have hp : IsPartialOrder ι (TightLE (sublatticeGame L) fun _ => 1) := by
    refine { toIsPreorder := claim_5_2_tightLE_preorder _ _, antisymm := fun a b hab hba => ?_ }
    rw [hle] at hab hba
    rcases hab with h1 | h1
    · exact h1
    · rcases hba with h2 | h2
      · exact h2.symm
      · exact absurd h2.1 h1.2
  have hext := theorem_5_2_9_b hf hy hp
  refine ⟨_, hf, _, hext, ?_⟩
  rw [(claim_5_2_adjacent_count hf hext).2]
  have hcov : coverPairs (sublatticeGame L) (fun _ => 1) = A ×ˢ Aᶜ := by
    ext ⟨a, b⟩
    rw [mem_coverPairs, claim_5_2_covers_iff hy, Finset.mem_product, Finset.mem_compl]
    simp only [hle]
    constructor
    · rintro ⟨⟨h1 | h1, h2⟩, _⟩
      · exact absurd h1 h2
      · exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Or.inr ⟨h1, h2⟩, fun e => h2 (e ▸ h1)⟩, ?_⟩
      rintro ⟨c, ⟨h3 | h3, h4⟩, h5 | h5, h6⟩
      · exact h4 h3
      · exact h4 h3
      · exact h6 h5
      · exact h5.2 h3.1
  rw [hcov, Finset.card_product, Finset.card_compl, hA]
  generalize Fintype.card ι = n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e1 : 2 * m / 2 = m := by omega
    have e2 : 2 * m - m = m := by omega
    have e3 : (2 * m) ^ 2 = 4 * (m * m) := by ring
    rw [e1, e2, e3]; omega
  · have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : 2 * m + 1 - m = m + 1 := by omega
    have e3 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [e1, e2, e3]; omega

/-! ### Consecutive players -/

/-- For a strictly supermodular game consecutive players of the permutation that generates `y` are
related by `C`. -/
theorem consecutive_cover_of_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ}
    (hj : j + 1 < Fintype.card ι) :
    π ⟨j, by omega⟩ ∈ tightCovers f (greedy f π) (π ⟨j + 1, hj⟩) := by
  have hy := greedy_extreme h π
  refine cover_of_consecutive h.empty hy.1 hj ?_
  rcases (theorem_5_2_9_e h hs hy).total (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩) with h1 | h1
  · exact h1
  · have h2 := greedy_tightLE_pos h.empty hy.1 h1
    simp [Fin.le_def] at h2

/-- **Topkis, p. 234**: if `f` is strictly supermodular, then for each extreme point of the core
there are exactly `n - 1` pairs `(i', i'')` with `i' ∈ C(y, i'')`, and there are exactly `n - 1`
adjacent extreme points. (For `n = 0` this is `0`.) -/
theorem claim_5_2_adjacent_strict [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (hs : StrictSupermodularOn f Set.univ) {y : ι → ℝ} (hy : y ∈ (core f).extremePoints ℝ) :
    (coverPairs f y).card = Fintype.card ι - 1 ∧
      {z | IsAdjacent (core f) y z}.ncard = Fintype.card ι - 1 := by
  rw [(claim_5_2_adjacent_count h hy).2, and_self]
  obtain ⟨π, rfl⟩ := exists_greedy_eq h hy
  rw [← Finset.card_range (Fintype.card ι - 1)]
  symm
  refine Finset.card_bij (fun j hj => (π ⟨j, by rw [Finset.mem_range] at hj; omega⟩,
    π ⟨j + 1, by rw [Finset.mem_range] at hj; omega⟩)) (fun j hj => ?_) (fun j hj k hk e => ?_) ?_
  · exact mem_coverPairs.2 (consecutive_cover_of_strict h hs π _)
  · have := π.injective (Prod.ext_iff.1 e).1
    exact Fin.ext_iff.1 this
  · rintro ⟨a, b⟩ hab
    obtain ⟨ρ, j, hj, h1, _, _, h2, h3⟩ :=
      claim_5_2_cover_permutation h hy (mem_coverPairs.1 hab)
    have h4 : π = ρ := (lemma_5_2_2 h).1 hs h1
    subst h4
    exact ⟨j, Finset.mem_range.2 (by omega), Prod.ext h3 h2⟩

/-- **Topkis, pp. 234-235**: let the greedy algorithm generate `y'` with a permutation in which `i'`
is directly before `i''`, and `y''` with the permutation after `i'` and `i''` change places. Either
`i' ∈ C(y', i'')`, and then `y''` is an extreme point adjacent to `y'`; or `i' ∉ B(y', i'')`, and
then `y'' = y'`. -/
theorem claim_5_2_exchange_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    (π : Fin (Fintype.card ι) ≃ ι) {j : ℕ} (hj : j + 1 < Fintype.card ι) {i' i'' : ι}
    (h' : π ⟨j, by omega⟩ = i') (h'' : π ⟨j + 1, hj⟩ = i'') :
    (i' ∈ tightCovers f (greedy f π) i'' ∧
        greedy f (swapPlayers π i' i'') ≠ greedy f π ∧
        IsAdjacent (core f) (greedy f π) (greedy f (swapPlayers π i' i''))) ∨
      (i' ∉ tightHull f (greedy f π) i'' ∧
        greedy f (swapPlayers π i' i'') = greedy f π) := by
  subst h' h''
  have hy := greedy_extreme h π
  have hij : π ⟨j, by omega⟩ ≠ π ⟨j + 1, hj⟩ := fun e => by
    have := Fin.ext_iff.1 (π.injective e); simp at this
  have he := greedy_exchange_eq_transfer f π hj
  have hg := exchangeGain_pos_iff h π hj
  rw [swapPlayers_eq_exchange, ← tightLE_iff_mem hy.1]
  by_cases hle : TightLE f (greedy f π) (π ⟨j, by omega⟩) (π ⟨j + 1, hj⟩)
  · refine Or.inl ⟨cover_of_consecutive h.empty hy.1 hj hle, fun e => ?_, ?_⟩
    · have := congrFun e (π ⟨j, by omega⟩)
      rw [he, transfer_fst hij] at this
      linarith [hg.2 hle]
    · refine (theorem_5_2_12 h hy (greedy_extreme h _)).2 ⟨_, _, ⟨?_, ?_, fun k h1 h2 => ?_⟩,
        cover_of_consecutive h.empty hy.1 hj hle⟩
      · rw [he, transfer_fst hij]; linarith [hg.2 hle]
      · rw [he, transfer_snd hij]; linarith [hg.2 hle]
      · rw [he, transfer_of_ne h1 h2]
  · refine Or.inr ⟨hle, ?_⟩
    have h0 : exchangeGain f π j hj = 0 :=
      le_antisymm (not_lt.1 fun hpos => hle (hg.1 hpos)) (exchangeGain_nonneg h.supermodular π hj)
    rw [he, h0]
    funext k
    simp [transfer]

/-- Adjacent extreme points come from permutations that differ by an exchange. -/
theorem exchange_of_adjacent [DecidableEq ι] {f : Finset ι → ℝ} (h : IsConvexGame f)
    {y' y'' : ι → ℝ} (hadj : IsAdjacent (core f) y' y'') :
    ∃ (π : Fin (Fintype.card ι) ≃ ι) (j : ℕ) (hj : j + 1 < Fintype.card ι),
      y' = greedy f π ∧ y'' = greedy f (exchange π j hj) ∧ 0 < exchangeGain f π j hj := by
  obtain ⟨i', i'', ⟨h1, _, h3⟩, hc⟩ := (theorem_5_2_12 h hadj.1 hadj.2.1).1 hadj
  obtain ⟨π, j, hj, h4, _, _, h5, h6⟩ := claim_5_2_cover_permutation h hadj.1 hc
  obtain ⟨h7, h8, _, _, h9⟩ :=
    claim_5_2_two_components_permutation h hadj.1 hadj.2.1 h1 h3 h4 hj h6 h5
  refine ⟨π, j, hj, h4, ?_, by linarith⟩
  rw [h8, ← swapPlayers_eq_exchange, h5, h6]

end Topkis.ConvexGames
