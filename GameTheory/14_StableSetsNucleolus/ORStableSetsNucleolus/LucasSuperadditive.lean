/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.LucasNoStableSet

/-!
# A superadditive game without a stable set (O&R, §14.2, p. 279, claim 14.2 e)

O&R (p. 279) remark that Lucas (1969) found a game, "satisfying superadditivity", that has no
stable set. Lucas's printed game `lucasGame` (`ORStableSetsNucleolus.LucasGame`) is not
superadditive; his §8 (W. F. Lucas, RAND RM-5543, 1968 = Trans. AMS 137 (1969) 219–229) passes
to its superadditive cover by the method of Gillies (D. B. Gillies, "Solutions to general
non-zero-sum games", Annals of Mathematics Studies 40, 1959, pp. 68–69):
`v'(S) = max ∑_h v(S_h)` over the partitions `{S_1, …, S_m}` of `S`. This module formalises
that step.

**The cover.** `lucasCoverV S` is the maximum of `∑_{T ∈ F} v(T)` over the families `F` of
pairwise disjoint coalitions of `lucasPositive` (the 21 coalitions of positive worth, `N`
included) contained in `S` (`lucasCoverFamilies`). Since every other coalition, in particular
every singleton, has worth `0`, this is Gillies's maximum over partitions of `S` into Lucas's
coalitions and singletons. The empty family always qualifies, so the maximum is taken over a
nonempty finite set (`Finset.sup'`).

* `v ≤ v'` (`lucasV_le_coverV`), `v'(N) = 5` (`lucasCoverV_univ`; upper bound from the core
  point `c₀ = (1,0,1,0,1,0,1,0,1,0)`: `∑_F v(T) ≤ ∑_F c₀(T) ≤ c₀(N)`,
  `lucas_coverV_le_of_mem_core`), `v'({h}) = 0` (`lucasCoverV_singleton`), and Lucas's remark
  `v'(S) = v(S)` whenever `v(S) > 0` (`lucasCoverGame_v_eq_of_pos`).
* Lucas's printed game is not superadditive (`lucasGame_not_isSuperadditive`);
  `lucasCoverGame` is superadditive (`lucasCoverGame_isSuperadditive`: the union of maximising
  families of two disjoint coalitions is admissible for their union), hence cohesive
  (`lucasCoverGame_isCohesive`).
* Both games have the same imputations (`lucasCover_imputations`) and the same domination
  relation up to the coalition used (`lucas_dominates_cover_of_dominates`,
  `lucas_exists_dominates_of_dominates_cover`: if `y` dominates `x` via `S` in the cover, then
  via some member `T` of a maximising family for `S` in Lucas's game, since otherwise
  `y(S) ≥ ∑_F y(T) > ∑_F v(T) = v'(S)`), hence the same stable sets
  (`lucas_isStableSet_cover_iff`).
* **Claim 14.2 e** (`claim_14_2_e`): a superadditive game with no stable set; and
  `claim_14_2_e_printed`: Lucas's printed (not superadditive) game has none.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### Gillies's superadditive cover of Lucas's game -/

/-- The families admissible in the superadditive cover at `S` (Lucas §8, Gillies 1959): the
pairwise disjoint families of coalitions of positive worth (`lucasPositive`) contained in
`S`. -/
def lucasCoverFamilies (S : Finset (Fin 10)) : Finset (Finset (Finset (Fin 10))) :=
  lucasPositive.powerset.filter fun F =>
    (∀ T ∈ F, T ⊆ S) ∧ ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint T T'

/-- Membership in `lucasCoverFamilies`. -/
theorem lucas_mem_coverFamilies {S : Finset (Fin 10)} {F : Finset (Finset (Fin 10))} :
    F ∈ lucasCoverFamilies S ↔ F ⊆ lucasPositive ∧ (∀ T ∈ F, T ⊆ S) ∧
      ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint T T' := by
  rw [lucasCoverFamilies, Finset.mem_filter, Finset.mem_powerset]

/-- The empty family is admissible at every `S`. -/
theorem lucas_empty_mem_coverFamilies (S : Finset (Fin 10)) :
    (∅ : Finset (Finset (Fin 10))) ∈ lucasCoverFamilies S :=
  lucas_mem_coverFamilies.2 ⟨Finset.empty_subset _, by simp, by simp⟩

/-- **Lucas, §8** (Gillies 1959, pp. 68–69). The superadditive cover
`v'(S) = max ∑_{T ∈ F} v(T)` over the admissible families `F` at `S`. Irreducible, so that
elaboration never tries to evaluate the maximum over the `2²¹` subfamilies. -/
@[irreducible] def lucasCoverV (S : Finset (Fin 10)) : ℝ :=
  (lucasCoverFamilies S).sup' ⟨∅, lucas_empty_mem_coverFamilies S⟩
    fun F => ∑ T ∈ F, lucasV T

/-- Every admissible family gives a lower bound for the cover. -/
theorem lucas_sum_le_coverV {S : Finset (Fin 10)} {F : Finset (Finset (Fin 10))}
    (hF : F ∈ lucasCoverFamilies S) : ∑ T ∈ F, lucasV T ≤ lucasCoverV S := by
  unfold lucasCoverV
  exact Finset.le_sup' (fun F => ∑ T ∈ F, lucasV T) hF

/-- The cover is attained by some admissible family. -/
theorem lucas_coverV_attained (S : Finset (Fin 10)) :
    ∃ F ∈ lucasCoverFamilies S, lucasCoverV S = ∑ T ∈ F, lucasV T := by
  unfold lucasCoverV
  exact Finset.exists_mem_eq_sup' _ _

/-- The empty set is not a coalition of positive worth. -/
theorem lucas_empty_not_mem_positive : (∅ : Finset (Fin 10)) ∉ lucasPositive := by
  decide +kernel

/-- `v ≤ v'`. -/
theorem lucasV_le_coverV (S : Finset (Fin 10)) : lucasV S ≤ lucasCoverV S := by
  by_cases hS : S ∈ lucasPositive
  · have hF : ({S} : Finset (Finset (Fin 10))) ∈ lucasCoverFamilies S :=
      lucas_mem_coverFamilies.2 ⟨Finset.singleton_subset_iff.2 hS,
        fun T hT => (Finset.mem_singleton.1 hT).le, fun T hT T' hT' hne => absurd
          ((Finset.mem_singleton.1 hT).trans (Finset.mem_singleton.1 hT').symm) hne⟩
    simpa using lucas_sum_le_coverV hF
  · have h0 : lucasV S = 0 := lucasV_eq_zero hS
    rw [h0]
    simpa using lucas_sum_le_coverV (lucas_empty_mem_coverFamilies S)

/-- The cover vanishes on `S` when every subset of `S` has worth `0`. -/
theorem lucas_coverV_eq_zero {S : Finset (Fin 10)} (h : ∀ T ⊆ S, lucasV T = 0) :
    lucasCoverV S = 0 := by
  obtain ⟨F, hF, hFeq⟩ := lucas_coverV_attained S
  rw [hFeq]
  exact Finset.sum_eq_zero fun T hT => h T ((lucas_mem_coverFamilies.1 hF).2.1 T hT)

/-- Lucas's worth of the empty set is `0`. -/
theorem lucasV_empty : lucasV ∅ = 0 := lucasGame.v_empty

/-- **Lucas, §8.** The superadditive cover `(N, v')` of Lucas's game, `N = {1, …, 10}` (indices
`0, …, 9` of `Fin 10`). -/
def lucasCoverGame : TUGame (Fin 10) where
  N := Finset.univ
  v := lucasCoverV
  v_empty := lucas_coverV_eq_zero fun T hT => by
    rw [Finset.subset_empty.1 hT]
    exact lucasV_empty

/-- The worth function of `lucasCoverGame` is `lucasCoverV`. -/
theorem lucasCoverGame_v (S : Finset (Fin 10)) : lucasCoverGame.v S = lucasCoverV S := rfl

/-- The worth function of `lucasGame` is `lucasV`. -/
theorem lucasGame_v (S : Finset (Fin 10)) : lucasGame.v S = lucasV S := rfl

/-- `v(S) ≤ v'(S)` for every `S`, in terms of the two games. -/
theorem lucasGame_v_le_cover (S : Finset (Fin 10)) : lucasGame.v S ≤ lucasCoverGame.v S := by
  rw [lucasGame_v, lucasCoverGame_v]
  exact lucasV_le_coverV S

/-- The cover is bounded by `x(S)` for every core point `x` of Lucas's game. -/
theorem lucas_coverV_le_of_mem_core {x : Fin 10 → ℝ} (hx : x ∈ lucasGame.core)
    (S : Finset (Fin 10)) : lucasCoverGame.v S ≤ ∑ i ∈ S, x i := by
  have hx' := (lucasGame.mem_core_iff x).1 hx
  have hnn : ∀ i, 0 ≤ x i := fun i => by
    have h := hx'.2 {i} ⟨Finset.singleton_nonempty i, Finset.subset_univ _⟩
    rwa [lucasV_singleton, Finset.sum_singleton] at h
  have hT : ∀ T, lucasV T ≤ ∑ i ∈ T, x i := fun T => by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [lucasV_empty, Finset.sum_empty]
    · exact hx'.2 T ⟨hne, Finset.subset_univ _⟩
  rw [lucasCoverGame_v]
  unfold lucasCoverV
  refine Finset.sup'_le _ _ fun F hF => ?_
  obtain ⟨-, hsub, hdisj⟩ := lucas_mem_coverFamilies.1 hF
  calc ∑ T ∈ F, lucasV T ≤ ∑ T ∈ F, ∑ i ∈ T, x i := Finset.sum_le_sum fun T _ => hT T
    _ = ∑ i ∈ F.biUnion id, x i :=
        (Finset.sum_biUnion fun T hT T' hT' h => hdisj T hT T' hT' h).symm
    _ ≤ ∑ i ∈ S, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hsub)
          fun i _ _ => hnn i

/-- The point `c₀ = (1,0,1,0,1,0,1,0,1,0)` (each odd player of Lucas gets `1`) is in the core
of Lucas's game. -/
theorem lucas_c0_mem_core : lucasVec (fun _ => 1) ∈ lucasGame.core :=
  lucasVec_mem_core (fun _ _ => ⟨zero_le_one, le_rfl⟩) (by rw [lucas_sum_odd]; norm_num)

/-- `v'(N) = 5 = v(N)`. -/
theorem lucasCoverV_univ : lucasCoverGame.v Finset.univ = 5 := by
  refine le_antisymm ?_ (lucasV_univ ▸ lucasGame_v_le_cover Finset.univ)
  have h := lucas_coverV_le_of_mem_core lucas_c0_mem_core Finset.univ
  have hN := ((lucasGame.mem_core_iff _).1 lucas_c0_mem_core).1
  rw [show lucasGame.N = Finset.univ from rfl, lucasV_univ] at hN
  linarith

/-- `v'({h}) = 0` for every player `h`. -/
theorem lucasCoverV_singleton (i : Fin 10) : lucasCoverGame.v {i} = 0 := by
  rw [lucasCoverGame_v]
  exact lucas_coverV_eq_zero fun T hT => by
    rcases Finset.subset_singleton_iff.1 hT with rfl | rfl
    · exact lucasV_empty
    · exact lucasV_singleton i

/-! ### Superadditivity -/

/-- **Lucas, §8** (Gillies 1959). The cover `v'` is superadditive: the union of maximising
families for two disjoint coalitions is admissible for their union. -/
theorem lucasCoverGame_isSuperadditive : lucasCoverGame.IsSuperadditive := by
  intro S T _ _ hST
  obtain ⟨F, hF, hFeq⟩ := lucas_coverV_attained S
  obtain ⟨F', hF', hF'eq⟩ := lucas_coverV_attained T
  obtain ⟨hFp, hFs, hFd⟩ := lucas_mem_coverFamilies.1 hF
  obtain ⟨hF'p, hF's, hF'd⟩ := lucas_mem_coverFamilies.1 hF'
  have hdisjF : Disjoint F F' := by
    rw [Finset.disjoint_left]
    intro U hU hU'
    have hU0 : U = ∅ := Finset.subset_empty.1 fun a ha =>
      (Finset.disjoint_left.1 hST (hFs U hU ha) (hF's U hU' ha)).elim
    exact lucas_empty_not_mem_positive (hU0 ▸ hFp hU)
  have hmem : F ∪ F' ∈ lucasCoverFamilies (S ∪ T) := by
    refine lucas_mem_coverFamilies.2 ⟨Finset.union_subset hFp hF'p, fun U hU => ?_,
      fun U hU U' hU' hne => ?_⟩
    · rcases Finset.mem_union.1 hU with h | h
      · exact (hFs U h).trans Finset.subset_union_left
      · exact (hF's U h).trans Finset.subset_union_right
    · rcases Finset.mem_union.1 hU with h | h <;> rcases Finset.mem_union.1 hU' with h' | h'
      · exact hFd U h U' h' hne
      · exact hST.mono (hFs U h) (hF's U' h')
      · exact (hST.mono (hFs U' h') (hF's U h)).symm
      · exact hF'd U h U' h' hne
  rw [lucasCoverGame_v, lucasCoverGame_v, lucasCoverGame_v]
  rw [hFeq, hF'eq, ← Finset.sum_union hdisjF]
  exact lucas_sum_le_coverV hmem

/-- The cover is cohesive (`claim_13_1_a`). -/
theorem lucasCoverGame_isCohesive : lucasCoverGame.IsCohesive :=
  claim_13_1_a lucasCoverGame_isSuperadditive

/-! ### Same imputations, same domination, same stable sets -/

/-- **Lucas, §8.** The cover has the same imputations as Lucas's game (`v'(N) = v(N)`,
`v'({h}) = v({h}) = 0`). -/
theorem lucasCover_imputations : imputations lucasCoverGame = imputations lucasGame := by
  ext x
  change (∑ i ∈ Finset.univ, x i = lucasCoverGame.v Finset.univ ∧
      ∀ i ∈ Finset.univ, lucasCoverGame.v {i} ≤ x i) ↔
    (∑ i ∈ Finset.univ, x i = lucasGame.v Finset.univ ∧
      ∀ i ∈ Finset.univ, lucasGame.v {i} ≤ x i)
  simp only [lucasCoverV_univ, lucasV_univ, lucasCoverV_singleton, lucasV_singleton]

/-- Domination in Lucas's game implies domination (via the same coalition) in the cover. -/
theorem lucas_dominates_cover_of_dominates {S : Finset (Fin 10)} {x y : Fin 10 → ℝ}
    (h : Dominates lucasGame S y x) : Dominates lucasCoverGame S y x := by
  obtain ⟨hS, hy, hx, hlt, hle⟩ := h
  rw [← lucasCover_imputations] at hy hx
  exact ⟨hS, hy, hx, hlt, hle.trans (lucasGame_v_le_cover S)⟩

/-- **Lucas, §8** (Gillies 1959). If `y` dominates `x` via `S` in the cover, then `y`
dominates `x` in Lucas's game via some `T ⊆ S` (a member of a maximising family for `S`):
otherwise `y(S) ≥ ∑_F y(T) > ∑_F v(T) = v'(S)`. -/
theorem lucas_exists_dominates_of_dominates_cover {S : Finset (Fin 10)} {x y : Fin 10 → ℝ}
    (h : Dominates lucasCoverGame S y x) : ∃ T ⊆ S, Dominates lucasGame T y x := by
  obtain ⟨hS, hy, hx, hlt, hle⟩ := h
  rw [lucasCover_imputations] at hy hx
  have hy0 : ∀ i, 0 ≤ y i := (lucas_mem_imputations.1 hy).1
  have hx0 : ∀ i, 0 ≤ x i := (lucas_mem_imputations.1 hx).1
  obtain ⟨F, hF, hFeq⟩ := lucas_coverV_attained S
  obtain ⟨hFp, hFs, hFd⟩ := lucas_mem_coverFamilies.1 hF
  rw [lucasCoverGame_v] at hle
  by_contra hno
  have hgt : ∀ T ∈ F, lucasV T < ∑ i ∈ T, y i := by
    intro T hT
    by_contra hc
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 =>
      lucas_empty_not_mem_positive (h0 ▸ hFp hT)
    exact hno ⟨T, hFs T hT, ⟨hne, Finset.subset_univ _⟩, hy, hx,
      fun i hi => hlt i (hFs T hT hi), not_lt.1 hc⟩
  have hpos : 0 < ∑ i ∈ S, y i := by
    obtain ⟨i, hi⟩ := hS.1
    exact Finset.sum_pos' (fun i _ => hy0 i) ⟨i, hi, lt_of_le_of_lt (hx0 i) (hlt i hi)⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [Finset.sum_empty] at hFeq
    linarith
  · have h1 : ∑ T ∈ F, lucasV T < ∑ T ∈ F, ∑ i ∈ T, y i :=
      Finset.sum_lt_sum_of_nonempty hFne hgt
    have h2 : ∑ T ∈ F, ∑ i ∈ T, y i = ∑ i ∈ F.biUnion id, y i :=
      (Finset.sum_biUnion fun T hT T' hT' h => hFd T hT T' hT' h).symm
    have h3 : ∑ i ∈ F.biUnion id, y i ≤ ∑ i ∈ S, y i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hFs)
        fun i _ _ => hy0 i
    linarith

/-- **Lucas, §8.** The two games have the same domination relation between imputations. -/
theorem lucas_exists_dominates_cover_iff (x y : Fin 10 → ℝ) :
    (∃ S, Dominates lucasCoverGame S y x) ↔ ∃ S, Dominates lucasGame S y x := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨T, -, hT⟩ := lucas_exists_dominates_of_dominates_cover hS
    exact ⟨T, hT⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, lucas_dominates_cover_of_dominates hS⟩

/-- **Lucas, §8.** The cover and Lucas's game have the same stable sets. -/
theorem lucas_isStableSet_cover_iff (Y : Set (Fin 10 → ℝ)) :
    IsStableSet lucasCoverGame Y ↔ IsStableSet lucasGame Y := by
  unfold IsStableSet IsInternallyStable IsExternallyStable
  rw [lucasCover_imputations]
  constructor
  · rintro ⟨hY, hint, hext⟩
    refine ⟨hY, fun y hy z hz S hd => hint y hy z hz S (lucas_dominates_cover_of_dominates hd),
      fun z hz hzY => ?_⟩
    obtain ⟨y, hyY, S, hd⟩ := hext z hz hzY
    obtain ⟨T, -, hT⟩ := lucas_exists_dominates_of_dominates_cover hd
    exact ⟨y, hyY, T, hT⟩
  · rintro ⟨hY, hint, hext⟩
    refine ⟨hY, fun y hy z hz S hd => ?_, fun z hz hzY => ?_⟩
    · obtain ⟨T, -, hT⟩ := lucas_exists_dominates_of_dominates_cover hd
      exact hint y hy z hz T hT
    · obtain ⟨y, hyY, S, hd⟩ := hext z hz hzY
      exact ⟨y, hyY, S, lucas_dominates_cover_of_dominates hd⟩

/-- **Lucas, §8.** The cover has no stable set. -/
theorem lucasCoverGame_not_exists_stableSet : ¬ ∃ Y, IsStableSet lucasCoverGame Y := by
  rintro ⟨Y, hY⟩
  exact lucasGame_not_exists_stableSet ⟨Y, (lucas_isStableSet_cover_iff Y).1 hY⟩

/-! ### Lucas's remark: `v' = v` on coalitions of positive worth -/

/-- The core point `(1,0,1,0,1,0,0,1,1,0)` of Lucas's game (Lucas's player `7` gets `0`). -/
theorem lucas_c7_mem_core : (![1, 0, 1, 0, 1, 0, 0, 1, 1, 0] : Fin 10 → ℝ) ∈ lucasGame.core := by
  have hB := lucas_B_mk (c0 := 1) (c2 := 1) (c4 := 1) (c6 := 0) (c8 := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have he : (![1, 0, 1, 0, 1, 0, 0, 1, 1, 0] : Fin 10 → ℝ) =
      ![1, 1 - 1, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0, 1, 1 - 1] := by
    ext i; fin_cases i <;> norm_num
  rw [he]
  exact lucas_mem_core_of_B hB (by norm_num)

/-- The core point `(1,0,1,0,1,0,1,0,0,1)` of Lucas's game (Lucas's player `9` gets `0`). -/
theorem lucas_c9_mem_core : (![1, 0, 1, 0, 1, 0, 1, 0, 0, 1] : Fin 10 → ℝ) ∈ lucasGame.core := by
  have hB := lucas_B_mk (c0 := 1) (c2 := 1) (c4 := 1) (c6 := 1) (c8 := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have he : (![1, 0, 1, 0, 1, 0, 1, 0, 0, 1] : Fin 10 → ℝ) =
      ![1, 1 - 1, 1, 1 - 1, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0] := by
    ext i; fin_cases i <;> norm_num
  rw [he]
  exact lucas_mem_core_of_B hB (by norm_num)

/-- **Lucas, §8** (remark). `v'(S) = v(S)` for every coalition with `v(S) > 0`: for each of
Lucas's 21 coalitions `S` one of the core points `(1,0,1,0,1,0,0,1,1,0)`,
`(1,0,1,0,1,0,1,0,0,1)` has `x(S) = v(S)`, and `v'(S) ≤ x(S)` for core points. -/
theorem lucasCoverGame_v_eq_of_pos {S : Finset (Fin 10)} (h : 0 < lucasGame.v S) :
    lucasCoverGame.v S = lucasGame.v S := by
  refine le_antisymm ?_ (lucasGame_v_le_cover S)
  have hS := lucas_mem_positive_of_pos h
  simp only [lucasPositive, lucasPairs, lucasThrees, lucasTwos, Finset.mem_insert,
    Finset.mem_union, Finset.mem_singleton, or_assoc] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (refine (lucas_coverV_le_of_mem_core lucas_c7_mem_core _).trans (le_of_eq ?_)
       first
       | rw [lucasV_univ, lucas_sum_univ]
       | rw [lucasV_odd, lucas_sum_odd]
       | rw [lucasV_pair (by decide +kernel)]
       | rw [lucasV_three (by decide +kernel)]
       | rw [lucasV_two (by decide +kernel)]
       norm_num
       done)
    | (refine (lucas_coverV_le_of_mem_core lucas_c9_mem_core _).trans (le_of_eq ?_)
       rw [lucasV_two (by decide +kernel)]
       norm_num)

/-- Lucas's printed game is not superadditive: `v(12) + v(34) = 2 > 0 = v(1234)` (Lucas §8). -/
theorem lucasGame_not_isSuperadditive : ¬ lucasGame.IsSuperadditive := by
  intro hsa
  have h := hsa {0, 1} {2, 3} ⟨⟨0, by simp⟩, Finset.subset_univ _⟩
    ⟨⟨2, by simp⟩, Finset.subset_univ _⟩ (by decide)
  rw [lucasV_pair (by decide +kernel), lucasV_pair (by decide +kernel),
    lucasV_eq_zero (by decide +kernel)] at h
  norm_num at h

/-! ### Claim 14.2 e -/

/-- **Claim** (O&R, §14.2, p. 279). There is a (superadditive) game with no stable set
(Lucas 1969): Gillies's superadditive cover of Lucas's ten-player game (Lucas §8). -/
theorem claim_14_2_e :
    ∃ G : TUGame (Fin 10), G.IsSuperadditive ∧ ¬ ∃ Y, IsStableSet G Y :=
  ⟨lucasCoverGame, lucasCoverGame_isSuperadditive, lucasCoverGame_not_exists_stableSet⟩

/-- **Claim** (O&R, §14.2, p. 279), Lucas's printed game (Lucas 1969, §3), which is not
superadditive: it has no stable set. -/
theorem claim_14_2_e_printed : ¬ ∃ Y, IsStableSet lucasGame Y :=
  lucasGame_not_exists_stableSet

end OR.StableSetsNucleolus
