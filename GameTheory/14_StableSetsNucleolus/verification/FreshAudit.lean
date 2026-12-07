import ORCore.Exercises13_2
import ORCore.Examples
import ORCore.Exchange
import ORCore.Market
import ORCore.Balanced
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import MWGWelfareBargaining.Nucleolus
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Imputations, domination and stable sets (O&R, §14.1–14.2, pp. 277–280)

Games are ORCore's `TUGame U` (a `Finset` of players `N` in a universe `U`, `v ∅ = 0`); payoff
profiles are `x : U → ℝ`, whose values outside `N` are irrelevant (as for ORCore's core).
This module sets up the vocabulary the whole chapter uses.

* **Imputations** (p. 278): feasible profiles with `xᵢ ≥ v({i})` for `i ∈ N` (`imputations`);
  the set is nonempty iff `∑ᵢ v({i}) ≤ v(N)` (`imputations_nonempty_iff`), in particular for
  cohesive games (`imputations_nonempty_of_cohesive`). Core points are imputations
  (`core_subset_imputations`).
* **Excess** (p. 283): `e(S, x) = v(S) - x(S)` (`excess`), zero at `N` for imputations.
* **Domination** (p. 278): `x ≻_S y` (`Dominates`): `S` a coalition, `x, y` imputations,
  `xᵢ > yᵢ` on `S`, `x(S) ≤ v(S)`; `D(Y)` (`domSet`).
* **Simple games** (ORCore `TUGame.IsSimple`): winning and minimal winning coalitions
  (`IsWinning`, `IsMinimalWinning`); **dummy players** (`IsDummy`, Exercise 280.4).
* Claim 14.2 a: for cohesive games, `S` has an objection to the imputation `y` iff some
  `S`-feasible vector beats `y` on `S` (`claim_14_2_a`). Key lemma: in a cohesive game
  `v(S) + ∑_{j ∉ S} v({j}) ≤ v(N)` (`cohesive_add_sum_singletons`).
* Claim 14.2 b: the core is the set of undominated imputations (`claim_14_2_b`); `⊆` always
  (`core_subset_undominated`), `⊇` needs cohesiveness (`claim_14_2_b_printed_false`).
* Definition 279.1 (stable sets, `IsStableSet`, `definition_279_1`) and its reformulation
  `Y = X \ D(Y)` (`claim_14_2_c`, with the internal and external halves).
* Proposition 279.2 (a)–(c). The proof of (b) needs internal stability of the larger set as
  well (correction).
* Exercise 280.1: in a simple cohesive game the imputations vanishing off a minimal winning
  coalition form a stable set (`exercise_280_1`); without cohesiveness this fails
  (`exercise_280_1_printed_false`).
* Exercise 280.4: a dummy gets `v({i})` in every member of every stable set
  (`exercise_280_4`; no cohesiveness needed).
* Instances for the hypotheses: additive games (every player a dummy, `X` = core = a stable
  set) and unanimity games (simple, cohesive, `{j}` minimal winning).

Verbal or cited (source map): the two approaches of §14.1 (claim 14.1 a), the existence of
games without stable sets (Lucas 1969, claim 14.2 e, OPEN), the "standard of behavior"
interpretation (claim 14.2 f).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Imputations and excess -/

/-- **Definition** (O&R, §14.2, p. 278). The set `X` of imputations of `⟨N, v⟩`: feasible payoff
profiles (`x(N) = v(N)`) with `xᵢ ≥ v({i})` for every `i ∈ N`. -/
def imputations (G : TUGame U) : Set (U → ℝ) :=
  {x | ∑ i ∈ G.N, x i = G.v G.N ∧ ∀ i ∈ G.N, G.v {i} ≤ x i}

/-- Imputations in terms of ORCore's feasibility. -/
theorem mem_imputations {G : TUGame U} {x : U → ℝ} :
    x ∈ imputations G ↔ G.IsFeasible x ∧ ∀ i ∈ G.N, G.v {i} ≤ x i := Iff.rfl

/-- **Definition** (O&R, §14.3.2, p. 283). The excess of the coalition `S` at `x`:
`e(S, x) = v(S) - x(S)`. -/
def excess (G : TUGame U) (S : Finset U) (x : U → ℝ) : ℝ :=
  G.v S - ∑ i ∈ S, x i

/-- `e(N, x) = 0` for every imputation `x`. -/
theorem excess_N_eq_zero {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    excess G G.N x = 0 := by
  rw [excess, hx.1, sub_self]

/-- The set of imputations is nonempty iff `∑_{i ∈ N} v({i}) ≤ v(N)`. -/
theorem imputations_nonempty_iff (G : TUGame U) :
    (imputations G).Nonempty ↔ ∑ i ∈ G.N, G.v {i} ≤ G.v G.N := by
  constructor
  · rintro ⟨x, hxN, hxi⟩
    rw [← hxN]
    exact Finset.sum_le_sum hxi
  · intro h
    set c : ℝ := (G.v G.N - ∑ i ∈ G.N, G.v {i}) / G.N.card with hc
    refine ⟨fun i => G.v {i} + c, ?_, fun i _ => ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rcases G.N.eq_empty_or_nonempty with hN | hN
      · simp [hN, G.v_empty]
      · have hpos : (0 : ℝ) < G.N.card := Nat.cast_pos.2 hN.card_pos
        rw [hc, mul_div_cancel₀ _ hpos.ne']
        ring
    · have : 0 ≤ c := div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith

/-- In a cohesive game, `∑_{i ∈ N} v({i}) ≤ v(N)` (the partition into singletons). -/
theorem cohesive_sum_singletons_le [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    ∑ i ∈ G.N, G.v {i} ≤ G.v G.N := by
  have h := hG ⊥
  simpa [Finpartition.parts_bot, Finset.sum_map] using h

/-- **Remark** (O&R, §14.2, p. 278). A cohesive game has imputations. -/
theorem imputations_nonempty_of_cohesive [DecidableEq U] {G : TUGame U}
    (hG : G.IsCohesive) : (imputations G).Nonempty :=
  (imputations_nonempty_iff G).2 (cohesive_sum_singletons_le hG)

/-- In a cohesive game, `v(S) + ∑_{j ∈ N \ S} v({j}) ≤ v(N)` for every coalition `S` (the
partition of `N` into `S` and singletons). -/
theorem cohesive_add_sum_singletons [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive)
    {S : Finset U} (hS : IsCoalition G.N S) :
    G.v S + ∑ j ∈ G.N \ S, G.v {j} ≤ G.v G.N := by
  have hne : S ≠ ⊥ := hS.1.ne_empty
  have hdisj : Disjoint (G.N \ S) S := Finset.sdiff_disjoint
  have hsup : G.N \ S ⊔ S = G.N := Finset.sdiff_union_of_subset hS.2
  have h := hG ((⊥ : Finpartition (G.N \ S)).extend hne hdisj hsup)
  have hnot : S ∉ (⊥ : Finpartition (G.N \ S)).parts := by
    rw [Finpartition.mem_bot_iff]
    rintro ⟨a, ha, haS⟩
    exact (Finset.mem_sdiff.1 ha).2 (haS ▸ Finset.mem_singleton_self a)
  rw [Finpartition.extend_parts, Finset.sum_insert hnot] at h
  simpa [Finpartition.parts_bot, Finset.sum_map] using h

/-- Every core point is an imputation (a singleton cannot block it). -/
theorem core_subset_imputations (G : TUGame U) : G.core ⊆ imputations G := by
  intro x hx
  rw [TUGame.mem_core_iff] at hx
  refine ⟨hx.1, fun i hi => ?_⟩
  have h := hx.2 {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
  simpa using h

/-! ### Domination -/

/-- **Definition** (O&R, §14.2, p. 278). The imputation `x` is an objection of the coalition `S`
to the imputation `y` (`x ≻_S y`, "`x` dominates `y` via `S`"): `xᵢ > yᵢ` for all `i ∈ S` and
`x(S) ≤ v(S)`. -/
def Dominates (G : TUGame U) (S : Finset U) (x y : U → ℝ) : Prop :=
  IsCoalition G.N S ∧ x ∈ imputations G ∧ y ∈ imputations G ∧
    (∀ i ∈ S, y i < x i) ∧ ∑ i ∈ S, x i ≤ G.v S

/-- **Definition** (O&R, §14.2, p. 279). `D(Y)`: the imputations `z` with an objection `y ≻_S z`
for some coalition `S` and some `y ∈ Y`. -/
def domSet (G : TUGame U) (Y : Set (U → ℝ)) : Set (U → ℝ) :=
  {z | ∃ S, ∃ y ∈ Y, Dominates G S y z}

/-- A dominated imputation is blocked by the dominating coalition. -/
theorem blocks_of_dominates {G : TUGame U} {S : Finset U} {x y : U → ℝ}
    (h : Dominates G S x y) : G.Blocks S y := by
  obtain ⟨hS, -, -, hlt, hle⟩ := h
  exact (G.blocks_iff S y).2 ⟨hS, (Finset.sum_lt_sum_of_nonempty hS.1 hlt).trans_le hle⟩

/-- No imputation dominates a core point. -/
theorem not_dominates_of_mem_core {G : TUGame U} {x : U → ℝ} (hx : x ∈ G.core)
    (S : Finset U) (y : U → ℝ) : ¬ Dominates G S y x :=
  fun h => hx.2 S (blocks_of_dominates h)

/-- In a cohesive game, an imputation `y` with `y(S) < v(S)` for a coalition `S` is dominated
via `S`: give `S` the vector `yᵢ + δ` and the others `v({j})` plus an equal share of the slack
`v(N) - v(S) - ∑_{j ∉ S} v({j}) ≥ 0`. -/
theorem exists_dominates_of_sum_lt [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive)
    {S : Finset U} (hS : IsCoalition G.N S) {y : U → ℝ} (hy : y ∈ imputations G)
    (hlt : ∑ i ∈ S, y i < G.v S) : ∃ x, Dominates G S x y := by
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.1.card_pos
  set δ : ℝ := (G.v S - ∑ i ∈ S, y i) / S.card with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hSc
  have hslack := cohesive_add_sum_singletons hG hS
  set c : ℝ := (G.v G.N - G.v S - ∑ j ∈ G.N \ S, G.v {j}) / (G.N \ S).card with hcdef
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (Nat.cast_nonneg _)
  set x : U → ℝ := fun i => if i ∈ S then y i + δ else G.v {i} + c with hxdef
  have hxS : ∑ i ∈ S, x i = G.v S := by
    rw [Finset.sum_congr rfl fun i hi => (by simp only [hxdef, hi, ↓reduceIte] :
      x i = y i + δ), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hδ,
      mul_div_cancel₀ _ hSc.ne']
    ring
  have hxR : ∑ i ∈ G.N \ S, x i = G.v G.N - G.v S := by
    rw [Finset.sum_congr rfl fun i hi => (by
      simp only [hxdef, (Finset.mem_sdiff.1 hi).2, ↓reduceIte] : x i = G.v {i} + c),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rcases (G.N \ S).eq_empty_or_nonempty with hR | hR
    · have hSN : S = G.N :=
        Finset.Subset.antisymm hS.2 (Finset.sdiff_eq_empty_iff_subset.1 hR)
      simp [hSN]
    · have hpos : (0 : ℝ) < (G.N \ S).card := Nat.cast_pos.2 hR.card_pos
      rw [hcdef, mul_div_cancel₀ _ hpos.ne']
      ring
  have hxX : x ∈ imputations G := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← Finset.sum_sdiff hS.2, hxR, hxS]
      ring
    · by_cases hiS : i ∈ S
      · have h1 : x i = y i + δ := by simp only [hxdef, hiS, ↓reduceIte]
        linarith [hy.2 i hi]
      · have h1 : x i = G.v {i} + c := by simp only [hxdef, hiS, ↓reduceIte]
        linarith
  refine ⟨x, hS, hxX, hy, fun i hi => ?_, hxS.le⟩
  have h1 : x i = y i + δ := by simp only [hxdef, hi, ↓reduceIte]
  linarith

/-- **Claim** (O&R, §14.2, p. 278). "Since `⟨N, v⟩` is cohesive we have `x ≻_S y` if and only if
there is an `S`-feasible payoff vector `(xᵢ)_{i∈S}` for which `xᵢ > yᵢ` for all `i ∈ S`": for a
coalition `S` and an imputation `y`, some imputation is an objection of `S` to `y` iff some
`S`-feasible vector beats `y` on `S`. -/
theorem claim_14_2_a [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) {S : Finset U}
    (hS : IsCoalition G.N S) {y : U → ℝ} (hy : y ∈ imputations G) :
    (∃ x, Dominates G S x y) ↔ ∃ x : U → ℝ, G.IsSFeasible S x ∧ ∀ i ∈ S, y i < x i := by
  constructor
  · rintro ⟨x, hx⟩
    exact (blocks_of_dominates hx).2
  · rintro ⟨x, hxS, hlt⟩
    have h : ∑ i ∈ S, y i < G.v S := (Finset.sum_lt_sum_of_nonempty hS.1 hlt).trans_eq hxS
    exact exists_dominates_of_sum_lt hG hS hy h

/-- Half of claim 14.2 b, without cohesiveness: core points are undominated imputations. -/
theorem core_subset_undominated (G : TUGame U) :
    G.core ⊆ {y | y ∈ imputations G ∧ ¬ ∃ S, ∃ x ∈ imputations G, Dominates G S x y} :=
  fun _ hy => ⟨core_subset_imputations G hy,
    fun ⟨S, x, _, hd⟩ => not_dominates_of_mem_core hy S x hd⟩

/-- **Claim** (O&R, §14.2, p. 278). For a cohesive game the core is the set of imputations to
which there is no objection: `{y ∈ X : there is no coalition S and imputation x with x ≻_S y}`.
(Cohesiveness is the chapter's standing assumption; it is needed:
`claim_14_2_b_printed_false`.) -/
theorem claim_14_2_b [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    G.core = {y | y ∈ imputations G ∧ ¬ ∃ S, ∃ x ∈ imputations G, Dominates G S x y} := by
  refine Set.Subset.antisymm (core_subset_undominated G) ?_
  rintro y ⟨hy, hnd⟩
  rw [TUGame.mem_core_iff]
  refine ⟨hy.1, fun S hS => ?_⟩
  by_contra hlt
  obtain ⟨x, hx⟩ := exists_dominates_of_sum_lt hG hS hy (not_le.1 hlt)
  exact hnd ⟨S, x, hx.2.1, hx⟩

/-- The (non-cohesive) game of `claim_14_2_b_printed_false`: `N = {0, 1, 2}`, `v({0, 1}) = 2`,
`v(N) = 1`, `v(S) = 0` otherwise. -/
def basicNoncohesiveGame : TUGame (Fin 3) where
  N := Finset.univ
  v S := if S = {0, 1} then 2 else if S = Finset.univ then 1 else 0
  v_empty := by
    simp only [show (∅ : Finset (Fin 3)) ≠ {0, 1} by decide,
      show (∅ : Finset (Fin 3)) ≠ Finset.univ by decide, ↓reduceIte]

/-- **Claim** (O&R, §14.2, p. 278), without the standing cohesiveness assumption: the core is
NOT always the set of undominated imputations. In `basicNoncohesiveGame` the imputation
`(1/2, 1/2, 0)` is undominated but `{0, 1}` blocks it; the game is not cohesive. -/
theorem claim_14_2_b_printed_false :
    ¬ basicNoncohesiveGame.IsCohesive ∧ basicNoncohesiveGame.core ≠
      {y | y ∈ imputations basicNoncohesiveGame ∧
        ¬ ∃ S, ∃ x ∈ imputations basicNoncohesiveGame, Dominates basicNoncohesiveGame S x y} := by
  set G := basicNoncohesiveGame with hGdef
  have hvi : ∀ i : Fin 3, G.v {i} = 0 := by
    intro i
    have h1 : ({i} : Finset (Fin 3)) ≠ {0, 1} := by fin_cases i <;> decide
    have h2 : ({i} : Finset (Fin 3)) ≠ Finset.univ := by fin_cases i <;> decide
    simp only [hGdef, basicNoncohesiveGame, h1, h2, ↓reduceIte]
  have hvN : G.v G.N = 1 := by
    have h1 : (Finset.univ : Finset (Fin 3)) ≠ {0, 1} := by decide
    simp only [hGdef, basicNoncohesiveGame, h1, ↓reduceIte]
  have hv01 : G.v {0, 1} = 2 := by simp [hGdef, basicNoncohesiveGame]
  set y : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0] with hydef
  have hyX : y ∈ imputations G := by
    refine ⟨?_, fun i _ => ?_⟩
    · rw [hvN]
      simp only [hGdef, basicNoncohesiveGame, Fin.sum_univ_three, hydef]
      norm_num
    · rw [hvi]
      fin_cases i <;> simp [hydef]
  have hycore : y ∉ G.core := by
    intro h
    rw [TUGame.mem_core_iff] at h
    have h2 := h.2 {0, 1} ⟨by simp, Finset.subset_univ _⟩
    rw [hv01] at h2
    simp [hydef] at h2
    norm_num at h2
  have hund : ¬ ∃ S, ∃ x ∈ imputations G, Dominates G S x y := by
    rintro ⟨S, x, -, hS, hxX, -, hlt, hle⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => by
      have := hxX.2 i (Finset.mem_univ i)
      rwa [hvi] at this
    have hxN : x 0 + x 1 + x 2 = 1 := by
      have := hxX.1
      rw [hvN] at this
      simpa [hGdef, basicNoncohesiveGame, Fin.sum_univ_three] using this
    by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S
    · have a0 := hlt 0 h01.1
      have a1 := hlt 1 h01.2
      simp only [hydef] at a0 a1
      norm_num at a0 a1
      linarith [hx0 2]
    · have hS01 : S ≠ {0, 1} := by
        rintro rfl
        exact h01 ⟨by simp, by simp⟩
      have hSN : S ≠ Finset.univ := by
        rintro rfl
        exact h01 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have hvS : G.v S = 0 := by
        simp only [hGdef, basicNoncohesiveGame, hS01, hSN, ↓reduceIte]
      have hpos : 0 < ∑ i ∈ S, x i := by
        refine Finset.sum_pos (fun i hi => ?_) hS.1
        have h1 := hlt i hi
        have h2 := hyX.2 i (Finset.mem_univ i)
        rw [hvi] at h2
        linarith
      linarith
  refine ⟨fun hcoh => ?_, fun h => ?_⟩
  · have h := claim_14_2_b hcoh
    exact hycore (h ▸ ⟨hyX, hund⟩)
  · exact hycore (h ▸ ⟨hyX, hund⟩)

/-! ### Definition 279.1: stable sets -/

/-- **Definition 279.1** (O&R, p. 279), internal stability: no member of `Y` is dominated by a
member of `Y`. -/
def IsInternallyStable (G : TUGame U) (Y : Set (U → ℝ)) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Y, ∀ S, ¬ Dominates G S z y

/-- **Definition 279.1** (O&R, p. 279), external stability: every imputation outside `Y` is
dominated by a member of `Y`. -/
def IsExternallyStable (G : TUGame U) (Y : Set (U → ℝ)) : Prop :=
  ∀ z ∈ imputations G, z ∉ Y → ∃ y ∈ Y, ∃ S, Dominates G S y z

/-- **Definition 279.1** (O&R, p. 279). A stable set: a set of imputations that is internally
and externally stable. -/
def IsStableSet (G : TUGame U) (Y : Set (U → ℝ)) : Prop :=
  Y ⊆ imputations G ∧ IsInternallyStable G Y ∧ IsExternallyStable G Y

/-- **Definition 279.1** (O&R, p. 279), name of the book item, in the book's wording. -/
theorem definition_279_1 (G : TUGame U) (Y : Set (U → ℝ)) :
    IsStableSet G Y ↔ Y ⊆ imputations G ∧
      (∀ y ∈ Y, ¬ ∃ z ∈ Y, ∃ S, Dominates G S z y) ∧
      (∀ z ∈ imputations G \ Y, ∃ y ∈ Y, ∃ S, Dominates G S y z) := by
  constructor
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy ⟨z, hz, S, hS⟩ => hint y hy z hz S hS, fun z hz => hext z hz.1 hz.2⟩
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy z hz S hS => hint y hy ⟨z, hz, S, hS⟩,
      fun z hz hzY => hext z ⟨hz, hzY⟩⟩

/-- **Claim** (O&R, §14.2, p. 279), internal half: for a set of imputations, internal stability
is `Y ⊆ X \ D(Y)`. -/
theorem claim_14_2_c_internal {G : TUGame U} {Y : Set (U → ℝ)} (hY : Y ⊆ imputations G) :
    IsInternallyStable G Y ↔ Y ⊆ imputations G \ domSet G Y := by
  constructor
  · intro h y hy
    exact ⟨hY hy, fun ⟨S, z, hz, hd⟩ => h y hy z hz S hd⟩
  · intro h y hy z hz S hd
    exact (h hy).2 ⟨S, z, hz, hd⟩

/-- **Claim** (O&R, §14.2, p. 279), external half: external stability is `Y ⊇ X \ D(Y)`. -/
theorem claim_14_2_c_external (G : TUGame U) (Y : Set (U → ℝ)) :
    IsExternallyStable G Y ↔ imputations G \ domSet G Y ⊆ Y := by
  constructor
  · rintro h z ⟨hz, hzD⟩
    by_contra hzY
    obtain ⟨y, hy, S, hd⟩ := h z hz hzY
    exact hzD ⟨S, y, hy, hd⟩
  · intro h z hz hzY
    by_contra hne
    exact hzY (h ⟨hz, fun ⟨S, y, hy, hd⟩ => hne ⟨y, hy, S, hd⟩⟩)

/-- **Claim** (O&R, §14.2, p. 279). A set of imputations is a stable set iff `Y = X \ D(Y)`. -/
theorem claim_14_2_c (G : TUGame U) (Y : Set (U → ℝ)) :
    IsStableSet G Y ↔ Y = imputations G \ domSet G Y := by
  constructor
  · rintro ⟨hY, hint, hext⟩
    exact Set.Subset.antisymm ((claim_14_2_c_internal hY).1 hint)
      ((claim_14_2_c_external G Y).1 hext)
  · intro h
    have hY : Y ⊆ imputations G := by
      intro y hy
      rw [h] at hy
      exact hy.1
    exact ⟨hY, (claim_14_2_c_internal hY).2 h.subset, (claim_14_2_c_external G Y).2 h.symm.subset⟩

/-! ### Proposition 279.2 -/

/-- **Proposition 279.2 (a)** (O&R, p. 279). The core is a subset of every stable set. -/
theorem proposition_279_2_a {G : TUGame U} {Y : Set (U → ℝ)} (hY : IsStableSet G Y) :
    G.core ⊆ Y := by
  intro x hx
  by_contra hxY
  obtain ⟨y, -, S, hd⟩ := hY.2.2 x (core_subset_imputations G hx) hxY
  exact not_dominates_of_mem_core hx S y hd

/-- **Proposition 279.2 (b)** (O&R, p. 279). No stable set is a proper subset of another: if
`Y ⊆ Y'` are stable then `Y = Y'`. (The proof uses external stability of `Y` and internal
stability of `Y'`; the book cites only the former.) -/
theorem proposition_279_2_b {G : TUGame U} {Y Y' : Set (U → ℝ)} (hY : IsStableSet G Y)
    (hY' : IsStableSet G Y') (h : Y ⊆ Y') : Y = Y' := by
  refine Set.Subset.antisymm h fun z hz => ?_
  by_contra hzY
  obtain ⟨y, hy, S, hd⟩ := hY.2.2 z (hY'.1 hz) hzY
  exact hY'.2.1 z hz y (h hy) S hd

/-- **Proposition 279.2 (c)** (O&R, p. 279). If the core is a stable set then it is the only
stable set. -/
theorem proposition_279_2_c {G : TUGame U} (hc : IsStableSet G G.core) {Y : Set (U → ℝ)}
    (hY : IsStableSet G Y) : Y = G.core :=
  (proposition_279_2_b hc hY (proposition_279_2_a hY)).symm

/-! ### Simple games, minimal winning coalitions, dummies -/

/-- **Definition** (O&R, Exercise 261.1, p. 261; used in Exercise 280.1, p. 280). A winning
coalition of a simple game: a coalition with `v(S) = 1`. -/
def IsWinning (G : TUGame U) (S : Finset U) : Prop :=
  IsCoalition G.N S ∧ G.v S = 1

/-- **Definition** (O&R, Exercise 280.1, p. 280). A minimal winning coalition: a winning
coalition with no winning strict subset. -/
def IsMinimalWinning (G : TUGame U) (T : Finset U) : Prop :=
  IsWinning G T ∧ ∀ S, S ⊂ T → ¬ IsWinning G S

/-- **Definition** (O&R, Exercise 280.4, p. 280). Player `i ∈ N` is a dummy:
`v(S ∪ {i}) - v(S) = v({i})` for every coalition `S` with `i ∉ S`. -/
def IsDummy [DecidableEq U] (G : TUGame U) (i : U) : Prop :=
  i ∈ G.N ∧ ∀ S, IsCoalition G.N S → i ∉ S → G.v (insert i S) - G.v S = G.v {i}

/-! ### Exercise 280.1 -/

/-- **Exercise 280.1** (O&R, p. 280). In a simple (cohesive) game, for a minimal winning
coalition `T`, the set of imputations assigning `0` to every player outside `T` is a stable
set. (Cohesiveness, the chapter's standing assumption, is needed:
`exercise_280_1_printed_false`.) -/
theorem exercise_280_1 [DecidableEq U] {G : TUGame U} (hs : G.IsSimple) (hc : G.IsCohesive)
    {T : Finset U} (hT : IsMinimalWinning G T) :
    IsStableSet G {x | x ∈ imputations G ∧ ∀ i ∈ G.N, i ∉ T → x i = 0} := by
  obtain ⟨⟨hTc, hvT⟩, hmin⟩ := hT
  have hvN : G.v G.N = 1 := hs.2
  have hv01 : ∀ j ∈ G.N, G.v {j} = 0 ∨ G.v {j} = 1 := fun j hj =>
    hs.1 {j} ⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 hj⟩
  have hvnn : ∀ j ∈ G.N, 0 ≤ G.v {j} := fun j hj => by
    rcases hv01 j hj with h | h <;> linarith
  have hvout : ∀ j ∈ G.N, j ∉ T → G.v {j} = 0 := by
    have h := cohesive_add_sum_singletons hc hTc
    rw [hvT, hvN] at h
    have hsum : ∑ j ∈ G.N \ T, G.v {j} = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j hj => hvnn j (Finset.mem_sdiff.1 hj).1)
    intro j hj hjT
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => hvnn k (Finset.mem_sdiff.1 hk).1)).1 hsum j (Finset.mem_sdiff.2 ⟨hj, hjT⟩)
  have hsumT : ∀ x : U → ℝ, (∀ i ∈ G.N, i ∉ T → x i = 0) →
      ∑ i ∈ T, x i = ∑ i ∈ G.N, x i := fun x hx =>
    Finset.sum_subset hTc.2 fun i hi hiT => hx i hi hiT
  refine ⟨fun x hx => hx.1, ?_, ?_⟩
  · rintro y ⟨hyX, hy0⟩ z ⟨hzX, hz0⟩ S ⟨hS, -, -, hlt, hle⟩
    have hST : S ⊆ T := by
      intro k hk
      by_contra hkT
      have h1 := hlt k hk
      rw [hy0 k (hS.2 hk) hkT, hz0 k (hS.2 hk) hkT] at h1
      exact lt_irrefl _ h1
    have hsl := Finset.sum_lt_sum_of_nonempty hS.1 hlt
    by_cases hSeq : S = T
    · subst hSeq
      rw [hsumT y hy0, hsumT z hz0, hyX.1, hzX.1] at hsl
      exact lt_irrefl _ hsl
    · have hvS : G.v S = 0 := by
        rcases hs.1 S hS with h | h
        · exact h
        · exact absurd ⟨hS, h⟩ (hmin S (Finset.ssubset_iff_subset_ne.2 ⟨hST, hSeq⟩))
      have hy_nn : 0 ≤ ∑ i ∈ S, y i := Finset.sum_nonneg fun i hi =>
        (hvnn i (hS.2 hi)).trans (hyX.2 i (hS.2 hi))
      linarith
  · intro z hzX hzY
    have hex : ∃ j ∈ G.N, j ∉ T ∧ z j ≠ 0 := by
      by_contra hne
      exact hzY ⟨hzX, fun k hk hkT => by_contra fun h => hne ⟨k, hk, hkT, h⟩⟩
    obtain ⟨j, hjN, hjT, hzj⟩ := hex
    have hznn : ∀ k ∈ G.N \ T, 0 ≤ z k := fun k hk => by
      have := hzX.2 k (Finset.mem_sdiff.1 hk).1
      rwa [hvout k (Finset.mem_sdiff.1 hk).1 (Finset.mem_sdiff.1 hk).2] at this
    have hzjpos : 0 < z j :=
      lt_of_le_of_ne (hznn j (Finset.mem_sdiff.2 ⟨hjN, hjT⟩)) (Ne.symm hzj)
    have hout : z j ≤ ∑ k ∈ G.N \ T, z k :=
      Finset.single_le_sum hznn (Finset.mem_sdiff.2 ⟨hjN, hjT⟩)
    have hsplit := Finset.sum_sdiff hTc.2 (f := z)
    rw [hzX.1, hvN] at hsplit
    have hTcard : (0 : ℝ) < T.card := Nat.cast_pos.2 hTc.1.card_pos
    set δ : ℝ := (1 - ∑ k ∈ T, z k) / T.card with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hTcard
    set y : U → ℝ := fun k => if k ∈ T then z k + δ else 0 with hydef
    have hy0 : ∀ i ∈ G.N, i ∉ T → y i = 0 := fun i _ hiT => by
      simp only [hydef, hiT, ↓reduceIte]
    have hyT : ∑ k ∈ T, y k = 1 := by
      rw [Finset.sum_congr rfl fun k hk => (by simp only [hydef, hk, ↓reduceIte] :
        y k = z k + δ), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hδ,
        mul_div_cancel₀ _ hTcard.ne']
      ring
    have hyX : y ∈ imputations G := by
      refine ⟨by rw [← hsumT y hy0, hyT, hvN], fun k hk => ?_⟩
      by_cases hkT : k ∈ T
      · have h1 : y k = z k + δ := by simp only [hydef, hkT, ↓reduceIte]
        linarith [hzX.2 k hk]
      · rw [hy0 k hk hkT, hvout k hk hkT]
    refine ⟨y, ⟨hyX, hy0⟩, T, hTc, hyX, hzX, fun k hk => ?_, by rw [hyT, hvT]⟩
    have h1 : y k = z k + δ := by simp only [hydef, hk, ↓reduceIte]
    linarith

/-- The simple, non-cohesive game of `exercise_280_1_printed_false`: `N = {0, 1, 2}`,
`v({0}) = v({1, 2}) = v(N) = 1`, `v(S) = 0` otherwise. -/
def basicSimpleNoncohesiveGame : TUGame (Fin 3) where
  N := Finset.univ
  v S := if S = {0} ∨ S = {1, 2} ∨ S = Finset.univ then 1 else 0
  v_empty := by
    have h : ¬ ((∅ : Finset (Fin 3)) = {0} ∨ (∅ : Finset (Fin 3)) = {1, 2} ∨
        (∅ : Finset (Fin 3)) = Finset.univ) := by decide
    simp only [h, ↓reduceIte]

/-- **Exercise 280.1** (O&R, p. 280), without the standing cohesiveness assumption: false. In
`basicSimpleNoncohesiveGame` (simple, `{1, 2}` minimal winning) the only imputation is
`(1, 0, 0)`, so the set of imputations vanishing off `{1, 2}` is empty and not externally
stable. -/
theorem exercise_280_1_printed_false :
    basicSimpleNoncohesiveGame.IsSimple ∧ IsMinimalWinning basicSimpleNoncohesiveGame {1, 2} ∧
      ¬ IsStableSet basicSimpleNoncohesiveGame
        {x | x ∈ imputations basicSimpleNoncohesiveGame ∧
          ∀ i ∈ basicSimpleNoncohesiveGame.N, i ∉ ({1, 2} : Finset (Fin 3)) → x i = 0} := by
  set G := basicSimpleNoncohesiveGame with hGdef
  have hv : ∀ S : Finset (Fin 3), G.v S =
      if S = {0} ∨ S = {1, 2} ∨ S = Finset.univ then 1 else 0 := fun _ => rfl
  have hvN : G.v G.N = 1 := by
    rw [hv]
    simp [hGdef, basicSimpleNoncohesiveGame]
  have hv0 : G.v {0} = 1 := by
    rw [hv]
    simp
  have hv1 : G.v {1} = 0 := by
    rw [hv]
    have h : ¬ (({1} : Finset (Fin 3)) = {0} ∨ ({1} : Finset (Fin 3)) = {1, 2} ∨
        ({1} : Finset (Fin 3)) = Finset.univ) := by decide
    simp only [h, ↓reduceIte]
  have hv2 : G.v {2} = 0 := by
    rw [hv]
    have h : ¬ (({2} : Finset (Fin 3)) = {0} ∨ ({2} : Finset (Fin 3)) = {1, 2} ∨
        ({2} : Finset (Fin 3)) = Finset.univ) := by decide
    simp only [h, ↓reduceIte]
  refine ⟨⟨fun S _ => ?_, hvN⟩, ⟨⟨⟨by simp, Finset.subset_univ _⟩, by rw [hv]; simp⟩, ?_⟩, ?_⟩
  · rw [hv]
    split_ifs <;> simp
  · rintro S hS ⟨-, hvS⟩
    rw [hv] at hvS
    have hcases : S = {0} ∨ S = {1, 2} ∨ S = Finset.univ := by
      by_contra h
      simp only [h, ↓reduceIte] at hvS
      norm_num at hvS
    rcases hcases with rfl | rfl | rfl
    · exact absurd hS (by decide)
    · exact absurd hS (by decide)
    · exact absurd hS (by decide)
  · rintro ⟨-, -, hext⟩
    have heX : (![1, 0, 0] : Fin 3 → ℝ) ∈ imputations G := by
      refine ⟨?_, fun i _ => ?_⟩
      · rw [hvN]
        simp [hGdef, basicSimpleNoncohesiveGame, Fin.sum_univ_three]
      · fin_cases i
        · simp [hv0]
        · simp [hv1]
        · simp [hv2]
    have heY : (![1, 0, 0] : Fin 3 → ℝ) ∉
        {x | x ∈ imputations G ∧ ∀ i ∈ G.N, i ∉ ({1, 2} : Finset (Fin 3)) → x i = 0} := by
      rintro ⟨-, h⟩
      have := h 0 (Finset.mem_univ _) (by decide)
      simp at this
    obtain ⟨y, ⟨hyX, hy0⟩, -⟩ := hext _ heX heY
    have h1 := hyX.2 0 (Finset.mem_univ _)
    rw [hv0, hy0 0 (Finset.mem_univ _) (by decide)] at h1
    norm_num at h1

/-! ### Exercise 280.4 -/

/-- **Exercise 280.4** (O&R, p. 280). If player `i` is a dummy then his payoff in every
imputation of every stable set is `v({i})`. (No cohesiveness needed.) -/
theorem exercise_280_4 [DecidableEq U] {G : TUGame U} {i : U} (hi : IsDummy G i)
    {Y : Set (U → ℝ)} (hY : IsStableSet G Y) {x : U → ℝ} (hx : x ∈ Y) : x i = G.v {i} := by
  obtain ⟨hiN, hdum⟩ := hi
  have hxX := hY.1 hx
  by_contra hne
  have hlt : G.v {i} < x i := lt_of_le_of_ne (hxX.2 i hiN) fun h => hne h.symm
  set S0 := G.N.erase i with hS0
  have hxN := Finset.add_sum_erase G.N x hiN
  rw [hxX.1] at hxN
  rcases S0.eq_empty_or_nonempty with hE | hS0ne
  · have hNi : G.N = {i} := by
      rw [← Finset.insert_erase hiN, ← hS0, hE]
      rfl
    rw [← hS0, hE, Finset.sum_empty, add_zero, hNi] at hxN
    exact hne hxN
  have hS0c : IsCoalition G.N S0 := ⟨hS0ne, Finset.erase_subset i G.N⟩
  have hdN := hdum S0 hS0c (Finset.notMem_erase i G.N)
  rw [hS0, Finset.insert_erase hiN] at hdN
  have hcard : (0 : ℝ) < S0.card := Nat.cast_pos.2 hS0ne.card_pos
  set δ : ℝ := (x i - G.v {i}) / S0.card with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hcard
  set y : U → ℝ := fun k => if k = i then G.v {i} else x k + δ with hydef
  have hyi : y i = G.v {i} := by simp only [hydef, ↓reduceIte]
  have hyk : ∀ k, k ≠ i → y k = x k + δ := fun k hk => by simp only [hydef, hk, ↓reduceIte]
  have hyS0 : ∑ k ∈ S0, y k = ∑ k ∈ S0, x k + (x i - G.v {i}) := by
    rw [Finset.sum_congr rfl fun k hk => hyk k (Finset.ne_of_mem_erase hk),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hδ, mul_div_cancel₀ _ hcard.ne']
  have hyX : y ∈ imputations G := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← Finset.add_sum_erase G.N y hiN, ← hS0, hyS0, hyi]
      linarith
    · by_cases hki : k = i
      · rw [hki, hyi]
      · rw [hyk k hki]
        linarith [hxX.2 k hk]
  have hyx : Dominates G S0 y x := by
    refine ⟨hS0c, hyX, hxX, fun k hk => ?_, ?_⟩
    · rw [hyk k (Finset.ne_of_mem_erase hk)]
      linarith
    · rw [hyS0]
      linarith
  have hyY : y ∉ Y := fun hyY => hY.2.1 x hx y hyY S0 hyx
  obtain ⟨z, hz, S, hS, hzX, -, hlt', hle⟩ := hY.2.2 y hyX hyY
  have hxz : ∀ k ∈ S, k ≠ i → x k < z k := fun k hk hki => by
    have h1 := hlt' k hk
    rw [hyk k hki] at h1
    linarith
  by_cases hiS : i ∈ S
  · have hzS := Finset.add_sum_erase S z hiS
    rcases (S.erase i).eq_empty_or_nonempty with hE | hSne
    · have hSi : S = {i} := by
        rw [← Finset.insert_erase hiS, hE]
        rfl
      have h1 := hlt' i hiS
      rw [hyi] at h1
      rw [hE, Finset.sum_empty, add_zero] at hzS
      rw [← hzS, hSi] at hle
      linarith
    · have hSc : IsCoalition G.N (S.erase i) :=
        ⟨hSne, (Finset.erase_subset i S).trans hS.2⟩
      have hdS := hdum (S.erase i) hSc (Finset.notMem_erase i S)
      rw [Finset.insert_erase hiS] at hdS
      have hzi := hzX.2 i hiN
      refine hY.2.1 x hx z hz (S.erase i)
        ⟨hSc, hzX, hxX, fun k hk => hxz k (Finset.mem_of_mem_erase hk)
          (Finset.ne_of_mem_erase hk), ?_⟩
      linarith
  · exact hY.2.1 x hx z hz S ⟨hS, hzX, hxX,
      fun k hk => hxz k hk fun h => hiS (h ▸ hk), hle⟩

/-! ### Instances of the hypotheses -/

/-- In the additive game of `a`, the imputations are the profiles equal to `a` on `N`. -/
theorem ofWeights_mem_imputations_iff (N : Finset U) (a x : U → ℝ) :
    x ∈ imputations (TUGame.ofWeights N a) ↔ ∀ i ∈ N, x i = a i := by
  constructor
  · rintro ⟨hsum, hge⟩
    have hge' : ∀ i ∈ N, a i ≤ x i := fun i hi => by
      have := hge i hi
      simpa [TUGame.ofWeights] using this
    exact fun i hi => ((Finset.sum_eq_sum_iff_of_le hge').1 hsum.symm i hi).symm
  · intro h
    refine ⟨Finset.sum_congr rfl h, fun i hi => ?_⟩
    simp [TUGame.ofWeights, h i hi]

/-- Instance for Proposition 279.2 and Exercise 280.4: in an additive game the set of
imputations is a stable set (no imputation dominates another). -/
theorem ofWeights_imputations_isStableSet (N : Finset U) (a : U → ℝ) :
    IsStableSet (TUGame.ofWeights N a) (imputations (TUGame.ofWeights N a)) := by
  refine ⟨subset_rfl, ?_, fun z hz hzY => absurd hz hzY⟩
  rintro y hy z hz S ⟨hS, -, -, hlt, -⟩
  obtain ⟨k, hk⟩ := hS.1
  have h1 := hlt k hk
  rw [(ofWeights_mem_imputations_iff N a y).1 hy k (hS.2 hk),
    (ofWeights_mem_imputations_iff N a z).1 hz k (hS.2 hk)] at h1
  exact lt_irrefl _ h1

/-- Instance for Proposition 279.2 (c): the core of an additive game equals its set of
imputations, hence is a stable set. -/
theorem ofWeights_core_isStableSet (N : Finset U) (a : U → ℝ) :
    IsStableSet (TUGame.ofWeights N a) (TUGame.ofWeights N a).core := by
  have h : (TUGame.ofWeights N a).core = imputations (TUGame.ofWeights N a) := by
    refine Set.Subset.antisymm (core_subset_imputations _) fun x hx => ?_
    have hxa := (ofWeights_mem_imputations_iff N a x).1 hx
    rw [TUGame.mem_core_iff]
    refine ⟨hx.1, fun S hS => le_of_eq ?_⟩
    simp only [TUGame.ofWeights]
    exact Finset.sum_congr rfl fun i hi => (hxa i (hS.2 hi)).symm
  rw [h]
  exact ofWeights_imputations_isStableSet N a

/-- Instance for Exercise 280.4: every player of an additive game is a dummy. -/
theorem ofWeights_isDummy [DecidableEq U] {N : Finset U} {a : U → ℝ} {i : U} (hi : i ∈ N) :
    IsDummy (TUGame.ofWeights N a) i := by
  refine ⟨hi, fun S _ hiS => ?_⟩
  simp [TUGame.ofWeights, Finset.sum_insert hiS]

/-- Instance for Exercise 280.1: the unanimity game of `j ∈ N` (`v(S) = 1` iff `j ∈ S`) is
simple and cohesive, and `{j}` is a minimal winning coalition. -/
theorem unanimityGame_minimalWinning [DecidableEq U] {N : Finset U} {j : U} (hj : j ∈ N) :
    (unanimityGame N j).IsSimple ∧ (unanimityGame N j).IsCohesive ∧
      IsMinimalWinning (unanimityGame N j) {j} := by
  refine ⟨(unanimityGame_isSimple_veto hj).1, claim_13_1_a fun S T _ _ hST => ?_, ?_⟩
  · simp only [unanimityGame]
    have hnot : ¬ (j ∈ S ∧ j ∈ T) := fun h => Finset.disjoint_left.1 hST h.1 h.2
    split_ifs with h1 h2 h3 <;> simp_all
  · refine ⟨⟨⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 hj⟩, ?_⟩,
      fun S hS hw => ?_⟩
    · simp [unanimityGame]
    · rw [Finset.ssubset_singleton_iff] at hS
      subst hS
      exact Finset.not_nonempty_empty hw.1.1

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of stable sets (O&R, §14.2, pp. 279–281)

* **Example 279.3** (pp. 279–280), the three-player majority game (ORCore's `majority3Game 1`).
  Domination in this game is "two players both gain" (`majority3_dominates_iff`).
  (a) `Y = {(½,½,0), (½,0,½), (0,½,½)}` is a stable set (`example_279_3_a`);
  (b) for every `c ∈ [0, ½)` and every player `i`, `Y_{i,c} = {x ∈ X : xᵢ = c}` is a stable set
  (`example_279_3_b`). The internal-stability argument "only one player prefers `x` to `y`"
  (claim 14.2 g) is `claim_14_2_g_a` and `claim_14_2_g_b`.
* **Claim 14.2 d** (p. 279): a game may have more than one stable set (`claim_14_2_d`), indeed
  infinitely many (`claim_14_2_d_infinite`), and a stable set may contain infinitely many
  imputations (`claim_14_2_d_large`).
* **Exercise 280.2** (p. 280), the market for an indivisible good (ORCore's `indivGame B L`,
  Example 260.1) with `|B| ≥ |L|`: the equal-treatment imputations form a stable set
  (`exercise_280_2`). The interpretation asked for is verbal.
* **Exercise 280.5** (pp. 280–281). (a) Stable sets for an arbitrary set `X` of outcomes and an
  arbitrary relation `D` (`IsAbstractStable`); Definition 279.1 is the case `D = "≻_S for some
  S"` (`exercise_280_5_a`), and Proposition 279.2 (a)–(c) hold in this generality with the
  core replaced by the `D`-undominated outcomes (`abstract_core_subset`,
  `abstract_eq_of_subset`, `abstract_eq_core`). (b) In a two-agent exchange economy (ORCore's
  `ExchangeEconomy (Fin 2) ℓ`; the book has `ℓ = 2`, the proof works for any number of goods),
  with `X` the individually rational allocations and `x D y` iff both agents prefer `x` to
  `y`, the core is the only stable set (`exercise_280_5_b`). External stability of the core
  needs a `≿₁`-maximal allocation among those that agent 2 weakly prefers to a given one; it
  exists by continuity of the preferences (MWG's `bb_exists_maximal`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### Three-element index sets -/

/-- Three distinct elements exhaust `Fin 3`. -/
theorem stable_fin3_eq_or {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Fin 3) :
    p = i ∨ p = j ∨ p = k := by
  revert i j k p
  decide

/-- Every element of `Fin 3` has two further, distinct, elements. -/
theorem stable_fin3_others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  revert i
  decide

/-- The sum over `Fin 3` as the sum at three distinct elements. -/
theorem stable_fin3_sum {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Fin 3 → ℝ) :
    ∑ p, x p = x i + x j + x k := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact stable_fin3_eq_or hij hik hjk p
  rw [hu, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

/-! ### Example 279.3: the three-player majority game -/

/-- The imputations of the three-player majority game (`v(S) = 1` for `|S| ≥ 2`): the
nonnegative profiles summing to `1`. -/
theorem majority3_mem_imputations {x : Fin 3 → ℝ} :
    x ∈ imputations (majority3Game 1) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  simp only [imputations, majority3Game, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
    ↓reduceIte, Finset.card_singleton, Finset.mem_univ, forall_const]
  norm_num
  exact And.comm

/-- Domination in the three-player majority game: `y` dominates the imputation `z` via some
coalition iff two distinct players both prefer `y` to `z` (for imputations `y`, `z`). -/
theorem majority3_dominates_iff {y z : Fin 3 → ℝ} (hy : y ∈ imputations (majority3Game 1))
    (hz : z ∈ imputations (majority3Game 1)) :
    (∃ S, Dominates (majority3Game 1) S y z) ↔ ∃ i j, i ≠ j ∧ z i < y i ∧ z j < y j := by
  have hy' := majority3_mem_imputations.1 hy
  have hz' := majority3_mem_imputations.1 hz
  constructor
  · rintro ⟨S, hS, -, -, hlt, hle⟩
    rcases hS.1.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | hnt
    · have h1 := hlt a (Finset.mem_singleton_self a)
      have h2 : y a ≤ 0 := by simpa [majority3Game] using hle
      linarith [hz'.1 a]
    · obtain ⟨i, hi, j, hj, hij⟩ := hnt
      exact ⟨i, j, hij, hlt i hi, hlt j hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨{i, j}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rw [Finset.mem_singleton.1 hk]
        exact hj
    · have hsub : ∑ p ∈ {i, j}, y p ≤ ∑ p, y p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hy'.1 p
      have hv : (majority3Game 1).v {i, j} = 1 := by
        simp [majority3Game, Finset.card_pair hij]
      rw [hv]
      linarith [hy'.2]

/-- **Example 279.3** (O&R, p. 279). The set `Y = {(½,½,0), (½,0,½), (0,½,½)}` of the
three-player majority game. -/
def majority3Y : Set (Fin 3 → ℝ) :=
  {![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]}

/-- Every coordinate of a member of `Y` is `0` or `½`. -/
theorem majority3Y_vals {x : Fin 3 → ℝ} (hx : x ∈ majority3Y) (p : Fin 3) :
    x p = 0 ∨ x p = 1 / 2 := by
  rcases hx with rfl | rfl | rfl <;> fin_cases p <;> simp

/-- A member of `Y` has exactly one zero coordinate. -/
theorem majority3Y_zero_unique {x : Fin 3 → ℝ} (hx : x ∈ majority3Y) {i j : Fin 3}
    (hi : x i = 0) (hj : x j = 0) : i = j := by
  rcases hx with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp_all

/-- The members of `Y` are imputations. -/
theorem majority3Y_subset : majority3Y ⊆ imputations (majority3Game 1) := by
  intro x hx
  rw [majority3_mem_imputations]
  refine ⟨fun p => ?_, ?_⟩
  · rcases majority3Y_vals hx p with h | h <;> norm_num [h]
  · rcases hx with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]

/-- **Example 279.3 (a)** (O&R, p. 279). `Y = {(½,½,0), (½,0,½), (0,½,½)}` is a stable set of
the three-player majority game. Internal stability: between two members of `Y` at most one
player gains; external stability: an imputation outside `Y` gives two players less than `½`,
and the member of `Y` splitting the unit between them is an objection of the pair. -/
theorem example_279_3_a : IsStableSet (majority3Game 1) majority3Y := by
  refine ⟨majority3Y_subset, ?_, ?_⟩
  · intro y hy z hz S hd
    obtain ⟨i, j, hij, hi, hj⟩ :=
      (majority3_dominates_iff (majority3Y_subset hz) (majority3Y_subset hy)).1 ⟨S, hd⟩
    have hyi : y i = 0 := by
      rcases majority3Y_vals hy i with h | h
      · exact h
      · rcases majority3Y_vals hz i with h' | h' <;> linarith
    have hyj : y j = 0 := by
      rcases majority3Y_vals hy j with h | h
      · exact h
      · rcases majority3Y_vals hz j with h' | h' <;> linarith
    exact hij (majority3Y_zero_unique hy hyi hyj)
  · intro z hz hzY
    have hz' := majority3_mem_imputations.1 hz
    have hsum : z 0 + z 1 + z 2 = 1 := by simpa [Fin.sum_univ_three] using hz'.2
    have hnn := hz'.1
    have dom : ∀ i j : Fin 3, i ≠ j → ∀ y ∈ majority3Y, z i < y i → z j < y j →
        ∃ y ∈ majority3Y, ∃ S, Dominates (majority3Game 1) S y z := fun i j hij y hy hi hj =>
      ⟨y, hy, (majority3_dominates_iff (majority3Y_subset hy) hz).2 ⟨i, j, hij, hi, hj⟩⟩
    by_cases h0 : z 0 < 1 / 2 <;> by_cases h1 : z 1 < 1 / 2 <;> by_cases h2 : z 2 < 1 / 2
    · exact dom 0 1 (by decide) ![1 / 2, 1 / 2, 0] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h1)
    · exact dom 0 1 (by decide) ![1 / 2, 1 / 2, 0] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h1)
    · exact dom 0 2 (by decide) ![1 / 2, 0, 1 / 2] (by simp [majority3Y]) (by simpa using h0)
        (by simpa using h2)
    · exfalso
      refine hzY (Or.inr (Or.inr ?_))
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exact dom 1 2 (by decide) ![0, 1 / 2, 1 / 2] (by simp [majority3Y]) (by simpa using h1)
        (by simpa using h2)
    · exfalso
      refine hzY (Or.inr (Or.inl ?_))
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exfalso
      refine hzY (Or.inl ?_)
      funext p
      fin_cases p <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
    · exfalso
      linarith

/-- **Claim** (O&R, §14.2, p. 279, inside Example 279.3). For distinct `x, y ∈ Y` exactly one
player prefers `x` to `y`. -/
theorem claim_14_2_g_a {x y : Fin 3 → ℝ} (hx : x ∈ majority3Y) (hy : y ∈ majority3Y)
    (hne : x ≠ y) : ∃! p, y p < x p := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨1, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨0, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨2, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact absurd rfl hne
  · exact ⟨0, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨2, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact ⟨1, by norm_num, fun q hq => by fin_cases q <;> first | rfl | norm_num at hq⟩
  · exact absurd rfl hne

/-- **Example 279.3** (O&R, p. 280). The set `Y_{i,c} = {x ∈ X : xᵢ = c}` of the three-player
majority game. -/
def majority3Yic (i : Fin 3) (c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ imputations (majority3Game 1) ∧ x i = c}

/-- **Example 279.3 (b)** (O&R, p. 280). For every `c ∈ [0, ½)` and every player `i`,
`Y_{i,c} = {x ∈ X : xᵢ = c}` is a stable set of the three-player majority game. (The book checks
external stability for `i = 3`; the argument is the same for every `i`.) -/
theorem example_279_3_b (i : Fin 3) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    IsStableSet (majority3Game 1) (majority3Yic i c) := by
  refine ⟨fun x hx => hx.1, ?_, ?_⟩
  · rintro y ⟨hyX, hyc⟩ z ⟨hzX, hzc⟩ S hd
    obtain ⟨a, b, hab, ha, hb⟩ := (majority3_dominates_iff hzX hyX).1 ⟨S, hd⟩
    have hai : a ≠ i := by
      rintro rfl
      rw [hyc, hzc] at ha
      exact lt_irrefl _ ha
    have hbi : b ≠ i := by
      rintro rfl
      rw [hyc, hzc] at hb
      exact lt_irrefl _ hb
    have hy1 := (majority3_mem_imputations.1 hyX).2
    have hz1 := (majority3_mem_imputations.1 hzX).2
    rw [stable_fin3_sum hab hai hbi] at hy1 hz1
    linarith
  · intro z hz hzY
    have hz' := majority3_mem_imputations.1 hz
    obtain ⟨j, k, hij, hik, hjk⟩ := stable_fin3_others i
    have hsum := hz'.2
    rw [stable_fin3_sum hij hik hjk] at hsum
    have hzi : z i ≠ c := fun h => hzY ⟨hz, h⟩
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · have key : ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → z j ≤ z k →
          ∃ y ∈ majority3Yic i c, ∃ S, Dominates (majority3Game 1) S y z := by
        intro j k hij hik hjk hle
        have hs := hz'.2
        rw [stable_fin3_sum hij hik hjk] at hs
        set y : Fin 3 → ℝ := fun p => if p = i then c else if p = j then 1 - c else 0 with hy
        have hyi : y i = c := by simp [hy]
        have hyj : y j = 1 - c := by simp [hy, Ne.symm hij]
        have hyk : y k = 0 := by simp [hy, Ne.symm hik, Ne.symm hjk]
        have hyX : y ∈ imputations (majority3Game 1) := by
          refine majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩
          · rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
            · rw [hyi]
              exact hc0
            · rw [hyj]
              linarith
            · rw [hyk]
          · rw [stable_fin3_sum hij hik hjk, hyi, hyj, hyk]
            ring
        refine ⟨y, ⟨hyX, hyi⟩, (majority3_dominates_iff hyX hz).2 ⟨i, j, hij, ?_, ?_⟩⟩
        · rw [hyi]
          exact hlt
        · rw [hyj]
          linarith [hz'.1 i]
      rcases le_total (z j) (z k) with h | h
      · exact key j k hij hik hjk h
      · exact key k j hik hij (Ne.symm hjk) h
    · set δ : ℝ := (1 - c - z j - z k) / 2 with hδ
      have hδpos : 0 < δ := by rw [hδ]; linarith
      set y : Fin 3 → ℝ := fun p => if p = i then c else z p + δ with hy
      have hyi : y i = c := by simp [hy]
      have hyj : y j = z j + δ := by simp [hy, Ne.symm hij]
      have hyk : y k = z k + δ := by simp [hy, Ne.symm hik]
      have hyX : y ∈ imputations (majority3Game 1) := by
        refine majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩
        · rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
          · rw [hyi]
            exact hc0
          · rw [hyj]
            linarith [hz'.1 p]
          · rw [hyk]
            linarith [hz'.1 p]
        · rw [stable_fin3_sum hij hik hjk, hyi, hyj, hyk, hδ]
          ring
      refine ⟨y, ⟨hyX, hyi⟩, (majority3_dominates_iff hyX hz).2 ⟨j, k, hjk, ?_, ?_⟩⟩
      · rw [hyj]
        linarith
      · rw [hyk]
        linarith

/-- **Claim** (O&R, §14.2, p. 280, inside Example 279.3). For distinct `x, y ∈ Y_{i,c}` exactly
one player prefers `x` to `y`. -/
theorem claim_14_2_g_b {i : Fin 3} {c : ℝ} {x y : Fin 3 → ℝ} (hx : x ∈ majority3Yic i c)
    (hy : y ∈ majority3Yic i c) (hne : x ≠ y) : ∃! p, y p < x p := by
  obtain ⟨j, k, hij, hik, hjk⟩ := stable_fin3_others i
  have hx1 := (majority3_mem_imputations.1 hx.1).2
  have hy1 := (majority3_mem_imputations.1 hy.1).2
  rw [stable_fin3_sum hij hik hjk] at hx1 hy1
  have hxi := hx.2
  have hyi := hy.2
  have hjne : x j ≠ y j := by
    intro h
    refine hne (funext fun p => ?_)
    rcases stable_fin3_eq_or hij hik hjk p with rfl | rfl | rfl
    · rw [hxi, hyi]
    · exact h
    · linarith
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · refine ⟨k, by linarith, fun q hq => ?_⟩
    rcases stable_fin3_eq_or hij hik hjk q with h | h | h
    · rw [h, hxi, hyi] at hq
      exact absurd hq (lt_irrefl _)
    · rw [h] at hq
      linarith
    · exact h
  · refine ⟨j, hgt, fun q hq => ?_⟩
    rcases stable_fin3_eq_or hij hik hjk q with h | h | h
    · rw [h, hxi, hyi] at hq
      exact absurd hq (lt_irrefl _)
    · exact h
    · rw [h] at hq
      linarith

/-- The point `(1 - c, 0, c)` lies in `Y_{3,c}` for `c ∈ [0, 1]`. -/
theorem majority3Yic_two_mem {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ![1 - c, 0, c] ∈ majority3Yic 2 c := by
  refine ⟨majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩, by simp⟩
  · fin_cases p <;> simp <;> linarith
  · simp [Fin.sum_univ_three]

/-- **Claim** (O&R, §14.2, p. 279). A game may have more than one stable set: in the
three-player majority game both `Y` and `Y_{3,0}` are stable, and they differ. -/
theorem claim_14_2_d : IsStableSet (majority3Game 1) majority3Y ∧
    IsStableSet (majority3Game 1) (majority3Yic 2 0) ∧ majority3Y ≠ majority3Yic 2 0 := by
  refine ⟨example_279_3_a, example_279_3_b 2 le_rfl (by norm_num), fun h => ?_⟩
  have hmem : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ majority3Y := by simp [majority3Y]
  rw [h] at hmem
  have := hmem.2
  norm_num at this

/-- **Claim** (O&R, §14.2, p. 279). The three-player majority game has infinitely many stable
sets (the sets `Y_{3,c}`, `c ∈ [0, ½)`, are stable and pairwise distinct). -/
theorem claim_14_2_d_infinite : {Y | IsStableSet (majority3Game 1) Y}.Infinite := by
  have hc : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) < 1 / 2 := fun n => by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => majority3Yic 2 (1 / (n + 3)))
    (fun n m hnm => ?_) fun n => example_279_3_b 2 (hc n).1 (hc n).2
  have hmem := majority3Yic_two_mem (hc n).1 (by linarith [(hc n).2])
  simp only at hnm
  rw [hnm] at hmem
  have h2 := hmem.2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  have hn : (0 : ℝ) < n + 3 := by positivity
  have hm : (0 : ℝ) < m + 3 := by positivity
  rw [div_eq_div_iff hn.ne' hm.ne'] at h2
  exact_mod_cast (by linarith : (n : ℝ) = m)

/-- **Claim** (O&R, §14.2, p. 279). A stable set may contain many (here infinitely many)
imputations: the stable set `Y_{3,0}` of the three-player majority game is infinite. -/
theorem claim_14_2_d_large : (majority3Yic 2 0).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (![1 / ((n : ℝ) + 1), 1 - 1 / ((n : ℝ) + 1), 0] : Fin 3 → ℝ))
    (fun n m hnm => ?_) fun n => ?_
  · have h0 := congrFun hnm 0
    simp only [Matrix.cons_val_zero] at h0
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hm : (0 : ℝ) < m + 1 := by positivity
    rw [div_eq_div_iff hn.ne' hm.ne'] at h0
    exact_mod_cast (by linarith : (n : ℝ) = m)
  · have hn : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      have h := one_div_le_one_div_of_le one_pos hn
      simpa using h
    refine ⟨majority3_mem_imputations.2 ⟨fun p => ?_, ?_⟩, by simp⟩
    · fin_cases p
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        positivity
      · simp only [one_div, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_nonneg]
        exact hle
      · simp
    · simp [Fin.sum_univ_three]

/-! ### Exercise 280.2: the market for an indivisible good -/

/-- In the market for an indivisible good (`B`, `L` disjoint) every singleton is worth `0`. -/
theorem indivGame_v_singleton {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) (i : U) : (indivGame B L).v {i} = 0 := by
  by_cases hiL : i ∈ L
  · have hiB : i ∉ B := Finset.disjoint_right.1 hBL hiL
    have h : ({i} : Finset U) ∩ B = ∅ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      exact hiB
    simp [indivGame, h]
  · have h : ({i} : Finset U) ∩ L = ∅ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      exact hiL
    simp [indivGame, h]

/-- The imputations of the market for an indivisible good with `|L| ≤ |B|`: the profiles that are
nonnegative on `B ∪ L` and sum to `|L|` there. -/
theorem indivGame_mem_imputations {U : Type*} [DecidableEq U] {B L : Finset U}
    (hBL : Disjoint B L) (hcard : L.card ≤ B.card) {x : U → ℝ} :
    x ∈ imputations (indivGame B L) ↔
      ∑ i ∈ B ∪ L, x i = L.card ∧ ∀ i ∈ B ∪ L, 0 ≤ x i := by
  have hv : (indivGame B L).v (B ∪ L) = L.card := by
    simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
      min_eq_right hcard]
  change (∑ i ∈ B ∪ L, x i = (indivGame B L).v (B ∪ L) ∧
    ∀ i ∈ B ∪ L, (indivGame B L).v {i} ≤ x i) ↔ _
  simp only [hv, indivGame_v_singleton hBL]

/-- **Exercise 280.2** (O&R, p. 280). The equal-treatment imputations of the market for an
indivisible good: `Y = {x ∈ X : xᵢ = xⱼ if i, j ∈ L or i, j ∈ B}`. -/
def indivEqualTreatment {U : Type*} [DecidableEq U] (B L : Finset U) : Set (U → ℝ) :=
  {x | x ∈ imputations (indivGame B L) ∧ ∀ i j, (i ∈ L ∧ j ∈ L ∨ i ∈ B ∧ j ∈ B) → x i = x j}

/-- **Exercise 280.2** (O&R, p. 280). In the market for an indivisible good (Example 260.1) with
`|B| ≥ |L|`, the set of equal-treatment imputations is a stable set. Internal stability: an
objection needs a buyer and a seller who both gain, and then by equal treatment every player
gains, which is impossible between two imputations. External stability: if `z` treats two
sellers or two buyers differently, the lowest payoffs `m` of a seller and `a` of a buyer satisfy
`|L| m + |B| a < |L|`; share the slack to get an equal-treatment imputation that gives a seller
more than `m` and a buyer more than `a` and that the pair can afford (`|B| ≥ |L|`). (The
interpretation asked for in the exercise is verbal.) -/
theorem exercise_280_2 {U : Type*} [DecidableEq U] {B L : Finset U} (hBL : Disjoint B L)
    (hcard : L.card ≤ B.card) : IsStableSet (indivGame B L) (indivEqualTreatment B L) := by
  refine ⟨fun x hx => hx.1, ?_, ?_⟩
  · rintro y ⟨hyX, hyeq⟩ z ⟨hzX, hzeq⟩ S ⟨hS, -, -, hlt, hle⟩
    have hy' := (indivGame_mem_imputations hBL hcard).1 hyX
    have hz' := (indivGame_mem_imputations hBL hcard).1 hzX
    have hpos : 0 < ∑ i ∈ S, z i := by
      refine Finset.sum_pos (fun i hi => ?_) hS.1
      exact (hy'.2 i (hS.2 hi)).trans_lt (hlt i hi)
    have hSB : (S ∩ B).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hv : (indivGame B L).v S = 0 := by simp [indivGame, h]
      linarith
    have hSL : (S ∩ L).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hv : (indivGame B L).v S = 0 := by simp [indivGame, h]
      linarith
    obtain ⟨b, hb⟩ := hSB
    obtain ⟨s, hs⟩ := hSL
    rw [Finset.mem_inter] at hb hs
    have hall : ∀ p ∈ B ∪ L, y p < z p := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpB | hpL
      · rw [hyeq p b (Or.inr ⟨hpB, hb.2⟩), hzeq p b (Or.inr ⟨hpB, hb.2⟩)]
        exact hlt b hb.1
      · rw [hyeq p s (Or.inl ⟨hpL, hs.2⟩), hzeq p s (Or.inl ⟨hpL, hs.2⟩)]
        exact hlt s hs.1
    have h := Finset.sum_lt_sum_of_nonempty ⟨b, Finset.mem_union_left L hb.2⟩ hall
    rw [hy'.1, hz'.1] at h
    exact lt_irrefl _ h
  · intro z hzX hzY
    have hz' := (indivGame_mem_imputations hBL hcard).1 hzX
    have hex : ∃ i j, (i ∈ L ∧ j ∈ L ∨ i ∈ B ∧ j ∈ B) ∧ z i ≠ z j := by
      by_contra hne
      push Not at hne
      exact hzY ⟨hzX, hne⟩
    obtain ⟨i, j, hij, hzij⟩ := hex
    have hsplit : ∑ p ∈ B ∪ L, z p = ∑ p ∈ B, z p + ∑ p ∈ L, z p := Finset.sum_union hBL
    rcases L.eq_empty_or_nonempty with hL | hLne
    · exfalso
      subst hL
      have hB0 : ∑ p ∈ B, z p = 0 := by simpa using hz'.1
      have hzero : ∀ p ∈ B, z p = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
        hz'.2 p (by simpa using hp)).1 hB0
      rcases hij with ⟨hi, -⟩ | ⟨hi, hj⟩
      · exact absurd hi (Finset.notMem_empty i)
      · exact hzij (by rw [hzero i hi, hzero j hj])
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      exact (Finset.card_pos.2 hLne).trans_le hcard
    obtain ⟨s, hsL, hsmin⟩ := Finset.exists_min_image L z hLne
    obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B z hBne
    have hsB : s ∉ B := Finset.disjoint_right.1 hBL hsL
    set nL : ℝ := (L.card : ℝ) with hnL
    set nB : ℝ := (B.card : ℝ) with hnB
    have hnLpos : 0 < nL := Nat.cast_pos.2 (Finset.card_pos.2 hLne)
    have hnBpos : 0 < nB := Nat.cast_pos.2 (Finset.card_pos.2 hBne)
    have hnLB : nL ≤ nB := Nat.cast_le.2 hcard
    have hLsum : ∑ p ∈ L, (z p - z s) = ∑ p ∈ L, z p - nL * z s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hBsum : ∑ p ∈ B, (z p - z b) = ∑ p ∈ B, z p - nB * z b := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hLnn : 0 ≤ ∑ p ∈ L, (z p - z s) :=
      Finset.sum_nonneg fun p hp => sub_nonneg.2 (hsmin p hp)
    have hBnn : 0 ≤ ∑ p ∈ B, (z p - z b) :=
      Finset.sum_nonneg fun p hp => sub_nonneg.2 (hbmin p hp)
    have hstrict : 0 < ∑ p ∈ L, (z p - z s) ∨ 0 < ∑ p ∈ B, (z p - z b) := by
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left
        refine Finset.sum_pos' (fun p hp => sub_nonneg.2 (hsmin p hp)) ?_
        by_cases h : z i = z s
        · refine ⟨j, hj, sub_pos.2 (lt_of_le_of_ne (hsmin j hj) ?_)⟩
          rw [← h]
          exact hzij
        · exact ⟨i, hi, sub_pos.2 (lt_of_le_of_ne (hsmin i hi) (Ne.symm h))⟩
      · right
        refine Finset.sum_pos' (fun p hp => sub_nonneg.2 (hbmin p hp)) ?_
        by_cases h : z i = z b
        · refine ⟨j, hj, sub_pos.2 (lt_of_le_of_ne (hbmin j hj) ?_)⟩
          rw [← h]
          exact hzij
        · exact ⟨i, hi, sub_pos.2 (lt_of_le_of_ne (hbmin i hi) (Ne.symm h))⟩
    set σ : ℝ := nL - nL * z s - nB * z b with hσ
    have hσpos : 0 < σ := by
      have htot : ∑ p ∈ B, z p + ∑ p ∈ L, z p = nL := by rw [← hsplit, hz'.1]
      rcases hstrict with h | h <;> linarith
    have hzs0 : 0 ≤ z s := hz'.2 s (Finset.mem_union_right B hsL)
    have hzb0 : 0 ≤ z b := hz'.2 b (Finset.mem_union_left L hbB)
    set yb : ℝ := z b + σ / (2 * nB) with hyb
    set ys : ℝ := z s + σ / (2 * nL) with hys
    have hybpos : z b < yb := by
      rw [hyb]
      have : 0 < σ / (2 * nB) := by positivity
      linarith
    have hyspos : z s < ys := by
      rw [hys]
      have : 0 < σ / (2 * nL) := by positivity
      linarith
    have hbal : nB * yb + nL * ys = nL := by
      rw [hyb, hys, hσ]
      field_simp
      ring
    set y : U → ℝ := fun p => if p ∈ B then yb else ys with hy
    have hyB : ∀ p ∈ B, y p = yb := fun p hp => by simp only [hy, hp, ↓reduceIte]
    have hyL : ∀ p ∈ L, y p = ys := fun p hp => by
      simp only [hy, Finset.disjoint_right.1 hBL hp, ↓reduceIte]
    have hyX : y ∈ imputations (indivGame B L) := by
      refine (indivGame_mem_imputations hBL hcard).2 ⟨?_, fun p hp => ?_⟩
      · rw [Finset.sum_union hBL, Finset.sum_congr rfl hyB, Finset.sum_congr rfl hyL,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hnB, ← hnL, hbal]
      · rcases Finset.mem_union.1 hp with hpB | hpL
        · rw [hyB p hpB]
          linarith
        · rw [hyL p hpL]
          linarith
    have hyY : y ∈ indivEqualTreatment B L := by
      refine ⟨hyX, fun p q hpq => ?_⟩
      rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hyL p hp, hyL q hq]
      · rw [hyB p hp, hyB q hq]
    have hsb : s ≠ b := fun h => hsB (h ▸ hbB)
    have hinterB : ({s, b} : Finset U) ∩ B = {b} := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hp⟩
        · exact absurd hp hsB
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hbB⟩
    have hinterL : ({s, b} : Finset U) ∩ L = {s} := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hp⟩
        · rfl
        · exact absurd hbB (Finset.disjoint_right.1 hBL hp)
      · rintro rfl
        exact ⟨Or.inl rfl, hsL⟩
    have hv : (indivGame B L).v {s, b} = 1 := by
      simp only [indivGame, hinterB, hinterL, Finset.card_singleton, min_self, Nat.cast_one]
    have hyb0 : 0 ≤ yb := hzb0.trans hybpos.le
    have hsum_le : ys + yb ≤ 1 := by
      have h1 : 0 ≤ (nB - nL) * yb := mul_nonneg (sub_nonneg.2 hnLB) hyb0
      have h2 : nL * (ys + yb) ≤ nL * 1 := by nlinarith
      exact le_of_mul_le_mul_left h2 hnLpos
    refine ⟨y, hyY, {s, b}, ⟨Finset.insert_nonempty _ _, ?_⟩, hyX, hzX, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Finset.mem_union_right B hsL
      · rw [Finset.mem_singleton.1 hp]
        exact Finset.mem_union_left L hbB
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hyL p hsL]
        exact hyspos
      · rw [Finset.mem_singleton.1 hp, hyB b hbB]
        exact hybpos
    · rw [Finset.sum_pair hsb, hyL s hsL, hyB b hbB, hv]
      exact hsum_le

/-! ### Exercise 280.5: stable sets for an arbitrary relation -/

/-- **Exercise 280.5** (O&R, pp. 280–281). Stable sets for an arbitrary set `X` of outcomes and
a binary relation `D` on `X` (`x D y`: `x` is an objection of some coalition to `y`): `Y ⊆ X`
with internal stability (no `z ∈ Y` with `z D y` for `y ∈ Y`) and external stability (every
`z ∈ X \ Y` has some `y ∈ Y` with `y D z`). -/
def IsAbstractStable {α : Type*} (X : Set α) (D : α → α → Prop) (Y : Set α) : Prop :=
  Y ⊆ X ∧ (∀ y ∈ Y, ¬ ∃ z ∈ Y, D z y) ∧ ∀ z ∈ X \ Y, ∃ y ∈ Y, D y z

/-- The `D`-undominated outcomes of `X` (the analogue of the core, claim 14.2 b). -/
def abstractCore {α : Type*} (X : Set α) (D : α → α → Prop) : Set α :=
  {x | x ∈ X ∧ ¬ ∃ y ∈ X, D y x}

/-- **Exercise 280.5 (a)** (O&R, pp. 280–281). The generalized definition contains
Definition 279.1: a stable set of a TU game is a stable set for `X` the imputations and
`D = "≻_S for some coalition S"`. -/
theorem exercise_280_5_a {U : Type*} (G : TUGame U) (Y : Set (U → ℝ)) :
    IsStableSet G Y ↔ IsAbstractStable (imputations G) (fun x y => ∃ S, Dominates G S x y) Y := by
  rw [definition_279_1]
  constructor
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy ⟨z, hz, S, hd⟩ => hint y hy ⟨z, hz, S, hd⟩, fun z hz => hext z hz⟩
  · rintro ⟨hY, hint, hext⟩
    exact ⟨hY, fun y hy ⟨z, hz, S, hd⟩ => hint y hy ⟨z, hz, S, hd⟩, fun z hz => hext z hz⟩

/-- For cohesive games the undominated imputations (`abstractCore` for the relation of
Exercise 280.5 (a)) are the core (claim 14.2 b). -/
theorem abstractCore_imputations {U : Type*} [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    abstractCore (imputations G) (fun x y => ∃ S, Dominates G S x y) = G.core := by
  rw [claim_14_2_b hG]
  ext y
  simp only [abstractCore, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hnd⟩
    exact ⟨hy, fun ⟨S, x, hx, hd⟩ => hnd ⟨x, hx, S, hd⟩⟩
  · rintro ⟨hy, hnd⟩
    exact ⟨hy, fun ⟨x, hx, S, hd⟩ => hnd ⟨S, x, hx, hd⟩⟩

/-- Proposition 279.2 (a) for Exercise 280.5: the undominated outcomes lie in every stable set. -/
theorem abstract_core_subset {α : Type*} {X : Set α} {D : α → α → Prop} {Y : Set α}
    (hY : IsAbstractStable X D Y) : abstractCore X D ⊆ Y := by
  rintro x ⟨hx, hnd⟩
  by_contra hxY
  obtain ⟨y, hy, hd⟩ := hY.2.2 x ⟨hx, hxY⟩
  exact hnd ⟨y, hY.1 hy, hd⟩

/-- Proposition 279.2 (b) for Exercise 280.5: no stable set is a proper subset of another. -/
theorem abstract_eq_of_subset {α : Type*} {X : Set α} {D : α → α → Prop} {Y Y' : Set α}
    (hY : IsAbstractStable X D Y) (hY' : IsAbstractStable X D Y') (h : Y ⊆ Y') : Y = Y' := by
  refine Set.Subset.antisymm h fun z hz => ?_
  by_contra hzY
  obtain ⟨y, hy, hd⟩ := hY.2.2 z ⟨hY'.1 hz, hzY⟩
  exact hY'.2.1 z hz ⟨y, h hy, hd⟩

/-- Proposition 279.2 (c) for Exercise 280.5: if the undominated outcomes form a stable set, it
is the only stable set. -/
theorem abstract_eq_core {α : Type*} {X : Set α} {D : α → α → Prop}
    (hc : IsAbstractStable X D (abstractCore X D)) {Y : Set α} (hY : IsAbstractStable X D Y) :
    Y = abstractCore X D :=
  (abstract_eq_of_subset hc hY (abstract_core_subset hY)).symm

/-- **Exercise 280.5 (b)** (O&R, p. 281). The outcomes `X` of an exchange economy: allocations
that every agent weakly prefers to his endowment. -/
def exchIR {ι : Type*} [Fintype ι] {ℓ : ℕ} (E : ExchangeEconomy ι ℓ) :
    Set (ι → Fin ℓ → ℝ) :=
  {x | E.IsAllocation x ∧ ∀ i, E.pref i (x i) (E.ω i)}

/-- **Exercise 280.5 (b)** (O&R, p. 281). The relation `x D y`: every agent prefers `x` to
`y`. -/
def exchDom {ι : Type*} [Fintype ι] {ℓ : ℕ} (E : ExchangeEconomy ι ℓ)
    (x y : ι → Fin ℓ → ℝ) : Prop :=
  ∀ i, Kreps.PreferenceProperties.Strict (E.pref i) (x i) (y i)

/-- In a two-agent exchange economy the core is the set of `D`-undominated outcomes in `X`
(through ORCore's `claim_13_6_h`). -/
theorem exch_core_eq_abstractCore {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) :
    E.core = abstractCore (exchIR E) (exchDom E) := by
  ext x
  rw [claim_13_6_h E (Fintype.card_fin 2)]
  constructor
  · rintro ⟨hal, hir, hpo⟩
    exact ⟨⟨hal, hir⟩, fun ⟨y, hy, hd⟩ => hpo ⟨y, hy.1, hd⟩⟩
  · rintro ⟨⟨hal, hir⟩, hnd⟩
    refine ⟨hal, hir, fun ⟨y, hy, hd⟩ => hnd ⟨y, ⟨hy, fun i => ?_⟩, hd⟩⟩
    exact (E.pref_rational i).2 _ (hy.1 i) _ (hal.1 i) _ (E.ω_mem i) (hd i).1 (hir i)

/-- **Exercise 280.5 (b)** (O&R, p. 281), existence: in a two-agent exchange economy the core
is a stable set for `X` = individually rational allocations and `D` = "both agents prefer".
External stability: if `z ∈ X` is not in the core, some allocation `w` is strictly better for
both agents; a `≿₁`-best allocation among those that agent 2 weakly prefers to `w` (it exists by
continuity, the set being compact) is in the core and is better than `z` for both agents. -/
theorem exercise_280_5_b_core {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) :
    IsAbstractStable (exchIR E) (exchDom E) E.core := by
  have htr : ∀ i : Fin 2, ∀ a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
      ∀ b ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ c ∈ MWG.ConsumerChoice.nonnegOrthant ℓ,
      E.pref i a b → E.pref i b c → E.pref i a c := fun i => (E.pref_rational i).2
  refine ⟨fun x hx => ⟨((E.mem_core_iff x).1 hx).1, E.core_pref_endowment hx⟩,
    fun y hy ⟨z, hz, hd⟩ => E.core_not_dominated hy ⟨z, ((E.mem_core_iff z).1 hz).1, hd⟩, ?_⟩
  rintro z ⟨⟨hzal, hzir⟩, hzc⟩
  have hw : ∃ w, E.IsAllocation w ∧
      ∀ j, Kreps.PreferenceProperties.Strict (E.pref j) (w j) (z j) := by
    by_contra h
    exact hzc ((claim_13_6_h E (Fintype.card_fin 2) z).2 ⟨hzal, hzir, h⟩)
  obtain ⟨w, ⟨hw0, hwsum⟩, hwz⟩ := hw
  set T : Fin ℓ → ℝ := E.ω 0 + E.ω 1 with hT
  have hwT : w 0 + w 1 = T := by simpa [Fin.sum_univ_two] using hwsum
  set K : Set (Fin ℓ → ℝ) := {a | a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧
    T - a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ∧ E.pref 1 (T - a) (w 1)} with hK
  have hTw : T - w 0 = w 1 := by rw [← hwT]; abel
  have hwK : w 0 ∈ K := ⟨hw0 0, by rw [hTw]; exact hw0 1, by
    rw [hTw]
    exact ((E.pref_rational 1).1 _ (hw0 1) _ (hw0 1)).elim id id⟩
  have hKsub : K ⊆ MWG.ConsumerChoice.nonnegOrthant ℓ := fun a ha => ha.1
  have hKclosed : IsClosed K := by
    refine IsSeqClosed.isClosed fun {as} {a} has hlim => ?_
    have hlim' : Filter.Tendsto (fun n => T - as n) Filter.atTop (nhds (T - a)) :=
      tendsto_const_nhds.sub hlim
    have ha0 : a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
      MWG.WelfareTheorems.isClosed_nonnegOrthant.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n => (has n).1)
    have ha1 : T - a ∈ MWG.ConsumerChoice.nonnegOrthant ℓ :=
      MWG.WelfareTheorems.isClosed_nonnegOrthant.mem_of_tendsto hlim'
        (Filter.Eventually.of_forall fun n => (has n).2.1)
    exact ⟨ha0, ha1, E.pref_cont 1 (fun n => T - as n) (fun _ => w 1) (T - a) (w 1)
      (fun n => (has n).2.1) (fun _ => hw0 1) ha1 (hw0 1) (fun n => (has n).2.2) hlim'
      tendsto_const_nhds⟩
  have hKcpt : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Fin ℓ → ℝ)) (b := T)).of_isClosed_subset hKclosed ?_
    intro a ha
    refine ⟨fun k => ha.1 k, fun k => ?_⟩
    have h := ha.2.1 k
    simp only [Pi.sub_apply, sub_nonneg] at h
    exact h
  obtain ⟨m, hmK, hmax⟩ := MWG.PositiveEquilibriumTheory.bb_exists_maximal (E.pref_rational 0)
    (E.pref_cont 0) hKcpt hKsub ⟨w 0, hwK⟩
  set y : Fin 2 → Fin ℓ → ℝ := ![m, T - m] with hy
  have hy0 : y 0 = m := rfl
  have hy1 : y 1 = T - m := rfl
  have hymem : ∀ i, y i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ := by
    intro i
    fin_cases i
    · exact hmK.1
    · exact hmK.2.1
  have hyal : E.IsAllocation y := by
    refine ⟨hymem, ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hy0, hy1, ← hT]
    abel
  have hyw : ∀ i, E.pref i (y i) (w i) := by
    intro i
    fin_cases i
    · exact hmax (w 0) hwK
    · exact hmK.2.2
  have hyz : exchDom E y z := fun i =>
    E.strict_of_pref_of_strict i (hymem i) (hw0 i) (hzal.1 i) (hyw i) (hwz i)
  refine ⟨y, ?_, hyz⟩
  refine (claim_13_6_h E (Fintype.card_fin 2) y).2 ⟨hyal, fun i => ?_, ?_⟩
  · exact htr i _ (hymem i) _ (hzal.1 i) _ (E.ω_mem i) (hyz i).1 (hzir i)
  · rintro ⟨x, ⟨hx0, hxsum⟩, hxy⟩
    have hxT : T - x 0 = x 1 := by
      have : x 0 + x 1 = T := by simpa [Fin.sum_univ_two] using hxsum
      rw [← this]
      abel
    have hxK : x 0 ∈ K := ⟨hx0 0, by rw [hxT]; exact hx0 1, by
      rw [hxT]
      exact htr 1 _ (hx0 1) _ (hymem 1) _ (hw0 1) (hxy 1).1 (hyw 1)⟩
    exact (hxy 0).2 (hmax (x 0) hxK)

/-- **Exercise 280.5 (b)** (O&R, p. 281). In an exchange economy with two agents, with `X` the
allocations that both agents weakly prefer to their endowments and `x D y` iff both agents
prefer `x` to `y`, the core is the only (generalized) stable set. (The book has two goods; the
proof works for any number `ℓ` of goods.) -/
theorem exercise_280_5_b {ℓ : ℕ} (E : ExchangeEconomy (Fin 2) ℓ) (Y : Set (Fin 2 → Fin ℓ → ℝ)) :
    IsAbstractStable (exchIR E) (exchDom E) Y ↔ Y = E.core := by
  constructor
  · intro hY
    have hc := exercise_280_5_b_core E
    rw [exch_core_eq_abstractCore] at hc ⊢
    exact abstract_eq_core hc hY
  · rintro rfl
    exact exercise_280_5_b_core E

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The stable sets of a three-player market game (O&R, Exercise 280.3, p. 280)

The game (`sellerBuyersGame β`, players `1, 2, 3` of the book are `0, 1, 2` here):
`v({1, 2}) = β`, `v({1, 3}) = v(N) = 1`, `v(S) = 0` otherwise — a seller (player 1) and two
buyers with reservation values `β` and `1`. The book asks for "the general form of a stable
set" (to be found with the triangle diagram); we give and prove the full classification for
`0 ≤ β < 1`.

* Imputations are the nonnegative profiles summing to `1` (`sellerBuyers_mem_imputations`);
  `y` dominates `z` iff `y₁ > z₁` and either `y₃ > z₃` (via `{1, 3}`) or `y₂ > z₂` with
  `y₁ + y₂ ≤ β` (via `{1, 2}`) (`sellerBuyers_dominates_iff`).
* The core is `{(t, 0, 1 - t) : β ≤ t ≤ 1}` (`exercise_280_3_core`).
* **(a)** For every `g` with `g(β) = 0`, `g` nonincreasing on `[0, β]` and `a ↦ a + g(a)`
  nondecreasing on `[0, β]` (`SellerBuyersAdmissible`), the set
  `Y_g = core ∪ {(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}` is a stable set (`exercise_280_3_a`).
* **(b)** Every stable set is of this form (`exercise_280_3_b`); together,
  `exercise_280_3`. Proof: the core lies in `Y`; an imputation with `x₁ + x₂ > β` outside the
  core is dominated by the core, so the rest of `Y` lies in `R = {x₁ + x₂ ≤ β}`, where
  domination is `y₁ > z₁ ∧ (y₂ > z₂ ∨ y₁ + y₂ < z₁ + z₂)` and the core dominates nothing.
  External stability then forces exactly one point of `Y ∩ R` above every `a ∈ [0, β]`
  (two points above `a` leave `(a + ε, lower x₂)` undominated; a gap at `a` leaves
  `(a, sup of the x₂ to the right)` undominated), and internal stability gives the
  monotonicity of `g` and of `a + g(a)`.
* For `β > 0` there are infinitely many stable sets (`exercise_280_3_infinite`); for `β ≤ 0`
  (outside the market reading, which has `β ≥ 0`) the coalition `{1, 2}` never objects and the
  core `{(t, 0, 1 - t) : 0 ≤ t ≤ 1}` of the `β = 0` game is the unique stable set
  (`exercise_280_3_nonpos`).
* The equilateral-triangle representation of the imputations (claim 14.2 h) and the market
  interpretation of the stable sets are verbal/graphical (see the source map).
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-- **Exercise 280.3** (O&R, p. 280). The three-player game with `v({1, 2}) = β`,
`v({1, 3}) = v(N) = 1` and `v(S) = 0` otherwise (book players `1, 2, 3` are `0, 1, 2`). -/
def sellerBuyersGame (β : ℝ) : TUGame (Fin 3) where
  N := Finset.univ
  v S := if 0 ∈ S ∧ 2 ∈ S then 1 else if 0 ∈ S ∧ 1 ∈ S then β else 0
  v_empty := by simp

/-- The profile `(a, b, 1 - a - b)`. -/
def sbPt (a b : ℝ) : Fin 3 → ℝ := ![a, b, 1 - a - b]

/-- First coordinate of `sbPt a b`. -/
theorem sbPt_zero (a b : ℝ) : sbPt a b 0 = a := rfl

/-- Second coordinate of `sbPt a b`. -/
theorem sbPt_one (a b : ℝ) : sbPt a b 1 = b := rfl

/-- Third coordinate of `sbPt a b`. -/
theorem sbPt_two (a b : ℝ) : sbPt a b 2 = 1 - a - b := rfl

/-- The imputations of `sellerBuyersGame β`: nonnegative profiles summing to `1`. -/
theorem sellerBuyers_mem_imputations {β : ℝ} {x : Fin 3 → ℝ} :
    x ∈ imputations (sellerBuyersGame β) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  have hN : (sellerBuyersGame β).v Finset.univ = 1 := by simp [sellerBuyersGame]
  have h0 : (sellerBuyersGame β).v {0} = 0 := by simp [sellerBuyersGame]
  have h1 : (sellerBuyersGame β).v {1} = 0 := by simp [sellerBuyersGame]
  have h2 : (sellerBuyersGame β).v {2} = 0 := by simp [sellerBuyersGame]
  change (∑ i ∈ Finset.univ, x i = (sellerBuyersGame β).v Finset.univ ∧
    ∀ i ∈ Finset.univ, (sellerBuyersGame β).v {i} ≤ x i) ↔ _
  rw [Fin.sum_univ_three, hN]
  constructor
  · rintro ⟨hs, hi⟩
    have a := hi 0 (Finset.mem_univ _)
    have b := hi 1 (Finset.mem_univ _)
    have c := hi 2 (Finset.mem_univ _)
    rw [h0] at a
    rw [h1] at b
    rw [h2] at c
    exact ⟨a, b, c, hs⟩
  · rintro ⟨a, b, c, hs⟩
    refine ⟨hs, fun i _ => ?_⟩
    rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) i with
      rfl | rfl | rfl
    · rwa [h0]
    · rwa [h1]
    · rwa [h2]

/-- Domination in `sellerBuyersGame β` (for imputations `y`, `z`): via `{1, 3}` (`y₁ > z₁`,
`y₃ > z₃`) or via `{1, 2}` (`y₁ > z₁`, `y₂ > z₂`, `y₁ + y₂ ≤ β`); no other coalition can
object. -/
theorem sellerBuyers_dominates_iff {β : ℝ} {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β)) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔
      (z 0 < y 0 ∧ z 2 < y 2) ∨ (z 0 < y 0 ∧ z 1 < y 1 ∧ y 0 + y 1 ≤ β) := by
  obtain ⟨hy0, hy1, hy2, hys⟩ := sellerBuyers_mem_imputations.1 hy
  obtain ⟨hz0, hz1, hz2, -⟩ := sellerBuyers_mem_imputations.1 hz
  have h3 := stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hynn : ∀ i, 0 ≤ y i := fun i => by rcases h3 i with rfl | rfl | rfl <;> assumption
  have hznn : ∀ i, 0 ≤ z i := fun i => by rcases h3 i with rfl | rfl | rfl <;> assumption
  constructor
  · rintro ⟨S, hS, -, -, hlt, hle⟩
    by_cases h02 : (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
    · exact Or.inl ⟨hlt 0 h02.1, hlt 2 h02.2⟩
    by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S
    · have h2S : (2 : Fin 3) ∉ S := fun h => h02 ⟨h01.1, h⟩
      have hv : (sellerBuyersGame β).v S = β := by simp [sellerBuyersGame, h01, h2S]
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h01.1
        · exact h01.2
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := y) hsub fun i _ _ => hynn i
      rw [Finset.sum_pair (by decide)] at h
      rw [hv] at hle
      exact Or.inr ⟨hlt 0 h01.1, hlt 1 h01.2, by linarith⟩
    · exfalso
      have hv : (sellerBuyersGame β).v S = 0 := by
        simp only [sellerBuyersGame, h02, h01, ↓reduceIte]
      have hpos : 0 < ∑ i ∈ S, y i :=
        Finset.sum_pos (fun i hi => (hznn i).trans_lt (hlt i hi)) hS.1
      linarith
  · rintro (⟨h0, h2⟩ | ⟨h0, h1, hle⟩)
    · refine ⟨{0, 2}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h0
        · exact h2
      · have hv : (sellerBuyersGame β).v {0, 2} = 1 := by simp [sellerBuyersGame]
        rw [Finset.sum_pair (by decide), hv]
        linarith
    · refine ⟨{0, 1}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hy, hz, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h0
        · exact h1
      · have hv : (sellerBuyersGame β).v {0, 1} = β := by simp [sellerBuyersGame]
        rw [Finset.sum_pair (by decide), hv]
        exact hle

/-- Domination by an imputation `y` with `y₁ + y₂ ≤ β`: `y₁ > z₁` and either `y₂ > z₂` or
`y₁ + y₂ < z₁ + z₂`. -/
theorem sellerBuyers_dominates_iff_R {β : ℝ} {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β))
    (hyR : y 0 + y 1 ≤ β) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔
      z 0 < y 0 ∧ (z 1 < y 1 ∨ y 0 + y 1 < z 0 + z 1) := by
  rw [sellerBuyers_dominates_iff hy hz]
  have hys := (sellerBuyers_mem_imputations.1 hy).2.2.2
  have hzs := (sellerBuyers_mem_imputations.1 hz).2.2.2
  constructor
  · rintro (⟨h0, h2⟩ | ⟨h0, h1, -⟩)
    · exact ⟨h0, Or.inr (by linarith)⟩
    · exact ⟨h0, Or.inl h1⟩
  · rintro ⟨h0, h1 | h2⟩
    · exact Or.inr ⟨h0, h1, hyR⟩
    · exact Or.inl ⟨h0, by linarith⟩

/-- **Exercise 280.3** (O&R, p. 280). The core of the game: `{(t, 0, 1 - t) : β ≤ t ≤ 1}`
(for `0 ≤ β`). -/
theorem exercise_280_3_core {β : ℝ} (hβ0 : 0 ≤ β) :
    (sellerBuyersGame β).core = {x | β ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ x 2 = 1 - x 0} := by
  ext x
  rw [TUGame.mem_core_iff]
  have hN : (sellerBuyersGame β).N = Finset.univ := rfl
  have hcoal : ∀ S : Finset (Fin 3), S.Nonempty → IsCoalition (sellerBuyersGame β).N S :=
    fun S hS => ⟨hS, Finset.subset_univ S⟩
  constructor
  · rintro ⟨hs, hS⟩
    rw [hN, Fin.sum_univ_three] at hs
    have hv : (sellerBuyersGame β).v Finset.univ = 1 := by simp [sellerBuyersGame]
    rw [hv] at hs
    have h02 := hS {0, 2} (hcoal _ (Finset.insert_nonempty _ _))
    have h01 := hS {0, 1} (hcoal _ (Finset.insert_nonempty _ _))
    have h1 := hS {1} (hcoal _ (Finset.singleton_nonempty _))
    have h2 := hS {2} (hcoal _ (Finset.singleton_nonempty _))
    simp only [sellerBuyersGame] at h02 h01 h1 h2
    norm_num [Finset.sum_pair] at h02 h01 h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hβt, ht1, hx1, hx2⟩
    have hnn : ∀ i, 0 ≤ x i := fun i => by
      rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) i with
        rfl | rfl | rfl
      · linarith
      · rw [hx1]
      · rw [hx2]
        linarith
    refine ⟨?_, fun S hS => ?_⟩
    · rw [hN, Fin.sum_univ_three]
      simp only [sellerBuyersGame, Finset.mem_univ, and_self, ↓reduceIte]
      linarith
    · by_cases h02 : (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h02.1
          · exact h02.2
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun i _ _ => hnn i
        rw [Finset.sum_pair (by decide)] at h
        simp only [sellerBuyersGame, h02, and_self, ↓reduceIte]
        linarith
      by_cases h01 : (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S
      · have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h01.1
          · exact h01.2
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun i _ _ => hnn i
        rw [Finset.sum_pair (by decide)] at h
        have h2S : (2 : Fin 3) ∉ S := fun h => h02 ⟨h01.1, h⟩
        have hv : (sellerBuyersGame β).v S = β := by simp [sellerBuyersGame, h01, h2S]
        rw [hv]
        linarith
      · simp only [sellerBuyersGame, h02, h01, ↓reduceIte]
        exact Finset.sum_nonneg fun i _ => hnn i

/-- The points `(t, 0, 1 - t)`, `β ≤ t ≤ 1`, are in the core. -/
theorem sbPt_mem_core {β t : ℝ} (hβ0 : 0 ≤ β) (hβt : β ≤ t) (ht1 : t ≤ 1) :
    sbPt t 0 ∈ (sellerBuyersGame β).core := by
  rw [exercise_280_3_core hβ0]
  refine ⟨hβt, ht1, rfl, ?_⟩
  rw [sbPt_two, sbPt_zero]
  ring

/-- The profile `(a, b, 1 - a - b)` is an imputation iff `a, b ≥ 0` and `a + b ≤ 1`. -/
theorem sbPt_mem_imputations {β a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    sbPt a b ∈ imputations (sellerBuyersGame β) := by
  rw [sellerBuyers_mem_imputations, sbPt_zero, sbPt_one, sbPt_two]
  exact ⟨ha, hb, by linarith, by ring⟩

/-- No core point dominates an imputation `z` with `z₁ + z₂ ≤ β`. -/
theorem sellerBuyers_core_not_dom_R {β : ℝ} (hβ0 : 0 ≤ β) {c z : Fin 3 → ℝ}
    (hc : c ∈ (sellerBuyersGame β).core) (hz : z ∈ imputations (sellerBuyersGame β))
    (hzR : z 0 + z 1 ≤ β) : ¬ ∃ S, Dominates (sellerBuyersGame β) S c z := by
  have hcX := core_subset_imputations _ hc
  rw [sellerBuyers_dominates_iff hcX hz]
  have hc' := hc
  rw [exercise_280_3_core hβ0] at hc'
  obtain ⟨hβt, -, hc1, hc2⟩ := hc'
  obtain ⟨-, hz1, -, hzs⟩ := sellerBuyers_mem_imputations.1 hz
  rintro (⟨h0, h2⟩ | ⟨-, h1, -⟩)
  · linarith
  · linarith

/-- An imputation `z` outside the core with `z₁ + z₂ > β` is dominated (via `{1, 3}`) by a core
point `(t, 0, 1 - t)` with `max(z₁, β) < t < z₁ + z₂`. -/
theorem sellerBuyers_core_dom_out {β : ℝ} (hβ0 : 0 ≤ β) {z : Fin 3 → ℝ}
    (hz : z ∈ imputations (sellerBuyersGame β)) (hzc : z ∉ (sellerBuyersGame β).core)
    (hzR : β < z 0 + z 1) :
    ∃ c ∈ (sellerBuyersGame β).core, ∃ S, Dominates (sellerBuyersGame β) S c z := by
  obtain ⟨hz0, hz1, hz2, hzs⟩ := sellerBuyers_mem_imputations.1 hz
  have hz1pos : 0 < z 1 := by
    rcases lt_or_eq_of_le hz1 with h | h
    · exact h
    · exfalso
      refine hzc ?_
      rw [exercise_280_3_core hβ0]
      exact ⟨by linarith, by linarith, h.symm, by linarith⟩
  have hmax : max (z 0) β < z 0 + z 1 := max_lt (by linarith) hzR
  set t : ℝ := (max (z 0) β + (z 0 + z 1)) / 2 with ht
  have ht1 : max (z 0) β < t := by rw [ht]; linarith
  have ht2 : t < z 0 + z 1 := by rw [ht]; linarith
  have hβt : β < t := (le_max_right _ _).trans_lt ht1
  have hzt : z 0 < t := (le_max_left _ _).trans_lt ht1
  have hc := sbPt_mem_core hβ0 hβt.le (by linarith)
  refine ⟨sbPt t 0, hc, (sellerBuyers_dominates_iff (core_subset_imputations _ hc) hz).2
    (Or.inl ⟨by rw [sbPt_zero]; exact hzt, by rw [sbPt_two]; linarith⟩)⟩

/-- **Exercise 280.3** (O&R, p. 280). The admissible functions `g` (on `[0, β]`): `g(β) = 0`,
`g` nonincreasing and `a ↦ a + g(a)` nondecreasing. -/
def SellerBuyersAdmissible (β : ℝ) (g : ℝ → ℝ) : Prop :=
  g β = 0 ∧ AntitoneOn g (Set.Icc 0 β) ∧ MonotoneOn (fun a => a + g a) (Set.Icc 0 β)

/-- **Exercise 280.3** (O&R, p. 280). The curve `{(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}`. -/
def sellerBuyersCurve (β : ℝ) (g : ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 β ∧ x 1 = g (x 0) ∧ x 2 = 1 - x 0 - g (x 0)}

/-- **Exercise 280.3** (O&R, p. 280). The candidate stable set `Y_g = core ∪ curve`. -/
def sellerBuyersY (β : ℝ) (g : ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  (sellerBuyersGame β).core ∪ sellerBuyersCurve β g

/-- Admissible functions exist: `g = 0` (the corresponding `Y_g` is the core together with the
segment `{(a, 0, 1 - a) : 0 ≤ a ≤ β}`). -/
theorem sellerBuyersAdmissible_zero (β : ℝ) : SellerBuyersAdmissible β (fun _ => 0) :=
  ⟨rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ h => by simpa using h⟩

/-- `g(a) = c (β - a)` is admissible for `0 ≤ c ≤ 1`. -/
theorem sellerBuyersAdmissible_linear (β : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SellerBuyersAdmissible β (fun a => c * (β - a)) := by
  refine ⟨by ring, fun a _ b _ hab => ?_, fun a _ b _ hab => ?_⟩
  · simp only
    nlinarith
  · simp only
    nlinarith

/-- Properties of an admissible `g` on `[0, β]`: `0 ≤ g(a)` and `a + g(a) ≤ β`. -/
theorem SellerBuyersAdmissible.bounds {β : ℝ} {g : ℝ → ℝ} (hg : SellerBuyersAdmissible β g)
    {a : ℝ} (ha : a ∈ Set.Icc 0 β) : 0 ≤ g a ∧ a + g a ≤ β := by
  have hβ : β ∈ Set.Icc 0 β := ⟨ha.1.trans ha.2, le_rfl⟩
  have h1 := hg.2.1 ha hβ ha.2
  have h2 := hg.2.2 ha hβ ha.2
  simp only [hg.1, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Points of the curve are imputations with `x₁ + x₂ ≤ β`. -/
theorem sellerBuyersCurve_facts {β : ℝ} (hβ1 : β < 1) {g : ℝ → ℝ}
    (hg : SellerBuyersAdmissible β g) {x : Fin 3 → ℝ} (hx : x ∈ sellerBuyersCurve β g) :
    x ∈ imputations (sellerBuyersGame β) ∧ x 0 + x 1 ≤ β := by
  obtain ⟨ha, h1, h2⟩ := hx
  obtain ⟨hg0, hgβ⟩ := hg.bounds ha
  refine ⟨sellerBuyers_mem_imputations.2 ⟨ha.1, by rw [h1]; exact hg0, by
    rw [h2]; linarith, by rw [h1, h2]; ring⟩, by rw [h1]; exact hgβ⟩

/-- The curve point above `a ∈ [0, β]`. -/
theorem sbPt_mem_curve {β : ℝ} {g : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Icc 0 β) :
    sbPt a (g a) ∈ sellerBuyersCurve β g :=
  ⟨ha, rfl, rfl⟩

/-- **Exercise 280.3 (a)** (O&R, p. 280). For `0 ≤ β < 1` and every admissible `g`, the set
`Y_g = core ∪ {(a, g(a), 1 - a - g(a)) : 0 ≤ a ≤ β}` is a stable set. -/
theorem exercise_280_3_a {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g : ℝ → ℝ}
    (hg : SellerBuyersAdmissible β g) : IsStableSet (sellerBuyersGame β) (sellerBuyersY β g) := by
  have hsub : sellerBuyersY β g ⊆ imputations (sellerBuyersGame β) := by
    rintro x (hx | hx)
    · exact core_subset_imputations _ hx
    · exact (sellerBuyersCurve_facts hβ1 hg hx).1
  refine ⟨hsub, ?_, ?_⟩
  · rintro y (hy | hy) z hz S hd
    · exact not_dominates_of_mem_core hy S z hd
    obtain ⟨hyX, hyR⟩ := sellerBuyersCurve_facts hβ1 hg hy
    rcases hz with hz | hz
    · exact sellerBuyers_core_not_dom_R hβ0 hz hyX hyR ⟨S, hd⟩
    obtain ⟨hzX, hzR⟩ := sellerBuyersCurve_facts hβ1 hg hz
    obtain ⟨h0, h1⟩ := (sellerBuyers_dominates_iff_R hzX hyX hzR).1 ⟨S, hd⟩
    obtain ⟨hya, hy1, -⟩ := hy
    obtain ⟨hza, hz1, -⟩ := hz
    have hanti := hg.2.1 hya hza h0.le
    have hmono := hg.2.2 hya hza h0.le
    simp only at hmono
    rcases h1 with h1 | h1
    · rw [hy1, hz1] at h1
      linarith
    · rw [hy1, hz1] at h1
      linarith
  · intro z hz hzY
    obtain ⟨hz0, hz1, hz2, hzs⟩ := sellerBuyers_mem_imputations.1 hz
    have hzc : z ∉ (sellerBuyersGame β).core := fun h => hzY (Or.inl h)
    rcases lt_or_ge β (z 0 + z 1) with hR | hR
    · obtain ⟨c, hc, S, hd⟩ := sellerBuyers_core_dom_out hβ0 hz hzc hR
      exact ⟨c, Or.inl hc, S, hd⟩
    set a := z 0 with hadef
    have ha : a ∈ Set.Icc 0 β := ⟨hz0, by linarith⟩
    obtain ⟨hga0, hgaβ⟩ := hg.bounds ha
    have hne : z 1 ≠ g a := fun h => hzY (Or.inr ⟨ha, h, by rw [← h]; linarith⟩)
    have haβ : a < β := by
      rcases lt_or_eq_of_le ha.2 with h | h
      · exact h
      · exfalso
        have hg0 : g a = 0 := by rw [h]; exact hg.1
        refine hne ?_
        rw [hg0]
        linarith
    -- the dominating curve point lies just to the right of `a`
    have key : ∀ a' ∈ Set.Icc 0 β, a < a' →
        (z 1 < g a' ∨ a' + g a' < a + z 1) →
        ∃ y ∈ sellerBuyersY β g, ∃ S, Dominates (sellerBuyersGame β) S y z := by
      intro a' ha' haa' hor
      have hy := sbPt_mem_curve (g := g) ha'
      obtain ⟨hyX, hyR⟩ := sellerBuyersCurve_facts hβ1 hg hy
      refine ⟨sbPt a' (g a'), Or.inr hy, (sellerBuyers_dominates_iff_R hyX hz hyR).2
        ⟨by rw [sbPt_zero]; exact haa', ?_⟩⟩
      rw [sbPt_zero, sbPt_one]
      exact hor
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set δ : ℝ := min (β - a) (g a - z 1) / 2 with hδ
      have hmin : 0 < min (β - a) (g a - z 1) := lt_min (by linarith) (by linarith)
      have hδ1 : δ < β - a := by
        rw [hδ]
        linarith [min_le_left (β - a) (g a - z 1)]
      have hδ2 : δ < g a - z 1 := by
        rw [hδ]
        linarith [min_le_right (β - a) (g a - z 1)]
      have hδpos : 0 < δ := by rw [hδ]; linarith
      have ha' : a + δ ∈ Set.Icc 0 β := ⟨by linarith, by linarith⟩
      have hmono := hg.2.2 ha ha' (by linarith)
      simp only at hmono
      exact key (a + δ) ha' (by linarith) (Or.inl (by linarith))
    · set δ : ℝ := min (β - a) (z 1 - g a) / 2 with hδ
      have hmin : 0 < min (β - a) (z 1 - g a) := lt_min (by linarith) (by linarith)
      have hδ1 : δ < β - a := by
        rw [hδ]
        linarith [min_le_left (β - a) (z 1 - g a)]
      have hδ2 : δ < z 1 - g a := by
        rw [hδ]
        linarith [min_le_right (β - a) (z 1 - g a)]
      have hδpos : 0 < δ := by rw [hδ]; linarith
      have ha' : a + δ ∈ Set.Icc 0 β := ⟨by linarith, by linarith⟩
      have hanti := hg.2.1 ha ha' (by linarith)
      exact key (a + δ) ha' (by linarith) (Or.inr (by linarith))

/-- **Exercise 280.3 (b)** (O&R, p. 280). For `0 ≤ β < 1`, every stable set is `Y_g` for some
admissible `g`. -/
theorem exercise_280_3_b {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Y : Set (Fin 3 → ℝ)}
    (hY : IsStableSet (sellerBuyersGame β) Y) :
    ∃ g, SellerBuyersAdmissible β g ∧ Y = sellerBuyersY β g := by
  obtain ⟨hYX, hint, hext⟩ := hY
  have hcore : (sellerBuyersGame β).core ⊆ Y := proposition_279_2_a ⟨hYX, hint, hext⟩
  -- every member of `Y` is in the core or in `R = {x₁ + x₂ ≤ β}`
  have hB1 : ∀ y ∈ Y, y ∈ (sellerBuyersGame β).core ∨ y 0 + y 1 ≤ β := by
    intro y hy
    by_contra h
    push Not at h
    obtain ⟨c, hc, S, hd⟩ := sellerBuyers_core_dom_out hβ0 (hYX hy) h.1 h.2
    exact hint y hy c (hcore hc) S hd
  -- a member `u ∈ Y` that dominates `w ∈ R` lies in `R`
  have hdomR : ∀ u ∈ Y, ∀ w ∈ imputations (sellerBuyersGame β), w 0 + w 1 ≤ β →
      (∃ S, Dominates (sellerBuyersGame β) S u w) → u 0 + u 1 ≤ β := by
    intro u hu w hw hwR hd
    rcases hB1 u hu with huc | huR
    · exact absurd hd (sellerBuyers_core_not_dom_R hβ0 huc hw hwR)
    · exact huR
  -- internal stability within `R`
  have hintR : ∀ y ∈ Y, ∀ u ∈ Y, u 0 + u 1 ≤ β → y 0 < u 0 →
      u 1 ≤ y 1 ∧ y 0 + y 1 ≤ u 0 + u 1 := by
    intro y hy u hu huR hlt
    have hnd : ¬ ∃ S, Dominates (sellerBuyersGame β) S u y := fun ⟨S, hd⟩ => hint y hy u hu S hd
    rw [sellerBuyers_dominates_iff_R (hYX hu) (hYX hy) huR] at hnd
    push Not at hnd
    exact hnd hlt
  have hnn : ∀ y ∈ Y, 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 = 1 := fun y hy =>
    sellerBuyers_mem_imputations.1 (hYX hy)
  -- (B2) at most one point of `Y ∩ R` above each `a`
  have hfib : ∀ y ∈ Y, ∀ y' ∈ Y, y 0 + y 1 ≤ β → y' 0 + y' 1 ≤ β → y 0 = y' 0 →
      y 1 = y' 1 := by
    have half : ∀ y ∈ Y, ∀ y' ∈ Y, y 0 + y 1 ≤ β → y' 0 + y' 1 ≤ β → y 0 = y' 0 →
        ¬ y 1 < y' 1 := by
      intro y hy y' hy' hyR hy'R h0 hlt
      obtain ⟨hy0, hy1, -, -⟩ := hnn y hy
      set ε : ℝ := (y' 1 - y 1) / 2 with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      have hεlt : ε < y' 1 - y 1 := by rw [hε]; linarith
      have hwX : sbPt (y 0 + ε) (y 1) ∈ imputations (sellerBuyersGame β) :=
        sbPt_mem_imputations (by linarith) hy1 (by linarith)
      have hwR : sbPt (y 0 + ε) (y 1) 0 + sbPt (y 0 + ε) (y 1) 1 ≤ β := by
        rw [sbPt_zero, sbPt_one]
        linarith
      have hwY : sbPt (y 0 + ε) (y 1) ∉ Y := by
        intro hw
        have hd : ∃ S, Dominates (sellerBuyersGame β) S (sbPt (y 0 + ε) (y 1)) y' := by
          rw [sellerBuyers_dominates_iff_R hwX (hYX hy') hwR, sbPt_zero, sbPt_one]
          exact ⟨by linarith, Or.inr (by linarith)⟩
        obtain ⟨S, hd⟩ := hd
        exact hint y' hy' _ hw S hd
      obtain ⟨u, hu, S, hd⟩ := hext _ hwX hwY
      have huR := hdomR u hu _ hwX hwR ⟨S, hd⟩
      obtain ⟨h0', h1'⟩ := (sellerBuyers_dominates_iff_R (hYX hu) hwX huR).1 ⟨S, hd⟩
      rw [sbPt_zero] at h0'
      rw [sbPt_zero, sbPt_one] at h1'
      obtain ⟨hu1, hus⟩ := hintR y hy u hu huR (by linarith)
      obtain ⟨-, hus'⟩ := hintR y' hy' u hu huR (by linarith)
      rcases h1' with h | h
      · linarith
      · linarith
    intro y hy y' hy' hyR hy'R h0
    exact le_antisymm (not_lt.1 (half y' hy' y hy hy'R hyR h0.symm))
      (not_lt.1 (half y hy y' hy' hyR hy'R h0))
  -- the point `(β, 0, 1 - β)` is in the core and in `R`
  have hpstar : sbPt β 0 ∈ Y := hcore (sbPt_mem_core hβ0 le_rfl hβ1.le)
  -- (B3) a point of `Y ∩ R` above every `a ∈ [0, β]`
  have hcover : ∀ a ∈ Set.Icc 0 β, ∃ y ∈ Y, y 0 + y 1 ≤ β ∧ y 0 = a := by
    intro a ha
    by_contra hno
    push Not at hno
    have haβ : a < β := by
      rcases lt_or_eq_of_le ha.2 with h | h
      · exact h
      · exfalso
        exact hno _ hpstar (by rw [sbPt_zero, sbPt_one]; linarith) (by rw [sbPt_zero, h])
    set Rt : Set (Fin 3 → ℝ) := {y | y ∈ Y ∧ y 0 + y 1 ≤ β ∧ a < y 0} with hRt
    have hpRt : sbPt β 0 ∈ Rt :=
      ⟨hpstar, by rw [sbPt_zero, sbPt_one]; linarith, by rw [sbPt_zero]; exact haβ⟩
    set V : Set ℝ := (fun y => y 1) '' Rt with hV
    have hVne : V.Nonempty := ⟨_, Set.mem_image_of_mem _ hpRt⟩
    have hVbdd : BddAbove V := by
      refine ⟨β, ?_⟩
      rintro _ ⟨y, ⟨hy, hyR, -⟩, rfl⟩
      linarith [(hnn y hy).1]
    set b0 : ℝ := sSup V with hb0
    have hle_b0 : ∀ y ∈ Rt, y 1 ≤ b0 := fun y hy => le_csSup hVbdd (Set.mem_image_of_mem _ hy)
    have hpair : ∀ y ∈ Rt, ∀ y' ∈ Rt, y 1 ≤ y' 1 + y' 0 - a := by
      rintro y ⟨hy, hyR, hya⟩ y' ⟨hy', hy'R, hy'a⟩
      rcases lt_trichotomy (y 0) (y' 0) with h | h | h
      · obtain ⟨-, h2⟩ := hintR y hy y' hy' hy'R h
        linarith
      · have := hfib y hy y' hy' hyR hy'R h
        linarith
      · obtain ⟨h1, -⟩ := hintR y' hy' y hy hyR h
        linarith
    have hb0_le : ∀ y' ∈ Rt, b0 ≤ y' 1 + y' 0 - a := by
      intro y' hy'
      refine csSup_le hVne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hpair y hy y' hy'
    have hb0nn : 0 ≤ b0 := by
      have := hle_b0 _ hpRt
      rwa [sbPt_one] at this
    have hb0β : a + b0 ≤ β := by
      have := hb0_le _ hpRt
      rw [sbPt_zero, sbPt_one] at this
      linarith
    have hwX : sbPt a b0 ∈ imputations (sellerBuyersGame β) :=
      sbPt_mem_imputations ha.1 hb0nn (by linarith)
    have hwR : sbPt a b0 0 + sbPt a b0 1 ≤ β := by rw [sbPt_zero, sbPt_one]; exact hb0β
    have hwY : sbPt a b0 ∉ Y := fun hw => hno _ hw hwR (sbPt_zero a b0)
    obtain ⟨u, hu, S, hd⟩ := hext _ hwX hwY
    have huR := hdomR u hu _ hwX hwR ⟨S, hd⟩
    obtain ⟨h0, h1⟩ := (sellerBuyers_dominates_iff_R (hYX hu) hwX huR).1 ⟨S, hd⟩
    rw [sbPt_zero] at h0
    rw [sbPt_zero, sbPt_one] at h1
    have huRt : u ∈ Rt := ⟨hu, huR, h0⟩
    have h2 := hle_b0 u huRt
    have h3 := hb0_le u huRt
    rcases h1 with h | h
    · linarith
    · linarith
  -- the function `g`
  have hex : ∀ a : ℝ, ∃ b : ℝ, a ∈ Set.Icc 0 β → ∃ y ∈ Y, y 0 + y 1 ≤ β ∧ y 0 = a ∧ y 1 = b := by
    intro a
    by_cases ha : a ∈ Set.Icc 0 β
    · obtain ⟨y, hy, hyR, hya⟩ := hcover a ha
      exact ⟨y 1, fun _ => ⟨y, hy, hyR, hya, rfl⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using hex
  have hgβ : g β = 0 := by
    obtain ⟨y, hy, hyR, hy0, hy1⟩ := hg β ⟨hβ0, le_rfl⟩
    have := (hnn y hy).2.1
    linarith
  have hgmono : ∀ a ∈ Set.Icc 0 β, ∀ a' ∈ Set.Icc 0 β, a < a' →
      g a' ≤ g a ∧ a + g a ≤ a' + g a' := by
    intro a ha a' ha' hlt
    obtain ⟨y, hy, hyR, hy0, hy1⟩ := hg a ha
    obtain ⟨y', hy', hy'R, hy'0, hy'1⟩ := hg a' ha'
    obtain ⟨h1, h2⟩ := hintR y hy y' hy' hy'R (by rw [hy0, hy'0]; exact hlt)
    rw [hy0, hy1, hy'0, hy'1] at h2
    rw [hy1, hy'1] at h1
    exact ⟨h1, h2⟩
  have hadm : SellerBuyersAdmissible β g := by
    refine ⟨hgβ, fun a ha a' ha' hle => ?_, fun a ha a' ha' hle => ?_⟩
    · rcases lt_or_eq_of_le hle with h | h
      · exact (hgmono a ha a' ha' h).1
      · rw [h]
    · rcases lt_or_eq_of_le hle with h | h
      · exact (hgmono a ha a' ha' h).2
      · rw [h]
  refine ⟨g, hadm, Set.Subset.antisymm (fun y hy => ?_) ?_⟩
  · rcases hB1 y hy with hyc | hyR
    · exact Or.inl hyc
    · obtain ⟨hy0, hy1, hy2, hys⟩ := hnn y hy
      have ha : y 0 ∈ Set.Icc 0 β := ⟨hy0, by linarith⟩
      obtain ⟨y', hy', hy'R, hy'0, hy'1⟩ := hg (y 0) ha
      have h1 := hfib y hy y' hy' hyR hy'R hy'0.symm
      refine Or.inr ⟨ha, by rw [h1, hy'1], ?_⟩
      rw [← hy'1, ← h1]
      linarith
  · rintro x (hx | ⟨ha, hx1, hx2⟩)
    · exact hcore hx
    · obtain ⟨y', hy', -, hy'0, hy'1⟩ := hg (x 0) ha
      have hy's := (hnn y' hy').2.2.2
      have hx' : x = y' := by
        funext p
        rcases stable_fin3_eq_or (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
          p with rfl | rfl | rfl
        · exact hy'0.symm
        · rw [hx1, hy'1]
        · rw [hx2]
          linarith
      rw [hx']
      exact hy'

/-- **Exercise 280.3** (O&R, p. 280), the general form of a stable set: for `0 ≤ β < 1`, the
stable sets of the game are exactly the sets `Y_g` with `g` admissible. -/
theorem exercise_280_3 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Y : Set (Fin 3 → ℝ)) :
    IsStableSet (sellerBuyersGame β) Y ↔
      ∃ g, SellerBuyersAdmissible β g ∧ Y = sellerBuyersY β g := by
  constructor
  · exact exercise_280_3_b hβ0 hβ1
  · rintro ⟨g, hg, rfl⟩
    exact exercise_280_3_a hβ0 hβ1 hg

/-- **Exercise 280.3** (O&R, p. 280). For `0 < β < 1` the game has infinitely many stable sets
(the sets `Y_g` for `g(a) = c (β - a)`, `0 ≤ c ≤ 1`, are pairwise distinct). -/
theorem exercise_280_3_infinite {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    {Y | IsStableSet (sellerBuyersGame β) Y}.Infinite := by
  have hc : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => sellerBuyersY β (fun a => 1 / ((n : ℝ) + 1) * (β - a)))
    (fun n m hnm => ?_) fun n =>
      exercise_280_3_a hβ0.le hβ1 (sellerBuyersAdmissible_linear β (hc n).1 (hc n).2)
  have hmem : sbPt 0 (1 / ((n : ℝ) + 1) * (β - 0)) ∈
      sellerBuyersY β (fun a => 1 / ((n : ℝ) + 1) * (β - a)) :=
    Or.inr (sbPt_mem_curve (g := fun a => 1 / ((n : ℝ) + 1) * (β - a)) ⟨le_rfl, hβ0.le⟩)
  simp only at hnm
  rw [hnm] at hmem
  rcases hmem with hc' | ⟨-, h1, -⟩
  · rw [exercise_280_3_core hβ0.le, Set.mem_ofPred_eq, sbPt_zero] at hc'
    linarith [hc'.1]
  · rw [sbPt_one, sbPt_zero] at h1
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
      have := mul_right_cancel₀ (by linarith : β - 0 ≠ 0) h1
      exact this
    rw [div_eq_div_iff hn.ne' hm.ne'] at h2
    exact_mod_cast (by linarith : (n : ℝ) = m)

/-- For `β ≤ 0` the coalition `{1, 2}` never objects: domination in `sellerBuyersGame β` is
domination in `sellerBuyersGame 0` (the imputations are the same). -/
theorem sellerBuyers_dominates_nonpos {β : ℝ} (hβ : β ≤ 0) {y z : Fin 3 → ℝ}
    (hy : y ∈ imputations (sellerBuyersGame β)) (hz : z ∈ imputations (sellerBuyersGame β)) :
    (∃ S, Dominates (sellerBuyersGame β) S y z) ↔ ∃ S, Dominates (sellerBuyersGame 0) S y z := by
  have hy0 : y ∈ imputations (sellerBuyersGame 0) :=
    sellerBuyers_mem_imputations.2 (sellerBuyers_mem_imputations.1 hy)
  have hz0 : z ∈ imputations (sellerBuyersGame 0) :=
    sellerBuyers_mem_imputations.2 (sellerBuyers_mem_imputations.1 hz)
  rw [sellerBuyers_dominates_iff hy hz, sellerBuyers_dominates_iff hy0 hz0]
  obtain ⟨-, hz1, -, -⟩ := sellerBuyers_mem_imputations.1 hz
  obtain ⟨hz0', -, -, -⟩ := sellerBuyers_mem_imputations.1 hz
  constructor
  · rintro (h | ⟨h0, h1, hle⟩)
    · exact Or.inl h
    · exfalso
      linarith
  · rintro (h | ⟨h0, h1, hle⟩)
    · exact Or.inl h
    · exfalso
      linarith

/-- **Exercise 280.3** (O&R, p. 280), the case `β ≤ 0` (excluded from the market reading): the
unique stable set is the core `{(t, 0, 1 - t) : 0 ≤ t ≤ 1}` of the game with `β = 0`. -/
theorem exercise_280_3_nonpos {β : ℝ} (hβ : β ≤ 0) (Y : Set (Fin 3 → ℝ)) :
    IsStableSet (sellerBuyersGame β) Y ↔ Y = (sellerBuyersGame 0).core := by
  have himp : imputations (sellerBuyersGame β) = imputations (sellerBuyersGame 0) := by
    ext x
    rw [sellerBuyers_mem_imputations, sellerBuyers_mem_imputations]
  have hstab : IsStableSet (sellerBuyersGame β) Y ↔ IsStableSet (sellerBuyersGame 0) Y := by
    rw [exercise_280_5_a, exercise_280_5_a, himp]
    have hD : ∀ x ∈ imputations (sellerBuyersGame 0), ∀ y ∈ imputations (sellerBuyersGame 0),
        ((∃ S, Dominates (sellerBuyersGame β) S x y) ↔
          ∃ S, Dominates (sellerBuyersGame 0) S x y) := fun x hx y hy =>
      sellerBuyers_dominates_nonpos hβ (himp ▸ hx) (himp ▸ hy)
    constructor
    · rintro ⟨hY, hint, hext⟩
      refine ⟨hY, fun y hy ⟨z, hz, hd⟩ => hint y hy ⟨z, hz, (hD z (hY hz) y (hY hy)).2 hd⟩,
        fun z hz => ?_⟩
      obtain ⟨y, hy, hd⟩ := hext z hz
      exact ⟨y, hy, (hD y (hY hy) z hz.1).1 hd⟩
    · rintro ⟨hY, hint, hext⟩
      refine ⟨hY, fun y hy ⟨z, hz, hd⟩ => hint y hy ⟨z, hz, (hD z (hY hz) y (hY hy)).1 hd⟩,
        fun z hz => ?_⟩
      obtain ⟨y, hy, hd⟩ := hext z hz
      exact ⟨y, hy, (hD y (hY hy) z hz.1).2 hd⟩
  rw [hstab, exercise_280_3 le_rfl zero_lt_one]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine Set.union_eq_left.2 fun x hx => ?_
    obtain ⟨ha, hx1, hx2⟩ := hx
    have ha0 : x 0 = 0 := le_antisymm ha.2 ha.1
    rw [exercise_280_3_core le_rfl]
    rw [ha0, hg.1] at hx1
    rw [ha0, hg.1] at hx2
    exact ⟨ha.1, by linarith, hx1, by rw [hx2, ha0]; ring⟩
  · rintro rfl
    refine ⟨fun _ => 0, sellerBuyersAdmissible_zero 0, ?_⟩
    refine (Set.union_eq_left.2 fun x hx => ?_).symm
    obtain ⟨ha, hx1, hx2⟩ := hx
    have ha0 : x 0 = 0 := le_antisymm ha.2 ha.1
    rw [exercise_280_3_core le_rfl]
    rw [ha0] at hx2
    exact ⟨ha.1, by linarith, hx1, by rw [hx2, ha0]; ring⟩

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bargaining set (O&R, §14.3.1, pp. 281–283)

* **Definition 282.1** (pp. 281–282): objections `(y, S)` of `i` against `j` to an imputation
  `x` (`IsBSObjection`), counterobjections `(z, T)` (`IsBSCounterobjection`) and the bargaining
  set (`bargainingSet`, `definition_282_1`). An objection exists iff some coalition containing
  `i` but not `j` has positive excess (`bsObjection_exists_iff`); a counterobjection exists iff
  `v(T)` covers `y` on `T ∩ S` and `x` on `T \ S` (`bsCounter_exists_iff`). A coalition `T`
  with `e(T, x) ≥ e(S, x)` always gives a counterobjection (`bsCounter_of_excess_le`, the core
  of the proof of Lemma 285.1), and so does `T = {j}` when `xⱼ = v({j})`
  (`bsCounter_singleton`); hence imputations at which every pair `i ≠ j` has a coalition of
  maximal excess containing `j` but not `i` are in the bargaining set
  (`mem_bargainingSet_of_forall_exists_max`).
* **Claim 14.3 c** (p. 282): an imputation is in the core iff no player has an objection
  against another (`claim_14_3_c`); hence the core is a subset of the bargaining set
  (`core_subset_bargainingSet`).
* **Example 282.2**: the bargaining set of the three-player majority game is `{(⅓, ⅓, ⅓)}`
  (`example_282_2`). The book's argument needs the objection to exist, which happens iff
  `xⱼ > 0` (`example_282_2_objection_iff`); correction.
* **Example 282.3** ("My aunt and I", pp. 282–283, `auntGame`): the bargaining set is
  `{(1 - 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}` (`example_282_3_a`) and the core is empty
  (`example_282_3_b`). Objections of the aunt via a three-player coalition also exist; they
  are answered when `α ≤ 1/4` (handled in the proof; correction).
* **Exercise 283.1** (p. 283), the market of Exercise 265.2 (ORCore's `exercise265Market`):
  the bargaining set is `{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}` (`exercise_283_1_a`),
  while the core is the single point `α = 0` (`exercise_283_1_b`). The proof of `⊆` gives, for
  unequal payoffs of two workers or of the two capital owners, an explicit objection without
  counterobjection (`market_workers_unanswered`, `market_owners_unanswered`).

Verbal (source map): the interpretation of objections and counterobjections (claims 14.3 a, b),
the "muted competition" remark (claim 14.3 e, whose content is `exercise_283_1_b`) and the
interpretation asked for in Exercise 283.1. Nonemptiness of the bargaining set (claim 14.3 d)
is Corollary 288.3 (`corollary_288_3`, module `NucleolusExistence`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 282.1 -/

/-- **Definition 282.1** (O&R, p. 281). The pair `(y, S)` is an objection of `i` against `j`
to `x`: `S` is a coalition containing `i` but not the player `j`, `y` is `S`-feasible and
`yₖ > xₖ` for all `k ∈ S`. -/
def IsBSObjection (G : TUGame U) (i j : U) (x y : U → ℝ) (S : Finset U) : Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.IsSFeasible S y ∧ ∀ k ∈ S, x k < y k

/-- **Definition 282.1** (O&R, p. 281). The pair `(z, T)` is a counterobjection to the objection
`(y, S)` of `i` against `j` (to `x`): `T` is a coalition containing `j` but not `i`, `z` is
`T`-feasible, `zₖ ≥ xₖ` for `k ∈ T \ S` and `zₖ ≥ yₖ` for `k ∈ T ∩ S`. -/
def IsBSCounterobjection (G : TUGame U) (i j : U) (x y : U → ℝ) (S : Finset U) (z : U → ℝ)
    (T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ G.IsSFeasible T z ∧ (∀ k ∈ T, k ∉ S → x k ≤ z k) ∧
    ∀ k ∈ T, k ∈ S → y k ≤ z k

/-- **Definition 282.1** (O&R, p. 282). The bargaining set: the imputations `x` such that every
objection of any player against any other player to `x` has a counterobjection. -/
def bargainingSet (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i j y S, IsBSObjection G i j x y S →
    ∃ z T, IsBSCounterobjection G i j x y S z T}

/-- **Definition 282.1** (O&R, p. 282), name of the book item, unfolded. -/
theorem definition_282_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ bargainingSet G ↔ x ∈ imputations G ∧ ∀ i j : U, ∀ y : U → ℝ, ∀ S : Finset U,
      (IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ ∑ k ∈ S, y k = G.v S ∧
        ∀ k ∈ S, x k < y k) →
      ∃ z : U → ℝ, ∃ T : Finset U, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
        ∑ k ∈ T, z k = G.v T ∧ (∀ k ∈ T, k ∉ S → x k ≤ z k) ∧ ∀ k ∈ T, k ∈ S → y k ≤ z k :=
  Iff.rfl

/-- An objection is an objection of one player against a different player. -/
theorem IsBSObjection.ne {G : TUGame U} {i j : U} {x y : U → ℝ} {S : Finset U}
    (h : IsBSObjection G i j x y S) : i ≠ j := by
  rintro rfl
  exact h.2.2.2.1 h.2.1

/-- **Remark** (O&R, p. 282). Player `i` has an objection against `j` via `S` iff `S` is a
coalition containing `i` but not the player `j` with `x(S) < v(S)` (positive excess). -/
theorem bsObjection_exists_iff (G : TUGame U) (i j : U) (x : U → ℝ) (S : Finset U) :
    (∃ y, IsBSObjection G i j x y S) ↔
      IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ ∑ k ∈ S, x k < G.v S := by
  constructor
  · rintro ⟨y, hS, hi, hj, hjS, hy, hlt⟩
    refine ⟨hS, hi, hj, hjS, ?_⟩
    rw [← hy]
    exact Finset.sum_lt_sum_of_nonempty hS.1 hlt
  · rintro ⟨hS, hi, hj, hjS, hlt⟩
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.1.card_pos
    set d : ℝ := (G.v S - ∑ k ∈ S, x k) / S.card with hd
    have hd0 : 0 < d := div_pos (by linarith) hc
    refine ⟨fun k => x k + d, hS, hi, hj, hjS, ?_, fun k _ => by linarith⟩
    change ∑ k ∈ S, (x k + d) = G.v S
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd, mul_div_cancel₀ _ hc.ne']
    ring

/-- **Remark** (O&R, p. 282). A counterobjection `(z, T)` to `(y, S)` exists iff `T` is a
coalition containing `j` but not `i` with `v(T) ≥ y(T ∩ S) + x(T \ S)`, written as the sum over
`T` of `y` on `S` and `x` off `S`. -/
theorem bsCounter_exists_iff [DecidableEq U] (G : TUGame U) (i j : U) (x y : U → ℝ)
    (S T : Finset U) :
    (∃ z, IsBSCounterobjection G i j x y S z T) ↔
      IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
        ∑ k ∈ T, (if k ∈ S then y k else x k) ≤ G.v T := by
  constructor
  · rintro ⟨z, hT, hj, hi, hz, hx, hy⟩
    refine ⟨hT, hj, hi, ?_⟩
    rw [← hz]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with hkS
    · exact hy k hk hkS
    · exact hx k hk hkS
  · rintro ⟨hT, hj, hi, hle⟩
    have hc : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.1.card_pos
    set d : ℝ := (G.v T - ∑ k ∈ T, (if k ∈ S then y k else x k)) / T.card with hd
    have hd0 : 0 ≤ d := div_nonneg (by linarith) hc.le
    refine ⟨fun k => (if k ∈ S then y k else x k) + d, hT, hj, hi, ?_, fun k _ hkS => ?_,
      fun k _ hkS => ?_⟩
    · change ∑ k ∈ T, ((if k ∈ S then y k else x k) + d) = G.v T
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd,
        mul_div_cancel₀ _ hc.ne']
      ring
    · simp only [hkS, ↓reduceIte]
      linarith
    · simp only [hkS, ↓reduceIte]
      linarith

/-- The counterobjection criterion when `y = x` off `S`: `y(T) ≤ v(T)`. -/
theorem bsCounter_exists_iff_of_eq (G : TUGame U) (i j : U) {x y : U → ℝ}
    {S : Finset U} (hy : ∀ k, k ∉ S → y k = x k) (T : Finset U) :
    (∃ z, IsBSCounterobjection G i j x y S z T) ↔
      IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ ∑ k ∈ T, y k ≤ G.v T := by
  classical
  rw [bsCounter_exists_iff]
  have h : ∀ k, (if k ∈ S then y k else x k) = y k := fun k => by
    split_ifs with hk
    · rfl
    · exact (hy k hk).symm
  simp only [h]

/-- **Lemma 285.1, proof** (O&R, p. 285). If `T` contains `j` but not `i` and
`e(T, x) ≥ e(S, x)`, then `T` supports a counterobjection to any objection `(y, S)` of `i`
against `j`: `v(T) ≥ x(T) + (y - x)(S) ≥ y(T ∩ S) + x(T \ S)`. -/
theorem bsCounter_of_excess_le {G : TUGame U} {i j : U} {x y : U → ℝ} {S T : Finset U}
    (hobj : IsBSObjection G i j x y S) (hT : IsCoalition G.N T) (hjT : j ∈ T) (hiT : i ∉ T)
    (hle : excess G S x ≤ excess G T x) :
    ∃ z, IsBSCounterobjection G i j x y S z T := by
  classical
  rw [bsCounter_exists_iff]
  refine ⟨hT, hjT, hiT, ?_⟩
  have hsplit : ∑ k ∈ T, (if k ∈ S then y k else x k) =
      ∑ k ∈ T, x k + ∑ k ∈ T ∩ S, (y k - x k) := by
    rw [← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hsub : ∑ k ∈ T ∩ S, (y k - x k) ≤ ∑ k ∈ S, (y k - x k) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k hk _ => by
      linarith [hobj.2.2.2.2.2 k hk]
  have hS : ∑ k ∈ S, (y k - x k) = excess G S x := by
    rw [Finset.sum_sub_distrib, excess, hobj.2.2.2.2.1]
  rw [hsplit]
  unfold excess at hle hS
  linarith

/-- **Lemma 285.1, proof** (O&R, p. 285). If `xⱼ = v({j})` then `({j}, z)` with
`zⱼ = v({j})` is a counterobjection to every objection of `i` against `j`. -/
theorem bsCounter_singleton {G : TUGame U} {i j : U} {x y : U → ℝ} {S : Finset U}
    (hobj : IsBSObjection G i j x y S) (hxj : x j = G.v {j}) :
    ∃ z, IsBSCounterobjection G i j x y S z {j} := by
  classical
  rw [bsCounter_exists_iff]
  refine ⟨⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 hobj.2.2.1⟩,
    Finset.mem_singleton_self j, fun h => hobj.ne (Finset.mem_singleton.1 h), ?_⟩
  simp [hobj.2.2.2.1, hxj]

/-- A sufficient condition for membership: `x` is an imputation and for every pair of distinct
players `i, j` some coalition containing `j` but not `i` has maximal excess. -/
theorem mem_bargainingSet_of_forall_exists_max {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ imputations G)
    (h : ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j → ∃ T, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition G.N S → excess G S x ≤ excess G T x) :
    x ∈ bargainingSet G := by
  refine ⟨hx, fun i j y S hobj => ?_⟩
  obtain ⟨T, hT, hjT, hiT, hmax⟩ :=
    h i (hobj.1.2 hobj.2.1) j hobj.2.2.1 hobj.ne
  obtain ⟨z, hz⟩ := bsCounter_of_excess_le hobj hT hjT hiT (hmax S hobj.1)
  exact ⟨z, T, hz⟩

/-- Exchanging `i ∈ S` for `j ∉ S`: the coalition `T = (S \ {i}) ∪ {j}` contains `j` but not
`i`, and has the same number of members as `S`. -/
theorem swap_coalition [DecidableEq U] {N S : Finset U} {i j : U} (hS : S ⊆ N) (hi : i ∈ S)
    (hj : j ∈ N) (hjS : j ∉ S) :
    IsCoalition N (insert j (S.erase i)) ∧ j ∈ insert j (S.erase i) ∧
      i ∉ insert j (S.erase i) ∧ (insert j (S.erase i)).card = S.card := by
  have hij : i ≠ j := fun h => hjS (h ▸ hi)
  have hjE : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
  refine ⟨⟨Finset.insert_nonempty _ _, Finset.insert_subset hj
    ((Finset.erase_subset _ _).trans hS)⟩, Finset.mem_insert_self _ _, ?_, ?_⟩
  · simp [hij]
  · rw [Finset.card_insert_of_notMem hjE, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega

/-! ### Claim 14.3 c: core and bargaining set -/

/-- **Claim** (O&R, §14.3.1, p. 282). An imputation is in the core iff no player has an
objection against any other player. -/
theorem claim_14_3_c {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∈ G.core ↔ ∀ i j y S, ¬ IsBSObjection G i j x y S := by
  constructor
  · intro hc i j y S hobj
    rw [TUGame.mem_core_iff] at hc
    have h1 := hc.2 S hobj.1
    have h2 := ((bsObjection_exists_iff G i j x S).1 ⟨y, hobj⟩).2.2.2.2
    linarith
  · intro hno
    rw [TUGame.mem_core_iff]
    refine ⟨hx.1, fun S hS => ?_⟩
    by_contra hlt
    push Not at hlt
    have hSN : S ≠ G.N := by
      rintro rfl
      linarith [hx.1]
    obtain ⟨j, hjN, hjS⟩ : ∃ j ∈ G.N, j ∉ S := by
      by_contra hall
      push Not at hall
      exact hSN (Finset.Subset.antisymm hS.2 hall)
    obtain ⟨i, hi⟩ := hS.1
    obtain ⟨y, hy⟩ := (bsObjection_exists_iff G i j x S).2 ⟨hS, hi, hjN, hjS, hlt⟩
    exact hno i j y S hy

/-- **Claim** (O&R, §14.3.1, p. 282). The core is a subset of the bargaining set. -/
theorem core_subset_bargainingSet (G : TUGame U) : G.core ⊆ bargainingSet G := by
  intro x hx
  have hxi := core_subset_imputations G hx
  exact ⟨hxi, fun i j y S hobj => absurd hobj ((claim_14_3_c hxi).1 hx i j y S)⟩

/-- The bargaining set consists of imputations. -/
theorem bargainingSet_subset_imputations (G : TUGame U) : bargainingSet G ⊆ imputations G :=
  fun _ hx => hx.1

/-! ### Example 282.2: the three-player majority game -/

/-- In `Fin 3`, a set containing `b` but not `a` is `{b}` or `{b, c}` (`a, b, c` distinct). -/
theorem bs_fin3_subset {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : Finset (Fin 3)} (hb : b ∈ T) (ha : a ∉ T) : T = {b} ∨ T = {b, c} := by
  by_cases hc : c ∈ T
  · right
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases stable_fin3_eq_or hab hac hbc p with rfl | rfl | rfl
      · exact absurd hp ha
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> assumption
  · left
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      rcases stable_fin3_eq_or hab hac hbc p with rfl | rfl | rfl
      · exact absurd hp ha
      · rfl
      · exact absurd hp hc
    · rintro rfl
      exact hb

/-- The third player. -/
theorem bs_fin3_third {i j : Fin 3} (hij : i ≠ j) : ∃ h : Fin 3, i ≠ h ∧ j ≠ h := by
  revert i j
  decide

/-- The worth in the majority game `majority3Game 1` of a two-player coalition. -/
theorem majority3_v_pair {i j : Fin 3} (hij : i ≠ j) : (majority3Game 1).v {i, j} = 1 := by
  simp [majority3Game, Finset.card_pair hij]

/-- The worth in the majority game of a one-player coalition. -/
theorem majority3_v_singleton (i : Fin 3) : (majority3Game 1).v {i} = 0 := by
  simp [majority3Game]

/-- **Example 282.2** (O&R, p. 282), the step of the book's argument, made precise. In the
three-player majority game, player `i` has an objection against `j ≠ i` to the imputation `x`
iff `xⱼ > 0` (the objection uses `{i, h}`, `h` the third player). The book's inference
"`x_j ≤ x_i` for all `i, j`" therefore holds only for `x_j > 0`. -/
theorem example_282_2_objection_iff {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    {i j : Fin 3} (hij : i ≠ j) :
    (∃ y S, IsBSObjection (majority3Game 1) i j x y S) ↔ 0 < x j := by
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum hij hih hjh x
  constructor
  · rintro ⟨y, S, hobj⟩
    obtain ⟨-, hiS, -, hjS, hlt⟩ := (bsObjection_exists_iff _ i j x S).1 ⟨y, hobj⟩
    rcases bs_fin3_subset hij.symm hjh hih hiS hjS with rfl | rfl
    · rw [majority3_v_singleton, Finset.sum_singleton] at hlt
      linarith [hx'.1 i]
    · rw [majority3_v_pair hih, Finset.sum_pair hih] at hlt
      linarith [hx'.2]
  · intro hj
    obtain ⟨y, hy⟩ := (bsObjection_exists_iff _ i j x {i, h}).2
      ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
        by simp [hij.symm, hjh], by rw [majority3_v_pair hih, Finset.sum_pair hih]; linarith⟩
    exact ⟨y, _, hy⟩

/-- **Example 282.2** (O&R, p. 282), main step. If `x` is in the bargaining set of the
three-player majority game, `i ≠ j` and `xⱼ > 0`, then `xⱼ ≤ xᵢ`: otherwise `i` objects via
`{i, h}` giving `h` more than `1 - xⱼ`, and `j` has no counterobjection. -/
theorem majority3_bs_le {x : Fin 3 → ℝ} (hx : x ∈ bargainingSet (majority3Game 1)) {i j : Fin 3}
    (hij : i ≠ j) (hj : 0 < x j) : x j ≤ x i := by
  classical
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx.1
  have hs := stable_fin3_sum hij hih hjh x
  by_contra hlt
  push Not at hlt
  set yh : ℝ := (max (x h) (1 - x j) + (1 - x i)) / 2 with hyh
  have hmax : max (x h) (1 - x j) < 1 - x i := max_lt (by linarith [hx'.2]) (by linarith)
  have hyh1 : yh < 1 - x i := by rw [hyh]; linarith
  have hyh2 : max (x h) (1 - x j) < yh := by rw [hyh]; linarith
  have hyh3 : x h < yh := lt_of_le_of_lt (le_max_left _ _) hyh2
  have hyh4 : 1 - x j < yh := lt_of_le_of_lt (le_max_right _ _) hyh2
  set y : Fin 3 → ℝ := fun p => if p = i then 1 - yh else if p = h then yh else x p with hy
  have hyi : y i = 1 - yh := by simp [y]
  have hyhh : y h = yh := by simp [y, hih.symm]
  have hyj : y j = x j := by simp [y, hij.symm, hjh]
  have hoff : ∀ p, p ∉ ({i, h} : Finset (Fin 3)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hobj : IsBSObjection (majority3Game 1) i j x y {i, h} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hij.symm, hjh], ?_, ?_⟩
    · change ∑ p ∈ {i, h}, y p = _
      rw [Finset.sum_pair hih, hyi, hyhh, majority3_v_pair hih]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hyi]
        linarith
      · rw [hyhh]
        exact hyh3
  obtain ⟨z, T, hz⟩ := hx.2 i j y {i, h} hobj
  obtain ⟨-, hjT, hiT, hle⟩ :=
    (bsCounter_exists_iff_of_eq (majority3Game 1) i j hoff T).1 ⟨z, hz⟩
  rcases bs_fin3_subset hij hih hjh hjT hiT with rfl | rfl
  · rw [Finset.sum_singleton, majority3_v_singleton, hyj] at hle
    linarith
  · rw [Finset.sum_pair hjh, majority3_v_pair hjh, hyj, hyhh] at hle
    linarith

/-- **Example 282.2** (O&R, p. 282). The bargaining set of the three-player majority game
(`majority3Game 1`) is `{(⅓, ⅓, ⅓)}`. -/
theorem example_282_2 :
    bargainingSet (majority3Game 1) = {fun _ => (1 / 3 : ℝ)} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx' := majority3_mem_imputations.1 hx.1
    have hpos : ∀ p, 0 < x p := by
      intro p
      obtain ⟨j, k, hpj, hpk, hjk⟩ := stable_fin3_others p
      have hs := stable_fin3_sum hpj hpk hjk x
      by_contra hp
      push Not at hp
      have hp0 : x p = 0 := le_antisymm hp (hx'.1 p)
      rcases lt_or_ge 0 (x j) with hj | hj
      · linarith [majority3_bs_le hx hpj hj]
      · have hk : 0 < x k := by linarith [hx'.2, hx'.1 j]
        linarith [majority3_bs_le hx hpk hk]
    have heq : ∀ i j, i ≠ j → x i = x j := fun i j hij =>
      le_antisymm (majority3_bs_le hx hij.symm (hpos i)) (majority3_bs_le hx hij (hpos j))
    funext p
    obtain ⟨j, k, hpj, hpk, hjk⟩ := stable_fin3_others p
    have hs := stable_fin3_sum hpj hpk hjk x
    have h1 := heq p j hpj
    have h2 := heq p k hpk
    linarith [hx'.2]
  · rintro rfl
    have himp : (fun _ => (1 / 3 : ℝ)) ∈ imputations (majority3Game 1) := by
      rw [majority3_mem_imputations]
      refine ⟨fun _ => by norm_num, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    refine mem_bargainingSet_of_forall_exists_max himp fun i _ j _ hij => ?_
    obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
    refine ⟨{j, h}, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp,
      by simp [hij, hih], fun S hS => ?_⟩
    have hT : excess (majority3Game 1) {j, h} (fun _ => (1 / 3 : ℝ)) = 1 / 3 := by
      rw [excess, majority3_v_pair hjh, Finset.sum_const, Finset.card_pair hjh]
      norm_num
    rw [hT, excess, Finset.sum_const, nsmul_eq_mul]
    have h1 : 1 ≤ S.card := hS.1.card_pos
    have h3 : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    change (if S.card = 3 then (1 : ℝ) else if S.card = 2 then 1 else 0) - _ ≤ _
    interval_cases S.card <;> norm_num

/-! ### Example 282.3: "My aunt and I" -/

/-- **Example 282.3** (O&R, pp. 282–283). The simple game "My aunt and I": players `0` (the
aunt, the book's player 1) and `1, 2, 3` (the book's 2, 3, 4); `v(S) = 1` iff `S` contains
`{1, 2, 3}` or the aunt together with another player. -/
def auntGame : TUGame (Fin 4) where
  N := Finset.univ
  v S := if (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S) ∨ (0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S ∨ 3 ∈ S)) then 1 else 0
  v_empty := by simp

/-- The players of the aunt game. -/
theorem aunt_N : auntGame.N = Finset.univ := rfl

/-- Sums over a subset of `Fin 4`. -/
theorem fin4_sum {M : Type*} [AddCommMonoid M] (T : Finset (Fin 4)) (f : Fin 4 → M) :
    ∑ p ∈ T, f p = (if 0 ∈ T then f 0 else 0) + (if 1 ∈ T then f 1 else 0) +
      (if 2 ∈ T then f 2 else 0) + (if 3 ∈ T then f 3 else 0) := by
  have h : ∑ p ∈ T, f p = ∑ p, (if p ∈ T then f p else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_four]

/-- Worths in the aunt game are at most `1`. -/
theorem aunt_v_le_one (T : Finset (Fin 4)) : auntGame.v T ≤ 1 := by
  change (if _ then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

/-- Worths in the aunt game are `0` or `1`. -/
theorem aunt_v_cases (T : Finset (Fin 4)) : auntGame.v T = 0 ∨ auntGame.v T = 1 := by
  change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
  split_ifs <;> norm_num

/-- The imputations of the aunt game: nonnegative profiles summing to `1`. -/
theorem aunt_mem_imputations {x : Fin 4 → ℝ} :
    x ∈ imputations auntGame ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = 1 := by
  have hv1 : auntGame.v Finset.univ = 1 := by simp [auntGame]
  have hv0 : ∀ i, auntGame.v {i} = 0 := by
    intro i
    fin_cases i <;> simp [auntGame]
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => by simpa [hv0 i] using hi i (Finset.mem_univ i), ?_⟩
    rw [aunt_N, hv1, Fin.sum_univ_four] at hs
    exact hs
  · rintro ⟨hi, hs⟩
    refine ⟨?_, fun i _ => by simpa [hv0 i] using hi i⟩
    rw [aunt_N, hv1, Fin.sum_univ_four]
    exact hs

/-- The players other than the aunt. -/
theorem aunt_ne_zero_cases {k : Fin 4} (hk : k ≠ 0) : k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k
  decide

/-- **Example 282.3** (O&R, p. 283), first step. In the bargaining set of the aunt game the
players `1, 2, 3` (the book's 2, 3, 4) get the same payoff: if `xₖ < xₗ` then `k` objects
against `l` via `{0, k}` (the aunt and `k`) and `l` has no counterobjection. -/
theorem aunt_bs_le {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) {k l : Fin 4} (hk : k ≠ 0)
    (hl : l ≠ 0) (hkl : k ≠ l) : x l ≤ x k := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  have hx0 : x 0 + x k + x l ≤ 1 := by
    rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;>
      rcases aunt_ne_zero_cases hl with rfl | rfl | rfl <;>
      first | exact absurd rfl hkl | linarith [hpos 0, hpos 1, hpos 2, hpos 3]
  set yk : ℝ := (x k + x l) / 2 with hyk
  set y : Fin 4 → ℝ := fun p => if p = k then yk else if p = 0 then 1 - yk else x p with hy
  have hyk' : y k = yk := by simp [y]
  have hy0 : y 0 = 1 - yk := by simp [y, Ne.symm hk]
  have hyl : y l = x l := by simp [y, Ne.symm hkl, hl]
  have hoff : ∀ p, p ∉ ({0, k} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hnn : ∀ p, 0 ≤ y p := by
    intro p
    simp only [y]
    split_ifs
    · linarith [hpos k]
    · linarith [hpos k, hpos 0]
    · exact hpos p
  have hvS : auntGame.v {0, k} = 1 := by
    rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;> simp [auntGame]
  have hobj : IsBSObjection auntGame k l x y {0, k} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hl, hkl.symm], ?_, ?_⟩
    · change ∑ p ∈ {0, k}, y p = _
      rw [Finset.sum_pair (Ne.symm hk), hy0, hyk', hvS]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hy0]
        linarith [hpos k]
      · rw [hyk']
        linarith
  obtain ⟨z, T, hz⟩ := hx.2 k l y {0, k} hobj
  obtain ⟨-, hlT, hkT, hle⟩ := (bsCounter_exists_iff_of_eq auntGame k l hoff T).1 ⟨z, hz⟩
  by_cases h0T : (0 : Fin 4) ∈ T
  · have hsub : ∑ p ∈ {0, l}, y p ≤ ∑ p ∈ T, y p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hnn p
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    rw [Finset.sum_pair (Ne.symm hl), hy0, hyl] at hsub
    linarith [aunt_v_le_one T]
  · have hv0 : auntGame.v T = 0 := by
      rcases aunt_ne_zero_cases hk with rfl | rfl | rfl <;> simp [auntGame, h0T, hkT]
    have hsub : y l ≤ ∑ p ∈ T, y p := Finset.single_le_sum (fun p _ => hnn p) hlT
    rw [hyl] at hsub
    linarith [hpos k]

/-- **Example 282.3** (O&R, p. 283). At `x = (1 - 3α, α, α, α)` in the bargaining set,
`α ≥ 1/7`: otherwise player `1` objects against the aunt via `{1, 2, 3}`, giving the other two
more than `3α`, and the aunt has no counterobjection. -/
theorem aunt_bs_ge {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) (h12 : x 1 = x 2)
    (h13 : x 1 = x 3) : 1 / 7 ≤ x 1 := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  set g : ℝ := 1 - 7 * x 1 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set y : Fin 4 → ℝ := fun p =>
    if p = 0 then x 0 else if p = 1 then x 1 + g / 3 else 3 * x 1 + g / 3 with hy
  have hoff : ∀ p, p ∉ ({1, 2, 3} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    have : p = 0 := by revert p; decide
    simp [y, this]
  have hobj : IsBSObjection auntGame 1 0 x y {1, 2, 3} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp, ?_, ?_⟩
    · change ∑ p ∈ {1, 2, 3}, y p = _
      simp [y, auntGame, hg]
      ring
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [y] <;> linarith [hpos 1]
  obtain ⟨z, T, hz⟩ := hx.2 1 0 y {1, 2, 3} hobj
  obtain ⟨-, h0T, h1T, hle⟩ := (bsCounter_exists_iff_of_eq auntGame 1 0 hoff T).1 ⟨z, hz⟩
  rw [fin4_sum] at hle
  by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T <;>
    simp [auntGame, y, h0T, h1T, h2T, h3T] at hle <;> linarith [hpos 1]

/-- **Example 282.3** (O&R, p. 283). At `x = (1 - 3α, α, α, α)` in the bargaining set,
`α ≤ 1/5`: otherwise the aunt objects against player `1` via `{0, 2}`, giving `2` more than
`1 - 2α`, and `1` has no counterobjection. -/
theorem aunt_bs_le_fifth {x : Fin 4 → ℝ} (hx : x ∈ bargainingSet auntGame) (h12 : x 1 = x 2)
    (h13 : x 1 = x 3) : x 1 ≤ 1 / 5 := by
  obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
  by_contra hlt
  push Not at hlt
  set y2 : ℝ := (max (x 1) (1 - 2 * x 1) + 3 * x 1) / 2 with hy2
  have hm : max (x 1) (1 - 2 * x 1) < 3 * x 1 := max_lt (by linarith) (by linarith)
  have hy2a : y2 < 3 * x 1 := by rw [hy2]; linarith
  have hy2b : max (x 1) (1 - 2 * x 1) < y2 := by rw [hy2]; linarith
  have hy2c : x 1 < y2 := lt_of_le_of_lt (le_max_left _ _) hy2b
  have hy2d : 1 - 2 * x 1 < y2 := lt_of_le_of_lt (le_max_right _ _) hy2b
  set y : Fin 4 → ℝ := fun p => if p = 0 then 1 - y2 else if p = 2 then y2 else x p with hy
  have hoff : ∀ p, p ∉ ({0, 2} : Finset (Fin 4)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2]
  have hobj : IsBSObjection auntGame 0 1 x y {0, 2} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp, ?_, ?_⟩
    · change ∑ p ∈ {0, 2}, y p = _
      simp [y, auntGame]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [y] <;> linarith
  obtain ⟨z, T, hz⟩ := hx.2 0 1 y {0, 2} hobj
  obtain ⟨-, h1T, h0T, hle⟩ := (bsCounter_exists_iff_of_eq auntGame 0 1 hoff T).1 ⟨z, hz⟩
  rw [fin4_sum] at hle
  by_cases h2T : (2 : Fin 4) ∈ T <;> by_cases h3T : (3 : Fin 4) ∈ T <;>
    simp [auntGame, y, h0T, h1T, h2T, h3T] at hle <;> linarith [hpos 1]

/-- **Example 282.3** (O&R, pp. 282–283), membership. For `1/7 ≤ α ≤ 1/5`, the imputation
`(1 - 3α, α, α, α)` is in the bargaining set: every objection has a counterobjection (the
aunt's objections are answered by `{1, 2, 3}`, objections against the aunt by `{0, l}` for a
player `l` given at most `3α`, objections among `1, 2, 3` by `{0, j}`). -/
theorem aunt_mem_bs {α : ℝ} (h1 : 1 / 7 ≤ α) (h2 : α ≤ 1 / 5) :
    ![1 - 3 * α, α, α, α] ∈ bargainingSet auntGame := by
  have himp : ![1 - 3 * α, α, α, α] ∈ imputations auntGame := by
    rw [aunt_mem_imputations]
    refine ⟨fun i => ?_, by simp; ring⟩
    fin_cases i <;> simp <;> linarith
  refine ⟨himp, fun i j y S hobj => ?_⟩
  have hvS : auntGame.v S = 1 := by
    obtain ⟨-, -, -, -, hlt⟩ := (bsObjection_exists_iff _ i j _ S).1 ⟨y, hobj⟩
    have hnn : 0 ≤ ∑ k ∈ S, ![1 - 3 * α, α, α, α] k :=
      Finset.sum_nonneg fun k _ => (aunt_mem_imputations.1 himp).1 k
    rcases aunt_v_cases S with h | h
    · linarith
    · exact h
  obtain ⟨-, hiS, -, hjS, hyS, hlt⟩ := hobj
  have hyS' : ∑ k ∈ S, y k = 1 := hyS.trans hvS
  rw [fin4_sum] at hyS'
  have a0 := hlt 0
  have a1 := hlt 1
  have a2 := hlt 2
  have a3 := hlt 3
  suffices hT : ∃ T, IsCoalition auntGame.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∑ k ∈ T, (if k ∈ S then y k else ![1 - 3 * α, α, α, α] k) ≤ auntGame.v T by
    obtain ⟨T, hT⟩ := hT
    obtain ⟨z, hz⟩ := (bsCounter_exists_iff auntGame i j _ y S T).2 hT
    exact ⟨z, T, hz⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hiS hjS
    | skip
  -- `i = 0` (the aunt) against `j ∈ {1, 2, 3}`: `T = {1, 2, 3}`.
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{1, 2, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 1` against the aunt: `T = {0, 2}` or `{0, 3}`.
  · by_cases hl : y 2 ≤ 3 * α
    · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 1` against `j ∈ {2, 3}`: `T = {0, j}`.
  · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 2` against the aunt.
  · by_cases hl : y 1 ≤ 3 * α
    · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 2` against `j ∈ {1, 3}`.
  · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 3}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  -- `i = 3` against the aunt.
  · by_cases hl : y 1 ≤ 3 * α
    · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
    · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
      rw [fin4_sum]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢
      all_goals linarith
  -- `i = 3` against `j ∈ {1, 2}`.
  · refine ⟨{0, 1}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith
  · refine ⟨{0, 2}, ⟨by simp, Finset.subset_univ _⟩, by simp, by simp, ?_⟩
    rw [fin4_sum]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [auntGame, h0, h1, h2, h3] at hiS hjS hyS' hvS a0 a1 a2 a3 ⊢ <;> linarith

/-- **Example 282.3** (O&R, p. 283). The bargaining set of the aunt game is
`{(1 - 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}`. -/
theorem example_282_3_a :
    bargainingSet auntGame =
      {x | ∃ α : ℝ, 1 / 7 ≤ α ∧ α ≤ 1 / 5 ∧ x = ![1 - 3 * α, α, α, α]} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hpos, hsum⟩ := aunt_mem_imputations.1 hx.1
    have h12 : x 1 = x 2 :=
      le_antisymm (aunt_bs_le hx (by decide) (by decide) (by decide))
        (aunt_bs_le hx (by decide) (by decide) (by decide))
    have h13 : x 1 = x 3 :=
      le_antisymm (aunt_bs_le hx (by decide) (by decide) (by decide))
        (aunt_bs_le hx (by decide) (by decide) (by decide))
    refine ⟨x 1, aunt_bs_ge hx h12 h13, aunt_bs_le_fifth hx h12 h13, ?_⟩
    funext p
    fin_cases p <;> simp <;> linarith
  · rintro ⟨α, h1, h2, rfl⟩
    exact aunt_mem_bs h1 h2

/-- The aunt game is a simple game. -/
theorem aunt_isSimple : auntGame.IsSimple :=
  ⟨fun S _ => aunt_v_cases S, by simp [auntGame]⟩

/-- **Example 282.3** (O&R, p. 283). The core of the aunt game is empty (no veto player;
ORCore's `exercise_261_1_a`). -/
theorem example_282_3_b : auntGame.core = ∅ := by
  refine exercise_261_1_a aunt_isSimple fun j hj => ?_
  have hw : ∀ S : Finset (Fin 4), auntGame.v S = 1 → j ∈ S := fun S hS =>
    hj.2 S ⟨by
      rcases S.eq_empty_or_nonempty with rfl | h
      · rw [auntGame.v_empty] at hS
        norm_num at hS
      · exact h, Finset.subset_univ _⟩ hS
  fin_cases j
  · exact absurd (hw {1, 2, 3} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 2} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 1} (by simp [auntGame])) (by decide)
  · exact absurd (hw {0, 1} (by simp [auntGame])) (by decide)

/-! ### Exercise 283.1: the market of Exercise 265.2 -/

/-- The players of the market game of Exercise 265.2 (ORCore's `exercise265Market`): the two
owners `0, 1` of the first input (the book's 1, 2) and the three owners `2, 3, 4` of the second
(the book's 3, 4, 5). -/
theorem market_N : exercise265Market.game.N = Finset.univ := rfl

/-- One-player coalitions have worth `0` in the market game. -/
theorem market_v_singleton (i : Fin 5) : exercise265Market.game.v {i} = 0 := by
  have h : ∀ i : Fin 5, min (2 * (({i} : Finset (Fin 5)) ∩ {0, 1}).card)
      (({i} : Finset (Fin 5)) \ {0, 1}).card = 0 := by decide
  rw [exercise_265_2_a_worth, h i, Nat.cast_zero]

/-- The grand coalition has worth `3` in the market game. -/
theorem market_v_univ : exercise265Market.game.v Finset.univ = 3 := by
  have h : min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
      ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card = 3 := by decide
  rw [exercise_265_2_a_worth, h, Nat.cast_ofNat]

/-- The imputations of the market game: nonnegative profiles summing to `3`. -/
theorem market_mem_imputations {x : Fin 5 → ℝ} :
    x ∈ imputations exercise265Market.game ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 3 := by
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => by simpa [market_v_singleton i] using hi i (Finset.mem_univ i), ?_⟩
    rw [market_N, market_v_univ] at hs
    exact hs
  · rintro ⟨hi, hs⟩
    refine ⟨?_, fun i _ => by simpa [market_v_singleton i] using hi i⟩
    rw [market_N, market_v_univ]
    exact hs

/-- A labelling of the market's players: `{c, c'} = {0, 1}` (owners of the first input) and
`(k, l, m)` a permutation of `(2, 3, 4)` (owners of the second input). -/
def MarketCfg (c c' k l m : Fin 5) : Prop :=
  (c = 0 ∧ c' = 1 ∨ c = 1 ∧ c' = 0) ∧
    (k = 2 ∧ l = 3 ∧ m = 4 ∨ k = 2 ∧ l = 4 ∧ m = 3 ∨ k = 3 ∧ l = 2 ∧ m = 4 ∨
      k = 3 ∧ l = 4 ∧ m = 2 ∨ k = 4 ∧ l = 2 ∧ m = 3 ∨ k = 4 ∧ l = 3 ∧ m = 2)

/-- Exchanging the two owners of the first input. -/
theorem MarketCfg.swap {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) :
    MarketCfg c' c k l m :=
  ⟨h.1.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), h.2⟩

/-- The five labels of a labelling are distinct. -/
theorem MarketCfg.ne {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) :
    c ≠ c' ∧ c ≠ k ∧ c ≠ l ∧ c ≠ m ∧ c' ≠ k ∧ c' ≠ l ∧ c' ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> decide

/-- Sums over a subset of `Fin 5`. -/
theorem fin5_sum {M : Type*} [AddCommMonoid M] (T : Finset (Fin 5)) (f : Fin 5 → M) :
    ∑ p ∈ T, f p = (if 0 ∈ T then f 0 else 0) + (if 1 ∈ T then f 1 else 0) +
      (if 2 ∈ T then f 2 else 0) + (if 3 ∈ T then f 3 else 0) + (if 4 ∈ T then f 4 else 0) := by
  have h : ∑ p ∈ T, f p = ∑ p, (if p ∈ T then f p else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_five]

/-- Sums over a subset of `Fin 5`, in the order of a labelling. -/
theorem market_sum {M : Type*} [AddCommMonoid M] {c c' k l m : Fin 5}
    (h : MarketCfg c c' k l m) (T : Finset (Fin 5)) (f : Fin 5 → M) :
    ∑ p ∈ T, f p = (if c ∈ T then f c else 0) + (if c' ∈ T then f c' else 0) +
      (if k ∈ T then f k else 0) + (if l ∈ T then f l else 0) + (if m ∈ T then f m else 0) := by
  rw [fin5_sum]
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> abel

/-- The worth `v(T) = min {2 |T ∩ {0, 1}|, |T ∩ {2, 3, 4}|}`, in the order of a labelling. -/
theorem market_v {c c' k l m : Fin 5} (h : MarketCfg c c' k l m) (T : Finset (Fin 5)) :
    exercise265Market.game.v T =
      ((min (2 * ((if c ∈ T then 1 else 0) + (if c' ∈ T then 1 else 0)))
        ((if k ∈ T then 1 else 0) + (if l ∈ T then 1 else 0) + (if m ∈ T then 1 else 0)) : ℕ) :
        ℝ) := by
  have hA : (T ∩ {0, 1}).card = (if c ∈ T then 1 else 0) + (if c' ∈ T then 1 else 0) := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter, market_sum h]
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> simp
  have hW : (T \ {0, 1}).card =
      (if k ∈ T then 1 else 0) + (if l ∈ T then 1 else 0) + (if m ∈ T then 1 else 0) := by
    rw [Finset.sdiff_eq_filter, Finset.card_filter, market_sum h]
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h <;> simp
  rw [exercise_265_2_a_worth, hA, hW]

/-- **Exercise 283.1** (O&R, p. 283), proof of `⊆`, unequal second-input owners. Let `l` be a
best-paid owner of the second input and `xₖ < xₗ`, and let `c` be a worse-paid owner of the
first input. Then `k` has an objection against `l` via `{c, k, m}` without counterobjection
(`y_c > max(x_c, 1 - x_l)`, `y_m > max(x_m, 2 - x_{c'} - x_l)`, `x_k < y_k < x_l`). -/
theorem market_workers_unanswered {x : Fin 5 → ℝ} (hx : x ∈ imputations exercise265Market.game)
    {c c' k l m : Fin 5} (hcfg : MarketCfg c c' k l m) (hcc : x c ≤ x c') (hkl : x k < x l)
    (hml : x m ≤ x l) : x ∉ bargainingSet exercise265Market.game := by
  intro hbs
  obtain ⟨hcc', hck, hcl, hcm, hc'k, hc'l, hc'm, hkl', hkm, hlm⟩ := hcfg.ne
  obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx
  have hs : x c + x c' + x k + x l + x m = 3 := by
    rw [← hsum, market_sum hcfg Finset.univ x]
    simp
  have F1 : 1 < x c' + x l := by
    by_contra hF
    push Not at hF
    linarith [hpos c, hpos k, hpos m]
  have F2 : x k + x m < 1 + x l := by
    by_contra hF
    push Not at hF
    linarith [hpos c, hpos c']
  set Lc : ℝ := max (x c) (1 - x l) with hLc
  set Lm : ℝ := max (x m) (2 - x c' - x l) with hLm
  set g : ℝ := 2 - x k - Lc - Lm with hg
  have hg0 : 0 < g := by
    rw [hg, hLc, hLm]
    rcases max_cases (x c) (1 - x l) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (x m) (2 - x c' - x l) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> linarith
  set t : ℝ := min g (x l - x k) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min hg0 (by linarith))
  have htg : t < g := by rw [ht]; linarith [min_le_left g (x l - x k)]
  have htk : t < x l - x k := by rw [ht]; linarith [min_le_right g (x l - x k)]
  set y : Fin 5 → ℝ := fun p => if p = k then x k + t else if p = c then Lc + (g - t) / 2 else
    if p = m then Lm + (g - t) / 2 else x p with hy
  have hyk : y k = x k + t := by simp [y]
  have hyc : y c = Lc + (g - t) / 2 := by simp [y, hck]
  have hym : y m = Lm + (g - t) / 2 := by simp [y, hkm.symm, hcm.symm]
  have hyc' : y c' = x c' := by simp [y, hc'k, hcc'.symm, hc'm]
  have hyl : y l = x l := by simp [y, hkl'.symm, hcl.symm, hlm]
  have hoff : ∀ p, p ∉ ({c, k, m} : Finset (Fin 5)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2.1, hp.2.2]
  have hobj : IsBSObjection exercise265Market.game k l x y {c, k, m} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hcl.symm, hkl'.symm, hlm], ?_, ?_⟩
    · change ∑ p ∈ {c, k, m}, y p = _
      rw [market_sum hcfg, market_v hcfg]
      simp [hc'k, hcc'.symm, hc'm, hcl.symm, hkl'.symm, hlm, hyc, hyk, hym]
      linarith [hg]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hyc]
        linarith [le_max_left (x p) (1 - x l)]
      · rw [hyk]
        linarith
      · rw [hym]
        linarith [le_max_left (x p) (2 - x c' - x l)]
  obtain ⟨z, T, hz⟩ := hbs.2 k l y {c, k, m} hobj
  obtain ⟨-, hlT, hkT, hle⟩ :=
    (bsCounter_exists_iff_of_eq exercise265Market.game k l hoff T).1 ⟨z, hz⟩
  rw [market_sum hcfg, market_v hcfg, hyc, hyc', hyl, hym] at hle
  have a1 := le_max_left (x c) (1 - x l)
  have a2 := le_max_right (x c) (1 - x l)
  have a3 := le_max_left (x m) (2 - x c' - x l)
  have a4 := le_max_right (x m) (2 - x c' - x l)
  have hgt : Lc + (g - t) / 2 + (Lm + (g - t) / 2) = 2 - x k - t := by rw [hg]; ring
  have p1 := hpos c
  have p2 := hpos c'
  have p3 := hpos k
  have p4 := hpos m
  by_cases hcT : c ∈ T <;> by_cases hc'T : c' ∈ T <;> by_cases hmT : m ∈ T <;>
    simp [hcT, hc'T, hmT, hkT, hlT] at hle <;> linarith

/-- **Exercise 283.1** (O&R, p. 283), proof of `⊆`, unequal first-input owners. If the owners
`k, l, m` of the second input are paid equally and `x_c < x_{c'}`, then `k` has an objection
against `c'` via `{c, k, m}` without counterobjection
(`y_m > max(x_m, 1 - x_{c'}, 2 - x_{c'} - x_l)`). -/
theorem market_owners_unanswered {x : Fin 5 → ℝ} (hx : x ∈ imputations exercise265Market.game)
    {c c' k l m : Fin 5} (hcfg : MarketCfg c c' k l m) (hkl : x k = x l) (hlm : x l = x m)
    (hcc : x c < x c') : x ∉ bargainingSet exercise265Market.game := by
  intro hbs
  obtain ⟨hcc', hck, hcl, hcm, hc'k, hc'l, hc'm, hkl', hkm, hlm'⟩ := hcfg.ne
  obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx
  have hs : x c + x c' + x k + x l + x m = 3 := by
    rw [← hsum, market_sum hcfg Finset.univ x]
    simp
  have p1 := hpos c
  set L : ℝ := max (x m) (max (1 - x c') (2 - x c' - x l)) with hL
  set g : ℝ := 2 - x c - x k - L with hg
  have a1 := le_max_left (x m) (max (1 - x c') (2 - x c' - x l))
  have a2 := le_max_right (x m) (max (1 - x c') (2 - x c' - x l))
  have a3 := le_max_left (1 - x c') (2 - x c' - x l)
  have a4 := le_max_right (1 - x c') (2 - x c' - x l)
  have hg0 : 0 < g := by
    have hLlt : L < 2 - x c - x k :=
      max_lt (by linarith) (max_lt (by linarith) (by linarith))
    rw [hg]
    linarith
  set y : Fin 5 → ℝ := fun p => if p = c then x c + g / 3 else if p = k then x k + g / 3 else
    if p = m then L + g / 3 else x p with hy
  have hyk : y k = x k + g / 3 := by simp [y, hck.symm]
  have hyc : y c = x c + g / 3 := by simp [y]
  have hym : y m = L + g / 3 := by simp [y, hkm.symm, hcm.symm]
  have hyc' : y c' = x c' := by simp [y, hc'k, hcc'.symm, hc'm]
  have hyl : y l = x l := by simp [y, hkl'.symm, hcl.symm, hlm']
  have hoff : ∀ p, p ∉ ({c, k, m} : Finset (Fin 5)) → y p = x p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [y, hp.1, hp.2.1, hp.2.2]
  have hobj : IsBSObjection exercise265Market.game k c' x y {c, k, m} := by
    refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, by simp, Finset.mem_univ _,
      by simp [hcc'.symm, hc'k, hc'm], ?_, ?_⟩
    · change ∑ p ∈ {c, k, m}, y p = _
      rw [market_sum hcfg, market_v hcfg]
      simp [hc'k, hcc'.symm, hc'm, hcl.symm, hkl'.symm, hlm', hyc, hyk, hym]
      linarith [hg]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hyc]
        linarith
      · rw [hyk]
        linarith
      · rw [hym]
        linarith
  obtain ⟨z, T, hz⟩ := hbs.2 k c' y {c, k, m} hobj
  obtain ⟨-, hc'T, hkT, hle⟩ :=
    (bsCounter_exists_iff_of_eq exercise265Market.game k c' hoff T).1 ⟨z, hz⟩
  rw [market_sum hcfg, market_v hcfg, hyc, hyc', hyl, hym] at hle
  by_cases hcT : c ∈ T <;> by_cases hlT : l ∈ T <;> by_cases hmT : m ∈ T <;>
    simp [hcT, hc'T, hmT, hkT, hlT] at hle <;> linarith

/-- The payoff `x(S) = α |S ∩ {0, 1}| + β |S ∩ {2, 3, 4}|` at `x = (α, α, β, β, β)`. -/
theorem market_sym_sum (α β : ℝ) (S : Finset (Fin 5)) :
    ∑ p ∈ S, ![α, α, β, β, β] p = α * (S ∩ {0, 1}).card + β * (S \ {0, 1}).card := by
  rw [← Finset.sum_inter_add_sum_sdiff S {0, 1}]
  have h1 : ∀ p ∈ S ∩ {0, 1}, ![α, α, β, β, β] p = α := by
    intro p hp
    have : p = 0 ∨ p = 1 := by simpa using (Finset.mem_inter.1 hp).2
    rcases this with rfl | rfl <;> rfl
  have h2 : ∀ p ∈ S \ {0, 1}, ![α, α, β, β, β] p = β := by
    intro p hp
    have hp' := (Finset.mem_sdiff.1 hp).2
    fin_cases p <;> simp_all
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- At a symmetric imputation `(α, α, β, β, β)` of the market (`2α + 3β = 3`, `0 ≤ α ≤ 3/2`),
for every pair of distinct players `i, j` a coalition with one owner of the first input and
two of the second, containing `j` but not `i`, has maximal excess `α/3`. -/
theorem market_sym_max {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 2) (hab : 2 * α + 3 * β = 3)
    {i j : Fin 5} (hij : i ≠ j) :
    ∃ T, IsCoalition exercise265Market.game.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition exercise265Market.game.N S →
        excess exercise265Market.game S ![α, α, β, β, β] ≤
          excess exercise265Market.game T ![α, α, β, β, β] := by
  have hex : ∀ i j : Fin 5, i ≠ j → ∃ T : Finset (Fin 5), j ∈ T ∧ i ∉ T ∧
      (T ∩ {0, 1}).card = 1 ∧ (T \ {0, 1}).card = 2 := by decide
  obtain ⟨T, hjT, hiT, hA, hW⟩ := hex i j hij
  refine ⟨T, ⟨⟨j, hjT⟩, Finset.subset_univ _⟩, hjT, hiT, fun S _ => ?_⟩
  rw [excess, excess, market_sym_sum, market_sym_sum, exercise_265_2_a_worth,
    exercise_265_2_a_worth, hA, hW]
  have ha : (S ∩ {0, 1}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hb : (S \ {0, 1}).card ≤ 3 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl)).trans
      (by decide)
  generalize (S ∩ {0, 1}).card = a at ha ⊢
  generalize (S \ {0, 1}).card = b at hb ⊢
  interval_cases a <;> interval_cases b <;> norm_num <;> linarith

/-- **Exercise 283.1** (O&R, p. 283), membership: every symmetric imputation
`(α, α, β, β, β)` (`0 ≤ α ≤ 3/2`, `2α + 3β = 3`) is in the bargaining set. -/
theorem market_sym_mem_bs {α β : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 2) (hab : 2 * α + 3 * β = 3) :
    ![α, α, β, β, β] ∈ bargainingSet exercise265Market.game := by
  have himp : ![α, α, β, β, β] ∈ imputations exercise265Market.game := by
    rw [market_mem_imputations]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_five]
      linarith
  exact mem_bargainingSet_of_forall_exists_max himp fun i _ j _ hij =>
    market_sym_max h0 h1 hab hij

/-- **Exercise 283.1** (O&R, p. 283). The bargaining set of the market of Exercise 265.2 is
`{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}`. -/
theorem exercise_283_1_a :
    bargainingSet exercise265Market.game =
      {x | ∃ α β : ℝ, 0 ≤ α ∧ α ≤ 3 / 2 ∧ 2 * α + 3 * β = 3 ∧ x = ![α, α, β, β, β]} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hpos, hsum⟩ := market_mem_imputations.1 hx.1
    have hcfg : ∀ {k l m : Fin 5}, MarketCfg 0 1 k l m → x m ≤ x l → x l ≤ x k := by
      intro k l m hc hml
      by_contra hlt
      push Not at hlt
      rcases le_total (x 0) (x 1) with h01 | h10
      · exact market_workers_unanswered hx.1 hc h01 hlt hml hx
      · exact market_workers_unanswered hx.1 hc.swap h10 hlt hml hx
    have c234 : MarketCfg 0 1 2 3 4 := by unfold MarketCfg; decide
    have c243 : MarketCfg 0 1 2 4 3 := by unfold MarketCfg; decide
    have c324 : MarketCfg 0 1 3 2 4 := by unfold MarketCfg; decide
    have c342 : MarketCfg 0 1 3 4 2 := by unfold MarketCfg; decide
    have c423 : MarketCfg 0 1 4 2 3 := by unfold MarketCfg; decide
    have c432 : MarketCfg 0 1 4 3 2 := by unfold MarketCfg; decide
    have hw : x 2 = x 3 ∧ x 3 = x 4 := by
      rcases le_total (x 2) (x 3) with h23 | h32
      · rcases le_total (x 4) (x 3) with h43 | h34
        · have := hcfg c234 h43
          have := hcfg c432 h23
          constructor <;> linarith
        · have := hcfg c243 h34
          have := hcfg c342 (h23.trans h34)
          constructor <;> linarith
      · rcases le_total (x 4) (x 2) with h42 | h24
        · have := hcfg c324 h42
          have := hcfg c423 h32
          constructor <;> linarith
        · have := hcfg c243 (h32.trans h24)
          have := hcfg c342 h24
          constructor <;> linarith
    have h01 : x 0 = x 1 := by
      rcases lt_trichotomy (x 0) (x 1) with h | h | h
      · exact absurd hx (market_owners_unanswered hx.1 c234 hw.1 hw.2 h)
      · exact h
      · exact absurd hx (market_owners_unanswered hx.1 c234.swap hw.1 hw.2 h)
    rw [Fin.sum_univ_five] at hsum
    refine ⟨x 0, x 2, hpos 0, by linarith [hpos 2, hpos 3, hpos 4], by linarith, ?_⟩
    funext p
    fin_cases p <;> simp <;> linarith
  · rintro ⟨α, β, h0, h1, hab, rfl⟩
    exact market_sym_mem_bs h0 h1 hab

/-- **Exercise 283.1** (O&R, p. 283), the contrast with the core: the core of the market is the
single point `(0, 0, 1, 1, 1)` (`α = 0`; ORCore's `exercise_265_2_a`), a proper subset of the
bargaining set, which also contains `(3/2, 3/2, 0, 0, 0)`. -/
theorem exercise_283_1_b :
    exercise265Market.game.core = {![0, 0, 1, 1, 1]} ∧
      exercise265Market.game.core ⊂ bargainingSet exercise265Market.game ∧
      ![3 / 2, 3 / 2, 0, 0, 0] ∈ bargainingSet exercise265Market.game \
        exercise265Market.game.core := by
  have hcore : exercise265Market.game.core = {![0, 0, 1, 1, 1]} := exercise_265_2_a
  have hmem : ![3 / 2, 3 / 2, 0, 0, 0] ∈ bargainingSet exercise265Market.game \
      exercise265Market.game.core := by
    refine ⟨market_sym_mem_bs (by norm_num) le_rfl (by norm_num), ?_⟩
    rw [hcore, Set.mem_singleton_iff]
    intro h
    have := congrFun h 0
    norm_num at this
  exact ⟨hcore, Set.ssubset_iff_of_subset (core_subset_bargainingSet _) |>.2
    ⟨_, hmem.1, hmem.2⟩, hmem⟩

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The kernel (O&R, §14.3.2, pp. 283–285)

* **Definition 284.1** (p. 284): kernel objections (a coalition `S` containing `i` but not `j`,
  with `xⱼ > v({j})`, `IsKObjection`), counterobjections (a coalition `T` containing `j` but
  not `i` with `e(T, x) ≥ e(S, x)`, `IsKCounterobjection`) and the kernel (`kernel`,
  `definition_284_1`).
* **Claim 14.3 g** (p. 284): `s_ij(x)`, the maximal excess of a coalition containing `i` but not
  `j` (`maxExcess`; attained, `exists_maxExcess_eq`), and the alternative definition: `x` is in
  the kernel iff for all `i ≠ j`, `s_ji(x) ≥ s_ij(x)` or `xⱼ = v({j})` (`claim_14_3_g`;
  negated form `not_mem_kernel_iff`, used for Lemma 287.1).
* **Claim 14.3 h** (p. 284): the core of a general coalitional game is ORCore's
  `CoalitionalGame.core` (`claim_14_3_h_core`); the bargaining set extends to general
  coalitional games (`ntuBargainingSet`), and for a TU game it is the set of individually
  rational members of the bargaining set of the associated game (`claim_14_3_h`).
* **Lemma 285.1**: the kernel is a subset of the bargaining set (`lemma_285_1`).
* **Example 285.2**: in the three-player majority game `s_ij(x) = xⱼ` (`majority3_maxExcess`)
  and the kernel is `{(⅓, ⅓, ⅓)}` (`example_285_2`), also by the book's direct argument
  (`example_285_2_direct`).
* **Example 285.3**: in the aunt game, at `(1 - 3α, α, α, α)`, `s₁₂ = 2α` and `s₂₁ = 1 - 3α`
  (book numbering; `example_285_3_s`), and the kernel is `{(2/5, 1/5, 1/5, 1/5)}`
  (`example_285_3`). The book shows only `⊆` and gets membership from Corollary 288.3; here
  membership is proved directly (correction).
* **Remark** (not in the book): in the market of Exercise 283.1 the kernel equals the
  bargaining set (`market_kernel_eq`), so the kernel may contain many imputations.

Verbal (source map): the interpretation of the kernel's arguments, and that the kernel needs
interpersonal comparisons of excesses and does not extend to general coalitional games
(claim 14.3 i). Nonemptiness of the kernel (claim 14.3 j) is Corollary 288.3
(`corollary_288_3`, module `NucleolusExistence`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 284.1 -/

/-- **Definition 284.1** (O&R, p. 284). The coalition `S` is an objection of `i` against `j` to
`x`: `S` contains `i` but not the player `j`, and `xⱼ > v({j})`. -/
def IsKObjection (G : TUGame U) (i j : U) (x : U → ℝ) (S : Finset U) : Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.v {j} < x j

/-- **Definition 284.1** (O&R, p. 284). The coalition `T` is a counterobjection to the objection
`S` of `i` against `j`: `T` contains `j` but not `i` and `e(T, x) ≥ e(S, x)`. -/
def IsKCounterobjection (G : TUGame U) (i j : U) (x : U → ℝ) (S T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ excess G S x ≤ excess G T x

/-- **Definition 284.1** (O&R, p. 284). The kernel: the imputations `x` such that every
objection of any player against any other player to `x` has a counterobjection. -/
def kernel (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i j S, IsKObjection G i j x S → ∃ T, IsKCounterobjection G i j x S T}

/-- **Definition 284.1** (O&R, p. 284), name of the book item, unfolded. -/
theorem definition_284_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ kernel G ↔ x ∈ imputations G ∧ ∀ i j : U, ∀ S : Finset U,
      (IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ G.v {j} < x j) →
      ∃ T : Finset U, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ excess G S x ≤ excess G T x :=
  Iff.rfl

/-- The kernel consists of imputations. -/
theorem kernel_subset_imputations (G : TUGame U) : kernel G ⊆ imputations G := fun _ hx => hx.1

/-! ### The maximal excesses `s_ij` (claim 14.3 g) -/

/-- **Definition** (O&R, §14.3.2, p. 284). `s_ij(x)`: the maximum excess of a coalition that
contains `i` but not `j` (a supremum over a finite set; attained when `i ∈ N`, `i ≠ j`,
`exists_maxExcess_eq`). -/
noncomputable def maxExcess (G : TUGame U) (i j : U) (x : U → ℝ) : ℝ :=
  sSup ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S})

/-- The excesses entering `s_ij` form a finite set. -/
theorem maxExcess_finite (G : TUGame U) (i j : U) (x : U → ℝ) :
    ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S}).Finite := by
  refine Set.Finite.image _ ((Finset.finite_toSet G.N.powerset).subset fun S hS => ?_)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 hS.1.2)

/-- Every coalition containing `i` but not `j` has excess at most `s_ij(x)`. -/
theorem le_maxExcess {G : TUGame U} {i j : U} {x : U → ℝ} {S : Finset U} (hS : IsCoalition G.N S)
    (hi : i ∈ S) (hj : j ∉ S) : excess G S x ≤ maxExcess G i j x :=
  le_csSup (maxExcess_finite G i j x).bddAbove ⟨S, ⟨hS, hi, hj⟩, rfl⟩

/-- **Claim** (O&R, §14.3.2, p. 284). For `i ∈ N` and `j ≠ i` the maximum defining `s_ij(x)` is
attained (`{i}` qualifies). -/
theorem exists_maxExcess_eq {G : TUGame U} {i j : U} (x : U → ℝ) (hi : i ∈ G.N) (hij : i ≠ j) :
    ∃ S, IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S ∧ excess G S x = maxExcess G i j x := by
  have hne : ((fun S => excess G S x) '' {S | IsCoalition G.N S ∧ i ∈ S ∧ j ∉ S}).Nonempty :=
    ⟨_, {i}, ⟨⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩,
      Finset.mem_singleton_self i, fun h => hij (Finset.mem_singleton.1 h).symm⟩, rfl⟩
  obtain ⟨S, ⟨hS, hiS, hjS⟩, he⟩ := hne.csSup_mem (maxExcess_finite G i j x)
  exact ⟨S, hS, hiS, hjS, he⟩

/-- Computing `s_ij(x)`: a qualifying coalition whose excess bounds all qualifying excesses. -/
theorem maxExcess_eq_of {G : TUGame U} {i j : U} {x : U → ℝ} {S₀ : Finset U}
    (hS₀ : IsCoalition G.N S₀) (hi : i ∈ S₀) (hj : j ∉ S₀)
    (hmax : ∀ S, IsCoalition G.N S → i ∈ S → j ∉ S → excess G S x ≤ excess G S₀ x) :
    maxExcess G i j x = excess G S₀ x := by
  refine IsGreatest.csSup_eq ⟨⟨S₀, ⟨hS₀, hi, hj⟩, rfl⟩, ?_⟩
  rintro _ ⟨S, ⟨hS, hiS, hjS⟩, rfl⟩
  exact hmax S hS hiS hjS

/-- **Claim** (O&R, §14.3.2, p. 284). The alternative definition of the kernel: `x` is in the
kernel iff `x` is an imputation and for every pair of distinct players `i, j`, either
`s_ji(x) ≥ s_ij(x)` or `xⱼ = v({j})`. -/
theorem claim_14_3_g (G : TUGame U) (x : U → ℝ) :
    x ∈ kernel G ↔ x ∈ imputations G ∧ ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
      maxExcess G i j x ≤ maxExcess G j i x ∨ x j = G.v {j} := by
  constructor
  · rintro ⟨hx, hk⟩
    refine ⟨hx, fun i hi j hj hij => ?_⟩
    rcases (hx.2 j hj).lt_or_eq with hlt | heq
    · left
      obtain ⟨S, hS, hiS, hjS, he⟩ := exists_maxExcess_eq x hi hij
      obtain ⟨T, hT, hjT, hiT, hle⟩ := hk i j S ⟨hS, hiS, hj, hjS, hlt⟩
      rw [← he]
      exact hle.trans (le_maxExcess hT hjT hiT)
    · exact Or.inr heq.symm
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i j S ⟨hS, hiS, hj, hjS, hlt⟩ => ?_⟩
    have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    rcases h i (hS.2 hiS) j hj hij with hle | heq
    · obtain ⟨T, hT, hjT, hiT, he⟩ := exists_maxExcess_eq x hj hij.symm
      refine ⟨T, hT, hjT, hiT, ?_⟩
      rw [he]
      exact (le_maxExcess hS hiS hjS).trans hle
    · exact absurd heq hlt.ne'

/-- **Claim 14.3 g** (O&R, p. 284), negated form: an imputation is outside the kernel iff some
pair of distinct players has `s_ij(x) > s_ji(x)` and `xⱼ > v({j})`. -/
theorem not_mem_kernel_iff {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∉ kernel G ↔ ∃ i ∈ G.N, ∃ j ∈ G.N, i ≠ j ∧ maxExcess G j i x < maxExcess G i j x ∧
      G.v {j} < x j := by
  rw [claim_14_3_g]
  constructor
  · intro h
    have h' : ¬ ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
        maxExcess G i j x ≤ maxExcess G j i x ∨ x j = G.v {j} := fun h' => h ⟨hx, h'⟩
    push Not at h'
    obtain ⟨i, hi, j, hj, hij, hlt, hne⟩ := h'
    exact ⟨i, hi, j, hj, hij, hlt, lt_of_le_of_ne (hx.2 j hj) (Ne.symm hne)⟩
  · rintro ⟨i, hi, j, hj, hij, hlt, hv⟩ ⟨-, h⟩
    rcases h i hi j hj hij with hle | heq
    · exact absurd hle (not_le.2 hlt)
    · exact absurd heq hv.ne'

/-- A sufficient condition for membership: `x` is an imputation and for every pair of distinct
players `i, j` some coalition containing `j` but not `i` has maximal excess. -/
theorem mem_kernel_of_forall_exists_max {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G)
    (h : ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j → ∃ T, IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧
      ∀ S, IsCoalition G.N S → excess G S x ≤ excess G T x) :
    x ∈ kernel G := by
  refine ⟨hx, fun i j S ⟨hS, hiS, hj, hjS, _⟩ => ?_⟩
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  obtain ⟨T, hT, hjT, hiT, hmax⟩ := h i (hS.2 hiS) j hj hij
  exact ⟨T, hT, hjT, hiT, hmax S hS⟩

/-! ### Lemma 285.1 -/

/-- **Lemma 285.1** (O&R, p. 285). The kernel of a coalitional game with transferable payoff is
a subset of the bargaining set. If `xⱼ = v({j})` then `({j}, v({j}))` answers any objection
against `j`; otherwise the bargaining-set objection `(y, S)` gives the kernel objection `S`, and
a kernel counterobjection `T` (`e(T, x) ≥ e(S, x)`) supports a counterobjection `(z, T)`. -/
theorem lemma_285_1 (G : TUGame U) : kernel G ⊆ bargainingSet G := by
  rintro x ⟨hx, hk⟩
  refine ⟨hx, fun i j y S hobj => ?_⟩
  rcases (hx.2 j hobj.2.2.1).lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hjT, hiT, hle⟩ :=
      hk i j S ⟨hobj.1, hobj.2.1, hobj.2.2.1, hobj.2.2.2.1, hlt⟩
    obtain ⟨z, hz⟩ := bsCounter_of_excess_le hobj hT hjT hiT hle
    exact ⟨z, T, hz⟩
  · obtain ⟨z, hz⟩ := bsCounter_singleton hobj heq.symm
    exact ⟨z, {j}, hz⟩

/-! ### Example 285.2: the three-player majority game -/

/-- In the three-player majority game, `s_ij(x) = xⱼ` for every imputation `x` and `i ≠ j`
(the coalition `{i, h}` has excess `1 - xᵢ - x_h = xⱼ`). -/
theorem majority3_maxExcess {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    {i j : Fin 3} (hij : i ≠ j) : maxExcess (majority3Game 1) i j x = x j := by
  obtain ⟨h, hih, hjh⟩ := bs_fin3_third hij
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum hij hih hjh x
  have hpair : excess (majority3Game 1) {i, h} x = x j := by
    rw [excess, majority3_v_pair hih, Finset.sum_pair hih]
    linarith [hx'.2]
  rw [← hpair]
  refine maxExcess_eq_of ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by simp)
    (by simp [hij.symm, hjh]) fun S _ hiS hjS => ?_
  rcases bs_fin3_subset hij.symm hjh hih hiS hjS with rfl | rfl
  · rw [hpair, excess, majority3_v_singleton, Finset.sum_singleton]
    linarith [hx'.1 i, hx'.1 j]
  · exact le_rfl

/-- **Example 285.2** (O&R, p. 285). The kernel of the three-player majority game is
`{(⅓, ⅓, ⅓)}`: `⊆` by Lemma 285.1 and Example 282.2; `⊇` since all `s_ij` are equal there. -/
theorem example_285_2 : kernel (majority3Game 1) = {fun _ => (1 / 3 : ℝ)} := by
  refine Set.Subset.antisymm ((lemma_285_1 _).trans example_282_2.subset) ?_
  rintro x rfl
  have hx : (fun _ => (1 / 3 : ℝ)) ∈ imputations (majority3Game 1) :=
    (example_282_2.symm.subset rfl : _ ∈ bargainingSet _).1
  refine (claim_14_3_g _ _).2 ⟨hx, fun i _ j _ hij => Or.inl ?_⟩
  rw [majority3_maxExcess hx hij, majority3_maxExcess hx hij.symm]

/-- **Example 285.2** (O&R, p. 285), the book's direct argument: if `x₁ ≥ x₂ ≥ x₃` (Lean
players `0, 1, 2`) are not all equal, then `x₁ > x₃` (the only hypothesis used here), so
`s₃₁(x) = 1 - x₂ - x₃ > 1 - x₂ - x₁ = s₁₃(x)` and `x₁ > 0 = v({1})`: `x` is not in the
kernel. -/
theorem example_285_2_direct {x : Fin 3 → ℝ} (hx : x ∈ imputations (majority3Game 1))
    (h02 : x 2 < x 0) :
    maxExcess (majority3Game 1) 2 0 x = 1 - x 1 - x 2 ∧
      maxExcess (majority3Game 1) 0 2 x = 1 - x 1 - x 0 ∧
      maxExcess (majority3Game 1) 0 2 x < maxExcess (majority3Game 1) 2 0 x ∧
      (majority3Game 1).v {0} < x 0 ∧ x ∉ kernel (majority3Game 1) := by
  have hx' := majority3_mem_imputations.1 hx
  have hs := stable_fin3_sum (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) x
  have h20 := majority3_maxExcess hx (i := 2) (j := 0) (by decide)
  have h02' := majority3_maxExcess hx (i := 0) (j := 2) (by decide)
  have hv : (majority3Game 1).v {0} < x 0 := by
    rw [majority3_v_singleton]
    linarith [hx'.1 2]
  refine ⟨by rw [h20]; linarith [hx'.2], by rw [h02']; linarith [hx'.2],
    by rw [h20, h02']; exact h02, hv, ?_⟩
  rw [not_mem_kernel_iff hx]
  exact ⟨2, Finset.mem_univ _, 0, Finset.mem_univ _, by decide, by rw [h20, h02']; exact h02,
    hv⟩

/-! ### Example 285.3: "My aunt and I" -/

/-- The worths of the aunt game, unfolded. -/
theorem aunt_v_eq (T : Finset (Fin 4)) : auntGame.v T =
    if (1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) ∨ (0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T ∨ 3 ∈ T)) then 1 else 0 := rfl

/-- **Example 285.3** (O&R, p. 285). At `x = (1 - 3α, α, α, α)` with `0 ≤ α ≤ 1/3`,
`s₁₂(x) = 2α` and `s₂₁(x) = 1 - 3α` (book numbering: the aunt is player 1, Lean player `0`). -/
theorem example_285_3_s {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 3) :
    maxExcess auntGame 0 1 ![1 - 3 * α, α, α, α] = 2 * α ∧
      maxExcess auntGame 1 0 ![1 - 3 * α, α, α, α] = 1 - 3 * α := by
  constructor
  · have he : excess auntGame {0, 2} ![1 - 3 * α, α, α, α] = 2 * α := by
      simp [excess, aunt_v_eq]
      ring
    rw [← he]
    refine maxExcess_eq_of ⟨by simp, Finset.subset_univ _⟩ (by simp) (by simp)
      fun S _ h0S h1S => ?_
    rw [he, excess, fin4_sum, aunt_v_eq]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0S, h1S, h2, h3] <;> linarith
  · have he : excess auntGame {1, 2, 3} ![1 - 3 * α, α, α, α] = 1 - 3 * α := by
      simp [excess, aunt_v_eq]
      ring
    rw [← he]
    refine maxExcess_eq_of ⟨by simp, Finset.subset_univ _⟩ (by simp) (by simp)
      fun S _ h1S h0S => ?_
    rw [he, excess, fin4_sum, aunt_v_eq]
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0S, h1S, h2, h3] <;> linarith

/-- **Example 285.3** (O&R, p. 285). The kernel of the aunt game is `{(2/5, 1/5, 1/5, 1/5)}`.
`⊆`: by Lemma 285.1 and Example 282.3, `x = (1 - 3α, α, α, α)` with `1/7 ≤ α ≤ 1/5`; since
`x₁ = 1 - 3α > 0`, the kernel needs `s₁₂ = 2α ≥ s₂₁ = 1 - 3α`, so `α = 1/5`. `⊇` (which the
book takes from Corollary 288.3): every coalition has excess at most `2/5`, and for every pair
`i ≠ j` one of `{1, 2}, {1, 3}, {1, 4}, {2, 3, 4}` (excess `2/5`) contains `j` but not `i`. -/
theorem example_285_3 : kernel auntGame = {![2 / 5, 1 / 5, 1 / 5, 1 / 5]} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hbs := lemma_285_1 auntGame hx
    rw [example_282_3_a] at hbs
    obtain ⟨α, h1, h2, rfl⟩ := hbs
    obtain ⟨s01, s10⟩ := example_285_3_s (by linarith) (by linarith)
    rcases ((claim_14_3_g _ _).1 hx).2 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
      (by decide) with h | h
    · rw [s01, s10] at h
      have hα : α = 1 / 5 := by linarith
      subst hα
      funext p
      fin_cases p <;> norm_num
    · simp [aunt_v_eq] at h
      linarith
  · rintro rfl
    have himp : ![2 / 5, 1 / 5, 1 / 5, 1 / 5] ∈ imputations auntGame := by
      rw [aunt_mem_imputations]
      refine ⟨fun i => ?_, by norm_num⟩
      fin_cases i <;> norm_num
    refine mem_kernel_of_forall_exists_max himp fun i _ j _ hij => ?_
    have hpairs : ∀ i j : Fin 4, i ≠ j → ∃ T ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))), j ∈ T ∧ i ∉ T := by decide
    obtain ⟨T, hT, hjT, hiT⟩ := hpairs i j hij
    have hTe : excess auntGame T ![2 / 5, 1 / 5, 1 / 5, 1 / 5] = 2 / 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;> simp [excess, aunt_v_eq] <;> norm_num
    refine ⟨T, ⟨⟨j, hjT⟩, Finset.subset_univ _⟩, hjT, hiT, fun S _ => ?_⟩
    rw [hTe, excess, fin4_sum, aunt_v_eq]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3] <;> norm_num

/-! ### The kernel of the market of Exercise 283.1 -/

/-- **Remark** (not in the book; cf. claim 14.3 o, p. 288). In the market of Exercise 283.1
the kernel equals the bargaining set `{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}`: at each
of these imputations every `s_ij(x)` equals the maximal excess `α/3`. -/
theorem market_kernel_eq :
    kernel exercise265Market.game = bargainingSet exercise265Market.game := by
  refine Set.Subset.antisymm (lemma_285_1 _) ?_
  rw [exercise_283_1_a]
  rintro x ⟨α, β, h0, h1, hab, rfl⟩
  exact mem_kernel_of_forall_exists_max (market_sym_mem_bs h0 h1 hab).1 fun i _ j _ hij =>
    market_sym_max h0 h1 hab hij

/-! ### Claim 14.3 h: the core and the bargaining set of a general coalitional game -/

/-- **Claim** (O&R, §14.3.2, p. 284, recalling §13.5). The core of a general coalitional game
`⟨N, X, V, (≿ᵢ)⟩` is the set of `x ∈ V(N)` such that no coalition `S` has `y ∈ V(S)` with
`y ≻ᵢ x` for all `i ∈ S` (ORCore's `CoalitionalGame.core`, Definition 268.3); for the game
associated with a TU game it is the TU core (ORCore's `claim_13_5_c`). -/
theorem claim_14_3_h_core {X : Type*} (G : CoalitionalGame U X) (x : X) :
    x ∈ G.core ↔ x ∈ G.V G.N ∧ ¬ ∃ S, IsCoalition G.N S ∧
      ∃ y ∈ G.V S, ∀ i ∈ S, G.StrictPref i y x := by
  simp only [CoalitionalGame.core, CoalitionalGame.Blocks, Set.mem_ofPred_eq, not_exists]

/-- **Claim 14.3 h** (O&R, p. 284). Objections of the bargaining set in a general coalitional
game: `(y, S)`, `S` a coalition containing `i` but not the player `j`, `y ∈ V(S)`, `y ≻ₖ x` for
all `k ∈ S`. -/
def ntuBSObjection {X : Type*} (G : CoalitionalGame U X) (i j : U) (x y : X) (S : Finset U) :
    Prop :=
  IsCoalition G.N S ∧ i ∈ S ∧ j ∈ G.N ∧ j ∉ S ∧ y ∈ G.V S ∧ ∀ k ∈ S, G.StrictPref k y x

/-- **Claim 14.3 h** (O&R, p. 284). Counterobjections in a general coalitional game: `(z, T)`,
`T` a coalition containing `j` but not `i`, `z ∈ V(T)`, `z ≿ₖ x` for `k ∈ T \ S` and `z ≿ₖ y`
for `k ∈ T ∩ S`. -/
def ntuBSCounterobjection {X : Type*} (G : CoalitionalGame U X) (i j : U) (x y : X)
    (S : Finset U) (z : X) (T : Finset U) : Prop :=
  IsCoalition G.N T ∧ j ∈ T ∧ i ∉ T ∧ z ∈ G.V T ∧ (∀ k ∈ T, k ∉ S → G.pref k z x) ∧
    ∀ k ∈ T, k ∈ S → G.pref k z y

/-- **Claim 14.3 h** (O&R, p. 284). The bargaining set of a general coalitional game: the
`x ∈ V(N)` such that every objection has a counterobjection. -/
def ntuBargainingSet {X : Type*} (G : CoalitionalGame U X) : Set X :=
  {x | x ∈ G.V G.N ∧ ∀ i j y S, ntuBSObjection G i j x y S →
    ∃ z T, ntuBSCounterobjection G i j x y S z T}

/-- **Claim 14.3 h** (O&R, p. 284). "The definition of the bargaining set can easily be extended
to a general coalitional game": for a TU game, the bargaining set of Definition 282.1 is the
set of individually rational members of the bargaining set of the associated coalitional game
(Definition 268.2, ORCore's `TUGame.toNTU`). -/
theorem claim_14_3_h [DecidableEq U] (G : TUGame U) :
    bargainingSet G = {x | x ∈ ntuBargainingSet G.toNTU ∧ ∀ i ∈ G.N, G.v {i} ≤ x i} := by
  ext x
  constructor
  · rintro ⟨hx, hbs⟩
    refine ⟨⟨⟨hx.1, fun j hj => absurd (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2⟩,
      fun i j y S hobj => ?_⟩, hx.2⟩
    obtain ⟨hS, hiS, hj, hjS, ⟨hyS, -⟩, hlt⟩ := hobj
    obtain ⟨z, T, hT, hjT, hiT, hz, hzx, hzy⟩ :=
      hbs i j y S ⟨hS, hiS, hj, hjS, hyS, fun k hk => (G.toNTU_strictPref k x y).1 (hlt k hk)⟩
    refine ⟨fun k => if k ∈ T then z k else 0, T, hT, hjT, hiT, ⟨?_, fun k hk => ?_⟩,
      fun k hk hkS => ?_, fun k hk hkS => ?_⟩
    · rw [← hz]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
    · simp [(Finset.mem_sdiff.1 hk).2]
    · change x k ≤ (if k ∈ T then z k else 0)
      simpa [hk] using hzx k hk hkS
    · change y k ≤ (if k ∈ T then z k else 0)
      simpa [hk] using hzy k hk hkS
  · rintro ⟨⟨⟨hxN, -⟩, hbs⟩, hir⟩
    refine ⟨⟨hxN, hir⟩, fun i j y S ⟨hS, hiS, hj, hjS, hy, hlt⟩ => ?_⟩
    obtain ⟨z, T, hT, hjT, hiT, ⟨hz, -⟩, hzx, hzy⟩ := hbs i j (fun k => if k ∈ S then y k else 0)
      S ⟨hS, hiS, hj, hjS, ⟨by rw [← hy]; exact Finset.sum_congr rfl fun k hk => by simp [hk],
        fun k hk => by simp [(Finset.mem_sdiff.1 hk).2]⟩,
        fun k hk => (G.toNTU_strictPref k x _).2 (by simpa [hk] using hlt k hk)⟩
    refine ⟨z, T, hT, hjT, hiT, hz, fun k hk hkS => hzx k hk hkS, fun k hk hkS => ?_⟩
    have h := hzy k hk hkS
    change (if k ∈ S then y k else 0) ≤ z k at h
    simpa [hkS] using h

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The nucleolus (O&R, §14.3.3, pp. 285–287)

* **Definition 286.1** (pp. 285–286), the primary definition: objections `(S, y)` to `x`
  (`IsNObjection`: `S` a coalition, `y` an imputation, `e(S, y) < e(S, x)`), counterobjections
  `T` (`IsNCounterobjection`: `e(T, y) > e(T, x)` and `e(T, y) ≥ e(S, x)`) and the nucleolus
  (`nucleolus`, `definition_286_1`). The "put differently" reformulation is `claim_14_3_k`.
* **The sorted excess vector** (p. 286): `E(x)` (`sortedExcess`), the excesses of all
  `2^|N| - 1` coalitions (nonempty subsets of `N`, `N` included; ORCore's `coalitions`) in
  nonincreasing order, as a list (`length_sortedExcess`). It does not depend on how ties are
  broken (`claim_14_3_m`, `claim_14_3_m_exists`); the levels `e₁(x) > ⋯ > e_K(x)`
  (`excessLevels`) and cells `Bₖ(x)` (`excessCell`) partition the coalitions
  (`claim_14_3_m_cells`, `excessCell_nonempty`). Lexicographic order (`LexLt`, `List.Lex`) and
  lexicographic minimality over the imputations (`IsLexMin`). The two formulations of the
  order agree (`claim_14_3_n`, through the cell profile `excessProfile`).
* **Counting form** of the order (`lexLt_iff_count`): `E(x) <_lex E(y)` iff for some `t` fewer
  coalitions have excess `≥ t` at `x` than at `y`, the counts agreeing above `t`. Consequences:
  asymmetry, irreflexivity, transitivity, trichotomy (`sortedExcess_eq_of_not_lexLt`), the
  criterion `lexLt_of_subset`, the coordinate form
  `lexLt_iff_exists_index` (via `excessCoord`), and the midpoint step `lexLt_midpoint`.
* **Lemma 286.2** (p. 286): the nucleolus is the set of imputations with lexicographically
  minimal `E(x)` (`lemma_286_2`, `mem_nucleolus_iff`; this is also claim 14.3 l). The second
  half of the book's proof has a non sequitur (correction): we take `S` maximising `e(S, x)`
  among the coalitions with `e(S, y) < e(S, x)`.
* **Lemma 287.1** (p. 287): the nucleolus is a subset of the kernel (`lemma_287_1`). The book
  states the sign facts for `y = x + ε1_i - ε1_j` reversed (correction; correct versions
  `lemma_287_1_excess_lt_iff`, `lemma_287_1_excess_gt_iff`); the lexicographic step is
  `lemma_287_1_lexLt`.

Verbal (source map): the interpretation of objections and counterobjections (p. 286).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Definition 286.1 -/

/-- **Definition 286.1** (O&R, pp. 285–286). The pair `(S, y)` (a coalition `S` and an
imputation `y`) is an objection to `x`: `e(S, x) > e(S, y)`. -/
def IsNObjection (G : TUGame U) (x : U → ℝ) (S : Finset U) (y : U → ℝ) : Prop :=
  IsCoalition G.N S ∧ y ∈ imputations G ∧ excess G S y < excess G S x

/-- **Definition 286.1** (O&R, p. 286). The coalition `T` is a counterobjection to the objection
`(S, y)` to `x`: `e(T, y) > e(T, x)` and `e(T, y) ≥ e(S, x)`. -/
def IsNCounterobjection (G : TUGame U) (x : U → ℝ) (S : Finset U) (y : U → ℝ) (T : Finset U) :
    Prop :=
  IsCoalition G.N T ∧ excess G T x < excess G T y ∧ excess G S x ≤ excess G T y

/-- **Definition 286.1** (O&R, p. 286). The nucleolus: the imputations `x` such that every
objection to `x` has a counterobjection. -/
def nucleolus (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ S y, IsNObjection G x S y → ∃ T, IsNCounterobjection G x S y T}

/-- **Definition 286.1** (O&R, p. 286), name of the book item, unfolded. -/
theorem definition_286_1 (G : TUGame U) (x : U → ℝ) :
    x ∈ nucleolus G ↔ x ∈ imputations G ∧ ∀ (S : Finset U) (y : U → ℝ),
      (IsCoalition G.N S ∧ y ∈ imputations G ∧ excess G S y < excess G S x) →
      ∃ T : Finset U, IsCoalition G.N T ∧ excess G T x < excess G T y ∧
        excess G S x ≤ excess G T y :=
  Iff.rfl

/-- The nucleolus consists of imputations. -/
theorem nucleolus_subset_imputations (G : TUGame U) : nucleolus G ⊆ imputations G :=
  fun _ hx => hx.1

/-- **Definition 286.1** (O&R, p. 285): the parenthetical "i.e.": `e(S, x) > e(S, y)` iff
`y(S) > x(S)`. -/
theorem excess_lt_excess_iff (G : TUGame U) (S : Finset U) (x y : U → ℝ) :
    excess G S y < excess G S x ↔ ∑ i ∈ S, x i < ∑ i ∈ S, y i := by
  unfold excess
  constructor <;> intro h <;> linarith

/-- **Claim** (O&R, §14.3.3, p. 286), "Put differently": an imputation is outside the nucleolus
iff the excess of some coalition `S` can be reduced (an objection `(S, y)`) such that every
coalition whose excess increases ends up with an excess below the original excess of `S`. -/
theorem claim_14_3_k {G : TUGame U} {x : U → ℝ} (hx : x ∈ imputations G) :
    x ∉ nucleolus G ↔ ∃ S y, IsNObjection G x S y ∧ ∀ T, IsCoalition G.N T →
      excess G T x < excess G T y → excess G T y < excess G S x := by
  constructor
  · intro h
    by_contra hno
    refine h ⟨hx, fun S y hobj => ?_⟩
    by_contra hT
    refine hno ⟨S, y, hobj, fun T hTc hTlt => ?_⟩
    by_contra hle
    exact hT ⟨T, hTc, hTlt, not_lt.1 hle⟩
  · rintro ⟨S, y, hobj, hno⟩ ⟨-, h⟩
    obtain ⟨T, hTc, hTlt, hTle⟩ := h S y hobj
    exact absurd hTle (not_le.2 (hno T hTc hTlt))

/-! ### Coalitions and the sorted excess vector `E(x)` -/

/-- **Remark** (O&R, p. 286): there are `2^|N| - 1` coalitions (ORCore's `coalitions N`). -/
theorem card_coalitions (N : Finset U) : (coalitions N).card = 2 ^ N.card - 1 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := N.powerset)
    (fun S : Finset U => S.Nonempty)
  have h2 : N.powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨Finset.empty_subset _, rfl⟩
  rw [h2, Finset.card_singleton, Finset.card_powerset] at h
  unfold coalitions
  omega

/-- **Definition** (O&R, §14.3.3, p. 286). The vector `E(x)` of excesses of all coalitions, sorted
in nonincreasing order (as a list of length `2^|N| - 1`, `length_sortedExcess`; independent of
how ties are broken, `claim_14_3_m`). -/
noncomputable def sortedExcess (G : TUGame U) (x : U → ℝ) : List ℝ :=
  ((coalitions G.N).val.map (fun S => excess G S x)).sort (· ≥ ·)

/-- `E(x)` is nonincreasing. -/
theorem sortedExcess_pairwise (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- `E(x)` lists the excesses of the coalitions, with multiplicity. -/
theorem sortedExcess_coe (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x : Multiset ℝ) = (coalitions G.N).val.map (fun S => excess G S x) :=
  Multiset.sort_eq _ _

/-- `E(x)` has `2^|N| - 1` coordinates. -/
theorem length_sortedExcess (G : TUGame U) (x : U → ℝ) :
    (sortedExcess G x).length = 2 ^ G.N.card - 1 := by
  rw [sortedExcess, Multiset.length_sort, Multiset.card_map, ← card_coalitions G.N]
  rfl

/-- **Definition** (O&R, §14.3.3, p. 286). `E(x)` is lexicographically less than `E(y)`: at the
first coordinate where they differ, `E(x)` is smaller. -/
def LexLt (G : TUGame U) (x y : U → ℝ) : Prop :=
  List.Lex (· < ·) (sortedExcess G x) (sortedExcess G y)

/-- **Definition** (O&R, §14.3.3, p. 286). `E(x)` is lexicographically minimal (over the
imputations). -/
def IsLexMin (G : TUGame U) (x : U → ℝ) : Prop :=
  x ∈ imputations G ∧ ∀ y ∈ imputations G, ¬ LexLt G y x

/-! ### Counting form of the lexicographic order -/

/-- The number of coalitions whose excess at `x` is at least `t`. -/
noncomputable def excessCount (G : TUGame U) (x : U → ℝ) (t : ℝ) : ℕ :=
  ((coalitions G.N).filter (fun S => t ≤ excess G S x)).card

/-- In a nonincreasing list headed by `c`, no entry is above `c`. -/
theorem countP_cons_eq_zero {c s : ℝ} {l : List ℝ} (hl : (c :: l).Pairwise (· ≥ ·))
    (hs : c < s) : (c :: l).countP (fun r => decide (s ≤ r)) = 0 := by
  rw [List.countP_eq_zero]
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · simpa using hs
  · have := List.rel_of_pairwise_cons hl hr
    simp only [decide_eq_true_eq, not_le]
    exact lt_of_le_of_lt this hs

/-- A list headed by `c` has an entry `≥ s` when `s ≤ c`. -/
theorem countP_cons_pos {c s : ℝ} {l : List ℝ} (hs : s ≤ c) :
    0 < (c :: l).countP (fun r => decide (s ≤ r)) :=
  List.countP_pos_iff.2 ⟨c, List.mem_cons_self, by simpa using hs⟩

/-- Lexicographic order of nonincreasing real lists in counting form: `a` is lexicographically
less than `b` iff, at some threshold `t`, `a` has fewer entries `≥ t` than `b`, and the same
number of entries `≥ s` for every `s > t`. -/
theorem lex_lt_iff_countP {a b : List ℝ} (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·)) :
    List.Lex (· < ·) a b ↔ ∃ t : ℝ, a.countP (fun r => decide (t ≤ r)) <
      b.countP (fun r => decide (t ≤ r)) ∧ ∀ s : ℝ, t < s →
        a.countP (fun r => decide (s ≤ r)) = b.countP (fun r => decide (s ≤ r)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons d b' =>
      simp only [List.nil_lex_cons', true_iff, List.countP_nil]
      exact ⟨d, countP_cons_pos le_rfl, fun s hs => (countP_cons_eq_zero hb hs).symm⟩
  | cons c a' ih =>
    cases b with
    | nil => simp
    | cons d b' =>
      rw [List.cons_lex_cons_iff, ih ha.of_cons hb.of_cons]
      constructor
      · rintro (hcd | ⟨rfl, t, ht, hts⟩)
        · refine ⟨d, ?_, fun s hs => ?_⟩
          · rw [countP_cons_eq_zero ha hcd]
            exact countP_cons_pos le_rfl
          · rw [countP_cons_eq_zero ha (hcd.trans hs), countP_cons_eq_zero hb hs]
        · refine ⟨t, ?_, fun s hs => ?_⟩
          · rw [List.countP_cons, List.countP_cons]
            omega
          · rw [List.countP_cons, List.countP_cons, hts s hs]
      · rintro ⟨t, ht, hts⟩
        rcases lt_trichotomy c d with hcd | rfl | hdc
        · exact Or.inl hcd
        · refine Or.inr ⟨rfl, t, ?_, fun s hs => ?_⟩
          · rw [List.countP_cons, List.countP_cons] at ht
            omega
          · have h := hts s hs
            rw [List.countP_cons, List.countP_cons] at h
            omega
        · exfalso
          rcases lt_or_ge t c with htc | hct
          · have h := hts c htc
            rw [countP_cons_eq_zero hb hdc] at h
            exact (countP_cons_pos (l := a') le_rfl).ne' h
          · rw [countP_cons_eq_zero hb (lt_of_lt_of_le hdc hct)] at ht
            omega

/-- Counting the entries `≥ t` of `E(x)`. -/
theorem countP_sortedExcess (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    (sortedExcess G x).countP (fun r => decide (t ≤ r)) = excessCount G x t := by
  rw [← Multiset.coe_countP, sortedExcess_coe, Multiset.countP_map]
  rfl

/-- **Lexicographic order in counting form.** `E(x)` is lexicographically less than `E(y)` iff
for some threshold `t` fewer coalitions have excess `≥ t` at `x` than at `y`, while for every
`s > t` the numbers of coalitions with excess `≥ s` agree. -/
theorem lexLt_iff_count {G : TUGame U} {x y : U → ℝ} :
    LexLt G x y ↔ ∃ t : ℝ, excessCount G x t < excessCount G y t ∧
      ∀ s : ℝ, t < s → excessCount G x s = excessCount G y s := by
  simp only [LexLt, lex_lt_iff_countP (sortedExcess_pairwise G x) (sortedExcess_pairwise G y),
    countP_sortedExcess]

/-- The lexicographic order is asymmetric. -/
theorem lexLt_asymm {G : TUGame U} {x y : U → ℝ} (h₁ : LexLt G x y) : ¬ LexLt G y x := by
  intro h₂
  obtain ⟨t₁, h₁, e₁⟩ := lexLt_iff_count.1 h₁
  obtain ⟨t₂, h₂, e₂⟩ := lexLt_iff_count.1 h₂
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · have := e₁ t₂ h
    omega
  · omega
  · have := e₂ t₁ h
    omega

/-- The lexicographic order is irreflexive. -/
theorem lexLt_irrefl (G : TUGame U) (x : U → ℝ) : ¬ LexLt G x x :=
  fun h => lexLt_asymm h h

/-- The lexicographic order is transitive. -/
theorem lexLt_trans {G : TUGame U} {x y z : U → ℝ} (h₁ : LexLt G x y) (h₂ : LexLt G y z) :
    LexLt G x z := by
  obtain ⟨t₁, h₁, e₁⟩ := lexLt_iff_count.1 h₁
  obtain ⟨t₂, h₂, e₂⟩ := lexLt_iff_count.1 h₂
  rw [lexLt_iff_count]
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · refine ⟨t₂, ?_, fun s hs => (e₁ s (h.trans hs)).trans (e₂ s hs)⟩
    have := e₁ t₂ h
    omega
  · exact ⟨t₁, h₁.trans h₂, fun s hs => (e₁ s hs).trans (e₂ s hs)⟩
  · refine ⟨t₁, ?_, fun s hs => (e₁ s hs).trans (e₂ s (h.trans hs))⟩
    have := e₂ t₁ h
    omega

/-- **Key criterion.** If, above the level `t`, no coalition's excess at `y` exceeds its excess
at `x` (`e(S, y) ≥ t ⇒ e(S, y) ≤ e(S, x)`), and some coalition with `e(S, x) ≥ t` has
`e(S, y) < e(S, x)`, then `E(y)` is lexicographically less than `E(x)`. -/
theorem lexLt_of_subset {G : TUGame U} {x y : U → ℝ} {t : ℝ}
    (hsub : ∀ S, IsCoalition G.N S → t ≤ excess G S y → excess G S y ≤ excess G S x)
    (hw : ∃ S, IsCoalition G.N S ∧ t ≤ excess G S x ∧ excess G S y < excess G S x) :
    LexLt G y x := by
  classical
  obtain ⟨S, hS, htS, hlt⟩ := hw
  set W := (coalitions G.N).filter (fun S => t ≤ excess G S x ∧ excess G S y < excess G S x)
    with hW
  have hWne : W.Nonempty := ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, htS, hlt⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image W (fun S => excess G S x) hWne
  obtain ⟨hT₀C, htT₀, hltT₀⟩ := Finset.mem_filter.1 hT₀
  rw [lexLt_iff_count]
  refine ⟨excess G T₀ x, ?_, fun s hs => ?_⟩
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, le_rfl⟩, fun h => ?_⟩
      exact absurd (Finset.mem_filter.1 h).2 (not_le.2 hltT₀)
    · intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2 ⟨hRC, hR'.trans (hsub R (mem_coalitions.1 hRC) (htT₀.trans hR'))⟩
  · unfold excessCount
    congr 1
    apply Finset.filter_congr
    intro R hRC
    constructor
    · intro h
      exact h.trans (hsub R (mem_coalitions.1 hRC) (by linarith))
    · intro h
      by_contra hcon
      have hRW : R ∈ W := Finset.mem_filter.2 ⟨hRC, by linarith, by linarith [not_le.1 hcon]⟩
      have := hmax R hRW
      linarith

/-! ### Claim 14.3 m: `E(x)` is well defined; the cells `B_k(x)` -/

/-- **Claim** (O&R, §14.3.3, p. 286). `E(x)` is well defined: for every enumeration
`S₁, …, S_{2^|N|-1}` of the coalitions (each exactly once) with
`e(S_ℓ, x) ≥ e(S_{ℓ+1}, x)`, the vector `(e(S_ℓ, x))_ℓ` is `E(x)`, whatever the tie-breaking. -/
theorem claim_14_3_m (G : TUGame U) (x : U → ℝ) (L : List (Finset U))
    (hL : (L : Multiset (Finset U)) = (coalitions G.N).val)
    (hsort : L.Pairwise (fun S T => excess G T x ≤ excess G S x)) :
    L.map (fun S => excess G S x) = sortedExcess G x := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact List.pairwise_map.2 hsort
  · exact sortedExcess_pairwise G x
  · rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, hL, sortedExcess_coe]

/-- **Claim** (O&R, §14.3.3, p. 286). An ordering `S₁, …, S_{2^|N|-1}` of the coalitions with
nonincreasing excesses exists. -/
theorem claim_14_3_m_exists (G : TUGame U) (x : U → ℝ) :
    ∃ L : List (Finset U), (L : Multiset (Finset U)) = (coalitions G.N).val ∧
      L.Pairwise (fun S T => excess G T x ≤ excess G S x) := by
  refine ⟨(coalitions G.N).toList.mergeSort (fun S T => decide (excess G T x ≤ excess G S x)),
    ?_, ?_⟩
  · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Finset.coe_toList]
  · have h := List.pairwise_mergeSort (le := fun S T => decide (excess G T x ≤ excess G S x))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        linarith)
      (fun a b => by simpa using le_total _ _) (coalitions G.N).toList
    simpa using h

/-- **Definition** (O&R, §14.3.3, p. 286). The distinct excess levels `e₁(x) > e₂(x) > ⋯ > e_K(x)`
of the coalitions at `x`. -/
noncomputable def excessLevels (G : TUGame U) (x : U → ℝ) : List ℝ :=
  ((coalitions G.N).image (fun S => excess G S x)).sort (· ≥ ·)

/-- **Claim 14.3 m** (O&R, p. 286): `e₁(x) > e₂(x) > ⋯ > e_K(x)`. -/
theorem excessLevels_pairwise (G : TUGame U) (x : U → ℝ) :
    (excessLevels G x).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

/-- The excess levels are the excesses of coalitions. -/
theorem mem_excessLevels {G : TUGame U} {x : U → ℝ} {r : ℝ} :
    r ∈ excessLevels G x ↔ ∃ S, IsCoalition G.N S ∧ excess G S x = r := by
  simp only [excessLevels, Finset.mem_sort, Finset.mem_image, mem_coalitions]

/-- **Definition** (O&R, §14.3.3, p. 286). The cell of the level `r`: the coalitions with excess
`r` at `x` (so `B_k(x) = excessCell G x (eₖ(x))`). -/
noncomputable def excessCell (G : TUGame U) (x : U → ℝ) (r : ℝ) : Finset (Finset U) :=
  (coalitions G.N).filter (fun S => excess G S x = r)

/-- **Claim 14.3 m** (O&R, p. 286): the cells `B₁(x), …, B_K(x)` partition the coalitions: every
coalition lies in the cell of exactly one level. -/
theorem claim_14_3_m_cells (G : TUGame U) (x : U → ℝ) {S : Finset U} (hS : IsCoalition G.N S) :
    ∃! r, r ∈ excessLevels G x ∧ S ∈ excessCell G x r := by
  refine ⟨excess G S x, ⟨mem_excessLevels.2 ⟨S, hS, rfl⟩,
    Finset.mem_filter.2 ⟨mem_coalitions.2 hS, rfl⟩⟩, fun r ⟨_, hr⟩ => ?_⟩
  exact (Finset.mem_filter.1 hr).2.symm

/-- **Claim 14.3 m** (O&R, p. 286): every cell is nonempty. -/
theorem excessCell_nonempty {G : TUGame U} {x : U → ℝ} {r : ℝ} (hr : r ∈ excessLevels G x) :
    (excessCell G x r).Nonempty := by
  obtain ⟨S, hS, rfl⟩ := mem_excessLevels.1 hr
  exact ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, rfl⟩⟩

/-! ### Claim 14.3 n: lexicographic order via the cells -/

/-- The levels `eₖ(x)` with the cell sizes `|Bₖ(x)|`, `k = 1, …, K`. -/
noncomputable def excessProfile (G : TUGame U) (x : U → ℝ) : List (ℝ × ℕ) :=
  (excessLevels G x).map (fun r => (r, (excessCell G x r).card))

/-- The total size of the cells of levels `≥ t` in a list of (level, size) pairs. -/
noncomputable def profileCount (l : List (ℝ × ℕ)) (t : ℝ) : ℕ :=
  ((l.filter (fun q => decide (t ≤ q.1))).map Prod.snd).sum

/-- `profileCount` of a cons. -/
theorem profileCount_cons (p : ℝ × ℕ) (l : List (ℝ × ℕ)) (t : ℝ) :
    profileCount (p :: l) t = (if t ≤ p.1 then p.2 else 0) + profileCount l t := by
  by_cases h : t ≤ p.1 <;> simp [profileCount, h]

/-- `profileCount` vanishes above every level. -/
theorem profileCount_eq_zero {l : List (ℝ × ℕ)} {s : ℝ} (h : ∀ q ∈ l, q.1 < s) :
    profileCount l s = 0 := by
  unfold profileCount
  rw [List.filter_eq_nil_iff.2 (fun q hq => by simpa using h q hq)]
  rfl

/-- In a list with strictly decreasing levels headed by `p`, the tail has levels below `p.1`. -/
theorem profileCount_tail_eq_zero {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) {s : ℝ} (hs : p.1 ≤ s) :
    profileCount l s = 0 :=
  profileCount_eq_zero fun _ hq => lt_of_lt_of_le (List.rel_of_pairwise_cons hl hq) hs

/-- In a list with strictly decreasing levels headed by `p`, nothing lies above `p.1`. -/
theorem profileCount_head_eq_zero {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) {s : ℝ} (hs : p.1 < s) :
    profileCount (p :: l) s = 0 := by
  rw [profileCount_cons, profileCount_tail_eq_zero hl hs.le]
  simp [not_le.2 hs]

/-- At its own head level, a list with strictly decreasing levels counts exactly the head size. -/
theorem profileCount_head {p : ℝ × ℕ} {l : List (ℝ × ℕ)}
    (hl : (p :: l).Pairwise (fun p q => q.1 < p.1)) :
    profileCount (p :: l) p.1 = p.2 := by
  rw [profileCount_cons, profileCount_tail_eq_zero hl le_rfl]
  simp

/-- The book's second formulation of the lexicographic order (lists of levels with cell sizes,
compared by: smaller level, or equal level and smaller cell) in counting form. -/
theorem lex_profile_iff {l₁ l₂ : List (ℝ × ℕ)} (h₁ : l₁.Pairwise (fun p q => q.1 < p.1))
    (h₂ : l₂.Pairwise (fun p q => q.1 < p.1)) (p₁ : ∀ p ∈ l₁, 0 < p.2)
    (p₂ : ∀ p ∈ l₂, 0 < p.2) :
    List.Lex (fun p q : ℝ × ℕ => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) l₁ l₂ ↔
      ∃ t : ℝ, profileCount l₁ t < profileCount l₂ t ∧
        ∀ s : ℝ, t < s → profileCount l₁ s = profileCount l₂ s := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [profileCount]
    | cons q l₂' =>
      simp only [List.nil_lex_cons', true_iff]
      refine ⟨q.1, ?_, fun s hs => ?_⟩
      · rw [profileCount_head h₂]
        exact p₂ q List.mem_cons_self
      · rw [profileCount_head_eq_zero h₂ hs]
        rfl
  | cons p l₁' ih =>
    cases l₂ with
    | nil => simp [profileCount]
    | cons q l₂' =>
      rw [List.cons_lex_cons_iff, ih h₁.of_cons h₂.of_cons
        (fun r hr => p₁ r (List.mem_cons_of_mem _ hr))
        (fun r hr => p₂ r (List.mem_cons_of_mem _ hr))]
      constructor
      · rintro ((hlt | ⟨heq, hlt⟩) | ⟨rfl, t, ht, hts⟩)
        · refine ⟨q.1, ?_, fun s hs => ?_⟩
          · rw [profileCount_head_eq_zero h₁ hlt, profileCount_head h₂]
            exact p₂ q List.mem_cons_self
          · rw [profileCount_head_eq_zero h₁ (hlt.trans hs), profileCount_head_eq_zero h₂ hs]
        · refine ⟨p.1, ?_, fun s hs => ?_⟩
          · rw [profileCount_head h₁, heq, profileCount_head h₂]
            exact hlt
          · rw [profileCount_head_eq_zero h₁ hs, profileCount_head_eq_zero h₂ (heq ▸ hs)]
        · refine ⟨t, ?_, fun s hs => ?_⟩
          · rw [profileCount_cons, profileCount_cons]
            omega
          · rw [profileCount_cons, profileCount_cons, hts s hs]
      · rintro ⟨t, ht, hts⟩
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · have hpq : p = q := Prod.ext h h'
            subst hpq
            refine Or.inr ⟨rfl, t, ?_, fun s hs => ?_⟩
            · rw [profileCount_cons, profileCount_cons] at ht
              omega
            · have h2 := hts s hs
              rw [profileCount_cons, profileCount_cons] at h2
              omega
          · exfalso
            rcases lt_trichotomy t p.1 with htp | rfl | htp
            · have h2 := hts p.1 htp
              rw [profileCount_head h₁, h, profileCount_head h₂] at h2
              omega
            · rw [profileCount_head h₁, h, profileCount_head h₂] at ht
              omega
            · rw [profileCount_head_eq_zero h₂ (h ▸ htp)] at ht
              omega
        · exfalso
          rcases lt_or_ge t p.1 with htp | htp
          · have h2 := hts p.1 htp
            rw [profileCount_head h₁, profileCount_head_eq_zero h₂ h] at h2
            exact (p₁ p List.mem_cons_self).ne' h2
          · rw [profileCount_head_eq_zero h₂ (lt_of_lt_of_le h htp)] at ht
            omega

/-- The profile lists strictly decreasing levels. -/
theorem excessProfile_pairwise (G : TUGame U) (x : U → ℝ) :
    (excessProfile G x).Pairwise (fun p q => q.1 < p.1) :=
  List.pairwise_map.2 (excessLevels_pairwise G x)

/-- The profile lists nonempty cells. -/
theorem excessProfile_pos {G : TUGame U} {x : U → ℝ} :
    ∀ p ∈ excessProfile G x, 0 < p.2 := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  exact Finset.card_pos.2 (excessCell_nonempty hr)

/-- Counting coalitions through the profile. -/
theorem profileCount_excessProfile (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    profileCount (excessProfile G x) t = excessCount G x t := by
  classical
  unfold profileCount excessProfile excessLevels excessCount
  rw [List.filter_map, List.map_map,
    ← List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
    Finset.sort_toFinset]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S => excess G S x)
    (t := ((coalitions G.N).image (fun S => excess G S x)).filter (fun r => decide (t ≤ r)))]
  · apply Finset.sum_congr rfl
    intro r hr
    simp only [Finset.mem_filter, Function.comp_apply, decide_eq_true_eq] at hr
    simp only [Function.comp_apply, excessCell, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro S _
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact hr.2
    · intro h
      exact h.2
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS
    simp only [Finset.coe_filter, Finset.mem_image, decide_eq_true_eq, Set.mem_ofPred_eq]
    exact ⟨⟨S, hS.1, rfl⟩, hS.2⟩

/-- **Claim** (O&R, §14.3.3, p. 286). The two formulations of "`E(x)` is lexicographically less
than `E(y)`" agree: the first differing coordinate of `E(x)` is smaller iff, comparing the levels
`eₖ` with their cell sizes `|Bₖ|` in order, at the first difference either
`e_{k*}(x) < e_{k*}(y)`, or `e_{k*}(x) = e_{k*}(y)` and `|B_{k*}(x)| < |B_{k*}(y)|`. -/
theorem claim_14_3_n (G : TUGame U) (x y : U → ℝ) :
    LexLt G x y ↔ List.Lex (fun p q : ℝ × ℕ => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))
      (excessProfile G x) (excessProfile G y) := by
  rw [lexLt_iff_count, lex_profile_iff (excessProfile_pairwise G x) (excessProfile_pairwise G y)
    excessProfile_pos excessProfile_pos]
  simp only [profileCount_excessProfile]

/-! ### Coordinates of `E(x)` (for Section 14.3.3's existence and uniqueness results) -/

/-- The `k`-th coordinate `E_{k+1}(x)` of `E(x)` (0-indexed; `0` beyond the length). -/
noncomputable def excessCoord (G : TUGame U) (x : U → ℝ) (k : ℕ) : ℝ :=
  (sortedExcess G x).getD k 0

/-- Lexicographic order of lists of equal length via indices. -/
theorem lex_iff_exists_index {a b : List ℝ} (hab : a.length = b.length) :
    List.Lex (· < ·) a b ↔ ∃ k < a.length, (∀ l < k, a.getD l 0 = b.getD l 0) ∧
      a.getD k 0 < b.getD k 0 := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp
    | cons d b' => simp at hab
  | cons c a' ih =>
    cases b with
    | nil => simp at hab
    | cons d b' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hab
      rw [List.cons_lex_cons_iff, ih hab]
      constructor
      · rintro (h | ⟨rfl, k, hk, hl, hlt⟩)
        · exact ⟨0, by simp, fun l hl => absurd hl (Nat.not_lt_zero _), by simpa using h⟩
        · refine ⟨k + 1, by simpa using hk, fun l hl' => ?_, by simpa using hlt⟩
          cases l with
          | zero => rfl
          | succ l => simpa using hl l (by omega)
      · rintro ⟨k, hk, hl, hlt⟩
        cases k with
        | zero => exact Or.inl (by simpa using hlt)
        | succ k =>
          refine Or.inr ⟨by simpa using hl 0 (by omega), k, by simpa using hk,
            fun l hl' => by simpa using hl (l + 1) (by omega), by simpa using hlt⟩

/-- **Lexicographic order by coordinates.** `E(x)` is lexicographically less than `E(y)` iff at
some coordinate `k < 2^|N| - 1` they first differ and `E_k(x) < E_k(y)`. -/
theorem lexLt_iff_exists_index {G : TUGame U} {x y : U → ℝ} :
    LexLt G x y ↔ ∃ k < 2 ^ G.N.card - 1, (∀ l < k, excessCoord G x l = excessCoord G y l) ∧
      excessCoord G x k < excessCoord G y k := by
  rw [LexLt, lex_iff_exists_index (by rw [length_sortedExcess, length_sortedExcess]),
    length_sortedExcess]
  rfl

/-- Trichotomy for lists of equal length: neither lexicographically less means equal. -/
theorem eq_of_not_lex {a b : List ℝ} (hab : a.length = b.length)
    (h₁ : ¬ List.Lex (· < ·) a b) (h₂ : ¬ List.Lex (· < ·) b a) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons d b' => simp at hab
  | cons c a' ih =>
    cases b with
    | nil => simp at hab
    | cons d b' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hab
      rw [List.cons_lex_cons_iff] at h₁ h₂
      rcases lt_trichotomy c d with h | rfl | h
      · exact absurd (Or.inl h) h₁
      · rw [ih hab (fun h => h₁ (Or.inr ⟨rfl, h⟩)) (fun h => h₂ (Or.inr ⟨rfl, h⟩))]
      · exact absurd (Or.inl h) h₂

/-- If neither `E(x) <_lex E(y)` nor `E(y) <_lex E(x)`, then `E(x) = E(y)`. -/
theorem sortedExcess_eq_of_not_lexLt {G : TUGame U} {x y : U → ℝ} (h₁ : ¬ LexLt G x y)
    (h₂ : ¬ LexLt G y x) : sortedExcess G x = sortedExcess G y :=
  eq_of_not_lex (by rw [length_sortedExcess, length_sortedExcess]) h₁ h₂

/-! ### Convex combinations -/

/-- The excess is affine: `e(R, (x + y)/2) = (e(R, x) + e(R, y))/2`. -/
theorem excess_midpoint (G : TUGame U) (R : Finset U) (x y : U → ℝ) :
    excess G R (fun i => (x i + y i) / 2) = (excess G R x + excess G R y) / 2 := by
  unfold excess
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

/-- The midpoint of two imputations is an imputation. -/
theorem midpoint_mem_imputations {G : TUGame U} {x y : U → ℝ} (hx : x ∈ imputations G)
    (hy : y ∈ imputations G) : (fun i => (x i + y i) / 2) ∈ imputations G := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hx.1, hy.1]
    ring
  · have h1 := hx.2 i hi
    have h2 := hy.2 i hi
    dsimp only
    linarith

/-- Equal sorted excess vectors have equal counts. -/
theorem excessCount_eq_of_sortedExcess_eq {G : TUGame U} {x y : U → ℝ}
    (hE : sortedExcess G x = sortedExcess G y) (t : ℝ) :
    excessCount G x t = excessCount G y t := by
  rw [← countP_sortedExcess, hE, countP_sortedExcess]

/-- **Midpoint step** (O&R, proof of Proposition 288.4, p. 289). If `E(x) = E(y)` but some
coalition has different excesses at `x` and `y`, then `E((x + y)/2)` is lexicographically less
than `E(x)`. -/
theorem lexLt_midpoint {G : TUGame U} {x y : U → ℝ} (hE : sortedExcess G x = sortedExcess G y)
    (hS : ∃ S, IsCoalition G.N S ∧ excess G S x ≠ excess G S y) :
    LexLt G (fun i => (x i + y i) / 2) x := by
  classical
  obtain ⟨S, hSc, hSne⟩ := hS
  set D := (coalitions G.N).filter (fun S => excess G S x ≠ excess G S y) with hD
  have hDne : D.Nonempty := ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hSc, hSne⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image D
    (fun S => max (excess G S x) (excess G S y)) hDne
  obtain ⟨hT₀C, hT₀ne⟩ := Finset.mem_filter.1 hT₀
  set m := max (excess G T₀ x) (excess G T₀ y) with hm
  have hsame : ∀ R ∈ coalitions G.N, m ≤ excess G R (fun i => (x i + y i) / 2) →
      excess G R x = excess G R y := by
    intro R hR h
    by_contra hne
    have h1 := hmax R (Finset.mem_filter.2 ⟨hR, hne⟩)
    have h2 := le_max_left (excess G R x) (excess G R y)
    have h3 := le_max_right (excess G R x) (excess G R y)
    rw [excess_midpoint] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> linarith
  rw [lexLt_iff_count]
  refine ⟨m, ?_, fun s hs => ?_⟩
  · have hzx : (coalitions G.N).filter (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) ⊆
        (coalitions G.N).filter (fun R => m ≤ excess G R x) := by
      intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      have h' := hsame R hRC hR'
      rw [excess_midpoint, h'] at hR'
      exact Finset.mem_filter.2 ⟨hRC, by rw [h']; linarith⟩
    have hzy : (coalitions G.N).filter (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) ⊆
        (coalitions G.N).filter (fun R => m ≤ excess G R y) := by
      intro R hR
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      have h' := hsame R hRC hR'
      rw [excess_midpoint, h'] at hR'
      exact Finset.mem_filter.2 ⟨hRC, by linarith⟩
    have hT₀z : T₀ ∉ (coalitions G.N).filter
        (fun R => m ≤ excess G R (fun i => (x i + y i) / 2)) :=
      fun h => hT₀ne (hsame T₀ hT₀C (Finset.mem_filter.1 h).2)
    rcases max_choice (excess G T₀ x) (excess G T₀ y) with h | h
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hzx]
      exact ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, by rw [hm, h]⟩, hT₀z⟩
    · rw [excessCount_eq_of_sortedExcess_eq hE m]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hzy]
      exact ⟨T₀, Finset.mem_filter.2 ⟨hT₀C, by rw [hm, h]⟩, hT₀z⟩
  · unfold excessCount
    congr 1
    apply Finset.filter_congr
    intro R hR
    rw [excess_midpoint]
    by_cases hR' : excess G R x = excess G R y
    · rw [hR']
      constructor <;> intro h <;> linarith
    · have h1 := hmax R (Finset.mem_filter.2 ⟨hR, hR'⟩)
      have h2 := le_max_left (excess G R x) (excess G R y)
      have h3 := le_max_right (excess G R x) (excess G R y)
      constructor <;> intro h <;> linarith

/-! ### Lemma 286.2 -/

/-- **Lemma 286.2** (O&R, p. 286). The nucleolus (Definition 286.1) is the set of imputations
`x` for which `E(x)` is lexicographically minimal. The second half of the book's proof has a non
sequitur (correction): here the objection is built on a coalition `S` maximising `e(S, x)` among
those with `e(S, y) < e(S, x)`. -/
theorem lemma_286_2 (G : TUGame U) : nucleolus G = {x | IsLexMin G x} := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hnuc⟩
    refine ⟨hx, fun y hy hlt => ?_⟩
    have hD : ∃ S, IsCoalition G.N S ∧ excess G S y < excess G S x := by
      by_contra hno
      obtain ⟨t, ht, -⟩ := lexLt_iff_count.1 hlt
      refine absurd ht (not_lt.2 (Finset.card_le_card fun R hR => ?_))
      obtain ⟨hRC, hR'⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2
        ⟨hRC, hR'.trans (not_lt.1 fun h => hno ⟨R, mem_coalitions.1 hRC, h⟩)⟩
    obtain ⟨S, hS, hSlt⟩ := hD
    obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image
      ((coalitions G.N).filter (fun S => excess G S y < excess G S x)) (fun S => excess G S x)
      ⟨S, Finset.mem_filter.2 ⟨mem_coalitions.2 hS, hSlt⟩⟩
    obtain ⟨hS₀C, hS₀lt⟩ := Finset.mem_filter.1 hS₀
    have hI : ∀ T, IsCoalition G.N T → excess G T x < excess G T y →
        excess G T y ≤ excess G S₀ x := by
      intro T hT hTlt
      by_contra hcon
      have hsub : ∀ R, IsCoalition G.N R → excess G T y ≤ excess G R x →
          excess G R x ≤ excess G R y := by
        intro R hR hRt
        by_contra h2
        have := hmax R (Finset.mem_filter.2 ⟨mem_coalitions.2 hR, not_le.1 h2⟩)
        linarith [not_le.1 hcon]
      exact lexLt_asymm hlt (lexLt_of_subset hsub ⟨T, hT, le_rfl, hTlt⟩)
    obtain ⟨T, hT, hTx, hTS⟩ := hnuc S₀ (fun i => (x i + y i) / 2)
      ⟨mem_coalitions.1 hS₀C, midpoint_mem_imputations hx hy, by rw [excess_midpoint]; linarith⟩
    rw [excess_midpoint] at hTx hTS
    have := hI T hT (by linarith)
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun S y ⟨hS, hy, hSlt⟩ => ?_⟩
    by_contra hno
    refine hmin y hy (lexLt_of_subset (t := excess G S x) (fun R hR hRt => ?_)
      ⟨S, hS, le_rfl, hSlt⟩)
    by_contra h2
    exact hno ⟨R, hR, not_le.1 h2, hRt⟩

/-- Membership form of Lemma 286.2. -/
theorem mem_nucleolus_iff {G : TUGame U} {x : U → ℝ} : x ∈ nucleolus G ↔ IsLexMin G x := by
  rw [lemma_286_2]
  rfl

/-! ### Lemma 287.1 -/

/-- Transferring `ε` from `j` to `i` (the profile `x + ε 1_{i} - ε 1_{j}` of the proof of
Lemma 287.1) lowers the excess of coalitions containing `i` and raises that of coalitions
containing `j` (each by `ε`). -/
theorem excess_shift [DecidableEq U] (G : TUGame U) (x : U → ℝ) (i j : U) (ε : ℝ)
    (S : Finset U) :
    excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) =
      excess G S x - (if i ∈ S then ε else 0) + (if j ∈ S then ε else 0) := by
  simp only [excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

/-- **Lemma 287.1, proof** (O&R, p. 287), corrected sign facts: for `ε > 0` and
`y = x + ε 1_{i} - ε 1_{j}` (`i ≠ j`), `e(S, y) < e(S, x)` iff `S` contains `i` but not `j`
(the book has this reversed). -/
theorem lemma_287_1_excess_lt_iff [DecidableEq U] (G : TUGame U) (x : U → ℝ) {i j : U}
    {ε : ℝ} (hε : 0 < ε) (S : Finset U) :
    excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) <
      excess G S x ↔ i ∈ S ∧ j ∉ S := by
  rw [excess_shift]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_false, and_true,
      iff_false, iff_true, not_lt] <;> linarith

/-- **Lemma 287.1, proof** (O&R, p. 287), corrected sign facts: for `ε > 0` and
`y = x + ε 1_{i} - ε 1_{j}`, `e(S, y) > e(S, x)` iff `S` contains `j` but not `i`. -/
theorem lemma_287_1_excess_gt_iff [DecidableEq U] (G : TUGame U) (x : U → ℝ) {i j : U}
    {ε : ℝ} (hε : 0 < ε) (S : Finset U) :
    excess G S x <
      excess G S (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) ↔
      j ∈ S ∧ i ∉ S := by
  rw [excess_shift]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_false, and_true,
      iff_false, iff_true, not_lt] <;> linarith

/-- **Lemma 287.1, proof** (O&R, p. 287). If `s_ij(x) > s_ji(x)` and
`0 < ε < s_ij(x) - s_ji(x)`, then for `y = x + ε 1_{i} - ε 1_{j}` the vector `E(y)` is
lexicographically less than `E(x)`. -/
theorem lemma_287_1_lexLt [DecidableEq U] {G : TUGame U} {x : U → ℝ} {i j : U} (hi : i ∈ G.N)
    (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (hε' : ε < maxExcess G i j x - maxExcess G j i x) :
    LexLt G (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) x := by
  obtain ⟨S, hS, hiS, hjS, hSe⟩ := exists_maxExcess_eq x hi hij
  refine lexLt_of_subset (t := maxExcess G i j x) (fun T hT hTt => ?_) ⟨S, hS, hSe.ge, ?_⟩
  · rw [excess_shift] at hTt ⊢
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T <;> simp only [hiT, hjT, ↓reduceIte] <;> linarith
    · by_cases hjT : j ∈ T
      · have := le_maxExcess (x := x) hT hjT hiT
        simp only [hiT, hjT, ↓reduceIte] at hTt
        linarith
      · simp only [hiT, hjT, ↓reduceIte]
        linarith
  · rw [excess_shift]
    simp only [hiS, hjS, ↓reduceIte]
    linarith

/-- **Lemma 287.1** (O&R, p. 287). The nucleolus is a subset of the kernel. As in the book: if
`x` is not in the kernel, some `i ≠ j` have `s_ij(x) > s_ji(x)` and `xⱼ > v({j})`; moving a small
`ε` from `j` to `i` gives an imputation `y` with `E(y)` lexicographically less than `E(x)`
(`lemma_287_1_lexLt`), so `x` is not in the nucleolus by Lemma 286.2. -/
theorem lemma_287_1 (G : TUGame U) : nucleolus G ⊆ kernel G := by
  classical
  intro x hx
  by_contra hk
  obtain ⟨i, hi, j, hj, hij, hlt, hv⟩ := (not_mem_kernel_iff hx.1).1 hk
  set ε := min (x j - G.v {j}) ((maxExcess G i j x - maxExcess G j i x) / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεj : ε ≤ x j - G.v {j} := min_le_left _ _
  have hε' : ε < maxExcess G i j x - maxExcess G j i x :=
    (min_le_right _ _).trans_lt (by linarith)
  have hy : (fun k => x k + (if k = i then ε else 0) - (if k = j then ε else 0)) ∈
      imputations G := by
    refine ⟨?_, fun k hk => ?_⟩
    · have h := excess_shift G x i j ε G.N
      simp only [hi, hj, ↓reduceIte, excess] at h
      have h1 := hx.1.1
      linarith
    · have h0 := hx.1.2 k hk
      dsimp only
      split_ifs with h1 h2 h3
      · exact absurd (h1.symm.trans h2) hij
      · linarith
      · subst h3
        linarith
      · linarith
  have hmin : IsLexMin G x := mem_nucleolus_iff.1 hx
  exact hmin.2 _ hy (lemma_287_1_lexLt hi hij hε hε')

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence and uniqueness of the nucleolus (O&R, §14.3.3, pp. 288–289)

* **Equation (288.2)** (p. 288): the `k`-th coordinate of `E(x)` is
  `E_k(x) = min_{T ∈ C^{k-1}} max_{S ∈ C \ T} e(S, x)`, the minimum over collections `T` of
  `k - 1` coalitions (`eq_288_2`, with `maxExcessOutside`; coordinates are 0-indexed, so
  `excessCoord G x k` is the book's `E_{k+1}(x)` and `T` ranges over collections of `k`
  coalitions). The two halves are `eq_288_2_le` (every `C \ T` contains a coalition with excess
  `≥ E_k(x)`) and `eq_288_2_attained` (some `T` leaves only excesses `≤ E_k(x)`). Hence every
  coordinate `E_k` is continuous (`continuous_excessCoord`).
* **Proposition 288.1** (p. 288): if the game has imputations, its nucleolus is nonempty
  (`proposition_288_1`; `proposition_288_1_cohesive` under the chapter's standing cohesiveness
  assumption). The book's nested argmins `X₁ ⊇ X₂ ⊇ ⋯` are `nestedArgmin`, taken inside the
  compact slice `imputationSlice` of imputations vanishing off `N` (profiles are unconstrained
  off `N`, so the set of imputations itself is compact only on `N`): each is nonempty and
  compact (`nestedArgmin_isCompact_nonempty`), and the last one consists of lexicographic
  minimisers: it is the nucleolus within the slice (`nestedArgmin_subset_nucleolus`,
  `nestedArgmin_eq_nucleolus_inter`).
* **Corollary 288.3** (p. 288): the bargaining set and the kernel are then nonempty
  (`corollary_288_3`).
* **Proposition 288.4** (pp. 288–289): the nucleolus is a singleton: any two of its points agree
  on `N` (`proposition_288_4`, `nucleolus_eq_on_N`), and when `N` is the whole player type it is
  literally a singleton (`proposition_288_4_univ`).
* **Claim 14.3 o** (p. 288): the kernel may contain many imputations: the kernel of the market of
  Exercise 283.1 is infinite (`claim_14_3_o`).

Correction (E4): the book states Proposition 288.1, Corollary 288.3 and Proposition 288.4 for
"any" game; they need the set of imputations to be nonempty (guaranteed by the chapter's
standing cohesiveness assumption). Without it all three fail
(`proposition_288_1_printed_false`, `corollary_288_3_printed_false`,
`proposition_288_4_printed_false`: the game `nucexEmptyGame` on two players with
`v({1}) = v({2}) = v(N) = 1` has no imputations).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Order statistics of a nonincreasing list -/

/-- In a nonincreasing list, at least `k + 1` entries are `≥` the `k`-th one (0-indexed). -/
theorem nucex_countP_ge_getD {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) {k : ℕ}
    (hk : k < l.length) : k + 1 ≤ l.countP (fun r => decide (l.getD k 0 ≤ r)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons c l' ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      rw [List.getD_cons_zero, List.countP_cons]
      simp
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < l'.length := by omega
      have h := ih hl.2 hk'
      have hget : l'.getD k 0 = l'[k] := by simp [List.getD_eq_getElem?_getD, hk']
      have hle : l'.getD k 0 ≤ c := by
        rw [hget]
        exact hl.1 _ (List.getElem_mem hk')
      rw [List.getD_cons_succ, List.countP_cons]
      simp only [hle, decide_true, ↓reduceIte]
      omega

/-- In a nonincreasing list, at most `k` entries are `>` the `k`-th one (0-indexed). -/
theorem nucex_countP_gt_getD {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) {k : ℕ}
    (hk : k < l.length) : l.countP (fun r => decide (l.getD k 0 < r)) ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons c l' ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      rw [List.getD_cons_zero, List.countP_cons]
      have h0 : l'.countP (fun r => decide (c < r)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simpa using hl.1 a ha
      simp [h0]
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < l'.length := by omega
      have h := ih hl.2 hk'
      rw [List.getD_cons_succ, List.countP_cons]
      split_ifs <;> omega

/-- Counting the entries `> t` of `E(x)`. -/
theorem nucex_countP_lt_sortedExcess (G : TUGame U) (x : U → ℝ) (t : ℝ) :
    (sortedExcess G x).countP (fun r => decide (t < r)) =
      ((coalitions G.N).filter (fun S => t < excess G S x)).card := by
  rw [← Multiset.coe_countP, sortedExcess_coe, Multiset.countP_map]
  rfl

/-! ### Equation (288.2) -/

/-- **Equation (288.2)** (O&R, p. 288), the inner maximum: `max_{S ∈ C \ T} e(S, x)` for a
collection `T` of coalitions (`0` if `T` contains every coalition). -/
noncomputable def maxExcessOutside [DecidableEq U] (G : TUGame U) (x : U → ℝ)
    (T : Finset (Finset U)) : ℝ :=
  if h : (coalitions G.N \ T).Nonempty then (coalitions G.N \ T).sup' h (fun S => excess G S x)
  else 0

/-- **Equation (288.2)** (O&R, p. 288), first half: for every collection `T` of `k` coalitions,
some coalition outside `T` has excess at least `E_{k+1}(x)` (0-indexed `excessCoord G x k`). -/
theorem eq_288_2_le [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) {T : Finset (Finset U)}
    (hT : T ∈ (coalitions G.N).powersetCard k) :
    ∃ S ∈ coalitions G.N \ T, excessCoord G x k ≤ excess G S x := by
  have hl : k < (sortedExcess G x).length := by rw [length_sortedExcess]; exact hk
  have hc := nucex_countP_ge_getD (sortedExcess_pairwise G x) hl
  rw [countP_sortedExcess] at hc
  have hc' : k + 1 ≤ ((coalitions G.N).filter
      (fun S => excessCoord G x k ≤ excess G S x)).card := hc
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨S, hS, hST⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (coalitions G.N).filter (fun S => excessCoord G x k ≤ excess G S x))
    (by rw [hT.2]; omega)
  obtain ⟨hSC, hSle⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_sdiff.2 ⟨hSC, hST⟩, hSle⟩

/-- **Equation (288.2)** (O&R, p. 288), second half: some collection `T` of `k` coalitions
leaves only coalitions with excess at most `E_{k+1}(x)` (0-indexed `excessCoord G x k`). -/
theorem eq_288_2_attained [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) :
    ∃ T ∈ (coalitions G.N).powersetCard k, ∀ S ∈ coalitions G.N \ T,
      excess G S x ≤ excessCoord G x k := by
  have hl : k < (sortedExcess G x).length := by rw [length_sortedExcess]; exact hk
  have hc := nucex_countP_gt_getD (sortedExcess_pairwise G x) hl
  rw [nucex_countP_lt_sortedExcess] at hc
  have hc' : ((coalitions G.N).filter (fun S => excessCoord G x k < excess G S x)).card ≤ k :=
    hc
  have hkC : k ≤ (coalitions G.N).card := by rw [card_coalitions]; omega
  obtain ⟨T, hHT, hTC, hTk⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) hc' hkC
  refine ⟨T, Finset.mem_powersetCard.2 ⟨hTC, hTk⟩, fun S hS => ?_⟩
  obtain ⟨hSC, hST⟩ := Finset.mem_sdiff.1 hS
  by_contra hlt
  exact hST (hHT (Finset.mem_filter.2 ⟨hSC, not_le.1 hlt⟩))

/-- **Equation (288.2)** (O&R, p. 288). The `(k+1)`-th coordinate of `E(x)` (0-indexed
`excessCoord G x k`) is `min_{T ∈ C^k} max_{S ∈ C \ T} e(S, x)`, the minimum over all
collections `T` of `k` coalitions (`C^0 = {∅}`). -/
theorem eq_288_2 [DecidableEq U] (G : TUGame U) (x : U → ℝ) {k : ℕ}
    (hk : k < 2 ^ G.N.card - 1) :
    excessCoord G x k = ((coalitions G.N).powersetCard k).inf'
      (Finset.powersetCard_nonempty.2 (by rw [card_coalitions]; omega))
      (fun T => maxExcessOutside G x T) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro T hT
    obtain ⟨S, hS, hle⟩ := eq_288_2_le G x hk hT
    have hne : (coalitions G.N \ T).Nonempty := ⟨S, hS⟩
    simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact hle.trans (Finset.le_sup' (fun S => excess G S x) hS)
  · obtain ⟨T, hT, hmax⟩ := eq_288_2_attained G x hk
    refine (Finset.inf'_le _ hT).trans ?_
    by_cases hne : (coalitions G.N \ T).Nonempty
    · simp only [maxExcessOutside, hne, ↓reduceDIte]
      exact Finset.sup'_le hne _ hmax
    · obtain ⟨S, hS, -⟩ := eq_288_2_le G x hk hT
      exact absurd ⟨S, hS⟩ hne

/-- The excess of a coalition is continuous in the payoff profile. -/
theorem continuous_excess (G : TUGame U) (S : Finset U) :
    Continuous (fun x : U → ℝ => excess G S x) := by
  unfold excess
  exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

/-- **Proposition 288.1** (O&R, p. 288), first step of the proof: each coordinate `E_k` of the
sorted excess vector is continuous (by (288.2), a minimum of maxima of continuous functions). -/
theorem continuous_excessCoord (G : TUGame U) {k : ℕ} (hk : k < 2 ^ G.N.card - 1) :
    Continuous (fun x => excessCoord G x k) := by
  classical
  rw [show (fun x => excessCoord G x k) = _ from funext fun x => eq_288_2 G x hk]
  refine Continuous.finset_inf'_apply (f := fun T x => maxExcessOutside G x T) _ ?_
  intro T _
  by_cases hne : (coalitions G.N \ T).Nonempty
  · simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact Continuous.finset_sup'_apply (f := fun S x => excess G S x) hne
      fun S _ => continuous_excess G S
  · simp only [maxExcessOutside, hne, ↓reduceDIte]
    exact continuous_const

/-! ### Proposition 288.1: existence -/

/-- The imputations vanishing off `N`: a compact set (`isCompact_imputationSlice`) meeting every
class of imputations that agree on `N`. -/
def imputationSlice (G : TUGame U) : Set (U → ℝ) :=
  {x | x ∈ imputations G ∧ ∀ i, i ∉ G.N → x i = 0}

/-- The slice of imputations vanishing off `N` is compact (closed and inside a product of
compact intervals). -/
theorem isCompact_imputationSlice (G : TUGame U) : IsCompact (imputationSlice G) := by
  classical
  let B : U → Set ℝ := fun i =>
    if i ∈ G.N then Set.Icc (G.v {i}) (G.v {i} + (G.v G.N - ∑ j ∈ G.N, G.v {j})) else {0}
  have hB : IsCompact (Set.univ.pi B) := isCompact_univ_pi fun i => by
    by_cases hi : i ∈ G.N
    · simp only [B, hi, ↓reduceIte]
      exact isCompact_Icc
    · simp only [B, hi, ↓reduceIte]
      exact isCompact_singleton
  refine hB.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : U → ℝ | ∑ i ∈ G.N, x i = G.v G.N} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have h2 : IsClosed {x : U → ℝ | ∀ i ∈ G.N, G.v {i} ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i)
    have h3 : IsClosed {x : U → ℝ | ∀ i, i ∉ G.N → x i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have heq : imputationSlice G = ({x : U → ℝ | ∑ i ∈ G.N, x i = G.v G.N} ∩
        {x | ∀ i ∈ G.N, G.v {i} ≤ x i}) ∩ {x | ∀ i, i ∉ G.N → x i = 0} := by
      ext x
      simp [imputationSlice, imputations]
    rw [heq]
    exact (h1.inter h2).inter h3
  · intro x hx
    rw [Set.mem_univ_pi]
    intro i
    by_cases hi : i ∈ G.N
    · simp only [B, hi, ↓reduceIte, Set.mem_Icc]
      refine ⟨hx.1.2 i hi, ?_⟩
      have h := Finset.single_le_sum (f := fun j => x j - G.v {j})
        (fun j hj => sub_nonneg.2 (hx.1.2 j hj)) hi
      rw [Finset.sum_sub_distrib, hx.1.1] at h
      linarith
    · simp only [B, hi, ↓reduceIte, Set.mem_singleton_iff]
      exact hx.2 i hi

/-- The excess of a coalition `S ⊆ N` does not depend on payoffs off `N`. -/
theorem excess_indicator (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) (y : U → ℝ) :
    excess G S ((↑G.N : Set U).indicator y) = excess G S y := by
  unfold excess
  congr 1
  exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.2 (hS hi)) y

/-- `E(x)` depends only on the excesses of the coalitions. -/
theorem sortedExcess_congr {G : TUGame U} {x y : U → ℝ}
    (h : ∀ S, IsCoalition G.N S → excess G S x = excess G S y) :
    sortedExcess G x = sortedExcess G y := by
  unfold sortedExcess
  congr 1
  exact Multiset.map_congr rfl fun S hS => h S (mem_coalitions.1 hS)

/-- Setting the payoffs off `N` to zero maps imputations into the slice. -/
theorem indicator_mem_imputationSlice {G : TUGame U} {y : U → ℝ} (hy : y ∈ imputations G) :
    (↑G.N : Set U).indicator y ∈ imputationSlice G := by
  refine ⟨⟨?_, fun i hi => ?_⟩, fun i hi => Set.indicator_of_notMem (by simpa using hi) y⟩
  · rw [← hy.1]
    exact Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.2 hi) y
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 hi)]
    exact hy.2 i hi

/-- **Proposition 288.1** (O&R, p. 288), the sets of the proof: `X₀` is the slice of imputations
vanishing off `N`, and `X_{k+1} = argmin_{x ∈ X_k} E_{k+1}(x)` (0-indexed: the minimisers over
`X_k` of `excessCoord · k`). -/
def nestedArgmin (G : TUGame U) : ℕ → Set (U → ℝ)
  | 0 => imputationSlice G
  | k + 1 => {x | x ∈ nestedArgmin G k ∧
      ∀ y ∈ nestedArgmin G k, excessCoord G x k ≤ excessCoord G y k}

/-- The nested argmins decrease. -/
theorem nestedArgmin_antitone (G : TUGame U) : Antitone (nestedArgmin G) :=
  antitone_nat_of_succ_le fun _ _ hy => hy.1

/-- **Proposition 288.1** (O&R, p. 288), the induction of the proof: if there are imputations,
each `X_k` (`k ≤ 2^|N| - 1`) is nonempty and compact. -/
theorem nestedArgmin_isCompact_nonempty {G : TUGame U} (hX : (imputations G).Nonempty) {k : ℕ}
    (hk : k ≤ 2 ^ G.N.card - 1) :
    IsCompact (nestedArgmin G k) ∧ (nestedArgmin G k).Nonempty := by
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := hX
    exact ⟨isCompact_imputationSlice G, _, indicator_mem_imputationSlice hy⟩
  | succ k ih =>
    obtain ⟨hc, hne⟩ := ih (by omega)
    have hcont := continuous_excessCoord G (k := k) (by omega)
    have heq : nestedArgmin G (k + 1) = nestedArgmin G k ∩
        ⋂ y ∈ nestedArgmin G k, {x | excessCoord G x k ≤ excessCoord G y k} := by
      ext x
      simp [nestedArgmin]
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hc.inter_right (isClosed_biInter fun y _ => isClosed_le hcont continuous_const)
    · obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
      exact ⟨x, hx, fun y hy => isMinOn_iff.1 hmin y hy⟩

/-- **Proposition 288.1** (O&R, p. 288), last step of the proof: `X_{2^|N| - 1}` consists of
lexicographic minimisers of `E` over the imputations. -/
theorem isLexMin_of_mem_nestedArgmin {G : TUGame U} {x : U → ℝ}
    (hx : x ∈ nestedArgmin G (2 ^ G.N.card - 1)) : IsLexMin G x := by
  have hanti := nestedArgmin_antitone G
  have hx0 : x ∈ imputations G := (hanti (Nat.zero_le _) hx).1
  refine ⟨hx0, fun y hy hlt => ?_⟩
  have hE : sortedExcess G ((↑G.N : Set U).indicator y) = sortedExcess G y :=
    sortedExcess_congr fun S hS => excess_indicator G hS.2 y
  have hlt' : LexLt G ((↑G.N : Set U).indicator y) x := by
    unfold LexLt
    rw [hE]
    exact hlt
  obtain ⟨k, hk, heq, hklt⟩ := lexLt_iff_exists_index.1 hlt'
  have hmem : ∀ l ≤ k, (↑G.N : Set U).indicator y ∈ nestedArgmin G l := by
    intro l hl
    induction l with
    | zero => exact indicator_mem_imputationSlice hy
    | succ l ih =>
      refine ⟨ih (by omega), fun z hz => ?_⟩
      have hxl : x ∈ nestedArgmin G (l + 1) := hanti (by omega) hx
      rw [heq l (by omega)]
      exact hxl.2 z hz
  have hxk : x ∈ nestedArgmin G (k + 1) := hanti (by omega) hx
  have := hxk.2 _ (hmem k le_rfl)
  linarith

/-- **Proposition 288.1** (O&R, p. 288): "`X_{2^|N| - 1}` is the nucleolus" — every point of the
last nested argmin is in the nucleolus. -/
theorem nestedArgmin_subset_nucleolus (G : TUGame U) :
    nestedArgmin G (2 ^ G.N.card - 1) ⊆ nucleolus G :=
  fun _ hx => mem_nucleolus_iff.2 (isLexMin_of_mem_nestedArgmin hx)

/-- Points of `X_k` share the coordinates `E_1, …, E_k` (0-indexed `l < k`). -/
theorem nestedArgmin_coord_eq {G : TUGame U} {k : ℕ} {y z : U → ℝ} (hy : y ∈ nestedArgmin G k)
    (hz : z ∈ nestedArgmin G k) {l : ℕ} (hl : l < k) : excessCoord G y l = excessCoord G z l := by
  have hanti := nestedArgmin_antitone G
  have hy' : y ∈ nestedArgmin G (l + 1) := hanti (by omega) hy
  have hz' : z ∈ nestedArgmin G (l + 1) := hanti (by omega) hz
  exact le_antisymm (hy'.2 z hz'.1) (hz'.2 y hy'.1)

/-- **Proposition 288.1** (O&R, p. 288): "`X_{2^|N| - 1}` is the nucleolus" — within the slice of
imputations vanishing off `N`, the last nested argmin is exactly the nucleolus. -/
theorem nestedArgmin_eq_nucleolus_inter (G : TUGame U) :
    nestedArgmin G (2 ^ G.N.card - 1) = nucleolus G ∩ imputationSlice G := by
  refine Set.Subset.antisymm (fun x hx => ⟨nestedArgmin_subset_nucleolus G hx,
    nestedArgmin_antitone G (Nat.zero_le _) hx⟩) ?_
  rintro x ⟨hxn, hxs⟩
  rw [mem_nucleolus_iff] at hxn
  have key : ∀ k ≤ 2 ^ G.N.card - 1, x ∈ nestedArgmin G k := by
    intro k hk
    induction k with
    | zero => exact hxs
    | succ k ih =>
      have hxk := ih (by omega)
      refine ⟨hxk, fun y hy => ?_⟩
      by_contra hlt
      have hyimp : y ∈ imputations G := (nestedArgmin_antitone G (Nat.zero_le _) hy).1
      refine hxn.2 y hyimp (lexLt_iff_exists_index.2 ⟨k, by omega, fun l hl => ?_, not_le.1 hlt⟩)
      exact nestedArgmin_coord_eq hy hxk hl
  exact key _ le_rfl

/-- **Proposition 288.1** (O&R, p. 288), corrected (E4): the nucleolus of a game with
transferable payoff that has imputations is nonempty. -/
theorem proposition_288_1 {G : TUGame U} (hX : (imputations G).Nonempty) :
    (nucleolus G).Nonempty := by
  obtain ⟨x, hx⟩ := (nestedArgmin_isCompact_nonempty hX le_rfl).2
  exact ⟨x, nestedArgmin_subset_nucleolus G hx⟩

/-- **Proposition 288.1** (O&R, p. 288), under the chapter's standing assumption: the nucleolus
of a cohesive game is nonempty. -/
theorem proposition_288_1_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    (nucleolus G).Nonempty :=
  proposition_288_1 (imputations_nonempty_of_cohesive hG)

/-! ### The printed statements fail without imputations (E4) -/

/-- A two-player game without imputations: `v({1}) = v({2}) = v(N) = 1`. -/
noncomputable def nucexEmptyGame : TUGame (Fin 2) where
  N := Finset.univ
  v S := if S = ∅ then 0 else 1
  v_empty := by simp

/-- The game `nucexEmptyGame` has no imputations (`v({1}) + v({2}) > v(N)`). -/
theorem nucexEmptyGame_imputations : imputations nucexEmptyGame = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs, hi⟩
  have h0 := hi 0 (Finset.mem_univ _)
  have h1 := hi 1 (Finset.mem_univ _)
  have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simp [nucexEmptyGame, Fin.sum_univ_two, hne] at hs h0 h1
  linarith

/-- **Proposition 288.1** (O&R, p. 288) as printed ("the nucleolus of any coalitional game with
transferable payoff is nonempty") is false: `nucexEmptyGame` has an empty nucleolus. -/
theorem proposition_288_1_printed_false :
    ¬ ∀ G : TUGame (Fin 2), (nucleolus G).Nonempty := by
  intro h
  obtain ⟨x, hx⟩ := h nucexEmptyGame
  have := nucleolus_subset_imputations _ hx
  rw [nucexEmptyGame_imputations] at this
  exact this

/-! ### Corollary 288.3 -/

/-- **Corollary 288.3** (O&R, p. 288), corrected (E4): if the game has imputations, its
bargaining set and its kernel are nonempty (nucleolus ⊆ kernel ⊆ bargaining set). -/
theorem corollary_288_3 {G : TUGame U} (hX : (imputations G).Nonempty) :
    (bargainingSet G).Nonempty ∧ (kernel G).Nonempty := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  have hk := lemma_287_1 G hx
  exact ⟨⟨x, lemma_285_1 G hk⟩, ⟨x, hk⟩⟩

/-- **Corollary 288.3** (O&R, p. 288), under the chapter's standing assumption: a cohesive game
has a nonempty bargaining set and a nonempty kernel (claims 14.3 d and 14.3 j). -/
theorem corollary_288_3_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    (bargainingSet G).Nonempty ∧ (kernel G).Nonempty :=
  corollary_288_3 (imputations_nonempty_of_cohesive hG)

/-- **Corollary 288.3** (O&R, p. 288) as printed ("of any coalitional game") is false: the
bargaining set and the kernel of `nucexEmptyGame` are empty. -/
theorem corollary_288_3_printed_false :
    bargainingSet nucexEmptyGame = ∅ ∧ kernel nucexEmptyGame = ∅ := by
  constructor
  · exact Set.subset_empty_iff.1 fun x hx => by
      have := bargainingSet_subset_imputations _ hx
      rwa [nucexEmptyGame_imputations] at this
  · exact Set.subset_empty_iff.1 fun x hx => by
      have := kernel_subset_imputations _ hx
      rwa [nucexEmptyGame_imputations] at this

/-! ### Proposition 288.4: uniqueness -/

/-- **Proposition 288.4** (O&R, pp. 288–289), the proof: two points of the nucleolus have the same
excess for every coalition (else their midpoint is lexicographically better), hence agree on
every player in `N`. -/
theorem nucleolus_eq_on_N {G : TUGame U} {x y : U → ℝ} (hx : x ∈ nucleolus G)
    (hy : y ∈ nucleolus G) : ∀ i ∈ G.N, x i = y i := by
  rw [mem_nucleolus_iff] at hx hy
  have hE := sortedExcess_eq_of_not_lexLt (hy.2 x hx.1) (hx.2 y hy.1)
  have hall : ∀ S, IsCoalition G.N S → excess G S x = excess G S y := by
    by_contra hne
    push Not at hne
    exact hx.2 _ (midpoint_mem_imputations hx.1 hy.1) (lexLt_midpoint hE hne)
  intro i hi
  have := hall {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
  simp only [excess, Finset.sum_singleton] at this
  linarith

/-- **Proposition 288.4** (O&R, pp. 288–289), corrected (E4): if the game has imputations, its
nucleolus is a singleton — it is nonempty and any two of its points agree on `N` (payoff
profiles are unconstrained off `N`). -/
theorem proposition_288_4 {G : TUGame U} (hX : (imputations G).Nonempty) :
    ∃ x ∈ nucleolus G, ∀ y ∈ nucleolus G, ∀ i ∈ G.N, y i = x i := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  exact ⟨x, hx, fun y hy => nucleolus_eq_on_N hy hx⟩

/-- **Proposition 288.4** (O&R, pp. 288–289), when `N` is the whole (finite) player type: the
nucleolus is literally a singleton. -/
theorem proposition_288_4_univ [Fintype U] {G : TUGame U} (hN : G.N = Finset.univ)
    (hX : (imputations G).Nonempty) : ∃ x, nucleolus G = {x} := by
  obtain ⟨x, hx⟩ := proposition_288_1 hX
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => funext fun i => ?_⟩⟩
  exact nucleolus_eq_on_N hy hx i (hN ▸ Finset.mem_univ i)

/-- **Proposition 288.4** (O&R, pp. 288–289), under the chapter's standing assumption: the
nucleolus of a cohesive game is a singleton (on `N`). -/
theorem proposition_288_4_cohesive [DecidableEq U] {G : TUGame U} (hG : G.IsCohesive) :
    ∃ x ∈ nucleolus G, ∀ y ∈ nucleolus G, ∀ i ∈ G.N, y i = x i :=
  proposition_288_4 (imputations_nonempty_of_cohesive hG)

/-- **Proposition 288.4** (O&R, pp. 288–289) as printed ("of any coalitional game") is false:
the nucleolus of `nucexEmptyGame` is empty, not a singleton. -/
theorem proposition_288_4_printed_false : ¬ ∃ x, nucleolus nucexEmptyGame = {x} := by
  rintro ⟨x, hx⟩
  have hmem : x ∈ nucleolus nucexEmptyGame := hx ▸ Set.mem_singleton x
  have := nucleolus_subset_imputations _ hmem
  rw [nucexEmptyGame_imputations] at this
  exact this

/-! ### Claim 14.3 o: the kernel may contain many imputations -/

/-- The symmetric imputations `(α, α, β, β, β)` of the market of Exercise 283.1 used for
claim 14.3 o (`α = 1/(n+1)`, `β = (3 - 2α)/3`). -/
noncomputable def nucexMarketPoint (n : ℕ) : Fin 5 → ℝ :=
  ![1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1), (3 - 2 / ((n : ℝ) + 1)) / 3,
    (3 - 2 / ((n : ℝ) + 1)) / 3, (3 - 2 / ((n : ℝ) + 1)) / 3]

/-- **Claim** (O&R, §14.3.3, p. 288). "As we have seen above the bargaining set of a game may
contain many imputations; the same is true of the kernel." The book gives no kernel example:
in the market of Exercise 283.1 the kernel equals the bargaining set (`market_kernel_eq`), and
both are infinite. -/
theorem claim_14_3_o :
    (kernel exercise265Market.game).Infinite ∧ (bargainingSet exercise265Market.game).Infinite := by
  have hmem : ∀ n : ℕ, nucexMarketPoint n ∈ bargainingSet exercise265Market.game := by
    intro n
    rw [exercise_283_1_a]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine ⟨1 / ((n : ℝ) + 1), (3 - 2 / ((n : ℝ) + 1)) / 3, by positivity, by linarith, ?_, rfl⟩
    have : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    rw [this]
    ring
  have hinj : Function.Injective nucexMarketPoint := by
    intro m n h
    have h0 := congrFun h 0
    simp only [nucexMarketPoint, Matrix.cons_val_zero] at h0
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at h0
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this
  have hbs : (bargainingSet exercise265Market.game).Infinite :=
    Set.infinite_of_injective_forall_mem hinj hmem
  exact ⟨market_kernel_eq ▸ hbs, hbs⟩

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bridge: the O&R nucleolus and MWG's three-player nucleolus (O&R, §14.3.3, pp. 285–289)

MWG Exercise 22.F.5 (`MWG.WelfareBargaining.IsNucleolus`, through ORCore's dependency on MWG
Chapter 22) defines the nucleolus of a three-player game `v` (with `v({i}) = 0` and
`0 ≤ v(N \ {k}) ≤ v(N)`, `NucGame`) by lexicographically minimising the largest and the middle
of the three excesses of the TWO-player coalitions only, over the nonnegative profiles summing
to `v(N)`. The O&R game with the same characteristic function on `N = Fin 3` is `ofMWG3`; its
imputations are MWG's exactly feasible profiles (`mem_imputations_ofMWG3`).

* **Bridge** (`isNucleolus_iff_mem_nucleolus`): if `Σ_k v(N \ {k}) ≥ 2 v(N)`, the two notions
  agree; both single out MWG's equal-excess profile `c + t𝟙` (`nucEqual`), whose pair excesses
  `t ≥ 0` dominate every other excess (`nucleolus_ofMWG3_eq`). Instance: the majority game
  (`bridgeMajGame_hyp`, `bridgeMajGame_isNucleolus_iff`).
* **Failure** (`isNucleolus_not_mem_nucleolus`): without that hypothesis the notions can differ,
  because MWG ignores the singleton excesses `-uᵢ`. For `v(N) = 1`, `v({2,3}) = v({1,3}) = 1/2`,
  `v({1,2}) = 1/5` (`bridgeFailGame`) MWG's nucleolus is `(7/30, 7/30, 8/15)`, while the O&R
  nucleolus is `{(1/4, 1/4, 1/2)}` (`bridgeFail_nucleolus`): at MWG's point the singletons
  `{1}`, `{2}` have excess `-7/30 > -1/4`.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### The O&R game of an MWG three-player game -/

/-- The O&R game with transferable payoff on `N = Fin 3` with MWG's characteristic function
`v` (`v ∅ = 0`). -/
def ofMWG3 (v : MWG.WelfareBargaining.Game 3) (hv : v ∅ = 0) : TUGame (Fin 3) where
  N := Finset.univ
  v := v
  v_empty := hv

/-- Under MWG's standing assumptions the O&R imputations are MWG's exactly feasible profiles. -/
theorem mem_imputations_ofMWG3 {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v) (u : Fin 3 → ℝ) :
    u ∈ imputations (ofMWG3 v hv.1) ↔ MWG.WelfareBargaining.Feas3 v u := by
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => ?_, hs⟩
    have := hi i (Finset.mem_univ i)
    rwa [show (ofMWG3 v hv.1).v {i} = 0 from hv.2.1 i] at this
  · rintro ⟨hi, hs⟩
    refine ⟨hs, fun i _ => ?_⟩
    rw [show (ofMWG3 v hv.1).v {i} = 0 from hv.2.1 i]
    exact hi i

/-- The O&R excess of `N \ {k}` is MWG's pair excess. -/
theorem excess_ofMWG3_erase (v : MWG.WelfareBargaining.Game 3) (hv : v ∅ = 0) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    excess (ofMWG3 v hv) (Finset.univ.erase k) u = MWG.WelfareBargaining.pairEx v u k :=
  rfl

/-- `N \ {k}` is a coalition of the three-player game. -/
theorem isCoalition_erase_fin3 (k : Fin 3) :
    IsCoalition (Finset.univ : Finset (Fin 3)) (Finset.univ.erase k) :=
  ⟨by fin_cases k <;> decide, Finset.erase_subset _ _⟩

/-! ### The bridge under `Σ_k v(N \ {k}) ≥ 2 v(N)` -/

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)`, MWG's equal-excess profile `c + t𝟙` is nonnegative and its
common pair excess `t` is nonnegative. -/
theorem nucEqual_facts {v : MWG.WelfareBargaining.Game 3} (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) :
    (∀ k, 0 ≤ MWG.WelfareBargaining.nucEqual v k) ∧
      0 ≤ MWG.WelfareBargaining.pairEx v (MWG.WelfareBargaining.nucEqual v) 0 := by
  have hsumC : ∑ l, MWG.WelfareBargaining.nucC v l =
      3 * v Finset.univ - ∑ l, v (Finset.univ.erase l) := by
    simp only [MWG.WelfareBargaining.nucC, MWG.WelfareBargaining.sum3]
    ring
  have hA : ∀ k, 0 ≤ MWG.WelfareBargaining.nucEqual v k := by
    intro k
    have := (MWG.WelfareBargaining.nucC_bounds hv k).1
    simp only [MWG.WelfareBargaining.nucEqual, hsumC]
    have : 0 ≤ (v Finset.univ - (3 * v Finset.univ - ∑ l, v (Finset.univ.erase l))) / 3 := by
      apply div_nonneg _ (by norm_num)
      linarith
    linarith
  refine ⟨hA, ?_⟩
  obtain ⟨hf, -⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  rw [MWG.WelfareBargaining.pairEx_eq hf.2]
  simp only [MWG.WelfareBargaining.nucEqual, hsumC, add_sub_cancel_left]
  apply div_nonneg _ (by norm_num)
  linarith

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)`, every other imputation is lexicographically worse than
MWG's equal-excess profile: it has a pair excess above `t`, while every excess at `c + t𝟙` is at
most `t`. -/
theorem lexLt_nucEqual {v : MWG.WelfareBargaining.Game 3} (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) {y : Fin 3 → ℝ}
    (hy : y ∈ imputations (ofMWG3 v hv.1)) (hne : y ≠ MWG.WelfareBargaining.nucEqual v) :
    LexLt (ofMWG3 v hv.1) (MWG.WelfareBargaining.nucEqual v) y := by
  obtain ⟨hA, ht0⟩ := nucEqual_facts hv ht
  obtain ⟨hf, heq⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  set u := MWG.WelfareBargaining.nucEqual v with hu
  set t := MWG.WelfareBargaining.pairEx v u 0 with htdef
  have hyf := (mem_imputations_ofMWG3 hv y).1 hy
  -- every excess at `u` is at most `t`
  have hule : ∀ S, excess (ofMWG3 v hv.1) S u ≤ t := by
    intro S
    rcases MWG.WelfareBargaining.finset_fin3 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [excess, Finset.sum_empty, sub_zero]
      rw [show (ofMWG3 v hv.1).v ∅ = 0 from hv.1]
      exact ht0
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {0} = 0 from hv.2.1 0]
      linarith [hA 0]
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {1} = 0 from hv.2.1 1]
      linarith [hA 1]
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {2} = 0 from hv.2.1 2]
      linarith [hA 2]
    · exact (heq 2).le
    · exact (heq 1).le
    · exact (heq 0).le
    · simp only [excess]
      rw [show (ofMWG3 v hv.1).v Finset.univ = v Finset.univ from rfl, hf.2, sub_self]
      exact ht0
  -- some pair excess at `y` exceeds `t`
  have hsum : ∀ w, MWG.WelfareBargaining.Feas3 v w →
      ∑ k, MWG.WelfareBargaining.pairEx v w k = v Finset.univ -
        ∑ k, MWG.WelfareBargaining.nucC v k := by
    intro w hw
    simp only [MWG.WelfareBargaining.pairEx_eq hw.2, Finset.sum_sub_distrib, hw.2]
  have hk : ∃ k, t < MWG.WelfareBargaining.pairEx v y k := by
    by_contra hno
    push Not at hno
    have hsy := hsum y hyf
    have hsu := hsum u hf
    rw [MWG.WelfareBargaining.sum3] at hsy hsu
    rw [heq 1, heq 2] at hsu
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    refine hne (MWG.WelfareBargaining.eq_of_pairEx_eq hyf hf fun k => ?_)
    rw [heq k]
    fin_cases k
    · change MWG.WelfareBargaining.pairEx v y 0 = t
      linarith
    · change MWG.WelfareBargaining.pairEx v y 1 = t
      linarith
    · change MWG.WelfareBargaining.pairEx v y 2 = t
      linarith
  obtain ⟨k, hkt⟩ := hk
  refine lexLt_of_subset (t := MWG.WelfareBargaining.pairEx v y k) (fun S _ hS => ?_)
    ⟨Finset.univ.erase k, isCoalition_erase_fin3 k, le_rfl, ?_⟩
  · exact absurd (hS.trans (hule S)) (not_le.2 hkt)
  · exact (hule _).trans_lt hkt

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)` the O&R nucleolus of the three-player game is MWG's
equal-excess profile `c + t𝟙`. -/
theorem nucleolus_ofMWG3_eq {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) :
    nucleolus (ofMWG3 v hv.1) = {MWG.WelfareBargaining.nucEqual v} := by
  obtain ⟨hA, -⟩ := nucEqual_facts hv ht
  obtain ⟨hf, -⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  have hmem : MWG.WelfareBargaining.nucEqual v ∈ nucleolus (ofMWG3 v hv.1) := by
    rw [mem_nucleolus_iff]
    refine ⟨(mem_imputations_ofMWG3 hv _).2 hf, fun y hy hlt => ?_⟩
    by_cases hyu : y = MWG.WelfareBargaining.nucEqual v
    · subst hyu
      exact lexLt_irrefl _ _ hlt
    · exact lexLt_asymm (lexLt_nucEqual hv ht hy hyu) hlt
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact nucleolus_eq_on_N hy hmem i (Finset.mem_univ i)

/-- **Bridge** (O&R Definition 286.1 / Lemma 286.2 vs MWG Exercise 22.F.5). For a three-player
game satisfying MWG's assumptions and `Σ_k v(N \ {k}) ≥ 2 v(N)`, a profile is in MWG's
nucleolus iff it is in the O&R nucleolus of the same game. -/
theorem isNucleolus_iff_mem_nucleolus {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) (u : Fin 3 → ℝ) :
    MWG.WelfareBargaining.IsNucleolus v u ↔ u ∈ nucleolus (ofMWG3 v hv.1) := by
  obtain ⟨hA, -⟩ := nucEqual_facts hv ht
  obtain ⟨hf, heq⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  obtain ⟨hnuc, huniq⟩ := MWG.WelfareBargaining.nucleolus_of_equal hf heq
  rw [nucleolus_ofMWG3_eq hv ht, Set.mem_singleton_iff]
  constructor
  · exact huniq u
  · rintro rfl
    exact hnuc

/-- The three-player majority game in MWG's form: `v(S) = 1` if `|S| ≥ 2`, else `0`. -/
noncomputable def bridgeMajGame : MWG.WelfareBargaining.Game 3 := fun S =>
  if 2 ≤ S.card then 1 else 0

/-- The hypotheses of the bridge have an instance: the three-player majority game satisfies
MWG's assumptions and `Σ_k v(N \ {k}) = 3 ≥ 2 = 2 v(N)`; so there MWG's nucleolus is the O&R
nucleolus. -/
theorem bridgeMajGame_hyp :
    MWG.WelfareBargaining.NucGame bridgeMajGame ∧
      2 * bridgeMajGame Finset.univ ≤ ∑ k, bridgeMajGame (Finset.univ.erase k) := by
  have hc : ∀ k : Fin 3, (Finset.univ.erase k).card = 2 := by decide
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  refine ⟨⟨by simp [bridgeMajGame], fun i => by simp [bridgeMajGame], fun k => ?_⟩, ?_⟩
  · simp [bridgeMajGame, hc, hu]
  · simp [bridgeMajGame, hc, hu]
    norm_num

/-- **Bridge**, instance: in the three-player majority game MWG's nucleolus and the O&R
nucleolus coincide. -/
theorem bridgeMajGame_isNucleolus_iff (u : Fin 3 → ℝ) :
    MWG.WelfareBargaining.IsNucleolus bridgeMajGame u ↔
      u ∈ nucleolus (ofMWG3 bridgeMajGame bridgeMajGame_hyp.1.1) :=
  isNucleolus_iff_mem_nucleolus bridgeMajGame_hyp.1 bridgeMajGame_hyp.2 u

/-! ### The bridge fails without the hypothesis -/

/-- The three-player game of the failure example: `v(N) = 1`, `v({2,3}) = v({1,3}) = 1/2`,
`v({1,2}) = 1/5` (players `0, 1, 2` in Lean), `v = 0` otherwise. -/
noncomputable def bridgeFailGame : MWG.WelfareBargaining.Game 3 := fun S =>
  if S.card = 3 then 1 else if S.card = 2 then (if (2 : Fin 3) ∈ S then 1 / 2 else 1 / 5) else 0

/-- The eight subsets of `Fin 3`, in literal form. -/
theorem nucbr_finset_fin3 (S : Finset (Fin 3)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  revert S
  decide

/-- The failure example satisfies MWG's standing assumptions. -/
theorem bridgeFailGame_nucGame : MWG.WelfareBargaining.NucGame bridgeFailGame := by
  refine ⟨by simp [bridgeFailGame], fun i => by simp [bridgeFailGame], fun k => ?_⟩
  have hc : (Finset.univ.erase k).card = 2 := by fin_cases k <;> decide
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  simp only [bridgeFailGame, hc, hu, ↓reduceIte]
  split_ifs <;> norm_num

/-- MWG's nucleolus point of the failure example, `(7/30, 7/30, 8/15)`. -/
noncomputable def bridgeFailMWG : Fin 3 → ℝ := ![7 / 30, 7 / 30, 8 / 15]

/-- The O&R nucleolus point of the failure example, `(1/4, 1/4, 1/2)`. -/
noncomputable def bridgeFailOR : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- Values of the failure game on the eight subsets of `Fin 3`. -/
theorem bridgeFailGame_vals :
    bridgeFailGame ∅ = 0 ∧ bridgeFailGame {0} = 0 ∧ bridgeFailGame {1} = 0 ∧
      bridgeFailGame {2} = 0 ∧ bridgeFailGame {0, 1} = 1 / 5 ∧ bridgeFailGame {0, 2} = 1 / 2 ∧
      bridgeFailGame {1, 2} = 1 / 2 ∧ bridgeFailGame {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bridgeFailGame]

/-- MWG's nucleolus of the failure example is `(7/30, 7/30, 8/15)`. -/
theorem bridgeFail_isNucleolus :
    MWG.WelfareBargaining.IsNucleolus bridgeFailGame bridgeFailMWG := by
  obtain ⟨v0, v1, v2, v3, v01, v02, v12, vN⟩ := bridgeFailGame_vals
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have he0 : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  have hf : MWG.WelfareBargaining.Feas3 bridgeFailGame bridgeFailMWG := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [bridgeFailMWG] <;> norm_num
    · rw [MWG.WelfareBargaining.sum3, huniv, vN]
      simp [bridgeFailMWG]
      norm_num
  refine (MWG.WelfareBargaining.nucleolus_of_equal hf fun k => ?_).1
  fin_cases k <;>
    norm_num [MWG.WelfareBargaining.pairEx, he0, he1, he2, v01, v02, v12, bridgeFailMWG]

/-- Excess values of the failure example used below (coalitions as literal subsets). -/
theorem bridgeFail_excess (y : Fin 3 → ℝ) :
    excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0} y = -y 0 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {1} y = -y 1 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {2} y = -y 2 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 1} y = 1 / 5 - (y 0 + y 1) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 2} y = 1 / 2 - (y 0 + y 2) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {1, 2} y = 1 / 2 - (y 1 + y 2) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 1, 2} y =
        1 - (y 0 + y 1 + y 2) := by
  obtain ⟨-, v0, v1, v2, v01, v02, v12, vN⟩ := bridgeFailGame_vals
  have hG : ∀ S, (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1).v S = bridgeFailGame S :=
    fun _ => rfl
  simp only [excess, hG, v0, v1, v2, v01, v02, v12, vN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- The O&R nucleolus of the failure example is `{(1/4, 1/4, 1/2)}`: any other imputation has a
coalition among `{1}`, `{2}`, `{1,3}`, `{2,3}` with excess above `-1/4`, while at
`(1/4, 1/4, 1/2)` every coalition other than `N` has excess at most `-1/4`. -/
theorem bridgeFail_nucleolus :
    nucleolus (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) = {bridgeFailOR} := by
  set G := ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1 with hGdef
  have hN : G.N = Finset.univ := rfl
  have hsum : ∀ y : Fin 3 → ℝ, ∑ i ∈ G.N, y i = y 0 + y 1 + y 2 := fun y => by
    rw [hN, MWG.WelfareBargaining.sum3]
  have hvN : G.v G.N = 1 := by
    rw [hN]
    change bridgeFailGame Finset.univ = 1
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    exact bridgeFailGame_vals.2.2.2.2.2.2.2
  have hfeas : bridgeFailOR ∈ imputations G := by
    refine (mem_imputations_ofMWG3 bridgeFailGame_nucGame _).2 ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [bridgeFailOR]
    · rw [MWG.WelfareBargaining.sum3]
      have : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [this, (bridgeFailGame_vals).2.2.2.2.2.2.2]
      simp [bridgeFailOR]
      norm_num
  -- every coalition other than `N` has excess `≤ -1/4` at `(1/4, 1/4, 1/2)`
  have hORle : ∀ S, IsCoalition G.N S → S ≠ {0, 1, 2} → excess G S bridgeFailOR ≤ -1 / 4 := by
    intro S hS hSN
    obtain ⟨e0, e1, e2, e01, e02, e12, -⟩ := bridgeFail_excess bridgeFailOR
    rcases nucbr_finset_fin3 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hS.1 Finset.not_nonempty_empty
    · rw [e0]; norm_num [bridgeFailOR]
    · rw [e1]; norm_num [bridgeFailOR]
    · rw [e2]; norm_num [bridgeFailOR]
    · rw [e01]; norm_num [bridgeFailOR]
    · rw [e02]; norm_num [bridgeFailOR]
    · rw [e12]; norm_num [bridgeFailOR]
    · exact absurd rfl hSN
  have hlt : ∀ y ∈ imputations G, y ≠ bridgeFailOR → LexLt G bridgeFailOR y := by
    intro y hy hne
    have hyf := (mem_imputations_ofMWG3 bridgeFailGame_nucGame y).1 hy
    obtain ⟨e0, e1, -, -, e02, e12, eN⟩ := bridgeFail_excess y
    have hs : y 0 + y 1 + y 2 = 1 := by
      have := hy.1
      rw [hsum, hvN] at this
      exact this
    -- a coalition among `{1}`, `{2}`, `{1,3}`, `{2,3}` with excess above `-1/4`
    have hS : ∃ S, IsCoalition G.N S ∧ S ≠ {0, 1, 2} ∧ -1 / 4 < excess G S y := by
      by_contra hno
      push Not at hno
      have c0 := hno {0} ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩ (by decide)
      have c1 := hno {1} ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩ (by decide)
      have c02 := hno {0, 2} ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by decide)
      have c12 := hno {1, 2} ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by decide)
      rw [e0] at c0
      rw [e1] at c1
      rw [e02] at c02
      rw [e12] at c12
      refine hne (funext fun i => ?_)
      fin_cases i <;> simp [bridgeFailOR] <;> linarith
    obtain ⟨S, hSc, hSN, hSy⟩ := hS
    refine lexLt_of_subset (t := excess G S y) (fun R hR hRt => ?_) ⟨S, hSc, le_rfl, ?_⟩
    · by_cases hRN : R = {0, 1, 2}
      · subst hRN
        rw [eN, (bridgeFail_excess bridgeFailOR).2.2.2.2.2.2, hs]
        simp [bridgeFailOR]
        norm_num
      · exact absurd (hRt.trans (hORle R hR hRN)) (not_le.2 hSy)
    · exact (hORle S hSc hSN).trans_lt hSy
  have hmem : bridgeFailOR ∈ nucleolus G := by
    rw [mem_nucleolus_iff]
    refine ⟨hfeas, fun y hy hyl => ?_⟩
    by_cases hyu : y = bridgeFailOR
    · subst hyu
      exact lexLt_irrefl _ _ hyl
    · exact lexLt_asymm (hlt y hy hyu) hyl
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact nucleolus_eq_on_N hy hmem i (Finset.mem_univ i)

/-- **Bridge failure** (O&R Definition 286.1 vs MWG Exercise 22.F.5). Without
`Σ_k v(N \ {k}) ≥ 2 v(N)` MWG's nucleolus need not be the O&R nucleolus: in `bridgeFailGame`
(which satisfies MWG's assumptions, with `Σ_k v(N \ {k}) = 6/5 < 2 = 2 v(N)`) MWG's nucleolus
`(7/30, 7/30, 8/15)` is not in the O&R nucleolus `{(1/4, 1/4, 1/2)}`. -/
theorem isNucleolus_not_mem_nucleolus :
    MWG.WelfareBargaining.NucGame bridgeFailGame ∧
      MWG.WelfareBargaining.IsNucleolus bridgeFailGame bridgeFailMWG ∧
      bridgeFailMWG ∉ nucleolus (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) := by
  refine ⟨bridgeFailGame_nucGame, bridgeFail_isNucleolus, ?_⟩
  rw [bridgeFail_nucleolus, Set.mem_singleton_iff]
  intro h
  have := congrFun h 0
  simp [bridgeFailMWG, bridgeFailOR] at this
  norm_num at this

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises on the nucleolus (O&R, §14.3.3, p. 289; Notes, pp. 297–298)

* **Exercise 289.1** (production economy of Exercise 259.3, ORCore's `prodGame c W f`): the
  imputation `prodNucPoint` giving each worker `½(f(w) - f(w - 1))` (and the capitalist the rest)
  is in the nucleolus, and every point of the nucleolus gives each worker that amount
  (`exercise_289_1`, `exercise_289_1_unique`). Hypotheses: `f : ℕ → ℝ` with nonincreasing
  increments (discrete concavity) and `f(w - 1) ≤ f(w)`; the book's `f(0) = 0` is not needed. The
  book's real form (`f` concave and nondecreasing on `ℝ₊`) is `exercise_289_1_concave`; a
  concrete instance is `exercise_289_1_example`. The proof verifies Definition 286.1 directly:
  all coalitions other than `N` have excess at most `-½(f(w) - f(w - 1))` (`prodNuc_excess_le`),
  with equality at `{i}` and `N \ {i}` for each worker `i`.
* **Exercise 289.2** (Peleg 1968; weighted majority games `wmGame N w q`; homogeneity, zerosum
  and null weights bundled in `PelegHyp`; O&R's form of zerosum `isZerosum_iff_of_isSimple`).
  As printed the claim fails in the degenerate case `w(N) = 0` (correction):
  `exercise_289_2_printed_false` (one player, `w = 0`, `q = 0`). The quota must be positive; it is
  automatically when `|N| ≥ 2` (`wm_q_pos`). With `q > 0` we prove that `x = w / w(N)` is an
  imputation (`wm_mem_imputations`) and that it is the nucleolus (`exercise_289_2`,
  `wm_mem_nucleolus`). The key step is the least core condition `WMLeastCoreUnique`: every
  imputation `y` giving each minimal winning coalition at least `q / w(N)` equals `x` on `N`
  (`wm_leastCoreUnique`). Proof: if some `yᵢ < xᵢ`, take such `i` of least weight; `i` lies in a
  minimal winning `M`; `N \ (M \ {i})` wins (zerosum), so contains a minimal winning `M'` with
  `M ∩ M' = {i}`; the rest `K = N \ (M ∪ M')` has weight `wᵢ - (2q - w(N)) < wᵢ` (as `N \ M`
  loses), so `y ≥ x` on `K` and adding up gives `yᵢ ≥ xᵢ`. Instance: weights `(2, 1, 1, 1)`,
  quota `3` (`auntWM_pelegHyp`, `exercise_289_2_aunt`), the aunt game of Examples 282.3 and
  285.3 (`wmAunt_eq`); its nucleolus is `{(2/5, 1/5, 1/5, 1/5)}` (`aunt_nucleolus`), which is
  also its kernel (`aunt_nucleolus_eq_kernel`, by Example 285.3).

Verbal or cited (source map): the Notes on pp. 297–298 (claims 14 notes a–e); the equivalence
behind claim 14 notes b is Lemma 286.2 (`lemma_286_2`).
-/

namespace OR.StableSetsNucleolus

open OR.Core

variable {U : Type*}

/-! ### Exercise 289.1: the production economy -/

/-- **Exercise 289.1** (O&R, p. 289). The candidate imputation in the production economy of
Exercise 259.3: each worker gets `Δ/2`, `Δ = f(w) - f(w - 1)`, and the capitalist
`f(w) - wΔ/2`. -/
noncomputable def prodNucPoint [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) : U → ℝ :=
  fun i => if i = c then f W.card - W.card * ((f W.card - f (W.card - 1)) / 2)
    else (f W.card - f (W.card - 1)) / 2

/-- The candidate gives each worker `Δ/2`, so a set `T` of workers gets `|T| Δ/2`. -/
theorem prodNuc_sum_sub [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    {T : Finset U} (hT : T ⊆ W) :
    ∑ i ∈ T, prodNucPoint c W f i = T.card * ((f W.card - f (W.card - 1)) / 2) := by
  have h : ∀ i ∈ T, prodNucPoint c W f i = (f W.card - f (W.card - 1)) / 2 := by
    intro i hi
    have hic : i ≠ c := fun h => hc (h ▸ hT hi)
    simp [prodNucPoint, hic]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

/-- The capitalist's payoff in the candidate. -/
theorem prodNuc_c [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) :
    prodNucPoint c W f c = f W.card - W.card * ((f W.card - f (W.card - 1)) / 2) := by
  simp [prodNucPoint]

/-- The worth of the grand coalition of the production economy is `f(w)`. -/
theorem prodGame_v_N [DecidableEq U] (c : U) (W : Finset U) (f : ℕ → ℝ) :
    (prodGame c W f).v (insert c W) = f W.card := by
  have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
  change (if c ∈ insert c W then f (insert c W ∩ W).card else 0) = f W.card
  rw [hNW]
  simp

/-- **Exercise 289.1** (O&R, p. 289), the key estimate. Every coalition other than `N` has
excess at most `-Δ/2` at the candidate (`Δ = f(w) - f(w - 1) ≥ 0`, `f` discretely concave). -/
theorem prodNuc_excess_le [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card)
    {S : Finset U} (hS : IsCoalition (insert c W) S) (hSN : S ≠ insert c W) :
    excess (prodGame c W f) S (prodNucPoint c W f) ≤ -((f W.card - f (W.card - 1)) / 2) := by
  have hv : (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := rfl
  unfold excess
  rw [hv]
  by_cases hcS : c ∈ S
  · simp only [hcS, ↓reduceIte]
    have hSe : S = insert c (S ∩ W) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hi
        by_cases hic : i = c
        · exact Or.inl hic
        · rcases Finset.mem_insert.1 (hS.2 hi) with h | h
          · exact absurd h hic
          · exact Or.inr ⟨hi, h⟩
      · rintro (rfl | ⟨hi, -⟩)
        · exact hcS
        · exact hi
    have hcSW : c ∉ S ∩ W := fun h => hc (Finset.mem_inter.1 h).2
    have hsum : ∑ i ∈ S, prodNucPoint c W f i = prodNucPoint c W f c +
        (S ∩ W).card * ((f W.card - f (W.card - 1)) / 2) := by
      conv_lhs => rw [hSe]
      rw [Finset.sum_insert hcSW, prodNuc_sum_sub hc f Finset.inter_subset_right]
    have hlt : (S ∩ W).card < W.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h => hSN ?_⟩
      rw [hSe, h]
    obtain ⟨j, hj⟩ : ∃ j, W.card = (S ∩ W).card + j + 1 :=
      ⟨W.card - (S ∩ W).card - 1, by omega⟩
    have hb := increments_mul_le_of_concave f hconc (S ∩ W).card j
    have h1 : f W.card = f ((S ∩ W).card + j + 1) := by rw [hj]
    have h2 : f (W.card - 1) = f ((S ∩ W).card + j) := by
      congr 1
      omega
    have hw : (W.card : ℝ) = (S ∩ W).card + j + 1 := by
      rw [hj]
      push_cast
      ring
    rw [hsum, prodNuc_c, hw, h1, h2]
    rw [h1, h2] at hmono
    have hjΔ : 0 ≤ (j : ℝ) * (f ((S ∩ W).card + j + 1) - f ((S ∩ W).card + j)) :=
      mul_nonneg (Nat.cast_nonneg j) (by linarith)
    nlinarith [hb, hjΔ]
  · simp only [hcS, ↓reduceIte]
    have hSW : S ⊆ W := fun i hi => by
      rcases Finset.mem_insert.1 (hS.2 hi) with h | h
      · exact absurd (h ▸ hi) hcS
      · exact h
    rw [prodNuc_sum_sub hc f hSW]
    have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS.1
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hmono)]

/-- **Exercise 289.1** (O&R, p. 289). The candidate is an imputation. -/
theorem prodNuc_mem_imputations [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    {f : ℕ → ℝ} (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k)
    (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ imputations (prodGame c W f) := by
  refine ⟨?_, fun i hi => ?_⟩
  · change ∑ i ∈ insert c W, prodNucPoint c W f i = (prodGame c W f).v (insert c W)
    rw [prodGame_v_N, Finset.sum_insert hc, prodNuc_sum_sub hc f subset_rfl, prodNuc_c]
    ring
  · have hv : (prodGame c W f).v {i} = if c ∈ ({i} : Finset U) then f ({i} ∩ W).card else 0 :=
      rfl
    rcases Finset.mem_insert.1 hi with rfl | hiW
    · have hcW : ({i} ∩ W : Finset U) = ∅ := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact hc
      rw [hv, hcW, prodNuc_c]
      simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_empty]
      rcases Nat.eq_zero_or_eq_succ_pred W.card with h0 | hk
      · rw [h0]
        simp
      · set j := W.card.pred with hjdef
        have hb := increments_mul_le_of_concave f hconc 0 j
        have e1 : 0 + j + 1 = W.card := by omega
        have e2 : 0 + j = W.card - 1 := by omega
        rw [e1, e2] at hb
        have hw : (W.card : ℝ) = j + 1 := by
          rw [hk]
          push_cast
          ring
        rw [hw]
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith [mul_nonneg hj0 (sub_nonneg.2 hmono)]
    · have hci : c ∉ ({i} : Finset U) := by
        rw [Finset.mem_singleton]
        rintro rfl
        exact hc hiW
      have hic : i ≠ c := fun h => hci (Finset.mem_singleton.2 h.symm)
      rw [hv]
      simp only [hci, ↓reduceIte, prodNucPoint, hic]
      linarith

/-- **Exercise 289.1** (O&R, p. 289). The candidate is in the nucleolus (Definition 286.1): an
objection `(S, y)` has `S ≠ N`, so `e(S, x) ≤ -Δ/2`; if some worker `i` gets `yᵢ < Δ/2` then
`{i}` is a counterobjection, if `yᵢ > Δ/2` then `N \ {i}` is one, and otherwise `y = x` on `N`. -/
theorem prodNuc_mem_nucleolus [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ nucleolus (prodGame c W f) := by
  have hx := prodNuc_mem_imputations hc hconc hmono
  refine ⟨hx, fun S y ⟨hS, hy, hlt⟩ => ?_⟩
  have hS' : IsCoalition (insert c W) S := hS
  have hNx : excess (prodGame c W f) (insert c W) (prodNucPoint c W f) = 0 :=
    excess_N_eq_zero hx
  have hNy : excess (prodGame c W f) (insert c W) y = 0 := excess_N_eq_zero hy
  have hSN : S ≠ insert c W := by
    rintro rfl
    linarith
  have hle := prodNuc_excess_le hc hconc hmono hS' hSN
  have hyN : ∑ k ∈ insert c W, y k = f W.card := by
    rw [← prodGame_v_N c W f]
    exact hy.1
  have hxi : ∀ i ∈ W, prodNucPoint c W f i = (f W.card - f (W.card - 1)) / 2 := by
    intro i hi
    have hic : i ≠ c := fun h => hc (h ▸ hi)
    simp [prodNucPoint, hic]
  by_cases h1 : ∃ i ∈ W, y i < (f W.card - f (W.card - 1)) / 2
  · obtain ⟨i, hi, hyi⟩ := h1
    have hci : c ∉ ({i} : Finset U) := by
      rw [Finset.mem_singleton]
      rintro rfl
      exact hc hi
    have hv0 : (prodGame c W f).v {i} = 0 := by
      change (if c ∈ ({i} : Finset U) then f ({i} ∩ W).card else 0) = 0
      simp only [hci, ↓reduceIte]
    refine ⟨{i}, ⟨Finset.singleton_nonempty i,
      Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hi)⟩, ?_, ?_⟩
    · simp only [excess, hv0, Finset.sum_singleton, hxi i hi]
      linarith
    · simp only [excess, hv0, Finset.sum_singleton]
      unfold excess at hle
      linarith
  by_cases h2 : ∃ i ∈ W, (f W.card - f (W.card - 1)) / 2 < y i
  · obtain ⟨i, hi, hyi⟩ := h2
    have hiN : i ∈ insert c W := Finset.mem_insert_of_mem hi
    have hci : c ≠ i := fun h => hc (h ▸ hi)
    have hcE : c ∈ (insert c W).erase i :=
      Finset.mem_erase.2 ⟨hci, Finset.mem_insert_self c W⟩
    have hNW : insert c W ∩ W = W := Finset.inter_eq_right.2 (Finset.subset_insert c W)
    have hvT : (prodGame c W f).v ((insert c W).erase i) = f (W.card - 1) := by
      change (if c ∈ (insert c W).erase i then f ((insert c W).erase i ∩ W).card else 0) = _
      rw [Finset.erase_inter, hNW, Finset.card_erase_of_mem hi]
      simp only [hcE, ↓reduceIte]
    have hxN : ∑ k ∈ insert c W, prodNucPoint c W f k = f W.card := by
      rw [← prodGame_v_N c W f]
      exact hx.1
    refine ⟨(insert c W).erase i, ⟨⟨c, hcE⟩, Finset.erase_subset i _⟩, ?_, ?_⟩
    · simp only [excess, hvT, Finset.sum_erase_eq_sub hiN, hxN, hyN, hxi i hi]
      linarith
    · simp only [excess, hvT, Finset.sum_erase_eq_sub hiN, hyN]
      unfold excess at hle
      linarith
  · push Not at h1 h2
    have hyW : ∀ i ∈ W, y i = prodNucPoint c W f i := fun i hi => by
      rw [hxi i hi]
      exact le_antisymm (h2 i hi) (h1 i hi)
    have hsW : ∑ k ∈ W, y k = ∑ k ∈ W, prodNucPoint c W f k := Finset.sum_congr rfl hyW
    have hyc : y c = prodNucPoint c W f c := by
      rw [Finset.sum_insert hc, hsW, prodNuc_sum_sub hc f subset_rfl] at hyN
      rw [prodNuc_c]
      linarith
    have heq : ∀ i ∈ insert c W, y i = prodNucPoint c W f i := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | h
      · exact hyc
      · exact hyW i h
    have hSeq : ∑ k ∈ S, y k = ∑ k ∈ S, prodNucPoint c W f k :=
      Finset.sum_congr rfl fun k hk => heq k (hS'.2 hk)
    unfold excess at hlt
    rw [hSeq] at hlt
    exact absurd hlt (lt_irrefl _)

/-- **Exercise 289.1** (O&R, p. 289). In the production economy with `f` discretely concave and
`f(w - 1) ≤ f(w)`, the imputation `prodNucPoint` is in the nucleolus and every point of the
nucleolus gives each worker `½[f(w) - f(w - 1)]`. -/
theorem exercise_289_1 [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    prodNucPoint c W f ∈ nucleolus (prodGame c W f) ∧
      ∀ y ∈ nucleolus (prodGame c W f), ∀ i ∈ W, y i = (f W.card - f (W.card - 1)) / 2 := by
  have hmem := prodNuc_mem_nucleolus hc hconc hmono
  refine ⟨hmem, fun y hy i hi => ?_⟩
  rw [nucleolus_eq_on_N hy hmem i (Finset.mem_insert_of_mem hi)]
  have hic : i ≠ c := fun h => hc (h ▸ hi)
  simp [prodNucPoint, hic]

/-- **Exercise 289.1** (O&R, p. 289), "the single imputation in the nucleolus": every point of the
nucleolus agrees with `prodNucPoint` on `N = {c} ∪ W`. -/
theorem exercise_289_1_unique [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W) {f : ℕ → ℝ}
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f (W.card - 1) ≤ f W.card) :
    ∀ y ∈ nucleolus (prodGame c W f), ∀ i ∈ insert c W, y i = prodNucPoint c W f i :=
  fun _ hy i hi => nucleolus_eq_on_N hy (prodNuc_mem_nucleolus hc hconc hmono) i hi

/-- **Exercise 289.1** (O&R, p. 289), the book's form: for `f : ℝ → ℝ` concave and nondecreasing
on `ℝ₊` (the book's `f(0) = 0` is not needed), the nucleolus of the production economy gives
each worker `½[f(w) - f(w - 1)]`. -/
theorem exercise_289_1_concave [DecidableEq U] {c : U} {W : Finset U} (hc : c ∉ W)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (hm : MonotoneOn f (Set.Ici 0)) :
    prodNucPoint c W (fun m => f m) ∈ nucleolus (prodGame c W fun m => f m) ∧
      ∀ y ∈ nucleolus (prodGame c W fun m => f m), ∀ i ∈ W,
        y i = (f W.card - f ((W.card - 1 : ℕ) : ℝ)) / 2 := by
  have hconc : ∀ k : ℕ, f ((k + 2 : ℕ) : ℝ) - f ((k + 1 : ℕ) : ℝ) ≤
      f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k
    have hk0 : (k : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (Nat.cast_nonneg k)
    have hk2 : (k : ℝ) + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have h := hf.2 hk0 hk2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid : (1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k : ℝ) + 2) = (k : ℝ) + 1 := by
      simp only [smul_eq_mul]
      ring
    rw [hmid, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linarith
  have hmono : f ((W.card - 1 : ℕ) : ℝ) ≤ f (W.card : ℝ) :=
    hm (Set.mem_Ici.2 (Nat.cast_nonneg _)) (Set.mem_Ici.2 (Nat.cast_nonneg _))
      (Nat.cast_le.2 (Nat.sub_le _ _))
  exact exercise_289_1 (f := fun m : ℕ => f m) hc hconc hmono

/-- **Exercise 289.1** (O&R, p. 289), a concrete instance: one capitalist (`0`), two workers
(`1`, `2`), `f(m) = m`. The nucleolus is `{(1, 1/2, 1/2)}`. -/
theorem exercise_289_1_example :
    ∀ y ∈ nucleolus (prodGame (0 : Fin 3) {1, 2} fun m => (m : ℝ)), y = ![1, 1 / 2, 1 / 2] := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hW : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hconc : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
    intro k
    push_cast
    linarith
  have hmono : (((({1, 2} : Finset (Fin 3)).card - 1 : ℕ)) : ℝ) ≤
      ((({1, 2} : Finset (Fin 3)).card : ℕ) : ℝ) := by
    rw [hW]
    norm_num
  intro y hy
  have h := exercise_289_1_unique (f := fun m : ℕ => (m : ℝ)) hc hconc hmono y hy
  funext i
  rw [h i (by fin_cases i <;> decide)]
  fin_cases i <;> simp [prodNucPoint, hW] <;> norm_num

/-! ### Exercise 289.2: weighted majority games -/

/-- **Exercise 289.2** (O&R, p. 289). The weighted majority game with weights `w` and quota `q`:
`v(S) = 1` if `w(S) ≥ q` and `0` otherwise, for coalitions `S` (and `v ∅ = 0`, ORCore's
normalisation). -/
noncomputable def wmGame (N : Finset U) (w : U → ℝ) (q : ℝ) : TUGame U where
  N := N
  v S := if S.Nonempty ∧ q ≤ ∑ i ∈ S, w i then 1 else 0
  v_empty := by simp

/-- The worths of a weighted majority game, unfolded. -/
theorem wm_v (N : Finset U) (w : U → ℝ) (q : ℝ) (S : Finset U) :
    (wmGame N w q).v S = if S.Nonempty ∧ q ≤ ∑ i ∈ S, w i then 1 else 0 := rfl

/-- `v(S) = 1` iff `S` is nonempty with `w(S) ≥ q`. -/
theorem wm_v_eq_one_iff {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U} :
    (wmGame N w q).v S = 1 ↔ S.Nonempty ∧ q ≤ ∑ i ∈ S, w i := by
  rw [wm_v]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => absurd h0 (by norm_num), fun h' => absurd h' h⟩

/-- Worths of a weighted majority game are `0` or `1`. -/
theorem wm_v_cases (N : Finset U) (w : U → ℝ) (q : ℝ) (S : Finset U) :
    (wmGame N w q).v S = 0 ∨ (wmGame N w q).v S = 1 := by
  rw [wm_v]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Winning coalitions of a weighted majority game: coalitions with `w(S) ≥ q`. -/
theorem wm_isWinning_iff {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U} :
    IsWinning (wmGame N w q) S ↔ IsCoalition N S ∧ q ≤ ∑ i ∈ S, w i := by
  unfold IsWinning
  rw [wm_v_eq_one_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

/-- **Exercise 289.2** (O&R, p. 289). A weighted majority game is a simple game iff `N` is
nonempty and `w(N) ≥ q`. -/
theorem wm_isSimple_iff {N : Finset U} {w : U → ℝ} {q : ℝ} :
    (wmGame N w q).IsSimple ↔ N.Nonempty ∧ q ≤ ∑ i ∈ N, w i :=
  ⟨fun h => wm_v_eq_one_iff.1 h.2, fun h => ⟨fun S _ => wm_v_cases N w q S, wm_v_eq_one_iff.2 h⟩⟩

/-- **Exercise 289.2** (O&R, p. 289). For a simple game, ORCore's zerosum condition
(`v(S) + v(N \ S) = v(N)`, Exercise 261.2) is O&R's wording here: for each coalition `S` either
`v(S) = 1` or `v(N \ S) = 1`, but not both. -/
theorem isZerosum_iff_of_isSimple [DecidableEq U] {G : TUGame U} (hG : G.IsSimple) :
    G.IsZerosum ↔ ∀ S, IsCoalition G.N S →
      (G.v S = 1 ∨ G.v (G.N \ S) = 1) ∧ ¬ (G.v S = 1 ∧ G.v (G.N \ S) = 1) := by
  have hc : ∀ S, IsCoalition G.N S → G.v (G.N \ S) = 0 ∨ G.v (G.N \ S) = 1 := by
    intro S _
    rcases (G.N \ S).eq_empty_or_nonempty with h | h
    · left
      rw [h, G.v_empty]
    · exact hG.1 _ ⟨h, Finset.sdiff_subset⟩
  constructor
  · intro hz S hS
    have h := hz S hS
    rw [hG.2] at h
    rcases hG.1 S hS with h1 | h1 <;> rcases hc S hS with h2 | h2 <;> rw [h1, h2] at h ⊢
    all_goals first | (norm_num at h; done) | norm_num
  · intro hz S hS
    have h := hz S hS
    rw [hG.2]
    rcases hG.1 S hS with h1 | h1 <;> rcases hc S hS with h2 | h2 <;> rw [h1, h2] at h ⊢
    all_goals first | (norm_num at h; done) | norm_num

/-- **Exercise 289.2** (O&R, p. 289). The hypotheses of the exercise on the weighted majority
game `⟨N, v⟩` with weights `w` and quota `q`: nonnegative weights, a simple game, homogeneous
(`w(S) = q` for every minimal winning `S`), zerosum, and `wᵢ = 0` for every player in no minimal
winning coalition. -/
structure PelegHyp [DecidableEq U] (N : Finset U) (w : U → ℝ) (q : ℝ) : Prop where
  /-- Nonnegative weights `w ∈ ℝ^N_+`. -/
  nonneg : ∀ i ∈ N, 0 ≤ w i
  /-- The game is simple (`v(N) = 1`). -/
  simple : (wmGame N w q).IsSimple
  /-- Homogeneous: `w(S) = q` for every minimal winning coalition `S`. -/
  homogeneous : ∀ S, IsMinimalWinning (wmGame N w q) S → ∑ i ∈ S, w i = q
  /-- Zerosum (ORCore's form; O&R's form is `isZerosum_iff_of_isSimple`). -/
  zerosum : (wmGame N w q).IsZerosum
  /-- Players in no minimal winning coalition have weight `0`. -/
  null_weight : ∀ i ∈ N, (∀ S, IsMinimalWinning (wmGame N w q) S → i ∉ S) → w i = 0

/-- **Exercise 289.2** (O&R, p. 289), the uniqueness condition behind Peleg's theorem: every
imputation giving each minimal winning coalition at least `q / w(N)` (the share it gets at
`w / w(N)`) equals `w / w(N)` on `N`. (It holds under `PelegHyp` with `q > 0`:
`wm_leastCoreUnique`.) -/
def WMLeastCoreUnique (N : Finset U) (w : U → ℝ) (q : ℝ) : Prop :=
  ∀ y ∈ imputations (wmGame N w q),
    (∀ M, IsMinimalWinning (wmGame N w q) M → q / ∑ i ∈ N, w i ≤ ∑ i ∈ M, y i) →
      ∀ i ∈ N, y i = w i / ∑ j ∈ N, w j

/-- **Exercise 289.2** (O&R, p. 289), correction (E7). With at least two players the
hypotheses force a positive quota: if `q ≤ 0` then `{i}` and `N \ {i}` would both win. -/
theorem wm_q_pos [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ} (h : PelegHyp N w q)
    (hN : 1 < N.card) : 0 < q := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hN
  by_contra hq
  have hq' : q ≤ 0 := not_lt.1 hq
  have hz := h.zerosum {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
  change (wmGame N w q).v {i} + (wmGame N w q).v (N \ {i}) = (wmGame N w q).v N at hz
  have h1 : (wmGame N w q).v {i} = 1 := by
    refine wm_v_eq_one_iff.2 ⟨Finset.singleton_nonempty i, ?_⟩
    rw [Finset.sum_singleton]
    linarith [h.nonneg i hi]
  have hjm : j ∈ N \ {i} :=
    Finset.mem_sdiff.2 ⟨hj, fun hji => hij (Finset.mem_singleton.1 hji).symm⟩
  have h2 : (wmGame N w q).v (N \ {i}) = 1 :=
    wm_v_eq_one_iff.2 ⟨⟨j, hjm⟩,
      hq'.trans (Finset.sum_nonneg fun k hk => h.nonneg k (Finset.mem_sdiff.1 hk).1)⟩
  have h3 : (wmGame N w q).v N = 1 := h.simple.2
  linarith

/-- **Exercise 289.2** (O&R, p. 289). With a positive quota, `x = w / w(N)` is an imputation.
(If some `{i}` wins, every other player is in no minimal winning coalition, so has weight `0`
and `xᵢ = 1`.) -/
theorem wm_mem_imputations [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ imputations (wmGame N w q) := by
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  refine ⟨?_, fun i hi => ?_⟩
  · change ∑ i ∈ N, w i / t = (wmGame N w q).v N
    rw [hvN, ← Finset.sum_div, ← ht, div_self htpos.ne']
  · change (wmGame N w q).v {i} ≤ w i / t
    rcases wm_v_cases N w q {i} with h0 | h1
    · rw [h0]
      exact div_nonneg (h.nonneg i hi) htpos.le
    · rw [h1]
      have hiwin : IsWinning (wmGame N w q) {i} :=
        ⟨⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩, h1⟩
      have hzero : ∀ j ∈ N, j ≠ i → w j = 0 := by
        intro j hj hji
        apply h.null_weight j hj
        intro M hM hjM
        by_cases hiM : i ∈ M
        · refine hM.2 {i} ?_ hiwin
          refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hiM, fun he => ?_⟩
          rw [← he] at hjM
          exact hji (Finset.mem_singleton.1 hjM)
        · have hz := h.zerosum {i} ⟨Finset.singleton_nonempty i, Finset.singleton_subset_iff.2 hi⟩
          change (wmGame N w q).v {i} + (wmGame N w q).v (N \ {i}) = (wmGame N w q).v N at hz
          rw [h1, hvN] at hz
          have hMsub : M ⊆ N \ {i} := by
            intro k hk
            refine Finset.mem_sdiff.2 ⟨hM.1.1.2 hk, fun hki => hiM ?_⟩
            rw [Finset.mem_singleton] at hki
            exact hki ▸ hk
          have hMq : q ≤ ∑ k ∈ M, w k := (wm_v_eq_one_iff.1 hM.1.2).2
          have hle : ∑ k ∈ M, w k ≤ ∑ k ∈ N \ {i}, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub
              fun k hk _ => h.nonneg k (Finset.mem_sdiff.1 hk).1
          have hv1 : (wmGame N w q).v (N \ {i}) = 1 :=
            wm_v_eq_one_iff.2 ⟨⟨j, hMsub hjM⟩, hMq.trans hle⟩
          linarith
      have hti : t = w i := by
        rw [ht]
        exact Finset.sum_eq_single_of_mem i hi fun j hj hji => hzero j hj hji
      rw [← hti, div_self htpos.ne']

/-- Every winning coalition of a weighted majority game contains a minimal winning coalition. -/
theorem wm_exists_minimalWinning_subset {N : Finset U} {w : U → ℝ} {q : ℝ} {S : Finset U}
    (hS : IsWinning (wmGame N w q) S) :
    ∃ M, IsMinimalWinning (wmGame N w q) M ∧ M ⊆ S := by
  classical
  obtain ⟨M, hM, hmin⟩ := (S.powerset.filter fun T => IsWinning (wmGame N w q) T).exists_min_image
    Finset.card ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, hS⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  refine ⟨M, ⟨hM.2, fun T hT hTw => ?_⟩, hM.1⟩
  have hle := hmin T (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hT.subset.trans hM.1), hTw⟩)
  exact absurd (Finset.card_lt_card hT) (not_lt.2 hle)

/-- **Exercise 289.2** (O&R, p. 289), the least core condition: under the exercise's hypotheses
and `q > 0`, every imputation `y` with `y(M) ≥ q / w(N)` for all minimal winning `M` equals
`x = w / w(N)` on `N`. If `yᵢ < xᵢ` for some `i`, take such an `i` of least weight. Then `wᵢ > 0`,
so `i` is in a minimal winning `M`; `N \ (M \ {i})` wins (zerosum), so it contains a minimal
winning `M'`, and `M ∩ M' = {i}` since `N \ M` loses. With `K = N \ (M ∪ M')`, homogeneity gives
`w(K) = wᵢ - (2q - w(N)) < wᵢ`, so `y ≥ x` on `K`, and adding up `y(N) = x(N) = 1` over
`M`, `M'`, `K` yields `yᵢ ≥ xᵢ`. So `y ≥ x` on `N`, and equal sums force `y = x`. -/
theorem wm_leastCoreUnique [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) : WMLeastCoreUnique N w q := by
  intro y hy hM
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  have hyN : ∑ i ∈ N, y i = 1 := hy.1.trans hvN
  have hy0 : ∀ i ∈ N, 0 ≤ y i := fun i hi => by
    have h1 : (wmGame N w q).v {i} ≤ y i := hy.2 i hi
    rcases wm_v_cases N w q {i} with h0 | h0 <;> rw [h0] at h1 <;> linarith
  have key : ∀ i ∈ N, w i / t ≤ y i := by
    by_contra hneg
    push Not at hneg
    obtain ⟨i0, hi0, hlt0⟩ := hneg
    obtain ⟨i, hiB, himin⟩ := (N.filter fun k => y k < w k / t).exists_min_image w
      ⟨i0, Finset.mem_filter.2 ⟨hi0, hlt0⟩⟩
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.1 hiB
    have hwi : w i ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hlt
      linarith [hy0 i hi]
    obtain ⟨M, hMmin, hiM⟩ : ∃ M, IsMinimalWinning (wmGame N w q) M ∧ i ∈ M := by
      by_contra hno
      push Not at hno
      exact hwi (h.null_weight i hi hno)
    have hMN : M ⊆ N := hMmin.1.1.2
    have hwM : ∑ k ∈ M, w k = q := h.homogeneous M hMmin
    have hlose : ∑ k ∈ N \ M, w k < q := by
      have hz := h.zerosum M hMmin.1.1
      change (wmGame N w q).v M + (wmGame N w q).v (N \ M) = (wmGame N w q).v N at hz
      rw [hMmin.1.2, hvN] at hz
      have h0 : (wmGame N w q).v (N \ M) = 0 := by linarith
      by_contra hge
      push Not at hge
      rcases (N \ M).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty] at hge
        linarith
      · have h1 : (wmGame N w q).v (N \ M) = 1 := wm_v_eq_one_iff.2 ⟨hne, hge⟩
        linarith
    have htM : ∑ k ∈ N \ M, w k + ∑ k ∈ M, w k = t := Finset.sum_sdiff hMN
    have hSwin : IsWinning (wmGame N w q) (N \ M.erase i) := by
      refine ⟨⟨⟨i, Finset.mem_sdiff.2 ⟨hi, Finset.notMem_erase i M⟩⟩, Finset.sdiff_subset⟩, ?_⟩
      rcases (M.erase i).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sdiff_empty]
        exact hvN
      · have hlos : ¬ IsWinning (wmGame N w q) (M.erase i) :=
          hMmin.2 _ (Finset.erase_ssubset hiM)
        have hcoal : IsCoalition N (M.erase i) := ⟨hne, (Finset.erase_subset i M).trans hMN⟩
        have hz := h.zerosum (M.erase i) hcoal
        change (wmGame N w q).v (M.erase i) + (wmGame N w q).v (N \ M.erase i) =
          (wmGame N w q).v N at hz
        have h0 : (wmGame N w q).v (M.erase i) = 0 := by
          rcases wm_v_cases N w q (M.erase i) with h0 | h1
          · exact h0
          · exact absurd ⟨hcoal, h1⟩ hlos
        rw [h0, hvN] at hz
        linarith
    obtain ⟨M', hM'min, hM'S⟩ := wm_exists_minimalWinning_subset hSwin
    have hM'N : M' ⊆ N := hM'min.1.1.2
    have hwM' : ∑ k ∈ M', w k = q := h.homogeneous M' hM'min
    have hiM' : i ∈ M' := by
      by_contra hni
      have hsub : M' ⊆ N \ M := by
        intro k hk
        have hkS := Finset.mem_sdiff.1 (hM'S hk)
        refine Finset.mem_sdiff.2 ⟨hkS.1, fun hkM => hkS.2 (Finset.mem_erase.2 ⟨?_, hkM⟩)⟩
        rintro rfl
        exact hni hk
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun k hk _ => h.nonneg k (Finset.mem_sdiff.1 hk).1
      linarith
    have hinter : M ∩ M' = {i} := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hkM, hkM'⟩
        by_contra hki
        exact (Finset.mem_sdiff.1 (hM'S hkM')).2 (Finset.mem_erase.2 ⟨hki, hkM⟩)
      · rintro rfl
        exact ⟨hiM, hiM'⟩
    have hUN : M ∪ M' ⊆ N := Finset.union_subset hMN hM'N
    have hsplit : ∀ f : U → ℝ, ∑ k ∈ N, f k =
        ∑ k ∈ M, f k + ∑ k ∈ M', f k - f i + ∑ k ∈ N \ (M ∪ M'), f k := by
      intro f
      have h1 := Finset.sum_union_inter (s₁ := M) (s₂ := M') (f := f)
      rw [hinter, Finset.sum_singleton] at h1
      have h2 : ∑ k ∈ N \ (M ∪ M'), f k + ∑ k ∈ M ∪ M', f k = ∑ k ∈ N, f k :=
        Finset.sum_sdiff hUN
      linarith
    have hwK := hsplit w
    have hyK := hsplit y
    rw [← ht, hwM, hwM'] at hwK
    rw [hyN] at hyK
    have hKge : ∀ k ∈ N \ (M ∪ M'), w k / t ≤ y k := by
      intro k hk
      have hkN : k ∈ N := (Finset.mem_sdiff.1 hk).1
      by_contra hlt'
      push Not at hlt'
      have hle := himin k (Finset.mem_filter.2 ⟨hkN, hlt'⟩)
      have hwk : w k ≤ ∑ j ∈ N \ (M ∪ M'), w j :=
        Finset.single_le_sum (fun j hj => h.nonneg j (Finset.mem_sdiff.1 hj).1) hk
      linarith
    have hsumK : (∑ k ∈ N \ (M ∪ M'), w k) / t ≤ ∑ k ∈ N \ (M ∪ M'), y k := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hKge
    have hMy := hM M hMmin
    have hM'y := hM M' hM'min
    have hwi_eq : w i = 2 * q - t + ∑ k ∈ N \ (M ∪ M'), w k := by linarith
    have hdiv : w i / t = 2 * (q / t) - 1 + (∑ k ∈ N \ (M ∪ M'), w k) / t := by
      rw [hwi_eq, add_div, sub_div, div_self htpos.ne', mul_div_assoc]
    linarith
  intro i hi
  have hsum : ∑ k ∈ N, w k / t = ∑ k ∈ N, y k := by
    rw [← Finset.sum_div, ← ht, div_self htpos.ne', hyN]
  exact ((Finset.sum_eq_sum_iff_of_le key).1 hsum i hi).symm

/-- **Exercise 289.2** (O&R, p. 289). Under the exercise's hypotheses and `q > 0`,
`x = w / w(N)` is in the nucleolus (Definition 286.1): an objection `(S, y)` with `S` losing is
countered by the winning `N \ S` (zerosum); with `S` winning it is countered by a minimal winning
`M` with `y(M) < q / w(N) = x(M)` (homogeneity), which exists by `wm_leastCoreUnique`. -/
theorem wm_mem_nucleolus [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ nucleolus (wmGame N w q) := by
  have hL := wm_leastCoreUnique h hq
  have hx := wm_mem_imputations h hq
  set t := ∑ j ∈ N, w j with ht
  have hvN : (wmGame N w q).v N = 1 := h.simple.2
  have hqt : q ≤ t := (wm_v_eq_one_iff.1 hvN).2
  have htpos : 0 < t := lt_of_lt_of_le hq hqt
  have hex : ∀ T, excess (wmGame N w q) T (fun i => w i / t) =
      (wmGame N w q).v T - (∑ i ∈ T, w i) / t := fun T => by
    simp only [excess, Finset.sum_div]
  refine ⟨hx, fun S y ⟨hS, hy, hlt⟩ => ?_⟩
  have hS' : IsCoalition N S := hS
  have hyN : ∑ i ∈ N, y i = 1 := hy.1.trans hvN
  rw [hex] at hlt
  unfold excess at hlt
  rcases wm_v_cases N w q S with h0 | h1
  · have hz := h.zerosum S hS
    change (wmGame N w q).v S + (wmGame N w q).v (N \ S) = (wmGame N w q).v N at hz
    rw [h0, hvN] at hz
    have hT1 : (wmGame N w q).v (N \ S) = 1 := by linarith
    obtain ⟨hTne, -⟩ := wm_v_eq_one_iff.1 hT1
    have hsy : ∑ i ∈ N \ S, y i + ∑ i ∈ S, y i = ∑ i ∈ N, y i := Finset.sum_sdiff hS'.2
    have hsw : ∑ i ∈ N \ S, w i + ∑ i ∈ S, w i = t := Finset.sum_sdiff hS'.2
    have hab : (∑ i ∈ N \ S, w i) / t + (∑ i ∈ S, w i) / t = 1 := by
      rw [← add_div, hsw, div_self htpos.ne']
    have hb : 0 ≤ (∑ i ∈ S, w i) / t :=
      div_nonneg (Finset.sum_nonneg fun i hi => h.nonneg i (hS'.2 hi)) htpos.le
    refine ⟨N \ S, ⟨hTne, Finset.sdiff_subset⟩, ?_, ?_⟩
    · rw [hex]
      unfold excess
      rw [hT1]
      rw [h0] at hlt
      linarith
    · rw [hex]
      unfold excess
      rw [hT1, h0]
      rw [h0] at hlt
      linarith
  · have hqS : q ≤ ∑ i ∈ S, w i := (wm_v_eq_one_iff.1 h1).2
    obtain ⟨M, hM, hyM⟩ : ∃ M, IsMinimalWinning (wmGame N w q) M ∧ ∑ i ∈ M, y i < q / t := by
      by_contra hno
      have heq := hL y hy fun M hM => not_lt.1 fun hlt' => hno ⟨M, hM, hlt'⟩
      have hSeq : ∑ i ∈ S, y i = ∑ i ∈ S, w i / t :=
        Finset.sum_congr rfl fun i hi => heq i (hS'.2 hi)
      rw [hSeq, ← Finset.sum_div] at hlt
      linarith
    have hwM : ∑ i ∈ M, w i = q := h.homogeneous M hM
    have hvM : (wmGame N w q).v M = 1 := hM.1.2
    have hqdiv : q / t ≤ (∑ i ∈ S, w i) / t := (div_le_div_iff_of_pos_right htpos).2 hqS
    refine ⟨M, hM.1.1, ?_, ?_⟩
    · rw [hex]
      unfold excess
      rw [hvM, hwM]
      linarith
    · rw [hex]
      unfold excess
      rw [hvM, h1]
      linarith

/-- **Exercise 289.2** (O&R, p. 289; Peleg 1968), corrected (E7: `q > 0`, automatic when
`|N| ≥ 2` by `wm_q_pos`): the nucleolus of a zerosum homogeneous weighted majority game in which
players outside every minimal winning coalition have weight `0` consists of `x = w / w(N)` (it
is in the nucleolus, and every point of the nucleolus agrees with it on `N`). -/
theorem exercise_289_2 [DecidableEq U] {N : Finset U} {w : U → ℝ} {q : ℝ}
    (h : PelegHyp N w q) (hq : 0 < q) :
    (fun i => w i / ∑ j ∈ N, w j) ∈ nucleolus (wmGame N w q) ∧
      ∀ y ∈ nucleolus (wmGame N w q), ∀ i ∈ N, y i = w i / ∑ j ∈ N, w j := by
  have hmem := wm_mem_nucleolus h hq
  exact ⟨hmem, fun y hy i hi => nucleolus_eq_on_N hy hmem i hi⟩

/-- **Exercise 289.2** (O&R, p. 289) as printed is false in the degenerate case `w(N) = 0` (E7):
one player with weight `0` and quota `0` satisfies all the hypotheses, the nucleolus gives the
player `1`, but `w / w(N) = 0 / 0` (`= 0` in Lean) is not even an imputation. -/
theorem exercise_289_2_printed_false :
    PelegHyp (Finset.univ : Finset (Fin 1)) (fun _ => 0) 0 ∧
      (fun i => (fun _ : Fin 1 => (0 : ℝ)) i / ∑ j : Fin 1, (fun _ : Fin 1 => (0 : ℝ)) j) ∉
        nucleolus (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0) ∧
      ∀ y ∈ nucleolus (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0), y 0 = 1 := by
  have hv1 : (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v {0} = 1 :=
    wm_v_eq_one_iff.2 ⟨Finset.singleton_nonempty 0, by simp⟩
  refine ⟨⟨fun _ _ => le_rfl, wm_isSimple_iff.2 ⟨Finset.univ_nonempty, by simp⟩,
    fun _ _ => by simp, fun S hS => ?_, fun _ _ _ => rfl⟩, fun hmem => ?_, fun y hy => ?_⟩
  · have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      obtain ⟨k, hk⟩ := hS.1
      rwa [Subsingleton.elim i k]
    subst hSu
    change _ + (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v (Finset.univ \ Finset.univ) = _
    rw [Finset.sdiff_self, TUGame.v_empty, add_zero]
    rfl
  · have h := hmem.1.2 0 (Finset.mem_univ 0)
    change (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v {0} ≤ 0 / ∑ j : Fin 1, (0 : ℝ) at h
    rw [hv1] at h
    norm_num at h
  · have h := hy.1.1
    change ∑ i : Fin 1, y i = (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v Finset.univ at h
    have hvu : (wmGame Finset.univ (fun _ : Fin 1 => (0 : ℝ)) 0).v Finset.univ = 1 :=
      wm_v_eq_one_iff.2 ⟨Finset.univ_nonempty, by simp⟩
    rw [hvu, Fin.sum_univ_one] at h
    exact h

/-! ### A concrete instance: weights `(2, 1, 1, 1)`, quota `3` (the aunt game) -/

/-- Weights `(2, 1, 1, 1)` as natural numbers. -/
def auntWeightNat (i : Fin 4) : ℕ := if i = 0 then 2 else 1

/-- Weights `(2, 1, 1, 1)`: the aunt (player `0`) has two votes. -/
def auntWeight (i : Fin 4) : ℝ := (auntWeightNat i : ℝ)

/-- The quota test `w(S) ≥ 3` in natural numbers. -/
theorem auntWeight_le_iff (S : Finset (Fin 4)) :
    (3 : ℝ) ≤ ∑ i ∈ S, auntWeight i ↔ 3 ≤ ∑ i ∈ S, auntWeightNat i := by
  rw [show ∑ i ∈ S, auntWeight i = ((∑ i ∈ S, auntWeightNat i : ℕ) : ℝ) from
    (Nat.cast_sum S auntWeightNat).symm]
  exact Nat.ofNat_le_cast

/-- `w(N) = 5`. -/
theorem auntWeight_sum : ∑ j ∈ Finset.univ, auntWeight j = 5 := by
  simp [auntWeight, auntWeightNat, Fin.sum_univ_four]
  norm_num

/-- The worths of the weighted majority game `(2, 1, 1, 1; 3)`. -/
theorem auntWM_v (S : Finset (Fin 4)) : (wmGame Finset.univ auntWeight 3).v S =
    if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i then 1 else 0 := by
  rw [wm_v]
  simp only [auntWeight_le_iff]

/-- Winning coalitions of `(2, 1, 1, 1; 3)`, decidably. -/
theorem auntWM_win_iff (S : Finset (Fin 4)) :
    IsWinning (wmGame Finset.univ auntWeight 3) S ↔
      S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i := by
  simp only [wm_isWinning_iff, IsCoalition, Finset.subset_univ, and_true, auntWeight_le_iff]

/-- Minimal winning coalitions of `(2, 1, 1, 1; 3)`, decidably. -/
theorem auntWM_minWin_iff (M : Finset (Fin 4)) :
    IsMinimalWinning (wmGame Finset.univ auntWeight 3) M ↔
      (M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
        ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i) := by
  simp only [IsMinimalWinning, auntWM_win_iff]

/-- **Exercise 289.2** (O&R, p. 289), the hypotheses hold for `(2, 1, 1, 1; 3)`: simple,
homogeneous (every minimal winning coalition — `{0, j}` and `{1, 2, 3}` — has weight `3`),
zerosum, and every player is in a minimal winning coalition. -/
theorem auntWM_pelegHyp : PelegHyp Finset.univ auntWeight 3 := by
  have hhom : ∀ M : Finset (Fin 4), ((M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
      ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i)) →
        ∑ i ∈ M, auntWeightNat i = 3 := by decide
  have hzs : ∀ S : Finset (Fin 4), S.Nonempty →
      (if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i then 1 else 0) +
        (if (Finset.univ \ S).Nonempty ∧ 3 ≤ ∑ i ∈ Finset.univ \ S, auntWeightNat i
          then 1 else 0) =
      (if (Finset.univ : Finset (Fin 4)).Nonempty ∧
          3 ≤ ∑ i ∈ (Finset.univ : Finset (Fin 4)), auntWeightNat i then 1 else (0 : ℕ)) := by
    decide
  have hmem : ∀ i : Fin 4, ∃ M : Finset (Fin 4), i ∈ M ∧
      (M.Nonempty ∧ 3 ≤ ∑ i ∈ M, auntWeightNat i) ∧
        ∀ S, S ⊂ M → ¬ (S.Nonempty ∧ 3 ≤ ∑ i ∈ S, auntWeightNat i) := by decide
  refine ⟨fun i _ => Nat.cast_nonneg _, wm_isSimple_iff.2 ⟨Finset.univ_nonempty, ?_⟩,
    fun M hM => ?_, fun S hS => ?_, fun i _ hi => ?_⟩
  · rw [auntWeight_sum]
    norm_num
  · have h := hhom M ((auntWM_minWin_iff M).1 hM)
    rw [show ∑ i ∈ M, auntWeight i = ((∑ i ∈ M, auntWeightNat i : ℕ) : ℝ) from
      (Nat.cast_sum M auntWeightNat).symm, h]
    norm_num
  · change (wmGame Finset.univ auntWeight 3).v S +
      (wmGame Finset.univ auntWeight 3).v (Finset.univ \ S) =
        (wmGame Finset.univ auntWeight 3).v Finset.univ
    rw [auntWM_v, auntWM_v, auntWM_v]
    exact_mod_cast hzs S hS.1
  · obtain ⟨M, hiM, hM⟩ := hmem i
    exact absurd hiM (hi M ((auntWM_minWin_iff M).2 hM))

/-- **Exercise 289.2** (O&R, p. 289) for `(2, 1, 1, 1; 3)`: the nucleolus consists of
`w / w(N)`. -/
theorem exercise_289_2_aunt :
    (fun i => auntWeight i / ∑ j ∈ Finset.univ, auntWeight j) ∈
        nucleolus (wmGame Finset.univ auntWeight 3) ∧
      ∀ y ∈ nucleolus (wmGame Finset.univ auntWeight 3), ∀ i ∈ Finset.univ,
        y i = auntWeight i / ∑ j ∈ Finset.univ, auntWeight j :=
  exercise_289_2 auntWM_pelegHyp (by norm_num)

/-- **Examples 282.3, 285.3** (O&R, pp. 282, 285) cross-check: the aunt game is the weighted
majority game with weights `(2, 1, 1, 1)` and quota `3`. -/
theorem wmAunt_eq : wmGame Finset.univ auntWeight 3 = auntGame := by
  have key : ∀ T : Finset (Fin 4), (T.Nonempty ∧ 3 ≤ ∑ i ∈ T, auntWeightNat i) ↔
      ((1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) ∨ (0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T ∨ 3 ∈ T))) := by decide
  unfold wmGame auntGame
  congr 1
  funext T
  simp only [auntWeight_le_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((key T).1 h1) h2
  · exact absurd ((key T).2 h2) h1
  · rfl

/-- **Exercise 289.2** (O&R, p. 289) applied to the aunt game (Examples 282.3, 285.3): its
nucleolus is `{(2/5, 1/5, 1/5, 1/5)}`. -/
theorem aunt_nucleolus : nucleolus auntGame = {![2 / 5, 1 / 5, 1 / 5, 1 / 5]} := by
  have hx : (fun i => auntWeight i / ∑ j ∈ Finset.univ, auntWeight j) =
      ![2 / 5, 1 / 5, 1 / 5, 1 / 5] := by
    funext i
    rw [auntWeight_sum]
    fin_cases i <;> simp [auntWeight, auntWeightNat]
  obtain ⟨hmem, huniq⟩ := exercise_289_2_aunt
  rw [hx, wmAunt_eq] at hmem
  rw [wmAunt_eq] at huniq
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact (huniq y hy i (Finset.mem_univ i)).trans (congrFun hx i)

/-- **Examples 285.3** (O&R, p. 285) and **Exercise 289.2** cross-check: in the aunt game the
nucleolus equals the kernel (both are `{(2/5, 1/5, 1/5, 1/5)}`; Lemma 287.1 gives `⊆`). -/
theorem aunt_nucleolus_eq_kernel : nucleolus auntGame = kernel auntGame := by
  rw [aunt_nucleolus, example_285_3]

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lucas's ten-player game: setup and step (I) (O&R, §14.2, p. 279, claim 14.2 e)

O&R remark (p. 279) that a game may have no stable set, citing Lucas (1969). This module sets up
Lucas's game (W. F. Lucas, "The proof that a game may not have a solution", RAND RM-5543, 1968 =
Trans. AMS 137 (1969) 219–229) and proves step (I) of his proof.

**Indexing.** Lucas's players `1, …, 10` are the indices `0, …, 9` of `Fin 10` (player `h` is
index `h - 1`). Lucas's odd players `1,3,5,7,9` are the indices `0,2,4,6,8` (`lucasOdd`), and
his pair `{h-1, h}` (`h` even) is `{h-2, h-1}`. In docstrings coalitions are written in Lucas's
numbering, in statements in the indices.

* The game (`lucasGame`, worth function `lucasV`): `v(N) = 5`, `v(13579) = 4`, pairs `1`,
  `3579, 1579, 1379` worth `3`, `357, 157, 137, 359, 159, 139, 1479, 3679, 5279` worth `2`,
  else `0`. Values: `lucasV_univ`, `lucasV_odd`, `lucasV_pair`, `lucasV_three`, `lucasV_two`,
  `lucasV_eq_zero`, `lucasV_singleton`; `lucas_mem_positive_of_pos`.
* Imputations `A` (`lucas_mem_imputations`), the hypercube `B` (`lucasB`, `lucasB_bounds`,
  `lucasB_sum_pair`) and the core `C = {x ∈ B : x(13579) ≥ 4}` (`lucas_mem_core_iff`).
* The regions `E_i`, `E` (`lucasEi`, `lucasE`, cyclic index quadruples `lucasCyclic`) and the
  pieces of `F` (`lucasFjk`, `lucasFp`, `lucasF79`, `lucasF135`, `lucasF`); our `F` omits
  Lucas's "`- C`", so it contains Lucas's `F`. `C ∩ E = ∅` (`lucas_core_not_E`),
  `E ∩ F = ∅` (`lucas_E_not_F`).
* Domination inside `B` (Lucas §6, (10)–(12)): only coalitions in `lucasMid` can be used, and
  only via players with `x_h < 1` (`lucas_dominates_coalition`); into `E_i` only via
  `{i, r, 7, 9}` (`lucas_dominates_Ei`).
* **Step (I)** (Lucas §5): every imputation outside `C ∪ E ∪ F` is dominated by a core point
  (`lucas_step_I`), via the pair construction for `A - B` (`lucas_dom_pair`) and the raising
  construction for `B - (C ∪ E ∪ F)` (`lucas_raise`). Lucas's case (i) names the coalition
  `{2,4,6,8,10}` (a misprint for `{1,3,5,7,9}`); the construction uses the latter.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### The game -/

/-- Lucas's odd players `{1,3,5,7,9}`, i.e. the indices `{0,2,4,6,8}`. -/
def lucasOdd : Finset (Fin 10) := {0, 2, 4, 6, 8}

/-- Lucas's pairs `{1,2}, {3,4}, {5,6}, {7,8}, {9,10}` (worth `1`). -/
def lucasPairs : Finset (Finset (Fin 10)) := {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}}

/-- Lucas's coalitions `{3,5,7,9}, {1,5,7,9}, {1,3,7,9}` (worth `3`). -/
def lucasThrees : Finset (Finset (Fin 10)) := {{2, 4, 6, 8}, {0, 4, 6, 8}, {0, 2, 6, 8}}

/-- Lucas's coalitions of worth `2`: `{3,5,7}, {1,5,7}, {1,3,7}, {3,5,9}, {1,5,9}, {1,3,9}`,
`{1,4,7,9}, {3,6,7,9}, {5,2,7,9}`. -/
def lucasTwos : Finset (Finset (Fin 10)) :=
  {{2, 4, 6}, {0, 4, 6}, {0, 2, 6}, {2, 4, 8}, {0, 4, 8}, {0, 2, 8},
    {0, 3, 6, 8}, {2, 5, 6, 8}, {1, 4, 6, 8}}

/-- The worth function of Lucas's game. -/
def lucasV (S : Finset (Fin 10)) : ℝ :=
  if S = Finset.univ then 5 else if S = lucasOdd then 4 else if S ∈ lucasPairs then 1
  else if S ∈ lucasThrees then 3 else if S ∈ lucasTwos then 2 else 0

/-- **Lucas's game** (Lucas 1969). -/
def lucasGame : TUGame (Fin 10) where
  N := Finset.univ
  v := lucasV
  v_empty := by
    have h : (∅ : Finset (Fin 10)) ≠ Finset.univ ∧ (∅ : Finset (Fin 10)) ≠ lucasOdd ∧
        (∅ : Finset (Fin 10)) ∉ lucasPairs ∧ (∅ : Finset (Fin 10)) ∉ lucasThrees ∧
        (∅ : Finset (Fin 10)) ∉ lucasTwos := by decide +kernel
    simp only [lucasV, h, ite_false]

/-- The coalitions of positive worth. -/
def lucasPositive : Finset (Finset (Fin 10)) :=
  insert Finset.univ (insert lucasOdd (lucasPairs ∪ lucasThrees ∪ lucasTwos))

/-- `v(N) = 5`. -/
theorem lucasV_univ : lucasGame.v Finset.univ = 5 := by
  simp [lucasGame, lucasV]

/-- `v(13579) = 4`. -/
theorem lucasV_odd : lucasGame.v lucasOdd = 4 := by
  have h : lucasOdd ≠ Finset.univ := by decide +kernel
  simp [lucasGame, lucasV, h]

/-- The pairs are worth `1`. -/
theorem lucasV_pair {S : Finset (Fin 10)} (hS : S ∈ lucasPairs) : lucasGame.v S = 1 := by
  have h : ∀ T ∈ lucasPairs, T ≠ Finset.univ ∧ T ≠ lucasOdd := by decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2, hS]

/-- `v(3579) = v(1579) = v(1379) = 3`. -/
theorem lucasV_three {S : Finset (Fin 10)} (hS : S ∈ lucasThrees) : lucasGame.v S = 3 := by
  have h : ∀ T ∈ lucasThrees, T ≠ Finset.univ ∧ T ≠ lucasOdd ∧ T ∉ lucasPairs := by
    decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2.1, (h S hS).2.2, hS]

/-- The nine coalitions of `lucasTwos` are worth `2`. -/
theorem lucasV_two {S : Finset (Fin 10)} (hS : S ∈ lucasTwos) : lucasGame.v S = 2 := by
  have h : ∀ T ∈ lucasTwos, T ≠ Finset.univ ∧ T ≠ lucasOdd ∧ T ∉ lucasPairs ∧
      T ∉ lucasThrees := by decide +kernel
  simp [lucasGame, lucasV, (h S hS).1, (h S hS).2.1, (h S hS).2.2.1, (h S hS).2.2.2, hS]

/-- All coalitions outside `lucasPositive` are worth `0`. -/
theorem lucasV_eq_zero {S : Finset (Fin 10)} (hS : S ∉ lucasPositive) : lucasGame.v S = 0 := by
  simp only [lucasPositive, Finset.mem_insert, Finset.mem_union, not_or] at hS
  simp [lucasGame, lucasV, hS.1, hS.2.1, hS.2.2.1.1, hS.2.2.1.2, hS.2.2.2]

/-- Single players are worth `0`. -/
theorem lucasV_singleton (i : Fin 10) : lucasGame.v {i} = 0 := by
  have h : ∀ j : Fin 10, ({j} : Finset (Fin 10)) ∉ lucasPositive := by decide +kernel
  exact lucasV_eq_zero (h i)

/-- A coalition of positive worth is one of the listed coalitions. -/
theorem lucas_mem_positive_of_pos {S : Finset (Fin 10)} (h : 0 < lucasGame.v S) :
    S ∈ lucasPositive := by
  by_contra hS
  rw [lucasV_eq_zero hS] at h
  exact lt_irrefl 0 h

/-! ### Imputations and the hypercube `B` -/

/-- The sum over all ten players, coordinatewise. -/
theorem lucas_sum_univ (x : Fin 10 → ℝ) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 := by
  simp [Fin.sum_univ_succ]
  ring

/-- The sum over Lucas's odd players. -/
theorem lucas_sum_odd (x : Fin 10 → ℝ) :
    ∑ i ∈ lucasOdd, x i = x 0 + x 2 + x 4 + x 6 + x 8 := by
  simp [lucasOdd]
  ring

/-- The imputations of Lucas's game (Lucas's `A`): nonnegative profiles summing to `5`. -/
theorem lucas_mem_imputations {x : Fin 10 → ℝ} :
    x ∈ imputations lucasGame ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 5 := by
  simp only [imputations, Set.mem_ofPred_eq, lucasV_singleton]
  rw [show lucasGame.N = Finset.univ from rfl, lucasV_univ]
  simp only [Finset.mem_univ, forall_const]
  exact And.comm

/-- Lucas's hypercube `B`: the imputations with `x(h-1,h) = 1` for every pair. -/
def lucasB (x : Fin 10 → ℝ) : Prop :=
  x ∈ imputations lucasGame ∧ x 0 + x 1 = 1 ∧ x 2 + x 3 = 1 ∧ x 4 + x 5 = 1 ∧
    x 6 + x 7 = 1 ∧ x 8 + x 9 = 1

/-- Coordinates of points of `B` lie in `[0, 1]`. -/
theorem lucasB_bounds {x : Fin 10 → ℝ} (hx : lucasB x) (i : Fin 10) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨hI, h1, h2, h3, h4, h5⟩ := hx
  have h0 := (lucas_mem_imputations.1 hI).1
  refine ⟨h0 i, ?_⟩
  fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9]

/-- In `B`, every pair has sum `1`. -/
theorem lucasB_sum_pair {x : Fin 10 → ℝ} (hx : lucasB x) {S : Finset (Fin 10)}
    (hS : S ∈ lucasPairs) : ∑ i ∈ S, x i = 1 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hx
  simp only [lucasPairs, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl <;> simpa

/-! ### The core `C` -/

/-- **Lucas, §3.** The core of Lucas's game is `C = {x ∈ B : x(13579) ≥ 4}`. -/
theorem lucas_mem_core_iff {x : Fin 10 → ℝ} :
    x ∈ lucasGame.core ↔ lucasB x ∧ 4 ≤ x 0 + x 2 + x 4 + x 6 + x 8 := by
  rw [TUGame.mem_core_iff, show lucasGame.N = Finset.univ from rfl, lucasV_univ,
    lucas_sum_univ]
  constructor
  · rintro ⟨hsum, hS⟩
    have h0 : ∀ i, 0 ≤ x i := fun i => by
      simpa [lucasV_singleton] using hS {i} ⟨Finset.singleton_nonempty i, Finset.subset_univ _⟩
    have hp : ∀ S ∈ lucasPairs, 1 ≤ ∑ i ∈ S, x i := fun S h => by
      rw [← lucasV_pair h]
      exact hS S ⟨Finset.nonempty_of_ne_empty (by rintro rfl; exact absurd h (by decide)),
        Finset.subset_univ _⟩
    have p1 := hp {0, 1} (by simp [lucasPairs])
    have p2 := hp {2, 3} (by simp [lucasPairs])
    have p3 := hp {4, 5} (by simp [lucasPairs])
    have p4 := hp {6, 7} (by simp [lucasPairs])
    have p5 := hp {8, 9} (by simp [lucasPairs])
    have ho := hS lucasOdd ⟨by decide, Finset.subset_univ _⟩
    rw [lucasV_odd, lucas_sum_odd] at ho
    simp at p1 p2 p3 p4 p5
    refine ⟨⟨lucas_mem_imputations.2 ⟨h0, by rw [lucas_sum_univ]; linarith⟩, ?_, ?_, ?_, ?_,
      ?_⟩, ho⟩ <;> linarith
  · rintro ⟨hB, ho⟩
    have hb := lucasB_bounds hB
    obtain ⟨hI, h1, h2, h3, h4, h5⟩ := hB
    refine ⟨by linarith, fun S _ => ?_⟩
    by_cases hv : lucasGame.v S ≤ 0
    · exact hv.trans (Finset.sum_nonneg fun i _ => (hb i).1)
    have hS := lucas_mem_positive_of_pos (lt_of_not_ge hv)
    obtain ⟨b0, b0'⟩ := hb 0; obtain ⟨b1, b1'⟩ := hb 1; obtain ⟨b2, b2'⟩ := hb 2
    obtain ⟨b3, b3'⟩ := hb 3; obtain ⟨b4, b4'⟩ := hb 4; obtain ⟨b5, b5'⟩ := hb 5
    obtain ⟨b6, b6'⟩ := hb 6; obtain ⟨b7, b7'⟩ := hb 7; obtain ⟨b8, b8'⟩ := hb 8
    obtain ⟨b9, b9'⟩ := hb 9
    simp only [lucasPositive, lucasPairs, lucasThrees, lucasTwos, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, or_assoc] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [lucasV_univ, lucas_sum_univ]; linarith
    · rw [lucasV_odd, lucas_sum_odd]; linarith
    iterate 5
      · rw [lucasV_pair (by simp [lucasPairs])]
        simp
        linarith
    iterate 3
      · rw [lucasV_three (by simp [lucasThrees])]
        simp
        linarith
    all_goals rw [lucasV_two (by simp [lucasTwos])]
    all_goals simp
    all_goals linarith

/-- The core lies in `B`. -/
theorem lucas_core_subset_B {x : Fin 10 → ℝ} (hx : x ∈ lucasGame.core) : lucasB x :=
  (lucas_mem_core_iff.1 hx).1

/-- A point of `B` with `x(13579) ≥ 4` is in the core. -/
theorem lucas_mem_core_of_B {x : Fin 10 → ℝ} (hx : lucasB x)
    (h : 4 ≤ x 0 + x 2 + x 4 + x 6 + x 8) : x ∈ lucasGame.core :=
  lucas_mem_core_iff.2 ⟨hx, h⟩

/-! ### The regions `E` and `F` -/

/-- The cyclic index quadruples `(i, j, k, r)` of Lucas §4, `r = j + 1`: Lucas's
`(1,3,5,4), (3,5,1,6), (5,1,3,2)`, i.e. the indices `(0,2,4,3), (2,4,0,5), (4,0,2,1)`. -/
def lucasCyclic (i j k r : Fin 10) : Prop :=
  (i = 0 ∧ j = 2 ∧ k = 4 ∧ r = 3) ∨ (i = 2 ∧ j = 4 ∧ k = 0 ∧ r = 5) ∨
    (i = 4 ∧ j = 0 ∧ k = 2 ∧ r = 1)

/-- Lucas's `E_i = {x ∈ B : x_j = x_k = 1, x_i < 1, x(79) < 1}` (indices as in
`lucasCyclic`; Lucas's players `7, 9` are the indices `6, 8`). -/
def lucasEi (i j k : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x j = 1 ∧ x k = 1 ∧ x i < 1 ∧ x 6 + x 8 < 1

/-- Lucas's `E = E_1 ∪ E_3 ∪ E_5`. -/
def lucasE (x : Fin 10 → ℝ) : Prop :=
  lucasEi 0 2 4 x ∨ lucasEi 2 4 0 x ∨ lucasEi 4 0 2 x

/-- Lucas's `F_jk = {x ∈ B : x_j = x_k = 1, x(79) ≥ 1}` (without Lucas's "`- C`"). -/
def lucasFjk (j k : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x j = 1 ∧ x k = 1 ∧ 1 ≤ x 6 + x 8

/-- Lucas's `F_p = {x ∈ B : x_p = 1, x_q < 1, x(35q), x(51q), x(13q) ≥ 2}` (without "`- C`");
`(p, q)` is `(6, 8)` (Lucas's `F_7`) or `(8, 6)` (Lucas's `F_9`). -/
def lucasFp (p q : Fin 10) (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x p = 1 ∧ x q < 1 ∧ 2 ≤ x 2 + x 4 + x q ∧ 2 ≤ x 4 + x 0 + x q ∧
    2 ≤ x 0 + x 2 + x q

/-- Lucas's `F_79 = {x ∈ B : x_7 = x_9 = 1}` (without "`- C`"). -/
def lucasF79 (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x 6 = 1 ∧ x 8 = 1

/-- Lucas's `F_135 = {x ∈ B : x_1 = x_3 = x_5 = 1}` (without "`- C`"). -/
def lucasF135 (x : Fin 10 → ℝ) : Prop :=
  lucasB x ∧ x 0 = 1 ∧ x 2 = 1 ∧ x 4 = 1

/-- Lucas's `F = F_35 ∪ F_51 ∪ F_13 ∪ F_7 ∪ F_9 ∪ F_79 ∪ F_135` (without "`- C`", so this
set contains Lucas's `F`). -/
def lucasF (x : Fin 10 → ℝ) : Prop :=
  lucasFjk 2 4 x ∨ lucasFjk 4 0 x ∨ lucasFjk 0 2 x ∨ lucasFp 6 8 x ∨ lucasFp 8 6 x ∨
    lucasF79 x ∨ lucasF135 x

/-! ### Points of `B` built from their odd coordinates -/

/-- The point of `B` with odd coordinates `a 0, a 2, a 4, a 6, a 8` (and `1 - a` on the
partners). -/
def lucasVec (a : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![a 0, 1 - a 0, a 2, 1 - a 2, a 4, 1 - a 4, a 6, 1 - a 6, a 8, 1 - a 8]

/-- `lucasVec a` agrees with `a` on the odd players. -/
theorem lucasVec_of_mem_odd (a : Fin 10 → ℝ) {h : Fin 10} (hh : h ∈ lucasOdd) :
    lucasVec a h = a h := by
  simp only [lucasOdd, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `lucasVec a` is in the core when `0 ≤ a ≤ 1` on the odd players and `a(13579) ≥ 4`. -/
theorem lucasVec_mem_core {a : Fin 10 → ℝ} (ha : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1)
    (hs : 4 ≤ ∑ h ∈ lucasOdd, a h) : lucasVec a ∈ lucasGame.core := by
  rw [lucas_sum_odd] at hs
  obtain ⟨a0, a0'⟩ := ha 0 (by simp [lucasOdd])
  obtain ⟨a2, a2'⟩ := ha 2 (by simp [lucasOdd])
  obtain ⟨a4, a4'⟩ := ha 4 (by simp [lucasOdd])
  obtain ⟨a6, a6'⟩ := ha 6 (by simp [lucasOdd])
  obtain ⟨a8, a8'⟩ := ha 8 (by simp [lucasOdd])
  refine lucas_mem_core_of_B ⟨lucas_mem_imputations.2 ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · fin_cases i <;> simp [lucasVec] <;> linarith
  · rw [lucas_sum_univ]
    simp [lucasVec]
    ring
  all_goals simp [lucasVec]
  linarith

/-! ### Step (I): the core dominates everything outside `C ∪ E ∪ F` -/

/-- **Lucas, §5, the raising construction.** Let `x ∈ B` and let `T` be a set of odd players
with `x_h < 1` on `T`, `x(T) < |T| - 1 = v(T)`. Raise `x` on `T` towards `1`,
`y_h = x_h + t (1 - x_h)` with `t (|T| - x(T)) = |T| - 1 - x(T)`, put `y_h = 1` on the other odd
players and `1 - y` on the partners: then `y` is in the core and dominates `x` via `T`. -/
theorem lucas_raise {x : Fin 10 → ℝ} (hx : lucasB x) {T : Finset (Fin 10)} {n : ℕ}
    (hT : T ⊆ lucasOdd) (hne : T.Nonempty) (hcard : T.card = n)
    (hv : lucasGame.v T = n - 1) (hlt1 : ∀ h ∈ T, x h < 1)
    (hsum : ∑ h ∈ T, x h < n - 1) :
    ∃ y ∈ lucasGame.core, Dominates lucasGame T y x := by
  have hx0 : ∀ h, 0 ≤ x h := (lucas_mem_imputations.1 hx.1).1
  obtain ⟨t, ht0, ht1, htd⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      t * (n - ∑ h ∈ T, x h) = n - 1 - ∑ h ∈ T, x h := by
    have hd : 0 < (n : ℝ) - 1 - ∑ h ∈ T, x h := by linarith
    refine ⟨((n : ℝ) - 1 - ∑ h ∈ T, x h) / (n - ∑ h ∈ T, x h), div_pos hd (by linarith), ?_, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · exact div_mul_cancel₀ _ (show (0 : ℝ) < n - ∑ h ∈ T, x h by linarith).ne'
  set a : Fin 10 → ℝ := fun h => if h ∈ T then x h + t * (1 - x h) else 1 with ha
  have haT : ∀ h ∈ T, a h = x h + t * (1 - x h) := fun h hh => by simp [ha, hh]
  have ha01 : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1 := by
    intro h _
    by_cases hh : h ∈ T
    · have h1 := hlt1 h hh
      have h0 := hx0 h
      rw [haT h hh]
      constructor <;> nlinarith [mul_pos ht0 (sub_pos.2 h1)]
    · simp [ha, hh]
  have hsumT : ∑ h ∈ T, a h = n - 1 := by
    rw [Finset.sum_congr rfl haT, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linear_combination htd
  have hodd : ∑ h ∈ lucasOdd, a h = 4 := by
    rw [← Finset.sum_sdiff hT, hsumT,
      Finset.sum_congr rfl (fun h hh => by simp [ha, (Finset.mem_sdiff.1 hh).2] :
        ∀ h ∈ lucasOdd \ T, a h = 1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := Finset.card_sdiff_add_card_eq_card hT
    rw [hcard, show lucasOdd.card = 5 by decide] at hc
    have hc' : ((lucasOdd \ T).card : ℝ) + n = 5 := by exact_mod_cast hc
    linarith
  have hcore := lucasVec_mem_core ha01 hodd.ge
  refine ⟨lucasVec a, hcore, ⟨hne, Finset.subset_univ _⟩, core_subset_imputations _ hcore,
    hx.1, fun h hh => ?_, ?_⟩
  · rw [lucasVec_of_mem_odd a (hT hh), haT h hh]
    nlinarith [mul_pos ht0 (sub_pos.2 (hlt1 h hh))]
  · rw [Finset.sum_congr rfl (fun h hh => lucasVec_of_mem_odd a (hT hh)), hsumT, hv]

/-- **Lucas, §5, `A - B`.** If a pair has `x(p, q) < 1`, the point `c⁰` modified on that pair
to `x_p + e, x_q + e` (`2e = 1 - x(p,q)`) is in the core and dominates `x` via the pair. -/
theorem lucas_dom_pair {x : Fin 10 → ℝ} (hx : x ∈ imputations lucasGame) {p q : Fin 10}
    (hpq : (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 3) ∨ (p = 4 ∧ q = 5) ∨ (p = 6 ∧ q = 7) ∨
      (p = 8 ∧ q = 9))
    (hlt : x p + x q < 1) :
    ∃ y ∈ lucasGame.core, Dominates lucasGame {p, q} y x := by
  have hx0 : ∀ h, 0 ≤ x h := (lucas_mem_imputations.1 hx).1
  have hp : p ∈ lucasOdd ∧ p ≠ q ∧ ({p, q} : Finset (Fin 10)) ∈ lucasPairs := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide +kernel
  set e : ℝ := (1 - x p - x q) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  set a : Fin 10 → ℝ := fun h => if h = p then x p + e else 1 with ha
  have hap : a p = x p + e := by simp [ha]
  have hq : lucasVec a q = 1 - a p := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have ha01 : ∀ h ∈ lucasOdd, 0 ≤ a h ∧ a h ≤ 1 := by
    intro h _
    by_cases hh : h = p
    · subst hh
      rw [hap]
      have := hx0 h
      have := hx0 q
      constructor <;> linarith
    · simp [ha, hh]
  have hodd : 4 ≤ ∑ h ∈ lucasOdd, a h := by
    rw [← Finset.add_sum_erase _ _ hp.1,
      Finset.sum_congr rfl (fun h hh => by simp [ha, (Finset.mem_erase.1 hh).1] :
        ∀ h ∈ lucasOdd.erase p, a h = 1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hp.1, show lucasOdd.card = 5 by decide]
    have := (ha01 p hp.1).1
    norm_num
    linarith
  have hcore := lucasVec_mem_core ha01 hodd
  refine ⟨lucasVec a, hcore, ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩,
    core_subset_imputations _ hcore, hx, fun h hh => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · rw [lucasVec_of_mem_odd a hp.1, hap]
      linarith
    · rw [hq, hap, he]
      linarith
  · rw [Finset.sum_pair hp.2.1, lucasVec_of_mem_odd a hp.1, hq, lucasV_pair hp.2.2]
    linarith

/-- **Lucas, §5, step (I).** Every imputation outside `C ∪ E ∪ F` is dominated by a core
point (`Dom C ⊇ (A - B) ∪ (B - (C ∪ E ∪ F))`). Our `F` omits Lucas's "`- C`", which only
strengthens the hypothesis `x ∉ F` by points of `C`, already excluded. -/
theorem lucas_step_I {x : Fin 10 → ℝ} (hx : x ∈ imputations lucasGame)
    (hC : x ∉ lucasGame.core) (hE : ¬ lucasE x) (hF : ¬ lucasF x) :
    ∃ y ∈ lucasGame.core, ∃ S, Dominates lucasGame S y x := by
  have hx0 := (lucas_mem_imputations.1 hx).1
  have hs := (lucas_mem_imputations.1 hx).2
  rw [lucas_sum_univ] at hs
  by_cases hB : lucasB x
  swap
  · have hp : x 0 + x 1 < 1 ∨ x 2 + x 3 < 1 ∨ x 4 + x 5 < 1 ∨ x 6 + x 7 < 1 ∨
        x 8 + x 9 < 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      exact hB ⟨hx, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases hp with h | h | h | h | h
    · exact (lucas_dom_pair hx (Or.inl ⟨rfl, rfl⟩) h).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inl ⟨rfl, rfl⟩)) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_dom_pair hx (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) h).imp
        fun y hy => ⟨hy.1, _, hy.2⟩
  have hodd : x 0 + x 2 + x 4 + x 6 + x 8 < 4 :=
    lt_of_not_ge fun h => hC (lucas_mem_core_of_B hB h)
  have hb := lucasB_bounds hB
  simp only [lucasE, lucasF, not_or] at hE hF
  obtain ⟨hE1, hE3, hE5⟩ := hE
  obtain ⟨hF35, hF51, hF13, hF7, hF9, hF79, hF135⟩ := hF
  rcases (hb 0).2.eq_or_lt with a0 | a0 <;> rcases (hb 2).2.eq_or_lt with a2 | a2 <;>
    rcases (hb 4).2.eq_or_lt with a4 | a4
  · exact absurd ⟨hB, a0, a2, a4⟩ hF135
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a0, a2, a4, h⟩ hE5
    · exact absurd ⟨hB, a0, a2, h⟩ hF13
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a4, a0, a2, h⟩ hE3
    · exact absurd ⟨hB, a4, a0, h⟩ hF51
  · -- only `x_1 = 1` (Lucas's player 1)
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {2, 4, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a2, a4, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {2, 4, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a2, a4, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {2, 4, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a2, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · rcases lt_or_ge (x 6 + x 8) 1 with h | h
    · exact absurd ⟨hB, a2, a4, a0, h⟩ hE1
    · exact absurd ⟨hB, a2, a4, h⟩ hF35
  · -- only `x_3 = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 4, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a4, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 4, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a4, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 4, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a0, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · -- only `x_5 = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 2, 8}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a2, a8])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      exact (lucas_raise hB (T := {0, 2, 6}) (n := 3) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
        (by simp [a0, a2, a6])
        (by rcases hd with hd | hd | hd <;> simp <;> linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 2, 6, 8}) (n := 4) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [lucasV_three (by simp [lucasThrees])]; norm_num)
        (by simp [a0, a2, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
  · -- no `x_i = 1`
    rcases (hb 6).2.eq_or_lt with a6 | a6 <;> rcases (hb 8).2.eq_or_lt with a8 | a8
    · exact absurd ⟨hB, a6, a8⟩ hF79
    · have hd : x 2 + x 4 + x 8 < 2 ∨ x 4 + x 0 + x 8 < 2 ∨ x 0 + x 2 + x 8 < 2 := by
        by_contra hc
        push Not at hc
        exact hF7 ⟨hB, a6, a8, hc.1, hc.2.1, hc.2.2⟩
      rcases hd with hd | hd | hd
      · exact (lucas_raise hB (T := {2, 4, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a2, a4, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 4, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a4, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 2, 8}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a2, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · have hd : x 2 + x 4 + x 6 < 2 ∨ x 4 + x 0 + x 6 < 2 ∨ x 0 + x 2 + x 6 < 2 := by
        by_contra hc
        push Not at hc
        exact hF9 ⟨hB, a8, a6, hc.1, hc.2.1, hc.2.2⟩
      rcases hd with hd | hd | hd
      · exact (lucas_raise hB (T := {2, 4, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a2, a4, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 4, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a4, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
      · exact (lucas_raise hB (T := {0, 2, 6}) (n := 3) (by decide +kernel)
          (Finset.insert_nonempty _ _) (by decide +kernel)
          (by rw [lucasV_two (by simp [lucasTwos])]; norm_num)
          (by simp [a0, a2, a6]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩
    · exact (lucas_raise hB (T := {0, 2, 4, 6, 8}) (n := 5) (by decide +kernel)
        (Finset.insert_nonempty _ _) (by decide +kernel)
        (by rw [show ({0, 2, 4, 6, 8} : Finset (Fin 10)) = lucasOdd from rfl,
        lucasV_odd]; norm_num)
        (by simp [a0, a2, a4, a6, a8]) (by simp; linarith)).imp fun y hy => ⟨hy.1, _, hy.2⟩

/-! ### Which coalitions can dominate inside `B` (Lucas §6, (10)–(12)) -/

/-- The coalitions of positive worth other than `N` and the pairs: `{1,3,5,7,9}`, the three
coalitions of worth `3` and the nine of worth `2`. -/
def lucasMid : Finset (Finset (Fin 10)) :=
  insert lucasOdd (lucasThrees ∪ lucasTwos)

/-- **Lucas, §6, (10)–(11).** If `y` dominates `x` via `S` and both lie in `B`, then `S` is
one of the coalitions in `lucasMid` (not `N`, not a pair, not of worth `0`), and `x_h < 1` for
all `h ∈ S` (since `x_h < y_h ≤ 1`). -/
theorem lucas_dominates_coalition {x y : Fin 10 → ℝ} (hx : lucasB x) (hy : lucasB y)
    {S : Finset (Fin 10)} (h : Dominates lucasGame S y x) :
    S ∈ lucasMid ∧ ∀ i ∈ S, x i < 1 := by
  obtain ⟨hS, hyI, hxI, hlt, hle⟩ := h
  have hx0 := (lucas_mem_imputations.1 hxI).1
  have hsum : ∑ i ∈ S, x i < ∑ i ∈ S, y i := Finset.sum_lt_sum_of_nonempty hS.1 hlt
  have hpos : 0 < lucasGame.v S :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ => hx0 i) (hsum.trans_le hle)
  have hP := lucas_mem_positive_of_pos hpos
  have hnu : S ≠ Finset.univ := by
    rintro rfl
    have h1 := (lucas_mem_imputations.1 hxI).2
    have h2 := (lucas_mem_imputations.1 hyI).2
    linarith
  have hnp : S ∉ lucasPairs := fun hp => by
    rw [lucasB_sum_pair hx hp] at hsum
    rw [lucasV_pair hp] at hle
    linarith
  refine ⟨?_, fun i hi => (hlt i hi).trans_le (lucasB_bounds hy i).2⟩
  simp only [lucasPositive, lucasMid, Finset.mem_insert, Finset.mem_union] at hP ⊢
  tauto

/-- **Lucas, §6, (12).** If `x ∈ E_i` and `y ∈ B` dominates `x` via `S`, then
`S = {i, r, 7, 9}` (indices `{i, r, 6, 8}`). -/
theorem lucas_dominates_Ei {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasB y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) : S = {i, r, 6, 8} := by
  obtain ⟨hM, h1⟩ := lucas_dominates_coalition hx.1 hy h
  have hj : j ∉ S := fun hj => by
    have := h1 j hj
    rw [hx.2.1] at this
    exact lt_irrefl 1 this
  have hk : k ∉ S := fun hk => by
    have := h1 k hk
    rw [hx.2.2.1] at this
    exact lt_irrefl 1 this
  have key : ∀ T ∈ lucasMid, j ∉ T → k ∉ T → T = {i, r, 6, 8} := by
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      decide +kernel
  exact key S hM hj hk

/-- `E` as a union over the cyclic quadruples. -/
theorem lucasE_iff {x : Fin 10 → ℝ} :
    lucasE x ↔ ∃ i j k r, lucasCyclic i j k r ∧ lucasEi i j k x := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, 2, 4, 3, Or.inl ⟨rfl, rfl, rfl, rfl⟩, h⟩
    · exact ⟨2, 4, 0, 5, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), h⟩
    · exact ⟨4, 0, 2, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), h⟩
  · rintro ⟨i, j, k, r, hc, h⟩
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Points of `E` lie in `B`. -/
theorem lucasE_B {x : Fin 10 → ℝ} (hx : lucasE x) : lucasB x := by
  rcases hx with h | h | h <;> exact h.1

/-- Points of `F` lie in `B`. -/
theorem lucasF_B {x : Fin 10 → ℝ} (hx : lucasF x) : lucasB x := by
  rcases hx with h | h | h | h | h | h | h <;> exact h.1

/-- **Lucas, §4.** `C ∩ E = ∅`. -/
theorem lucas_core_not_E {x : Fin 10 → ℝ} (hx : x ∈ lucasGame.core) : ¬ lucasE x := by
  have ho := (lucas_mem_core_iff.1 hx).2
  have hb := lucasB_bounds (lucas_core_subset_B hx)
  have b0 := (hb 0).2
  have b2 := (hb 2).2
  have b4 := (hb 4).2
  rintro (⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2, h3, h4⟩ | ⟨-, h1, h2, h3, h4⟩) <;> linarith

/-- **Lucas, §4.** `E ∩ F = ∅`. -/
theorem lucas_E_not_F {x : Fin 10 → ℝ} (hx : lucasE x) : ¬ lucasF x := by
  have hb := lucasB_bounds (lucasE_B hx)
  have b6 := (hb 6).1
  have b8 := (hb 8).1
  rcases hx with ⟨-, e1, e2, e3, e4⟩ | ⟨-, e1, e2, e3, e4⟩ | ⟨-, e1, e2, e3, e4⟩ <;>
    rintro (⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, -⟩ |
      ⟨-, f1, f2, -⟩ | ⟨-, f1, f2⟩ | ⟨-, f1, f2, f3⟩) <;> linarith

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lucas's game has no stable set (O&R, §14.2, p. 279, claim 14.2 e)

O&R remark (p. 279) that a game may have no stable set, citing Lucas (1969). This module
completes Lucas's proof (W. F. Lucas, RAND RM-5543, 1968 = Trans. AMS 137 (1969) 219–229) for
the game `lucasGame` of `ORStableSetsNucleolus.LucasGame`, which proves step (I).

**Indexing.** As in `LucasGame`, Lucas's player `h` is the index `h - 1` of `Fin 10`; Lucas's
players `7, 9` are the indices `6, 8`. A cyclic quadruple `(i, j, k, r)` (`lucasCyclic`) is one
of Lucas's `(i, j, r, k) = (1,3,4,5), (3,5,6,1), (5,1,2,3)`, i.e. the indices `(0,2,4,3)`,
`(2,4,0,5)`, `(4,0,2,1)`, with `r = j + 1` (Lucas) and `T_i = {i, r, 7, 9}`.

* Points of `B` from odd coordinates (`lucas_B_mk`); `E ≠ ∅` (`lucasE_nonempty`).
* Domination at a point of `E_i` (`lucas_dom_Ei_unpack`): only via `T_i`, with
  `y_r > 0` and `y(T_i) ≤ 2`.
* **Step (II)** (Lucas §6, (13)–(14)): no point of `C ∪ F` dominates a point of `E`
  (`lucas_step_II`).
* Domination within `E` (Lucas §7): `y ∈ E` dominates `x ∈ E_i` iff `y ∈ E_j`, `y_7 > x_7`,
  `y_9 > x_9` and `y(i r 7 9) ≤ 2`, i.e. `y_7 + y_9 ≤ y_j` (`lucas_dom_E_char`,
  `lucas_dom_E_mk`). The regions `G_h(z)` (`lucasG`): `E ∩ Dom⁻¹ x = G_j(x)` for `x ∈ E_i`
  (`lucas_dominators_eq_G`), and `G_j(x) ≠ ∅` (`lucasG_nonempty`).
* **Step (III)** (Lucas §7, (15)–(18)): `E` has no solution, i.e. no `K ⊆ E` is internally
  stable and dominates every point of `E \ K` (`lucas_step_III`). Only the inclusions `⊆` of
  Lucas's identities `E ∩ Dom⁻¹ G_k(z) = G_i(z)`, `E ∩ Dom⁻¹ G_j(z) = G_k(z)` are used, and
  his unproved "`Dom G_j(z) ⊇ G_i(z)`" is proved by an explicit construction.
* **Main theorem** (`lucasGame_not_exists_stableSet`): Lucas's game has no stable set.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### Domination at a point of `E_i` -/

/-- **Lucas, §6, (12).** If `y ∈ B` dominates `x ∈ E_i` (via some `S`, necessarily
`T_i = {i, r, 7, 9}`), then `y_i > x_i`, `y_r > 0`, `y_7 > x_7`, `y_9 > x_9` and
`y(i r 7 9) ≤ v(T_i) = 2`. -/
theorem lucas_dom_Ei_unpack {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasB y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) :
    x i < y i ∧ 0 < y r ∧ x 6 < y 6 ∧ x 8 < y 8 ∧ y i + y r + y 6 + y 8 ≤ 2 := by
  have hS := lucas_dominates_Ei hc hx hy h
  subst hS
  obtain ⟨-, -, -, hlt, hle⟩ := h
  have hxb := hx.1
  have hxj := hx.2.1
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.2.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩
  · rw [lucasV_two (by decide +kernel)] at hle
    have := hxb.2.1
    simp only [Fin.isValue, Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, forall_eq_or_imp,
      forall_eq] at hle hlt
    refine ⟨hlt.1, by linarith [hlt.2.1], hlt.2.2.1, hlt.2.2.2, by linarith⟩

/-- A point of the hypercube `B` from its odd coordinates `c_1, c_3, c_5, c_7, c_9 ∈ [0, 1]`
(the even coordinates are `1 - c_{h-1}`). -/
theorem lucas_B_mk {c0 c2 c4 c6 c8 : ℝ} (h0 : 0 ≤ c0) (h0' : c0 ≤ 1) (h2 : 0 ≤ c2)
    (h2' : c2 ≤ 1) (h4 : 0 ≤ c4) (h4' : c4 ≤ 1) (h6 : 0 ≤ c6) (h6' : c6 ≤ 1) (h8 : 0 ≤ c8)
    (h8' : c8 ≤ 1) :
    lucasB ![c0, 1 - c0, c2, 1 - c2, c4, 1 - c4, c6, 1 - c6, c8, 1 - c8] := by
  refine ⟨lucas_mem_imputations.2 ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · rw [lucas_sum_univ]
    simp
    ring
  all_goals simp

/-- A point of `E_i` lies in `E`. -/
theorem lucasEi_E {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x : Fin 10 → ℝ}
    (hx : lucasEi i j k x) : lucasE x :=
  lucasE_iff.2 ⟨i, j, k, r, hc, hx⟩

/-- `E` is nonempty: the point with Lucas's `x_3 = x_5 = 1`, `x_1 = x_7 = x_9 = 0` lies in
`E_1`. -/
theorem lucasE_nonempty : lucasE ![0, 1 - 0, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0, 0, 1 - 0] := by
  refine Or.inl ⟨lucas_B_mk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Step (II): `C ∪ F` dominates no point of `E` -/

/-- **Lucas, §6, step (II)**, `E ∩ Dom (C ∪ F) = ∅` (with (13) for `C` and (14) for `F`): no
point `y` of the core or of `F` dominates a point `x ∈ E`, via any coalition. Domination is
only possible via `T_i = {i, r, 7, 9}` (`lucas_dom_Ei_unpack`), and then `y_r > 0` and
`y(i r 7 9) ≤ 2` contradict each of `C`, `F_{jk}`, `F_p`, `F_{79}`, `F_{135}`. -/
theorem lucas_step_II {x y : Fin 10 → ℝ} (hx : lucasE x) (hy : y ∈ lucasGame.core ∨ lucasF y)
    (S : Finset (Fin 10)) : ¬ Dominates lucasGame S y x := by
  intro h
  obtain ⟨i, j, k, r, hc, hxi⟩ := lucasE_iff.1 hx
  have hyB : lucasB y := hy.elim lucas_core_subset_B lucasF_B
  obtain ⟨d1, d2, d3, d4, d5⟩ := lucas_dom_Ei_unpack hc hxi hyB h
  have hb := lucasB_bounds hyB
  obtain ⟨y0, y0'⟩ := hb 0
  obtain ⟨y2, y2'⟩ := hb 2
  obtain ⟨y4, y4'⟩ := hb 4
  obtain ⟨y6, y6'⟩ := hb 6
  obtain ⟨y8, y8'⟩ := hb 8
  obtain ⟨-, p0, p2, p4, p6, p8⟩ := hyB
  have hy' : 4 ≤ y 0 + y 2 + y 4 + y 6 + y 8 ∨ lucasF y :=
    hy.imp (fun hC => (lucas_mem_core_iff.1 hC).2) id
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hy' with hC | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ | ⟨-, f1, f2, f3⟩ |
      ⟨-, f1, f2, f3, f4, f5⟩ | ⟨-, f1, f2, f3, f4, f5⟩ | ⟨-, f1, f2⟩ | ⟨-, f1, f2, f3⟩ <;>
    linarith

/-! ### Domination within `E` and the regions `G_h(z)` -/

/-- **Lucas, §7**, the regions `G_h(z) = {x ∈ E_h : x_7 > z_7, x_9 > z_9, x(h' h+1 7 9) ≤ 2}`,
`h'` the predecessor of `h` in the cycle `1 → 3 → 5 → 1`. On `E_h` one has `x_{h'} = 1` and
`x_{h+1} = 1 - x_h`, so the last condition reads `x_7 + x_9 ≤ x_h`. Here `(h, a, b)` is the
cyclic triple starting at `h` (so `lucasEi h a b` is `E_h`). -/
def lucasG (h a b : Fin 10) (z x : Fin 10 → ℝ) : Prop :=
  lucasEi h a b x ∧ z 6 < x 6 ∧ z 8 < x 8 ∧ x 6 + x 8 ≤ x h

/-- **Lucas, §7**, domination within `E`: if `y ∈ E` dominates `x ∈ E_i`, then `y ∈ G_j(x)`,
i.e. `y ∈ E_j`, `y_7 > x_7`, `y_9 > x_9` and `y_7 + y_9 ≤ y_j` (Lucas's `y(i r 7 9) ≤ 2`).
(Points of `E_i ∪ E_k` have `y_j = 1`, hence `y_r = 0`, and cannot dominate via `T_i`.) -/
theorem lucas_dom_E_char {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasE y) {S : Finset (Fin 10)}
    (h : Dominates lucasGame S y x) : lucasG j k i x y := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := lucas_dom_Ei_unpack hc hx (lucasE_B hy) h
  obtain ⟨-, p0, p2, p4, p6, p8⟩ := lucasE_B hy
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hy with ⟨hB, e1, e2, e3, e4⟩ | ⟨hB, e1, e2, e3, e4⟩ | ⟨hB, e1, e2, e3, e4⟩ <;>
    first
    | exact ⟨⟨hB, e1, e2, e3, e4⟩, d3, d4, by linarith⟩
    | (exfalso; linarith)

/-- **Lucas, §7**, the converse: every `y ∈ G_j(x)` dominates `x ∈ E_i` via
`T_i = {i, r, 7, 9}` (`y_i = 1 > x_i`, `y_r = 1 - y_j > 0 = x_r`, and
`y(i r 7 9) = 2 - y_j + y_7 + y_9 ≤ 2 = v(T_i)`). -/
theorem lucas_dom_E_mk {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x y : Fin 10 → ℝ}
    (hx : lucasEi i j k x) (hy : lucasG j k i x y) : Dominates lucasGame {i, r, 6, 8} y x := by
  obtain ⟨⟨hB, e1, e2, e3, e4⟩, g1, g2, g3⟩ := hy
  obtain ⟨hxB, x1, x2, x3, x4⟩ := hx
  obtain ⟨hyI, p0, p2, p4, p6, p8⟩ := hB
  obtain ⟨hxI, q0, q2, q4, q6, q8⟩ := hxB
  refine ⟨⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩, hyI, hxI, ?_, ?_⟩ <;>
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals first
    | (intro h hh
       simp only [Finset.mem_insert, Finset.mem_singleton] at hh
       rcases hh with rfl | rfl | rfl | rfl <;> linarith)
    | (rw [lucasV_two (by decide +kernel)]
       simp
       linarith)

/-- The successor of a cyclic quadruple `(i, j, k, r)` is again cyclic: `(j, k, i, r')`. -/
theorem lucasCyclic_next {i j k r : Fin 10} (hc : lucasCyclic i j k r) :
    ∃ r', lucasCyclic j k i r' := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨5, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨1, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨3, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Lucas, §7**, `E ∩ Dom⁻¹ x = G_j(x)` for `x ∈ E_i`: the points of `E` dominating `x` are
exactly the points of `G_j(x)`. -/
theorem lucas_dominators_eq_G {i j k r : Fin 10} (hc : lucasCyclic i j k r)
    {x y : Fin 10 → ℝ} (hx : lucasEi i j k x) :
    (lucasE y ∧ ∃ S, Dominates lucasGame S y x) ↔ lucasG j k i x y := by
  constructor
  · rintro ⟨hy, S, h⟩
    exact lucas_dom_E_char hc hx hy h
  · intro hy
    obtain ⟨r', hc'⟩ := lucasCyclic_next hc
    exact ⟨lucasEi_E hc' hy.1, _, lucas_dom_E_mk hc hx hy⟩

/-- **Lucas, §7**, `G_j(x) ≠ ∅` for `x ∈ E_i` ("it is clear that the `G_j(y)` are
nonempty"): with `ε = (1 - x_7 - x_9)/4 > 0`, the point of `E_j` with `y_7 = x_7 + ε`,
`y_9 = x_9 + ε` and `y_j = y_7 + y_9 < 1` lies in `G_j(x)`. -/
theorem lucasG_nonempty {i j k r : Fin 10} (hc : lucasCyclic i j k r) {x : Fin 10 → ℝ}
    (hx : lucasEi i j k x) : ∃ y, lucasG j k i x y := by
  obtain ⟨hxB, -, -, -, h4⟩ := hx
  obtain ⟨x6, -⟩ := lucasB_bounds hxB 6
  obtain ⟨x8, -⟩ := lucasB_bounds hxB 8
  set e : ℝ := (1 - x 6 - x 8) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : x 6 + x 8 + 2 * e < 1 := by rw [he]; linarith
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨![1, 1 - 1, x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), 1, 1 - 1, x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by norm_num) le_rfl (by linarith)
      (by linarith) (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨![1, 1 - 1, 1, 1 - 1, x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by norm_num) le_rfl (by norm_num)
      le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · refine ⟨![x 6 + x 8 + 2 * e, 1 - (x 6 + x 8 + 2 * e), 1, 1 - 1, 1, 1 - 1, x 6 + e,
      1 - (x 6 + e), x 8 + e, 1 - (x 8 + e)], ⟨lucas_B_mk (by linarith) (by linarith)
      (by norm_num) le_rfl (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-! ### Step (III): `E` has no solution -/

/-- **Lucas, §7, (15)–(18)**, for a fixed cyclic triple `(i, j, k)` and `z ∈ K ∩ E_j`. Here `K`
is a subset of `E` that is internally stable and dominates every point of `E \ K` (Lucas's
(3'), (4')).
* (15) `K ∩ G_k(z) = ∅`: points of `G_k(z)` dominate `z`.
* (16) `K ∩ G_i(z) ≠ ∅`: a point `w ∈ G_k(z)` is not in `K`, so it is dominated by some
  `u ∈ K`, and `u ∈ G_i(w) ⊆ G_i(z)`.
* (17) `G_j(z) ⊆ K`: a point of `G_j(z) \ K` would be dominated by a point of
  `G_k(z) ∩ K`.
* (18) `u ∈ G_i(z)` is dominated by a point `w ∈ G_j(u) ⊆ G_j(z) ⊆ K`, contradicting internal
  stability. -/
theorem lucas_step_III_aux {i j k ri rj rk : Fin 10} (hci : lucasCyclic i j k ri)
    (hcj : lucasCyclic j k i rj) (hck : lucasCyclic k i j rk) {K : Set (Fin 10 → ℝ)}
    (hK : ∀ x ∈ K, lucasE x) (hint : ∀ y ∈ K, ∀ x ∈ K, ∀ S, ¬ Dominates lucasGame S y x)
    (hext : ∀ x, lucasE x → x ∉ K → ∃ y ∈ K, ∃ S, Dominates lucasGame S y x)
    {z : Fin 10 → ℝ} (hzK : z ∈ K) (hz : lucasEi j k i z) : False := by
  -- (15)
  have h15 : ∀ w, lucasG k i j z w → w ∉ K := fun w hw hwK =>
    hint w hwK z hzK _ (lucas_dom_E_mk hcj hz hw)
  -- (16)
  obtain ⟨w, hw⟩ := lucasG_nonempty hcj hz
  obtain ⟨u, huK, S, hu⟩ := hext w (lucasEi_E hck hw.1) (h15 w hw)
  have hu' : lucasG i j k w u := lucas_dom_E_char hck hw.1 (hK u huK) hu
  have hG : lucasG i j k z u :=
    ⟨hu'.1, hw.2.1.trans hu'.2.1, hw.2.2.1.trans hu'.2.2.1, hu'.2.2.2⟩
  -- (17)
  have h17 : ∀ x, lucasG j k i z x → x ∈ K := by
    intro x hx
    by_contra hxK
    obtain ⟨v, hvK, S', hv⟩ := hext x (lucasEi_E hcj hx.1) hxK
    have hv' : lucasG k i j x v := lucas_dom_E_char hcj hx.1 (hK v hvK) hv
    exact h15 v ⟨hv'.1, hx.2.1.trans hv'.2.1, hx.2.2.1.trans hv'.2.2.1, hv'.2.2.2⟩ hvK
  -- (18)
  obtain ⟨w', hw'⟩ := lucasG_nonempty hci hG.1
  exact hint w' (h17 w' ⟨hw'.1, hG.2.1.trans hw'.2.1, hG.2.2.1.trans hw'.2.2.1, hw'.2.2.2⟩)
    u huK _ (lucas_dom_E_mk hci hG.1 hw')

/-- **Lucas, §7, step (III)**: there is no solution `K'` for `E`, i.e. no `K ⊆ E` that is
internally stable (no point of `K` dominates another, Lucas's (3')) and dominates every point
of `E \ K` (Lucas's (4')). `K ≠ ∅` because `E ≠ ∅`; a point `z ∈ K` lies in some `E_j`, and
`lucas_step_III_aux` applies to the cyclic triple with middle `j`. -/
theorem lucas_step_III : ¬ ∃ K : Set (Fin 10 → ℝ), (∀ x ∈ K, lucasE x) ∧
    (∀ y ∈ K, ∀ x ∈ K, ∀ S, ¬ Dominates lucasGame S y x) ∧
    (∀ x, lucasE x → x ∉ K → ∃ y ∈ K, ∃ S, Dominates lucasGame S y x) := by
  rintro ⟨K, hK, hint, hext⟩
  obtain ⟨z, hzK⟩ : K.Nonempty := by
    by_cases he : ![0, 1 - 0, 1, 1 - 1, 1, 1 - 1, 0, 1 - 0, 0, 1 - 0] ∈ K
    · exact ⟨_, he⟩
    · obtain ⟨y, hy, -⟩ := hext _ lucasE_nonempty he
      exact ⟨y, hy⟩
  rcases hK z hzK with h | h | h
  · exact lucas_step_III_aux (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hK hint hext hzK h
  · exact lucas_step_III_aux (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hK hint
      hext hzK h
  · exact lucas_step_III_aux (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hK hint hext hzK h

/-! ### Main theorem -/

/-- **Claim 14.2 e** (O&R, §14.2, p. 279; Lucas 1969): Lucas's ten-player game has no stable
set. Proof (Lucas §4): a stable set `Y` contains the core (`proposition_279_2_a`), hence by
step (I) (`lucas_step_I`) and internal stability `Y ⊆ C ∪ E ∪ F`. By step (II)
(`lucas_step_II`) a point of `E \ Y` can only be dominated by a point of `Y ∩ E`, so
`Y ∩ E` would be a solution for `E`, contradicting step (III) (`lucas_step_III`). -/
theorem lucasGame_not_exists_stableSet : ¬ ∃ Y, IsStableSet lucasGame Y := by
  rintro ⟨Y, hY⟩
  have hcore := proposition_279_2_a hY
  obtain ⟨hYA, hint, hext⟩ := hY
  have hsub : ∀ y ∈ Y, y ∈ lucasGame.core ∨ lucasE y ∨ lucasF y := by
    intro y hy
    by_cases hC : y ∈ lucasGame.core
    · exact Or.inl hC
    by_cases hE : lucasE y
    · exact Or.inr (Or.inl hE)
    by_cases hF : lucasF y
    · exact Or.inr (Or.inr hF)
    obtain ⟨c, hc, S, hd⟩ := lucas_step_I (hYA hy) hC hE hF
    exact absurd hd (hint y hy c (hcore hc) S)
  refine lucas_step_III ⟨{x | x ∈ Y ∧ lucasE x}, fun x hx => hx.2,
    fun y hy x hx S => hint x hx.1 y hy.1 S, fun x hx hxK => ?_⟩
  have hxY : x ∉ Y := fun h => hxK ⟨h, hx⟩
  obtain ⟨y, hy, S, hd⟩ := hext x (lucasE_B hx).1 hxY
  rcases hsub y hy with hC | hE | hF
  · exact absurd hd (lucas_step_II hx (Or.inl hC) S)
  · exact ⟨y, ⟨hy, hE⟩, S, hd⟩
  · exact absurd hd (lucas_step_II hx (Or.inr hF) S)

end OR.StableSetsNucleolus

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

set_option linter.style.longLine false
#print axioms OR.StableSetsNucleolus.imputations
#print axioms OR.StableSetsNucleolus.mem_imputations
#print axioms OR.StableSetsNucleolus.excess
#print axioms OR.StableSetsNucleolus.excess_N_eq_zero
#print axioms OR.StableSetsNucleolus.imputations_nonempty_iff
#print axioms OR.StableSetsNucleolus.cohesive_sum_singletons_le
#print axioms OR.StableSetsNucleolus.imputations_nonempty_of_cohesive
#print axioms OR.StableSetsNucleolus.cohesive_add_sum_singletons
#print axioms OR.StableSetsNucleolus.core_subset_imputations
#print axioms OR.StableSetsNucleolus.Dominates
#print axioms OR.StableSetsNucleolus.domSet
#print axioms OR.StableSetsNucleolus.blocks_of_dominates
#print axioms OR.StableSetsNucleolus.not_dominates_of_mem_core
#print axioms OR.StableSetsNucleolus.exists_dominates_of_sum_lt
#print axioms OR.StableSetsNucleolus.claim_14_2_a
#print axioms OR.StableSetsNucleolus.core_subset_undominated
#print axioms OR.StableSetsNucleolus.claim_14_2_b
#print axioms OR.StableSetsNucleolus.basicNoncohesiveGame
#print axioms OR.StableSetsNucleolus.claim_14_2_b_printed_false
#print axioms OR.StableSetsNucleolus.IsInternallyStable
#print axioms OR.StableSetsNucleolus.IsExternallyStable
#print axioms OR.StableSetsNucleolus.IsStableSet
#print axioms OR.StableSetsNucleolus.definition_279_1
#print axioms OR.StableSetsNucleolus.claim_14_2_c_internal
#print axioms OR.StableSetsNucleolus.claim_14_2_c_external
#print axioms OR.StableSetsNucleolus.claim_14_2_c
#print axioms OR.StableSetsNucleolus.proposition_279_2_a
#print axioms OR.StableSetsNucleolus.proposition_279_2_b
#print axioms OR.StableSetsNucleolus.proposition_279_2_c
#print axioms OR.StableSetsNucleolus.IsWinning
#print axioms OR.StableSetsNucleolus.IsMinimalWinning
#print axioms OR.StableSetsNucleolus.IsDummy
#print axioms OR.StableSetsNucleolus.exercise_280_1
#print axioms OR.StableSetsNucleolus.basicSimpleNoncohesiveGame
#print axioms OR.StableSetsNucleolus.exercise_280_1_printed_false
#print axioms OR.StableSetsNucleolus.exercise_280_4
#print axioms OR.StableSetsNucleolus.ofWeights_mem_imputations_iff
#print axioms OR.StableSetsNucleolus.ofWeights_imputations_isStableSet
#print axioms OR.StableSetsNucleolus.ofWeights_core_isStableSet
#print axioms OR.StableSetsNucleolus.ofWeights_isDummy
#print axioms OR.StableSetsNucleolus.unanimityGame_minimalWinning
#print axioms OR.StableSetsNucleolus.stable_fin3_eq_or
#print axioms OR.StableSetsNucleolus.stable_fin3_others
#print axioms OR.StableSetsNucleolus.stable_fin3_sum
#print axioms OR.StableSetsNucleolus.majority3_mem_imputations
#print axioms OR.StableSetsNucleolus.majority3_dominates_iff
#print axioms OR.StableSetsNucleolus.majority3Y
#print axioms OR.StableSetsNucleolus.majority3Y_vals
#print axioms OR.StableSetsNucleolus.majority3Y_zero_unique
#print axioms OR.StableSetsNucleolus.majority3Y_subset
#print axioms OR.StableSetsNucleolus.example_279_3_a
#print axioms OR.StableSetsNucleolus.claim_14_2_g_a
#print axioms OR.StableSetsNucleolus.majority3Yic
#print axioms OR.StableSetsNucleolus.example_279_3_b
#print axioms OR.StableSetsNucleolus.claim_14_2_g_b
#print axioms OR.StableSetsNucleolus.majority3Yic_two_mem
#print axioms OR.StableSetsNucleolus.claim_14_2_d
#print axioms OR.StableSetsNucleolus.claim_14_2_d_infinite
#print axioms OR.StableSetsNucleolus.claim_14_2_d_large
#print axioms OR.StableSetsNucleolus.indivGame_v_singleton
#print axioms OR.StableSetsNucleolus.indivGame_mem_imputations
#print axioms OR.StableSetsNucleolus.indivEqualTreatment
#print axioms OR.StableSetsNucleolus.exercise_280_2
#print axioms OR.StableSetsNucleolus.IsAbstractStable
#print axioms OR.StableSetsNucleolus.abstractCore
#print axioms OR.StableSetsNucleolus.exercise_280_5_a
#print axioms OR.StableSetsNucleolus.abstractCore_imputations
#print axioms OR.StableSetsNucleolus.abstract_core_subset
#print axioms OR.StableSetsNucleolus.abstract_eq_of_subset
#print axioms OR.StableSetsNucleolus.abstract_eq_core
#print axioms OR.StableSetsNucleolus.exchIR
#print axioms OR.StableSetsNucleolus.exchDom
#print axioms OR.StableSetsNucleolus.exch_core_eq_abstractCore
#print axioms OR.StableSetsNucleolus.exercise_280_5_b_core
#print axioms OR.StableSetsNucleolus.exercise_280_5_b
#print axioms OR.StableSetsNucleolus.sellerBuyersGame
#print axioms OR.StableSetsNucleolus.sbPt
#print axioms OR.StableSetsNucleolus.sbPt_zero
#print axioms OR.StableSetsNucleolus.sbPt_one
#print axioms OR.StableSetsNucleolus.sbPt_two
#print axioms OR.StableSetsNucleolus.sellerBuyers_mem_imputations
#print axioms OR.StableSetsNucleolus.sellerBuyers_dominates_iff
#print axioms OR.StableSetsNucleolus.sellerBuyers_dominates_iff_R
#print axioms OR.StableSetsNucleolus.exercise_280_3_core
#print axioms OR.StableSetsNucleolus.sbPt_mem_core
#print axioms OR.StableSetsNucleolus.sbPt_mem_imputations
#print axioms OR.StableSetsNucleolus.sellerBuyers_core_not_dom_R
#print axioms OR.StableSetsNucleolus.sellerBuyers_core_dom_out
#print axioms OR.StableSetsNucleolus.SellerBuyersAdmissible
#print axioms OR.StableSetsNucleolus.sellerBuyersCurve
#print axioms OR.StableSetsNucleolus.sellerBuyersY
#print axioms OR.StableSetsNucleolus.sellerBuyersAdmissible_zero
#print axioms OR.StableSetsNucleolus.sellerBuyersAdmissible_linear
#print axioms OR.StableSetsNucleolus.SellerBuyersAdmissible.bounds
#print axioms OR.StableSetsNucleolus.sellerBuyersCurve_facts
#print axioms OR.StableSetsNucleolus.sbPt_mem_curve
#print axioms OR.StableSetsNucleolus.exercise_280_3_a
#print axioms OR.StableSetsNucleolus.exercise_280_3_b
#print axioms OR.StableSetsNucleolus.exercise_280_3
#print axioms OR.StableSetsNucleolus.exercise_280_3_infinite
#print axioms OR.StableSetsNucleolus.sellerBuyers_dominates_nonpos
#print axioms OR.StableSetsNucleolus.exercise_280_3_nonpos
#print axioms OR.StableSetsNucleolus.IsBSObjection
#print axioms OR.StableSetsNucleolus.IsBSCounterobjection
#print axioms OR.StableSetsNucleolus.bargainingSet
#print axioms OR.StableSetsNucleolus.definition_282_1
#print axioms OR.StableSetsNucleolus.IsBSObjection.ne
#print axioms OR.StableSetsNucleolus.bsObjection_exists_iff
#print axioms OR.StableSetsNucleolus.bsCounter_exists_iff
#print axioms OR.StableSetsNucleolus.bsCounter_exists_iff_of_eq
#print axioms OR.StableSetsNucleolus.bsCounter_of_excess_le
#print axioms OR.StableSetsNucleolus.bsCounter_singleton
#print axioms OR.StableSetsNucleolus.mem_bargainingSet_of_forall_exists_max
#print axioms OR.StableSetsNucleolus.swap_coalition
#print axioms OR.StableSetsNucleolus.claim_14_3_c
#print axioms OR.StableSetsNucleolus.core_subset_bargainingSet
#print axioms OR.StableSetsNucleolus.bargainingSet_subset_imputations
#print axioms OR.StableSetsNucleolus.bs_fin3_subset
#print axioms OR.StableSetsNucleolus.bs_fin3_third
#print axioms OR.StableSetsNucleolus.majority3_v_pair
#print axioms OR.StableSetsNucleolus.majority3_v_singleton
#print axioms OR.StableSetsNucleolus.example_282_2_objection_iff
#print axioms OR.StableSetsNucleolus.majority3_bs_le
#print axioms OR.StableSetsNucleolus.example_282_2
#print axioms OR.StableSetsNucleolus.auntGame
#print axioms OR.StableSetsNucleolus.aunt_N
#print axioms OR.StableSetsNucleolus.fin4_sum
#print axioms OR.StableSetsNucleolus.aunt_v_le_one
#print axioms OR.StableSetsNucleolus.aunt_v_cases
#print axioms OR.StableSetsNucleolus.aunt_mem_imputations
#print axioms OR.StableSetsNucleolus.aunt_ne_zero_cases
#print axioms OR.StableSetsNucleolus.aunt_bs_le
#print axioms OR.StableSetsNucleolus.aunt_bs_ge
#print axioms OR.StableSetsNucleolus.aunt_bs_le_fifth
#print axioms OR.StableSetsNucleolus.aunt_mem_bs
#print axioms OR.StableSetsNucleolus.example_282_3_a
#print axioms OR.StableSetsNucleolus.aunt_isSimple
#print axioms OR.StableSetsNucleolus.example_282_3_b
#print axioms OR.StableSetsNucleolus.market_N
#print axioms OR.StableSetsNucleolus.market_v_singleton
#print axioms OR.StableSetsNucleolus.market_v_univ
#print axioms OR.StableSetsNucleolus.market_mem_imputations
#print axioms OR.StableSetsNucleolus.MarketCfg
#print axioms OR.StableSetsNucleolus.MarketCfg.swap
#print axioms OR.StableSetsNucleolus.MarketCfg.ne
#print axioms OR.StableSetsNucleolus.fin5_sum
#print axioms OR.StableSetsNucleolus.market_sum
#print axioms OR.StableSetsNucleolus.market_v
#print axioms OR.StableSetsNucleolus.market_workers_unanswered
#print axioms OR.StableSetsNucleolus.market_owners_unanswered
#print axioms OR.StableSetsNucleolus.market_sym_sum
#print axioms OR.StableSetsNucleolus.market_sym_max
#print axioms OR.StableSetsNucleolus.market_sym_mem_bs
#print axioms OR.StableSetsNucleolus.exercise_283_1_a
#print axioms OR.StableSetsNucleolus.exercise_283_1_b
#print axioms OR.StableSetsNucleolus.IsKObjection
#print axioms OR.StableSetsNucleolus.IsKCounterobjection
#print axioms OR.StableSetsNucleolus.kernel
#print axioms OR.StableSetsNucleolus.definition_284_1
#print axioms OR.StableSetsNucleolus.kernel_subset_imputations
#print axioms OR.StableSetsNucleolus.maxExcess
#print axioms OR.StableSetsNucleolus.maxExcess_finite
#print axioms OR.StableSetsNucleolus.le_maxExcess
#print axioms OR.StableSetsNucleolus.exists_maxExcess_eq
#print axioms OR.StableSetsNucleolus.maxExcess_eq_of
#print axioms OR.StableSetsNucleolus.claim_14_3_g
#print axioms OR.StableSetsNucleolus.not_mem_kernel_iff
#print axioms OR.StableSetsNucleolus.mem_kernel_of_forall_exists_max
#print axioms OR.StableSetsNucleolus.lemma_285_1
#print axioms OR.StableSetsNucleolus.majority3_maxExcess
#print axioms OR.StableSetsNucleolus.example_285_2
#print axioms OR.StableSetsNucleolus.example_285_2_direct
#print axioms OR.StableSetsNucleolus.aunt_v_eq
#print axioms OR.StableSetsNucleolus.example_285_3_s
#print axioms OR.StableSetsNucleolus.example_285_3
#print axioms OR.StableSetsNucleolus.market_kernel_eq
#print axioms OR.StableSetsNucleolus.claim_14_3_h_core
#print axioms OR.StableSetsNucleolus.ntuBSObjection
#print axioms OR.StableSetsNucleolus.ntuBSCounterobjection
#print axioms OR.StableSetsNucleolus.ntuBargainingSet
#print axioms OR.StableSetsNucleolus.claim_14_3_h
#print axioms OR.StableSetsNucleolus.IsNObjection
#print axioms OR.StableSetsNucleolus.IsNCounterobjection
#print axioms OR.StableSetsNucleolus.nucleolus
#print axioms OR.StableSetsNucleolus.definition_286_1
#print axioms OR.StableSetsNucleolus.nucleolus_subset_imputations
#print axioms OR.StableSetsNucleolus.excess_lt_excess_iff
#print axioms OR.StableSetsNucleolus.claim_14_3_k
#print axioms OR.StableSetsNucleolus.card_coalitions
#print axioms OR.StableSetsNucleolus.sortedExcess
#print axioms OR.StableSetsNucleolus.sortedExcess_pairwise
#print axioms OR.StableSetsNucleolus.sortedExcess_coe
#print axioms OR.StableSetsNucleolus.length_sortedExcess
#print axioms OR.StableSetsNucleolus.LexLt
#print axioms OR.StableSetsNucleolus.IsLexMin
#print axioms OR.StableSetsNucleolus.excessCount
#print axioms OR.StableSetsNucleolus.countP_cons_eq_zero
#print axioms OR.StableSetsNucleolus.countP_cons_pos
#print axioms OR.StableSetsNucleolus.lex_lt_iff_countP
#print axioms OR.StableSetsNucleolus.countP_sortedExcess
#print axioms OR.StableSetsNucleolus.lexLt_iff_count
#print axioms OR.StableSetsNucleolus.lexLt_asymm
#print axioms OR.StableSetsNucleolus.lexLt_irrefl
#print axioms OR.StableSetsNucleolus.lexLt_trans
#print axioms OR.StableSetsNucleolus.lexLt_of_subset
#print axioms OR.StableSetsNucleolus.claim_14_3_m
#print axioms OR.StableSetsNucleolus.claim_14_3_m_exists
#print axioms OR.StableSetsNucleolus.excessLevels
#print axioms OR.StableSetsNucleolus.excessLevels_pairwise
#print axioms OR.StableSetsNucleolus.mem_excessLevels
#print axioms OR.StableSetsNucleolus.excessCell
#print axioms OR.StableSetsNucleolus.claim_14_3_m_cells
#print axioms OR.StableSetsNucleolus.excessCell_nonempty
#print axioms OR.StableSetsNucleolus.excessProfile
#print axioms OR.StableSetsNucleolus.profileCount
#print axioms OR.StableSetsNucleolus.profileCount_cons
#print axioms OR.StableSetsNucleolus.profileCount_eq_zero
#print axioms OR.StableSetsNucleolus.profileCount_tail_eq_zero
#print axioms OR.StableSetsNucleolus.profileCount_head_eq_zero
#print axioms OR.StableSetsNucleolus.profileCount_head
#print axioms OR.StableSetsNucleolus.lex_profile_iff
#print axioms OR.StableSetsNucleolus.excessProfile_pairwise
#print axioms OR.StableSetsNucleolus.excessProfile_pos
#print axioms OR.StableSetsNucleolus.profileCount_excessProfile
#print axioms OR.StableSetsNucleolus.claim_14_3_n
#print axioms OR.StableSetsNucleolus.excessCoord
#print axioms OR.StableSetsNucleolus.lex_iff_exists_index
#print axioms OR.StableSetsNucleolus.lexLt_iff_exists_index
#print axioms OR.StableSetsNucleolus.eq_of_not_lex
#print axioms OR.StableSetsNucleolus.sortedExcess_eq_of_not_lexLt
#print axioms OR.StableSetsNucleolus.excess_midpoint
#print axioms OR.StableSetsNucleolus.midpoint_mem_imputations
#print axioms OR.StableSetsNucleolus.excessCount_eq_of_sortedExcess_eq
#print axioms OR.StableSetsNucleolus.lexLt_midpoint
#print axioms OR.StableSetsNucleolus.lemma_286_2
#print axioms OR.StableSetsNucleolus.mem_nucleolus_iff
#print axioms OR.StableSetsNucleolus.excess_shift
#print axioms OR.StableSetsNucleolus.lemma_287_1_excess_lt_iff
#print axioms OR.StableSetsNucleolus.lemma_287_1_excess_gt_iff
#print axioms OR.StableSetsNucleolus.lemma_287_1_lexLt
#print axioms OR.StableSetsNucleolus.lemma_287_1
#print axioms OR.StableSetsNucleolus.nucex_countP_ge_getD
#print axioms OR.StableSetsNucleolus.nucex_countP_gt_getD
#print axioms OR.StableSetsNucleolus.nucex_countP_lt_sortedExcess
#print axioms OR.StableSetsNucleolus.maxExcessOutside
#print axioms OR.StableSetsNucleolus.eq_288_2_le
#print axioms OR.StableSetsNucleolus.eq_288_2_attained
#print axioms OR.StableSetsNucleolus.eq_288_2
#print axioms OR.StableSetsNucleolus.continuous_excess
#print axioms OR.StableSetsNucleolus.continuous_excessCoord
#print axioms OR.StableSetsNucleolus.imputationSlice
#print axioms OR.StableSetsNucleolus.isCompact_imputationSlice
#print axioms OR.StableSetsNucleolus.excess_indicator
#print axioms OR.StableSetsNucleolus.sortedExcess_congr
#print axioms OR.StableSetsNucleolus.indicator_mem_imputationSlice
#print axioms OR.StableSetsNucleolus.nestedArgmin
#print axioms OR.StableSetsNucleolus.nestedArgmin_antitone
#print axioms OR.StableSetsNucleolus.nestedArgmin_isCompact_nonempty
#print axioms OR.StableSetsNucleolus.isLexMin_of_mem_nestedArgmin
#print axioms OR.StableSetsNucleolus.nestedArgmin_subset_nucleolus
#print axioms OR.StableSetsNucleolus.nestedArgmin_coord_eq
#print axioms OR.StableSetsNucleolus.nestedArgmin_eq_nucleolus_inter
#print axioms OR.StableSetsNucleolus.proposition_288_1
#print axioms OR.StableSetsNucleolus.proposition_288_1_cohesive
#print axioms OR.StableSetsNucleolus.nucexEmptyGame
#print axioms OR.StableSetsNucleolus.nucexEmptyGame_imputations
#print axioms OR.StableSetsNucleolus.proposition_288_1_printed_false
#print axioms OR.StableSetsNucleolus.corollary_288_3
#print axioms OR.StableSetsNucleolus.corollary_288_3_cohesive
#print axioms OR.StableSetsNucleolus.corollary_288_3_printed_false
#print axioms OR.StableSetsNucleolus.nucleolus_eq_on_N
#print axioms OR.StableSetsNucleolus.proposition_288_4
#print axioms OR.StableSetsNucleolus.proposition_288_4_univ
#print axioms OR.StableSetsNucleolus.proposition_288_4_cohesive
#print axioms OR.StableSetsNucleolus.proposition_288_4_printed_false
#print axioms OR.StableSetsNucleolus.nucexMarketPoint
#print axioms OR.StableSetsNucleolus.claim_14_3_o
#print axioms OR.StableSetsNucleolus.ofMWG3
#print axioms OR.StableSetsNucleolus.mem_imputations_ofMWG3
#print axioms OR.StableSetsNucleolus.excess_ofMWG3_erase
#print axioms OR.StableSetsNucleolus.isCoalition_erase_fin3
#print axioms OR.StableSetsNucleolus.nucEqual_facts
#print axioms OR.StableSetsNucleolus.lexLt_nucEqual
#print axioms OR.StableSetsNucleolus.nucleolus_ofMWG3_eq
#print axioms OR.StableSetsNucleolus.isNucleolus_iff_mem_nucleolus
#print axioms OR.StableSetsNucleolus.bridgeMajGame
#print axioms OR.StableSetsNucleolus.bridgeMajGame_hyp
#print axioms OR.StableSetsNucleolus.bridgeMajGame_isNucleolus_iff
#print axioms OR.StableSetsNucleolus.bridgeFailGame
#print axioms OR.StableSetsNucleolus.nucbr_finset_fin3
#print axioms OR.StableSetsNucleolus.bridgeFailGame_nucGame
#print axioms OR.StableSetsNucleolus.bridgeFailMWG
#print axioms OR.StableSetsNucleolus.bridgeFailOR
#print axioms OR.StableSetsNucleolus.bridgeFailGame_vals
#print axioms OR.StableSetsNucleolus.bridgeFail_isNucleolus
#print axioms OR.StableSetsNucleolus.bridgeFail_excess
#print axioms OR.StableSetsNucleolus.bridgeFail_nucleolus
#print axioms OR.StableSetsNucleolus.isNucleolus_not_mem_nucleolus
#print axioms OR.StableSetsNucleolus.prodNucPoint
#print axioms OR.StableSetsNucleolus.prodNuc_sum_sub
#print axioms OR.StableSetsNucleolus.prodNuc_c
#print axioms OR.StableSetsNucleolus.prodGame_v_N
#print axioms OR.StableSetsNucleolus.prodNuc_excess_le
#print axioms OR.StableSetsNucleolus.prodNuc_mem_imputations
#print axioms OR.StableSetsNucleolus.prodNuc_mem_nucleolus
#print axioms OR.StableSetsNucleolus.exercise_289_1
#print axioms OR.StableSetsNucleolus.exercise_289_1_unique
#print axioms OR.StableSetsNucleolus.exercise_289_1_concave
#print axioms OR.StableSetsNucleolus.exercise_289_1_example
#print axioms OR.StableSetsNucleolus.wmGame
#print axioms OR.StableSetsNucleolus.wm_v
#print axioms OR.StableSetsNucleolus.wm_v_eq_one_iff
#print axioms OR.StableSetsNucleolus.wm_v_cases
#print axioms OR.StableSetsNucleolus.wm_isWinning_iff
#print axioms OR.StableSetsNucleolus.wm_isSimple_iff
#print axioms OR.StableSetsNucleolus.isZerosum_iff_of_isSimple
#print axioms OR.StableSetsNucleolus.PelegHyp
#print axioms OR.StableSetsNucleolus.PelegHyp.mk
#print axioms OR.StableSetsNucleolus.PelegHyp.nonneg
#print axioms OR.StableSetsNucleolus.PelegHyp.simple
#print axioms OR.StableSetsNucleolus.PelegHyp.homogeneous
#print axioms OR.StableSetsNucleolus.PelegHyp.zerosum
#print axioms OR.StableSetsNucleolus.PelegHyp.null_weight
#print axioms OR.StableSetsNucleolus.WMLeastCoreUnique
#print axioms OR.StableSetsNucleolus.wm_q_pos
#print axioms OR.StableSetsNucleolus.wm_mem_imputations
#print axioms OR.StableSetsNucleolus.wm_exists_minimalWinning_subset
#print axioms OR.StableSetsNucleolus.wm_leastCoreUnique
#print axioms OR.StableSetsNucleolus.wm_mem_nucleolus
#print axioms OR.StableSetsNucleolus.exercise_289_2
#print axioms OR.StableSetsNucleolus.exercise_289_2_printed_false
#print axioms OR.StableSetsNucleolus.auntWeightNat
#print axioms OR.StableSetsNucleolus.auntWeight
#print axioms OR.StableSetsNucleolus.auntWeight_le_iff
#print axioms OR.StableSetsNucleolus.auntWeight_sum
#print axioms OR.StableSetsNucleolus.auntWM_v
#print axioms OR.StableSetsNucleolus.auntWM_win_iff
#print axioms OR.StableSetsNucleolus.auntWM_minWin_iff
#print axioms OR.StableSetsNucleolus.auntWM_pelegHyp
#print axioms OR.StableSetsNucleolus.exercise_289_2_aunt
#print axioms OR.StableSetsNucleolus.wmAunt_eq
#print axioms OR.StableSetsNucleolus.aunt_nucleolus
#print axioms OR.StableSetsNucleolus.aunt_nucleolus_eq_kernel
#print axioms OR.StableSetsNucleolus.lucasOdd
#print axioms OR.StableSetsNucleolus.lucasPairs
#print axioms OR.StableSetsNucleolus.lucasThrees
#print axioms OR.StableSetsNucleolus.lucasTwos
#print axioms OR.StableSetsNucleolus.lucasV
#print axioms OR.StableSetsNucleolus.lucasGame
#print axioms OR.StableSetsNucleolus.lucasPositive
#print axioms OR.StableSetsNucleolus.lucasV_univ
#print axioms OR.StableSetsNucleolus.lucasV_odd
#print axioms OR.StableSetsNucleolus.lucasV_pair
#print axioms OR.StableSetsNucleolus.lucasV_three
#print axioms OR.StableSetsNucleolus.lucasV_two
#print axioms OR.StableSetsNucleolus.lucasV_eq_zero
#print axioms OR.StableSetsNucleolus.lucasV_singleton
#print axioms OR.StableSetsNucleolus.lucas_mem_positive_of_pos
#print axioms OR.StableSetsNucleolus.lucas_sum_univ
#print axioms OR.StableSetsNucleolus.lucas_sum_odd
#print axioms OR.StableSetsNucleolus.lucas_mem_imputations
#print axioms OR.StableSetsNucleolus.lucasB
#print axioms OR.StableSetsNucleolus.lucasB_bounds
#print axioms OR.StableSetsNucleolus.lucasB_sum_pair
#print axioms OR.StableSetsNucleolus.lucas_mem_core_iff
#print axioms OR.StableSetsNucleolus.lucas_core_subset_B
#print axioms OR.StableSetsNucleolus.lucas_mem_core_of_B
#print axioms OR.StableSetsNucleolus.lucasCyclic
#print axioms OR.StableSetsNucleolus.lucasEi
#print axioms OR.StableSetsNucleolus.lucasE
#print axioms OR.StableSetsNucleolus.lucasFjk
#print axioms OR.StableSetsNucleolus.lucasFp
#print axioms OR.StableSetsNucleolus.lucasF79
#print axioms OR.StableSetsNucleolus.lucasF135
#print axioms OR.StableSetsNucleolus.lucasF
#print axioms OR.StableSetsNucleolus.lucasVec
#print axioms OR.StableSetsNucleolus.lucasVec_of_mem_odd
#print axioms OR.StableSetsNucleolus.lucasVec_mem_core
#print axioms OR.StableSetsNucleolus.lucas_raise
#print axioms OR.StableSetsNucleolus.lucas_dom_pair
#print axioms OR.StableSetsNucleolus.lucas_step_I
#print axioms OR.StableSetsNucleolus.lucasMid
#print axioms OR.StableSetsNucleolus.lucas_dominates_coalition
#print axioms OR.StableSetsNucleolus.lucas_dominates_Ei
#print axioms OR.StableSetsNucleolus.lucasE_iff
#print axioms OR.StableSetsNucleolus.lucasE_B
#print axioms OR.StableSetsNucleolus.lucasF_B
#print axioms OR.StableSetsNucleolus.lucas_core_not_E
#print axioms OR.StableSetsNucleolus.lucas_E_not_F
#print axioms OR.StableSetsNucleolus.lucas_dom_Ei_unpack
#print axioms OR.StableSetsNucleolus.lucas_B_mk
#print axioms OR.StableSetsNucleolus.lucasEi_E
#print axioms OR.StableSetsNucleolus.lucasE_nonempty
#print axioms OR.StableSetsNucleolus.lucas_step_II
#print axioms OR.StableSetsNucleolus.lucasG
#print axioms OR.StableSetsNucleolus.lucas_dom_E_char
#print axioms OR.StableSetsNucleolus.lucas_dom_E_mk
#print axioms OR.StableSetsNucleolus.lucasCyclic_next
#print axioms OR.StableSetsNucleolus.lucas_dominators_eq_G
#print axioms OR.StableSetsNucleolus.lucasG_nonempty
#print axioms OR.StableSetsNucleolus.lucas_step_III_aux
#print axioms OR.StableSetsNucleolus.lucas_step_III
#print axioms OR.StableSetsNucleolus.lucasGame_not_exists_stableSet
#print axioms OR.StableSetsNucleolus.lucasCoverFamilies
#print axioms OR.StableSetsNucleolus.lucas_mem_coverFamilies
#print axioms OR.StableSetsNucleolus.lucas_empty_mem_coverFamilies
#print axioms OR.StableSetsNucleolus.lucasCoverV
#print axioms OR.StableSetsNucleolus.lucas_sum_le_coverV
#print axioms OR.StableSetsNucleolus.lucas_coverV_attained
#print axioms OR.StableSetsNucleolus.lucas_empty_not_mem_positive
#print axioms OR.StableSetsNucleolus.lucasV_le_coverV
#print axioms OR.StableSetsNucleolus.lucas_coverV_eq_zero
#print axioms OR.StableSetsNucleolus.lucasV_empty
#print axioms OR.StableSetsNucleolus.lucasCoverGame
#print axioms OR.StableSetsNucleolus.lucasCoverGame_v
#print axioms OR.StableSetsNucleolus.lucasGame_v
#print axioms OR.StableSetsNucleolus.lucasGame_v_le_cover
#print axioms OR.StableSetsNucleolus.lucas_coverV_le_of_mem_core
#print axioms OR.StableSetsNucleolus.lucas_c0_mem_core
#print axioms OR.StableSetsNucleolus.lucasCoverV_univ
#print axioms OR.StableSetsNucleolus.lucasCoverV_singleton
#print axioms OR.StableSetsNucleolus.lucasCoverGame_isSuperadditive
#print axioms OR.StableSetsNucleolus.lucasCoverGame_isCohesive
#print axioms OR.StableSetsNucleolus.lucasCover_imputations
#print axioms OR.StableSetsNucleolus.lucas_dominates_cover_of_dominates
#print axioms OR.StableSetsNucleolus.lucas_exists_dominates_of_dominates_cover
#print axioms OR.StableSetsNucleolus.lucas_exists_dominates_cover_iff
#print axioms OR.StableSetsNucleolus.lucas_isStableSet_cover_iff
#print axioms OR.StableSetsNucleolus.lucasCoverGame_not_exists_stableSet
#print axioms OR.StableSetsNucleolus.lucas_c7_mem_core
#print axioms OR.StableSetsNucleolus.lucas_c9_mem_core
#print axioms OR.StableSetsNucleolus.lucasCoverGame_v_eq_of_pos
#print axioms OR.StableSetsNucleolus.lucasGame_not_isSuperadditive
#print axioms OR.StableSetsNucleolus.claim_14_2_e
#print axioms OR.StableSetsNucleolus.claim_14_2_e_printed
