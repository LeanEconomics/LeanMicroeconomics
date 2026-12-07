/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Exercises13_2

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
