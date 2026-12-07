/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.Examples
import MWGSimultaneousMoveGames.Existence
import LeanEconomics.FixedPoint.Kakutani

/-!
# Existence of a Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.4 (pp. 19-21).

* **Kakutani's fixed point theorem** (Lemma 20.1). The book's closed-graph condition is the
  sequential one: `SeqClosedGraph X f` (for sequences in `X` with limit in `X`); for closed `X` it
  is closedness of the graph of `f` over `X` (`seqClosedGraph_iff`). `lemma_20_1` (in
  `EuclideanSpace ℝ (Fin n)`, i.e. `ℝⁿ`) and `lemma_20_1_normed` (any real normed space) are
  obtained from LeanEconomics' `kakutani_euclidean` and `kakutani`, not re-proved. The book omits
  `X ≠ ∅`, which is needed: `lemma_20_1_printed_false`.
* **Exercise 20.2**: each hypothesis is necessary. For each of (i) compactness, (ii) convexity of
  `X`, (iii) convexity of the values and (iv) the closed graph, a nonempty `X ⊆ ℝ` and `f`
  satisfying all the other hypotheses, violating that one, without a fixed point
  (`exercise_20_2_i`, ..., `exercise_20_2_iv`).
* **Games with actions in normed spaces.** Proposition 20.3 concerns games whose action sets
  `Aᵢ` are subsets `S i` of real normed spaces `V i` (Euclidean spaces in the book; the proof
  works in any real normed space, and `proposition_20_3_euclidean` is the book's case). Such a
  game is a `StrategicGame ι fun i => S i`: actions are points of `S i` (subtypes), profiles
  carry the product of the subspace topologies, and `profileVal a ∈ ∏ V i` is the profile `a` as
  a point of the ambient space.
* **Quasi-concavity on `Aᵢ`** (p. 20): `StrategicGame.IsQuasiConcaveOn G i` (`claim_2_4_c`:
  every set `{aᵢ ∈ Aᵢ : (a*₋ᵢ, aᵢ) ≿ᵢ a*}` is convex). The hypotheses of Proposition 20.3 are
  `StrategicGame.SatisfiesProp203`.
* **The steps of the proof of Proposition 20.3**: best responses are nonempty
  (`claim_2_4_d`: a continuous preference attains a maximum on a compact set, by Cantor's
  intersection theorem applied to the closed upper contour sets), convex (`claim_2_4_e`), and
  the best-response correspondence has a closed graph (`bestResponse_seqClosed`, `claim_2_4_f`).
  `proposition_20_3` applies Kakutani's theorem to `B` directly, in preference form: no utility
  representation is needed.
* **Payoff form** (bridge to MWG Proposition 8.D.3): `proposition_20_3_payoff` is MWG's
  `nash_exists_of_quasiconcave` read through `isNashEquilibrium_ofPayoff_iff`, and
  `satisfiesProp203_ofPayoff` shows that continuous payoffs quasi-concave in the own action
  give a game satisfying the hypotheses of Proposition 20.3.
* **An instance**: `quadGame`, two players choosing `aᵢ ∈ [0, 1]` with payoffs
  `-(aᵢ - aⱼ/2)²`, satisfies the hypotheses of Proposition 20.3 (`quadGame_satisfiesProp203`), is
  symmetric, and `(0, 0)` is a (symmetric) equilibrium.
* **Comments after the proof** (p. 20): existence, not uniqueness (`claim_2_4_g`, BoS has two
  equilibria). The book's "Proposition 20.3 does not apply to any game in which some player has
  finitely many actions" is false for one-point action sets (`claim_2_4_h_printed_false`); the
  correct statement needs at least two (finitely many) actions (`claim_2_4_h`).
* **Exercise 20.4**: a symmetric two-player game satisfying the hypotheses of Proposition 20.3
  has a symmetric equilibrium (`exercise_20_4`), by Kakutani's theorem applied to
  `x ↦ B₁(x, x)` on `A₁` (the finite part, `exercise_20_4_2`, is in `Examples`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames MWG.SimultaneousMoveGames
open Function Filter Topology

/-! ### Kakutani's fixed point theorem (Lemma 20.1) -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed-graph condition of Lemma 20.1 (O&R, p. 20), for `f : X → 2^X` given as a map
`E → Set E` considered on `X`: whenever `xₙ ∈ X`, `yₙ ∈ f(xₙ)`, `xₙ → x ∈ X` and `yₙ → y`, then
`y ∈ f(x)`. -/
def SeqClosedGraph (X : Set E) (f : E → Set E) : Prop :=
  ∀ (x y : ℕ → E) (x₀ y₀ : E), (∀ n, x n ∈ X) → x₀ ∈ X → (∀ n, y n ∈ f (x n)) →
    Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ f x₀

omit [NormedSpace ℝ E] in
/-- For closed `X`, the sequential closed-graph condition is closedness of the graph of `f` over
`X` (LeanEconomics' `graphOn`). -/
theorem seqClosedGraph_iff {X : Set E} {f : E → Set E} (hX : IsClosed X) :
    SeqClosedGraph X f ↔ IsClosed (LeanEconomics.FixedPoint.graphOn X f) := by
  constructor
  · intro h
    refine IsSeqClosed.isClosed fun p q hp hq => ?_
    have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    have hq1 : q.1 ∈ X := hX.mem_of_tendsto h1 (Eventually.of_forall fun n => (hp n).1)
    exact ⟨hq1, h _ _ _ _ (fun n => (hp n).1) hq1 (fun n => (hp n).2) h1 h2⟩
  · intro h x y x₀ y₀ hx _ hy hxl hyl
    have hmem : (x₀, y₀) ∈ LeanEconomics.FixedPoint.graphOn X f :=
      h.mem_of_tendsto (hxl.prodMk_nhds hyl) (Eventually.of_forall fun n => ⟨hx n, hy n⟩)
    exact hmem.2

omit [NormedSpace ℝ E] in
/-- A continuous single-valued map, as a correspondence, has a closed graph. -/
theorem seqClosedGraph_singleton {g : E → E} (hg : Continuous g) (X : Set E) :
    SeqClosedGraph X fun x => {g x} := by
  intro x y x₀ y₀ _ _ hy hxl hyl
  have hyx : y = fun n => g (x n) := funext hy
  subst hyx
  exact tendsto_nhds_unique hyl ((hg.tendsto x₀).comp hxl)

/-- **Lemma 20.1** (Kakutani's fixed point theorem, O&R, p. 20), in a real normed space, with
`X` nonempty (see `lemma_20_1_printed_false`). Obtained from LeanEconomics' `kakutani`. -/
theorem lemma_20_1_normed {X : Set E} {f : E → Set E} (hne : X.Nonempty) (hc : IsCompact X)
    (hconv : Convex ℝ X) (hfX : ∀ x ∈ X, f x ⊆ X)
    (hf : ∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) (hgr : SeqClosedGraph X f) :
    ∃ x ∈ X, x ∈ f x :=
  LeanEconomics.FixedPoint.kakutani hc hconv hne (fun x hx => (hf x hx).1)
    (fun x hx => (hf x hx).2) hfX ((seqClosedGraph_iff hc.isClosed).mp hgr)

/-- **Lemma 20.1** (Kakutani's fixed point theorem, O&R, p. 20). Let `X ⊆ ℝⁿ` be nonempty,
compact and convex, and `f : X → 2^X` with `f(x)` nonempty and convex for all `x ∈ X` and a
closed graph. Then `x* ∈ f(x*)` for some `x* ∈ X`. The book omits `X ≠ ∅`
(`lemma_20_1_printed_false`). Obtained from LeanEconomics' `kakutani_euclidean`. -/
theorem lemma_20_1 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    (hc : IsCompact X) (hconv : Convex ℝ X) (hfX : ∀ x ∈ X, f x ⊆ X)
    (hf : ∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) (hgr : SeqClosedGraph X f) :
    ∃ x ∈ X, x ∈ f x :=
  LeanEconomics.FixedPoint.kakutani_euclidean hc hconv hne (fun x hx => (hf x hx).1)
    (fun x hx => (hf x hx).2) hfX ((seqClosedGraph_iff hc.isClosed).mp hgr)

/-- **Lemma 20.1** (O&R, p. 20), printed version false. Without `X ≠ ∅` the statement fails:
`X = ∅` is compact and convex and satisfies the conditions on `f` vacuously, but has no fixed
point. -/
theorem lemma_20_1_printed_false (n : ℕ) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Set _),
      IsCompact X ∧ Convex ℝ X ∧ (∀ x ∈ X, f x ⊆ X) ∧
        (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧ SeqClosedGraph X f ∧
        ¬∃ x ∈ X, x ∈ f x :=
  ⟨∅, fun _ => ∅, isCompact_empty, convex_empty, fun _ h => h.elim, fun _ h => h.elim,
    fun _ _ _ _ _ h => h.elim, fun ⟨_, h, _⟩ => h⟩

/-- **Lemma 20.1** (O&R, p. 20): its hypotheses hold for `X = [0, 1] ⊆ ℝ` and `f(x) = {1 - x}`
(fixed point `1/2`), and for `X = {0} ⊆ ℝⁿ` with `f(x) = {0}`. -/
theorem lemma_20_1_instance (n : ℕ) :
    ((Set.Icc (0 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
      Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ({1 - x} : Set ℝ) ⊆ Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ({1 - x} : Set ℝ).Nonempty ∧ Convex ℝ ({1 - x} : Set ℝ)) ∧
      SeqClosedGraph (Set.Icc (0 : ℝ) 1) (fun x => {1 - x})) ∧
    (({0} : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      IsCompact ({0} : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ ({0} : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))), ({0} : Set _) ⊆ {0}) ∧
      (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))),
        ({0} : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
          Convex ℝ ({0} : Set (EuclideanSpace ℝ (Fin n)))) ∧
      SeqClosedGraph ({0} : Set (EuclideanSpace ℝ (Fin n))) (fun _ => {0})) := by
  refine ⟨⟨Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc 0 1, ?_,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_const.sub continuous_id) _⟩,
    Set.singleton_nonempty _, isCompact_singleton, convex_singleton _, fun _ _ => le_rfl,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton continuous_const _⟩
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-! ### Exercise 20.2: each hypothesis of Kakutani's theorem is needed -/

/-- **Exercise 20.2 (i)** (O&R, p. 20). Compactness is needed: `X = [0, ∞)` and `f(x) = {x + 1}`
satisfy all the other hypotheses of Lemma 20.1 (`X` nonempty and convex, values nonempty and
convex, closed graph), `X` is not compact, and there is no fixed point. -/
theorem exercise_20_2_i :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ ¬IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Ici 0, fun x => {x + 1}, ⟨0, Set.mem_Ici.mpr le_rfl⟩,
    fun h => not_bddAbove_Ici (0 : ℝ) h.bddAbove, convex_Ici 0, ?_,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_id.add continuous_const) _, ?_⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
  · rintro ⟨x, -, hx⟩
    rw [Set.mem_singleton_iff] at hx
    linarith

/-- **Exercise 20.2 (ii)** (O&R, p. 20). Convexity of `X` is needed: `X = {0, 1}` and
`f(x) = {1 - x}` satisfy all the other hypotheses, `X` is not convex, and there is no fixed
point. (MWG's `circle_rotation_no_fixedPoint` is the analogous example with a circle.) -/
theorem exercise_20_2_ii :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ ¬Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨{0, 1}, fun x => {1 - x}, Set.insert_nonempty _ _, (Set.toFinite _).isCompact,
    fun h => ?_, ?_, fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_const.sub continuous_id) _, ?_⟩
  · have := footnote_8_5 (Set.toFinite _) h (Set.mem_insert 0 {1})
      (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    norm_num at this
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rcases hx with rfl | hx
    · norm_num
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      norm_num
  · rintro ⟨x, hx, hfx⟩
    rw [Set.mem_singleton_iff] at hfx
    rcases hx with rfl | hx
    · norm_num at hfx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      norm_num at hfx

/-- The correspondence of Exercise 20.2 (iii): `f(x) = {1}` for `x < 1/2`, `{0, 1}` at `1/2`,
`{0}` for `x > 1/2`. -/
def exercise_20_2_iii_corr (x : ℝ) : Set ℝ := {y | (x ≤ 1 / 2 ∧ y = 1) ∨ (1 / 2 ≤ x ∧ y = 0)}

/-- **Exercise 20.2 (iii)** (O&R, p. 20). Convexity of the values is needed: on `X = [0, 1]`,
`f(x) = {1}` for `x < 1/2`, `{0, 1}` at `1/2` and `{0}` for `x > 1/2` satisfies all the other
hypotheses (its graph is closed), `f(1/2)` is not convex, and there is no fixed point. -/
theorem exercise_20_2_iii :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty) ∧ (∃ x ∈ X, ¬Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Icc 0 1, exercise_20_2_iii_corr, Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc,
    convex_Icc 0 1, ?_, ?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩, ?_, ?_⟩
  · rintro x - y (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> norm_num
  · intro x _
    rcases le_total x (1 / 2) with h | h
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  · have h0 : (0 : ℝ) ∈ exercise_20_2_iii_corr (1 / 2) := Or.inr ⟨le_rfl, rfl⟩
    have h1 : (1 : ℝ) ∈ exercise_20_2_iii_corr (1 / 2) := Or.inl ⟨le_rfl, rfl⟩
    have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩ <;> norm_num at hm
  · have hcl : IsClosed {p : ℝ × ℝ | (p.1 ≤ 1 / 2 ∧ p.2 = 1) ∨ (1 / 2 ≤ p.1 ∧ p.2 = 0)} :=
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)).union
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_eq continuous_snd continuous_const))
    intro x y x₀ y₀ _ _ hy hxl hyl
    exact hcl.mem_of_tendsto (hxl.prodMk_nhds hyl) (Eventually.of_forall hy)
  · rintro ⟨x, -, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ <;> norm_num at hx

/-- The correspondence of Exercise 20.2 (iv): `f(x) = {1}` for `x ≤ 1/2`, `{0}` for
`x > 1/2`. -/
noncomputable def exercise_20_2_iv_corr (x : ℝ) : Set ℝ := if x ≤ 1 / 2 then {1} else {0}

/-- **Exercise 20.2 (iv)** (O&R, p. 20). The closed graph is needed: on `X = [0, 1]`,
`f(x) = {1}` for `x ≤ 1/2` and `{0}` for `x > 1/2` satisfies all the other hypotheses, its graph
is not closed, and there is no fixed point. -/
theorem exercise_20_2_iv :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      ¬SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Icc 0 1, exercise_20_2_iv_corr, Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc,
    convex_Icc 0 1, ?_, ?_, fun h => ?_, ?_⟩
  · intro x _ y hy
    unfold exercise_20_2_iv_corr at hy
    split_ifs at hy <;> rw [Set.mem_singleton_iff] at hy <;> subst hy <;> norm_num
  · intro x _
    unfold exercise_20_2_iv_corr
    split_ifs
    · exact ⟨Set.singleton_nonempty _, convex_singleton _⟩
    · exact ⟨Set.singleton_nonempty _, convex_singleton _⟩
  · obtain ⟨x, hxe⟩ : ∃ x : ℕ → ℝ, x = fun n : ℕ => 1 / 2 + 1 / ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
    have hxn : ∀ n : ℕ, x n = 1 / 2 + 1 / ((n : ℝ) + 1) / 2 := fun n => by rw [hxe]
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
      (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hxX : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by linarith [hpos n, hxn n], by linarith [hle n, hxn n]⟩
    have hxl : Tendsto x atTop (𝓝 (1 / 2)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)).const_add (1 / 2 : ℝ)
      rw [zero_div, add_zero] at this
      rw [hxe]
      exact this
    have hy : ∀ n, (0 : ℝ) ∈ exercise_20_2_iv_corr (x n) := by
      intro n
      have : ¬x n ≤ 1 / 2 := by linarith [hpos n, hxn n]
      simp only [exercise_20_2_iv_corr, this, ↓reduceIte, Set.mem_singleton_iff]
    have h0 := h x (fun _ => 0) (1 / 2) 0 hxX ⟨by norm_num, by norm_num⟩ hy hxl
      tendsto_const_nhds
    simp [exercise_20_2_iv_corr] at h0
  · rintro ⟨x, -, hx⟩
    unfold exercise_20_2_iv_corr at hx
    split_ifs at hx with h <;> rw [Set.mem_singleton_iff] at hx <;> subst hx <;> norm_num at h

/-! ### Games whose actions are points of subsets of normed spaces -/

variable {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {S : (i : ι) → Set (V i)}

/-- A profile of actions `aᵢ ∈ S i` as a point of the ambient product space `∏ V i`. -/
def profileVal (a : Profile fun i => S i) : (i : ι) → V i := fun i => (a i : V i)

/-- The profile of actions given by a point of `∏ S i`. -/
def profileMk (x : (i : ι) → V i) (hx : x ∈ Set.univ.pi S) : Profile fun i => S i :=
  fun i => ⟨x i, hx i (Set.mem_univ i)⟩

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
@[simp] theorem profileVal_profileMk (x : (i : ι) → V i) (hx : x ∈ Set.univ.pi S) :
    profileVal (profileMk x hx) = x := rfl

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_mem (a : Profile fun i => S i) : profileVal a ∈ Set.univ.pi S :=
  fun i _ => (a i).2

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_injective : Injective (profileVal (S := S)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

omit [∀ i, NormedSpace ℝ (V i)] in
theorem continuous_profileVal : Continuous (profileVal (S := S)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_update [DecidableEq ι] (a : Profile fun i => S i) (i : ι) (x : S i) :
    profileVal (update a i x) = update (profileVal a) i (x : V i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [profileVal]
  · simp [profileVal, update_of_ne hj]

omit [∀ i, NormedSpace ℝ (V i)] in
/-- Convergence of action profiles is convergence in the ambient space. -/
theorem tendsto_profile_iff {β : Type*} {l : Filter β} {a : β → Profile fun i => S i}
    {a₀ : Profile fun i => S i} :
    Tendsto a l (𝓝 a₀) ↔ Tendsto (fun n => profileVal (a n)) l (𝓝 (profileVal a₀)) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_congr' fun _ => tendsto_subtype_rng

/-- **Claim** (O&R, §2.4, p. 20). The definition of a preference relation quasi-concave on
`Aᵢ`, stated without decidability: see `claim_2_4_c` for the book's form. -/
def StrategicGame.IsQuasiConcaveOn (G : StrategicGame ι fun i => S i) (i : ι) : Prop :=
  ∀ a : Profile fun i => S i, Convex ℝ
    {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧ (b i : V i) = x ∧
      G.pref i b a}

/-- **Claim** (O&R, §2.4, p. 20). `≿ᵢ` is *quasi-concave on `Aᵢ`* iff for every `a* ∈ A` the
set `{aᵢ ∈ Aᵢ : (a*₋ᵢ, aᵢ) ≿ᵢ a*}` is convex. -/
theorem claim_2_4_c [DecidableEq ι] (G : StrategicGame ι fun i => S i) (i : ι) :
    G.IsQuasiConcaveOn i ↔
      ∀ a : Profile fun i => S i,
        Convex ℝ (Subtype.val '' {x : S i | G.pref i (combine (others a i) x) a}) := by
  have hset : ∀ a : Profile fun i => S i,
      {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧ (b i : V i) = x ∧
        G.pref i b a} = Subtype.val '' {x : S i | G.pref i (combine (others a i) x) a} := by
    intro a
    ext x
    constructor
    · rintro ⟨b, hb, rfl, hpref⟩
      refine ⟨b i, ?_, rfl⟩
      change G.pref i (combine (others a i) (b i)) a
      rw [← hb, combine_others_self]
      exact hpref
    · rintro ⟨y, hy, rfl⟩
      exact ⟨combine (others a i) y, others_combine _ _, by rw [combine_self], hy⟩
  simp only [StrategicGame.IsQuasiConcaveOn, hset]

/-- Quasi-concavity on `Aᵢ` with `Function.update`: every set
`{aᵢ ∈ Aᵢ : update a* i aᵢ ≿ᵢ a*}` is convex. -/
theorem StrategicGame.isQuasiConcaveOn_iff_update [DecidableEq ι]
    (G : StrategicGame ι fun i => S i) (i : ι) :
    G.IsQuasiConcaveOn i ↔
      ∀ a : Profile fun i => S i,
        Convex ℝ (Subtype.val '' {x : S i | G.pref i (update a i x) a}) := by
  rw [claim_2_4_c]
  simp only [combine_others]

/-- The hypotheses of Proposition 20.3 (O&R, p. 20): every action set `Aᵢ` is a nonempty
compact convex subset of a real normed space, and every preference relation `≿ᵢ` is continuous
and quasi-concave on `Aᵢ`. -/
def StrategicGame.SatisfiesProp203 (G : StrategicGame ι fun i => S i) : Prop :=
  ∀ i, (S i).Nonempty ∧ IsCompact (S i) ∧ Convex ℝ (S i) ∧ SeqContinuousPref (G.pref i) ∧
    G.IsQuasiConcaveOn i

/-! ### The steps of the proof of Proposition 20.3 -/

omit [∀ i, NormedSpace ℝ (V i)] in
/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If `Aᵢ` is compact and `≿ᵢ` is
continuous, then `Bᵢ(a₋ᵢ)` is nonempty for every `a`: a continuous preference relation attains
a maximum on a compact set. (The upper contour sets `{x : (a₋ᵢ, x) ≿ᵢ (a₋ᵢ, y)}` are closed,
nonempty and directed, so they have a common point by Cantor's intersection theorem.) -/
theorem claim_2_4_d (G : StrategicGame ι fun i => S i) (i : ι) (hc : IsCompact (S i))
    (hcont : SeqContinuousPref (G.pref i)) (a : Profile fun i => S i) :
    (G.bestResponse i (others a i)).Nonempty := by
  classical
  have hP := G.isPreference i
  let U : S i → Set (V i) := fun y =>
    {x | ∃ hx : x ∈ S i, G.pref i (update a i ⟨x, hx⟩) (update a i y)}
  have hUsub : ∀ y, U y ⊆ S i := fun y x hx => hx.1
  have hUcl : ∀ y, IsClosed (U y) := by
    intro y
    refine IsSeqClosed.isClosed fun xs x hxs hlim => ?_
    have hxS : x ∈ S i :=
      hc.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hUsub y (hxs n))
    choose hS hpref using hxs
    refine ⟨hxS, hcont _ _ _ _ ?_ tendsto_const_nhds hpref⟩
    have hsub : Tendsto (fun n => (⟨xs n, hS n⟩ : S i)) atTop (𝓝 ⟨x, hxS⟩) :=
      tendsto_subtype_rng.mpr hlim
    exact ((continuous_const.update i continuous_id).tendsto _).comp hsub
  have hdir : Directed (· ⊇ ·) U := by
    intro y₁ y₂
    rcases hP.complete (update a i y₁) (update a i y₂) with h | h
    · exact ⟨y₁, le_rfl, fun x hx => ⟨hx.1, hP.trans _ _ _ hx.2 h⟩⟩
    · exact ⟨y₂, fun x hx => ⟨hx.1, hP.trans _ _ _ hx.2 h⟩, le_rfl⟩
  have hne : ∀ y, (U y).Nonempty := fun y => ⟨y, y.2, hP.refl _⟩
  have : Nonempty (S i) := ⟨a i⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U hdir
    hne (fun y => hc.of_isClosed_subset (hUcl y) (hUsub y)) hUcl
  rw [Set.mem_iInter] at hx
  obtain ⟨hxS, -⟩ := hx (a i)
  refine ⟨⟨x, hxS⟩, (G.mem_bestResponse_iff_update i a _).mpr fun x' => ?_⟩
  obtain ⟨_, h⟩ := hx x'
  exact h

/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If `≿ᵢ` is quasi-concave on `Aᵢ`,
then `Bᵢ(a₋ᵢ)` is convex (as a subset of the ambient space). -/
theorem claim_2_4_e (G : StrategicGame ι fun i => S i) (i : ι) (hqc : G.IsQuasiConcaveOn i)
    (a : Profile fun i => S i) : Convex ℝ (Subtype.val '' G.bestResponse i (others a i)) := by
  classical
  rcases (G.bestResponse i (others a i)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, Set.image_empty]
    exact convex_empty
  · have heq : Subtype.val '' G.bestResponse i (others a i) =
        {x : V i | ∃ b : Profile fun i => S i, others b i = others (update a i x₀) i ∧
          (b i : V i) = x ∧ G.pref i b (update a i x₀)} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨update a i y, by simp, by simp, (G.mem_bestResponse_iff_update i a y).mp hy x₀⟩
      · rintro ⟨b, hb, rfl, hpref⟩
        rw [others_update] at hb
        have hb' : b = update a i (b i) := eq_update_of_others_eq hb
        refine ⟨b i, (G.mem_bestResponse_iff_update i a (b i)).mpr fun x' => ?_, rfl⟩
        rw [← hb']
        exact (G.isPreference i).trans _ _ _ hpref
          ((G.mem_bestResponse_iff_update i a x₀).mp hx₀ x')
    rw [heq]
    exact hqc _

/-- The best responses of a player with continuous preferences form a closed graph
(sequential form, any topological action spaces): if `aₙ → a`, `xₙ → x` and
`xₙ ∈ Bᵢ(aₙ₋ᵢ)` for all `n`, then `x ∈ Bᵢ(a₋ᵢ)`. -/
theorem bestResponse_seqClosed {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (G : StrategicGame ι A) (i : ι) (hcont : SeqContinuousPref (G.pref i))
    {a : ℕ → Profile A} {x : ℕ → A i} {a₀ : Profile A} {x₀ : A i}
    (ha : Tendsto a atTop (𝓝 a₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hax : ∀ n, x n ∈ G.bestResponse i (others (a n) i)) :
    x₀ ∈ G.bestResponse i (others a₀ i) := by
  classical
  refine (G.mem_bestResponse_iff_update i a₀ x₀).mpr fun x' => ?_
  refine hcont _ _ _ _ ?_ ?_ fun n => (G.mem_bestResponse_iff_update i (a n) (x n)).mp (hax n) x'
  · exact ((continuous_fst.update i continuous_snd).tendsto (a₀, x₀)).comp (ha.prodMk_nhds hx)
  · exact ((continuous_id.update i continuous_const).tendsto a₀).comp ha

/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If every `≿ᵢ` is continuous, the
best-response correspondence `B` has a closed graph: `aₙ → a`, `bₙ → b` and `bₙ ∈ B(aₙ)` for
all `n` imply `b ∈ B(a)`. -/
theorem claim_2_4_f {A : ι → Type*} [∀ i, TopologicalSpace (A i)] (G : StrategicGame ι A)
    (hcont : ∀ i, SeqContinuousPref (G.pref i)) {a b : ℕ → Profile A} {a₀ b₀ : Profile A}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hab : ∀ n, b n ∈ G.bestResponseCorr (a n)) : b₀ ∈ G.bestResponseCorr a₀ :=
  (G.mem_bestResponseCorr a₀ b₀).mpr fun i =>
    bestResponse_seqClosed G i (hcont i) ha (((continuous_apply i).tendsto b₀).comp hb)
      fun n => (G.mem_bestResponseCorr (a n) (b n)).mp (hab n) i

/-! ### Proposition 20.3 -/

/-- **Proposition 20.3** (O&R, p. 20). A strategic game `⟨N, (Aᵢ), (≿ᵢ)⟩` with finitely many
players has a Nash equilibrium if for every player `i` the action set `Aᵢ` is a nonempty
compact convex subset of a real normed space (a Euclidean space in the book:
`proposition_20_3_euclidean`) and `≿ᵢ` is continuous and quasi-concave on `Aᵢ`. As in the book,
Kakutani's theorem (`LeanEconomics.FixedPoint.kakutani`) is applied to `B(a) = ×ᵢ Bᵢ(a₋ᵢ)`,
viewed in `∏ V i`; its fixed points are Nash equilibria (`claim_2_4_b`). -/
theorem proposition_20_3 [Finite ι] (G : StrategicGame ι fun i => S i)
    (hG : G.SatisfiesProp203) : ∃ a, G.IsNashEquilibrium a := by
  classical
  have := Fintype.ofFinite ι
  let K : Set ((i : ι) → V i) := Set.univ.pi S
  let Fc : ((i : ι) → V i) → Set ((i : ι) → V i) := fun x =>
    {y | ∃ a b : Profile fun i => S i, profileVal a = x ∧ profileVal b = y ∧
      b ∈ G.bestResponseCorr a}
  have hKc : IsCompact K := isCompact_univ_pi fun i => (hG i).2.1
  have hKconv : Convex ℝ K := convex_pi fun i _ => (hG i).2.2.1
  have hKne : K.Nonempty := Set.univ_pi_nonempty_iff.mpr fun i => (hG i).1
  have hFeq : ∀ x (hx : x ∈ K), Fc x =
      Set.univ.pi fun i => Subtype.val '' G.bestResponse i (others (profileMk x hx) i) := by
    intro x hx
    ext y
    constructor
    · rintro ⟨a, b, rfl, rfl, hb⟩ i -
      have hamk : profileMk (profileVal a) hx = a := profileVal_injective rfl
      rw [hamk]
      exact ⟨b i, (G.mem_bestResponseCorr a b).mp hb i, rfl⟩
    · intro h
      choose c hc hcy using fun i => h i (Set.mem_univ i)
      exact ⟨profileMk x hx, c, rfl, funext hcy, (G.mem_bestResponseCorr _ _).mpr hc⟩
  have hFne : ∀ x ∈ K, (Fc x).Nonempty := by
    intro x hx
    rw [hFeq x hx]
    exact Set.univ_pi_nonempty_iff.mpr fun i =>
      (claim_2_4_d G i (hG i).2.1 (hG i).2.2.2.1 _).image _
  have hFconv : ∀ x ∈ K, Convex ℝ (Fc x) := by
    intro x hx
    rw [hFeq x hx]
    exact convex_pi fun i _ => claim_2_4_e G i (hG i).2.2.2.2 _
  have hFK : ∀ x ∈ K, Fc x ⊆ K := by
    rintro x - y ⟨a, b, -, rfl, -⟩
    exact profileVal_mem b
  have hgraph : SeqClosedGraph K Fc := by
    intro xs ys x y _ hx hys hxl hyl
    choose as bs has hbs hbr using hys
    have hyK : y ∈ K := hKc.isClosed.mem_of_tendsto hyl
      (Eventually.of_forall fun n => hbs n ▸ profileVal_mem (bs n))
    refine ⟨profileMk x hx, profileMk y hyK, rfl, rfl, ?_⟩
    refine claim_2_4_f G (fun i => (hG i).2.2.2.1) ?_ ?_ hbr
    · rw [tendsto_profile_iff]
      simpa only [has, profileVal_profileMk] using hxl
    · rw [tendsto_profile_iff]
      simpa only [hbs, profileVal_profileMk] using hyl
  obtain ⟨x, -, a, b, hax, hbx, hb⟩ :=
    lemma_20_1_normed hKne hKc hKconv hFK (fun x hx => ⟨hFne x hx, hFconv x hx⟩) hgraph
  have hab : a = b := profileVal_injective (hax.trans hbx.symm)
  subst hab
  exact ⟨a, ((G.claim_2_4_b a).2).mpr hb⟩

/-- **Proposition 20.3** (O&R, p. 20), with the action sets in Euclidean spaces
`Aᵢ ⊆ ℝ^{mᵢ}` as printed. -/
theorem proposition_20_3_euclidean [Finite ι] {m : ι → ℕ}
    {T : (i : ι) → Set (EuclideanSpace ℝ (Fin (m i)))} (G : StrategicGame ι fun i => T i)
    (hG : G.SatisfiesProp203) : ∃ a, G.IsNashEquilibrium a :=
  proposition_20_3 G hG

/-! ### Payoff form: the bridge to MWG Proposition 8.D.3 -/

/-- Payoff functions continuous on `∏ S i` and quasi-concave in the own action (the hypotheses
of MWG's `nash_exists_of_quasiconcave`) give a game satisfying the hypotheses of
Proposition 20.3 (O&R, p. 20): continuity of `≿ᵢ` from continuity of `uᵢ`
(`seqContinuousPref_of_represents`), quasi-concavity on `Aᵢ` from `QuasiconcaveOn`. -/
theorem satisfiesProp203_ofPayoff [DecidableEq ι] {u : ι → ((i : ι) → V i) → ℝ}
    (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    (StrategicGame.ofPayoff (restrictGame u S)).SatisfiesProp203 := by
  intro i
  refine ⟨hSne i, hcpt i, hconv i, ?_, ?_⟩
  · refine seqContinuousPref_of_represents (StrategicGame.ofPayoff_isPayoffRep _ i) ?_
    exact (hcont i).comp_continuous continuous_profileVal profileVal_mem
  · intro a
    have hset : {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧
        (b i : V i) = x ∧ (StrategicGame.ofPayoff (restrictGame u S)).pref i b a} =
        {x | x ∈ S i ∧ u i (profileVal a) ≤ u i (update (profileVal a) i x)} := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl, hpref⟩
        have hb' : b = update a i (b i) := eq_update_of_others_eq hb
        have h2 := profileVal_update a i (b i)
        rw [← hb'] at h2
        refine ⟨(b i).2, ?_⟩
        rw [← h2]
        exact hpref
      · rintro ⟨hx, hle⟩
        refine ⟨update a i ⟨x, hx⟩, by simp, by simp, ?_⟩
        change u i (profileVal a) ≤ u i (profileVal (update a i ⟨x, hx⟩))
        rw [profileVal_update]
        exact hle
    rw [hset]
    exact hqc i _ (profileVal_mem a) _

/-- **Proposition 20.3** (O&R, p. 20), payoff form: the game `⟨N, (Sᵢ), (uᵢ)⟩` with nonempty
compact convex `Sᵢ`, payoffs continuous on `∏ Sᵢ` and quasi-concave in the own action has a
Nash equilibrium. This is MWG's Proposition 8.D.3 (`nash_exists_of_quasiconcave`), read through
the bridge `isNashEquilibrium_ofPayoff_iff`. -/
theorem proposition_20_3_payoff [Finite ι] [DecidableEq ι] {u : ι → ((i : ι) → V i) → ℝ}
    (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    ∃ a, (StrategicGame.ofPayoff (restrictGame u S)).IsNashEquilibrium a := by
  obtain ⟨s, hs, hne⟩ := nash_exists_of_quasiconcave hSne hcpt hconv hcont hqc
  exact ⟨_, (StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).mpr
    (isNashEquilibrium_restrictGame hs hne)⟩

/-- The payoff form of Proposition 20.3 (O&R, p. 20) also follows from the preference form
(`proposition_20_3`) through `satisfiesProp203_ofPayoff`. -/
theorem proposition_20_3_payoff_of_pref [Finite ι] [DecidableEq ι]
    {u : ι → ((i : ι) → V i) → ℝ} (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    ∃ a, (StrategicGame.ofPayoff (restrictGame u S)).IsNashEquilibrium a :=
  proposition_20_3 _ (satisfiesProp203_ofPayoff hSne hcpt hconv hcont hqc)

/-! ### Comments after the proof (p. 20) -/

/-- **Claim** (O&R, §2.4, p. 20). Proposition 20.3 asserts existence, not uniqueness: a game can
have more than one Nash equilibrium (BoS, Example 15.3). -/
theorem claim_2_4_g :
    ∃ a b, a ≠ b ∧ bos.IsNashEquilibrium a ∧ bos.IsNashEquilibrium b := by
  have h := example_15_3
  rw [Set.ext_iff] at h
  refine ⟨_, _, fun hab => ?_, (h _).mpr (Or.inl rfl), (h _).mpr (Or.inr rfl)⟩
  have := congrFun hab 0
  simp at this

/-- **Claim** (O&R, §2.4, p. 20), corrected. Proposition 20.3 does not apply to a game in which
some player has *at least two but finitely many* actions: a finite set with two or more points is
not convex (MWG's `footnote_8_5`). -/
theorem claim_2_4_h (G : StrategicGame ι fun i => S i) {i : ι} (hfin : (S i).Finite)
    (hnt : (S i).Nontrivial) : ¬G.SatisfiesProp203 :=
  fun hG => hnt.not_subsingleton (footnote_8_5 hfin (hG i).2.2.1)

/-- The two-player game in which each player's only action is `0 ∈ ℝ`. -/
noncomputable def pointGame : StrategicGame (Fin 2) fun _ => ↥({0} : Set ℝ) :=
  StrategicGame.ofPayoff (restrictGame (E := fun _ => ℝ) (fun _ _ => 0) fun _ => {0})

/-- **Claim** (O&R, §2.4, p. 20), printed version false. "Proposition 20.3 does not apply to any
game in which some player has finitely many actions" fails when the finite action set is a
single point: in `pointGame` every action set is the finite set `{0}`, yet the game satisfies all
the hypotheses of Proposition 20.3 (and has a Nash equilibrium). -/
theorem claim_2_4_h_printed_false :
    (∀ _ : Fin 2, ({0} : Set ℝ).Finite) ∧ pointGame.SatisfiesProp203 ∧
      ∃ a, pointGame.IsNashEquilibrium a := by
  have h : pointGame.SatisfiesProp203 :=
    satisfiesProp203_ofPayoff (V := fun _ => ℝ) (fun _ => Set.singleton_nonempty 0)
      (fun _ => isCompact_singleton) (fun _ => convex_singleton 0)
      (fun _ => continuousOn_const)
      (fun _ _ _ _ => (Set.subsingleton_singleton.anti fun _ hx => hx.1).convex)
  exact ⟨fun _ => Set.finite_singleton 0, h, proposition_20_3 _ h⟩

/-! ### Exercise 20.4: symmetric equilibria -/

/-- **Exercise 20.4** (O&R, pp. 20-21). A symmetric two-player game (`A₁ = A₂ = T`, and
`(a₁, a₂) ≿₁ (b₁, b₂) ⟺ (a₂, a₁) ≿₂ (b₂, b₁)`) satisfying the hypotheses of Proposition 20.3
has a symmetric equilibrium `(a*, a*)`. Kakutani's theorem is applied to `x ↦ B₁(x)` on `A₁`
(player 1's best responses when player 2 plays `x`); a fixed point `a* ∈ B₁(a*)` gives player 1's
equilibrium condition, and symmetry gives player 2's. -/
theorem exercise_20_4 {T : Set E} (G : StrategicGame (Fin 2) fun _ => ↥T)
    (hG : G.SatisfiesProp203) (hsym : G.IsSymmetric) :
    ∃ x : T, G.IsSymmetricEquilibrium (prof2 x x) := by
  classical
  obtain ⟨hne, hc, hconv, hcont, hqc⟩ := hG 0
  let br : T → Set T := fun z => G.bestResponse 0 (others (prof2 (B := fun _ => ↥T) z z) 0)
  let Fc : E → Set E := fun x => {y | ∃ (hx : x ∈ T) (hy : y ∈ T), (⟨y, hy⟩ : T) ∈ br ⟨x, hx⟩}
  have hFeq : ∀ x (hx : x ∈ T), Fc x = Subtype.val '' br ⟨x, hx⟩ := by
    intro x hx
    ext y
    constructor
    · rintro ⟨_, hy, h⟩
      exact ⟨⟨y, hy⟩, h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hx, z.2, hz⟩
  have hprof : ∀ {z : ℕ → T} {z₀ : T}, Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n => prof2 (B := fun _ => ↥T) (z n) (z n)) atTop (𝓝 (prof2 z₀ z₀)) := by
    intro z z₀ hz
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hz
    · exact hz
  have hgraph : SeqClosedGraph T Fc := by
    intro xs ys x y _ hx hys hxl hyl
    choose hx' hy' hbr using hys
    have hyT : y ∈ T := hc.isClosed.mem_of_tendsto hyl (Eventually.of_forall hy')
    have hxs : Tendsto (fun n => (⟨xs n, hx' n⟩ : T)) atTop (𝓝 ⟨x, hx⟩) :=
      tendsto_subtype_rng.mpr hxl
    have hys : Tendsto (fun n => (⟨ys n, hy' n⟩ : T)) atTop (𝓝 ⟨y, hyT⟩) :=
      tendsto_subtype_rng.mpr hyl
    exact ⟨hx, hyT, bestResponse_seqClosed G 0 hcont (hprof hxs) hys hbr⟩
  have hFT : ∀ x ∈ T, Fc x ⊆ T := by
    intro x hx
    rw [hFeq x hx]
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hFv : ∀ x ∈ T, (Fc x).Nonempty ∧ Convex ℝ (Fc x) := by
    intro x hx
    rw [hFeq x hx]
    exact ⟨(claim_2_4_d G 0 hc hcont _).image _, claim_2_4_e G 0 hqc _⟩
  obtain ⟨x, hx, _, hx'', hbr⟩ := lemma_20_1_normed hne hc hconv hFT hFv hgraph
  let z : T := ⟨x, hx⟩
  have h1 : ∀ x' : T, G.pref 0 (prof2 z z) (prof2 x' z) := by
    intro x'
    have := (G.mem_bestResponse_iff_update 0 (prof2 z z) _).mp hbr x'
    simpa only [update_prof2_zero] using this
  refine ⟨z, ?_, rfl⟩
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  exact ⟨h1, fun y' => (hsym z z y' z).mp (h1 y')⟩

/-! ### An instance: a quadratic game on `[0, 1]` -/

/-- Payoffs of the quadratic game: `uᵢ(a) = -(aᵢ - aⱼ/2)²` (`j ≠ i`). -/
noncomputable def quadU (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := -(x i - x (1 - i) / 2) ^ 2

/-- The quadratic game: two players choose `aᵢ ∈ [0, 1]`, with payoffs `-(aᵢ - aⱼ/2)²`. -/
noncomputable def quadGame : StrategicGame (Fin 2) fun _ => ↥(Set.Icc (0 : ℝ) 1) :=
  StrategicGame.ofPayoff (restrictGame (E := fun _ => ℝ) quadU fun _ => Set.Icc 0 1)

/-- **Proposition 20.3** (O&R, p. 20): its hypotheses hold for the quadratic game (actions in
the nonempty compact convex `[0, 1]`, continuous preferences, quasi-concave on `Aᵢ`). -/
theorem quadGame_satisfiesProp203 : quadGame.SatisfiesProp203 := by
  refine satisfiesProp203_ofPayoff (V := fun _ => ℝ) (fun _ => Set.nonempty_Icc.mpr zero_le_one)
    (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1) (fun i => ?_) (fun i s _ => ?_)
  · exact ((((continuous_apply i).sub ((continuous_apply (1 - i)).div_const 2)).pow 2).neg
      ).continuousOn
  · have hne : (1 - i) ≠ i := by fin_cases i <;> decide
    have hfun : (fun t => quadU i (update s i t)) = fun t => -(t - s (1 - i) / 2) ^ 2 := by
      funext t
      simp [quadU, update_of_ne hne]
    rw [hfun]
    refine ConcaveOn.quasiconcaveOn ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The quadratic game is symmetric. -/
theorem quadGame_isSymmetric : quadGame.IsSymmetric := by
  intro a₁ a₂ b₁ b₂
  change quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) b₁ b₂ j : ℝ)) ≤
      quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) a₁ a₂ j : ℝ)) ↔
    quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) b₂ b₁ j : ℝ)) ≤
      quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) a₂ a₁ j : ℝ))
  simp [quadU]

/-- The action `0 ∈ [0, 1]`. -/
def zeroIcc : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- `(0, 0)` is a symmetric equilibrium of the quadratic game. -/
theorem quadGame_isSymmetricEquilibrium_zero :
    quadGame.IsSymmetricEquilibrium (prof2 zeroIcc zeroIcc) := by
  refine ⟨?_, rfl⟩
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  constructor
  · intro x'
    change quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) x' zeroIcc j : ℝ)) ≤
      quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc zeroIcc j : ℝ))
    simpa [quadU, zeroIcc] using sq_nonneg _
  · intro y'
    change quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc y' j : ℝ)) ≤
      quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc zeroIcc j : ℝ))
    simpa [quadU, zeroIcc] using sq_nonneg _

/-- **Exercise 20.4** (O&R, pp. 20-21): its hypotheses hold for the quadratic game, which
satisfies the hypotheses of Proposition 20.3 and is symmetric; `(0, 0)` is a symmetric
equilibrium. -/
theorem exercise_20_4_instance :
    quadGame.SatisfiesProp203 ∧ quadGame.IsSymmetric ∧
      ∃ x, quadGame.IsSymmetricEquilibrium (prof2 x x) :=
  ⟨quadGame_satisfiesProp203, quadGame_isSymmetric, _, quadGame_isSymmetricEquilibrium_zero⟩

end OR.StrategicGames
