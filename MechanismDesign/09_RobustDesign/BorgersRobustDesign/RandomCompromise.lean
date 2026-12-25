/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.VotingModel

/-!
# Random dictatorship with compromise: the mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 197-198), for any
finite sets of agents and candidates.

* `compromise P`: the mechanism of Definition 10.20. Every agent `i` names a nonempty set `Cᵢ` of
  acceptable candidates and a complete strict ranking `Rᵢ`. A dictator, drawn with the
  probabilities `P`, chooses the highest candidate of his ranking among the unanimously acceptable
  ones, or among all candidates if there is none.
* `IsTruthful`: the truthful strategies of p. 198.
* `claim_10_11_add_best`, `claim_10_11_true_ranking`: the two facts on weakly dominated strategies
  (p. 198). `claim_10_11_drop_worst`: also to list the worst candidate is weakly dominated, so some
  truthful strategies are weakly dominated, as the book remarks.
* `improve_le`: every strategy is weakly dominated by a truthful one which does not list the worst
  candidate.
-/

namespace Borgers.RobustDesign

open RobertsHylland (IsBestCandidate IsWorstCandidate)

/-! ## Rankings -/

/-- The set `ℛ` of the complete strict rankings of `C` (Börgers, p. 197). `R.1 x y` means that `x`
is ranked at least as high as `y`. -/
abbrev StrictRanking (C : Type*) := {R : C → C → Prop // (∀ x y, R x y ∨ R y x) ∧
  (∀ x y, R x y → R y x → x = y) ∧ ∀ x y z, R x y → R y z → R x z}

variable {ι C : Type*}

/-- The ranking of an agent with the utility function `u`. -/
def rankingOf (u : C → ℝ) (hu : Function.Injective u) : StrictRanking C :=
  ⟨fun x y => u y ≤ u x, fun x y => le_total (u y) (u x), fun _ _ h h' => hu (le_antisymm h' h),
    fun _ _ _ h h' => h'.trans h⟩

theorem StrictRanking.exists_top (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, R.1 x y := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun y hy => by
      rw [Finset.mem_singleton.1 hy]; exact (R.2.1 a a).elim id id⟩
  | cons a F ha hF ih =>
    obtain ⟨x, hx, h⟩ := ih
    rcases R.2.1 a x with h1 | h1
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact (R.2.1 y y).elim id id
      · exact R.2.2.2 _ _ _ h1 (h y hy)
    · refine ⟨x, by simp [hx], fun y hy => ?_⟩
      rcases Finset.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h y hy

/-- The highest candidate of the ranking `R` in the set `F`. -/
noncomputable def rankTop (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) : C :=
  (R.exists_top hF).choose

theorem rankTop_mem (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) : rankTop R hF ∈ F :=
  (R.exists_top hF).choose_spec.1

theorem rankTop_spec (R : StrictRanking C) {F : Finset C} (hF : F.Nonempty) {y : C}
    (hy : y ∈ F) : R.1 (rankTop R hF) y := (R.exists_top hF).choose_spec.2 y hy

theorem rankTop_eq {R : StrictRanking C} {F : Finset C} (hF : F.Nonempty) {x : C} (hx : x ∈ F)
    (h : ∀ y ∈ F, R.1 x y) : rankTop R hF = x :=
  R.2.2.1 _ _ (rankTop_spec R hF hx) (h _ (rankTop_mem R hF))

/-! ## The mechanism -/

/-- The strategy set `𝒞 × ℛ` of **Definition 10.20 (i)** (Börgers, p. 197): a nonempty set of
candidates and a ranking. -/
abbrev CompromiseStrategy (C : Type*) := {D : Finset C // D.Nonempty} × StrictRanking C

/-- The strategy sets are finite. -/
theorem compromiseStrategy_finite [Finite C] : Finite (CompromiseStrategy C) := by
  have h1 : Finite (Finset C) := Finite.of_injective (fun D : Finset C => (D : Set C))
    Finset.coe_injective
  have h2 : Finite (StrictRanking C) := Subtype.finite
  have h3 : Finite {D : Finset C // D.Nonempty} := Subtype.finite
  exact Finite.instProd

variable [Fintype C]

open Classical in
/-- The set `⋂ᵢ Cᵢ` of the candidates who are acceptable to all agents. -/
noncomputable def agreed (s : ι → CompromiseStrategy C) : Finset C :=
  Finset.univ.filter fun x => ∀ i, x ∈ (s i).1.1

theorem mem_agreed {s : ι → CompromiseStrategy C} {x : C} :
    x ∈ agreed s ↔ ∀ i, x ∈ (s i).1.1 := by
  simp [agreed]

open Classical in
/-- The set from which the dictator chooses. -/
noncomputable def choiceSet (s : ι → CompromiseStrategy C) : Finset C :=
  if (agreed s).Nonempty then agreed s else Finset.univ

theorem choiceSet_of_nonempty {s : ι → CompromiseStrategy C} (h : (agreed s).Nonempty) :
    choiceSet s = agreed s := by
  simp only [choiceSet, h, ↓reduceIte]

theorem choiceSet_of_empty {s : ι → CompromiseStrategy C} (h : ¬ (agreed s).Nonempty) :
    choiceSet s = Finset.univ := by
  simp only [choiceSet, h, ↓reduceIte]

theorem choiceSet_congr {s s' : ι → CompromiseStrategy C} (h : agreed s = agreed s') :
    choiceSet s = choiceSet s' := by
  simp only [choiceSet, h]

variable [Nonempty C]

theorem choiceSet_nonempty (s : ι → CompromiseStrategy C) : (choiceSet s).Nonempty := by
  by_cases h : (agreed s).Nonempty
  · rwa [choiceSet_of_nonempty h]
  · rw [choiceSet_of_empty h]
    exact Finset.univ_nonempty

/-- The candidate whom agent `i` chooses if he is the dictator. -/
noncomputable def pick (s : ι → CompromiseStrategy C) (i : ι) : C :=
  rankTop (s i).2 (choiceSet_nonempty s)

/-- **Definition 10.20** (Börgers, p. 197): random dictatorship with compromise, with the weights
`P`. -/
noncomputable def compromise (P : Lottery ι) : Mechanism (fun _ : ι => CompromiseStrategy C) C where
  nonempty _ := ⟨⟨Finset.univ, Finset.univ_nonempty⟩,
    ⟨fun x y => (Fintype.equivFin C) x ≤ (Fintype.equivFin C) y, fun _ _ => le_total _ _,
      fun _ _ h h' => (Fintype.equivFin C).injective (le_antisymm h h'), fun _ _ _ => le_trans⟩⟩
  outcome s := P.map (pick s)

theorem pick_eq {s : ι → CompromiseStrategy C} {i : ι} {x : C} (hx : x ∈ choiceSet s)
    (h : ∀ y ∈ choiceSet s, (s i).2.1 x y) : pick s i = x := rankTop_eq _ hx h

theorem pick_eq_iff {s : ι → CompromiseStrategy C} {i : ι} {x : C} :
    pick s i = x ↔ x ∈ choiceSet s ∧ ∀ y ∈ choiceSet s, (s i).2.1 x y :=
  ⟨fun h => h ▸ ⟨rankTop_mem _ _, fun _ hy => rankTop_spec _ _ hy⟩, fun h => pick_eq h.1 h.2⟩

theorem pick_mem (s : ι → CompromiseStrategy C) (i : ι) : pick s i ∈ choiceSet s :=
  rankTop_mem _ _

theorem pick_mem_agreed {s : ι → CompromiseStrategy C} (h : (agreed s).Nonempty) (i : ι) :
    pick s i ∈ agreed s := by
  have := pick_mem s i
  rwa [choiceSet_of_nonempty h] at this

theorem pick_spec (s : ι → CompromiseStrategy C) (i : ι) {y : C} (hy : y ∈ choiceSet s) :
    (s i).2.1 (pick s i) y := rankTop_spec _ _ hy

theorem pick_congr {s s' : ι → CompromiseStrategy C} {i : ι} (h : agreed s = agreed s')
    (hi : (s i).2 = (s' i).2) : pick s i = pick s' i := by
  rw [pick_eq_iff, choiceSet_congr h, hi]
  exact ⟨pick_mem _ _, fun _ => pick_spec _ _⟩

/-- **Definition 10.20 (ii)** (Börgers, p. 197): without an acceptable candidate, `x` has the total
weight of the agents who rank `x` highest among all candidates. -/
theorem definition_10_20_fallback [Fintype ι] (P : Lottery ι) {s : ι → CompromiseStrategy C}
    (h : agreed s = ∅) (x : C) [DecidablePred fun i => ∀ y, (s i).2.1 x y] :
    ((compromise P).outcome s).weights x =
      ∑ i, if ∀ y, (s i).2.1 x y then P.weights i else 0 := by
  classical
  have h1 : choiceSet s = Finset.univ := choiceSet_of_empty (by simp [h])
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map, expect_eq_sum]
  simp only [pick_eq_iff, h1, Finset.mem_univ, true_and, forall_const, mul_ite, mul_one, mul_zero]

/-- **Definition 10.20 (iii)** (Börgers, p. 197): if there are acceptable candidates, one of them,
`x`, has the total weight of the agents who rank him highest among the acceptable candidates. -/
theorem definition_10_20_compromise [Fintype ι] (P : Lottery ι) {s : ι → CompromiseStrategy C}
    {x : C} (hx : x ∈ agreed s) [DecidablePred fun i => ∀ y ∈ agreed s, (s i).2.1 x y] :
    ((compromise P).outcome s).weights x =
      ∑ i, if ∀ y ∈ agreed s, (s i).2.1 x y then P.weights i else 0 := by
  classical
  have h1 : choiceSet s = agreed s := choiceSet_of_nonempty ⟨x, hx⟩
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map, expect_eq_sum]
  simp only [pick_eq_iff, h1, hx, true_and, mul_ite, mul_one, mul_zero]

/-- **Definition 10.20 (iii)** (Börgers, p. 197): if there are acceptable candidates, all others
have the probability zero. -/
theorem definition_10_20_outside (P : Lottery ι) {s : ι → CompromiseStrategy C}
    (h : (agreed s).Nonempty) {x : C} (hx : x ∉ agreed s) :
    ((compromise P).outcome s).weights x = 0 := by
  classical
  rw [← expect_single]
  change expect (P.map (pick s)) _ = _
  rw [expect_map]
  refine (expect_congr fun i _ => ?_).trans (expect_const P 0)
  have h1 : pick s i ≠ x := fun h' => hx (h' ▸ pick_mem_agreed h i)
  simp only [h1, ↓reduceIte]

theorem expect_compromise (P : Lottery ι) (s : ι → CompromiseStrategy C) (f : C → ℝ) :
    expect ((compromise P).outcome s) f = expect P fun i => f (pick s i) := expect_map _ _ _

/-! ## Comparison of strategies -/

variable {u : C → ℝ} (hu : Function.Injective u)

/-- To add the best candidate to the own acceptable candidates improves the choice of every possible
dictator. -/
theorem pick_add_best [DecidableEq C] {s s' : ι → CompromiseStrategy C} {i : ι} {a : C}
    (ha : IsBestCandidate u a) (hi : (s' i).1.1 = insert a (s i).1.1) (hR : (s' i).2 = (s i).2)
    (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) : u (pick s j) ≤ u (pick s' j) := by
  have hR' : ∀ j, (s' j).2 = (s j).2 := fun j => by
    by_cases h : j = i
    · rw [h, hR]
    · rw [hj j h]
  by_cases hall : ∀ j, j ≠ i → a ∈ (s j).1.1
  · have h1 : agreed s' = insert a (agreed s) := by
      ext x
      rw [Finset.mem_insert, mem_agreed, mem_agreed]
      constructor
      · intro h
        by_cases hx : x = a
        · exact Or.inl hx
        · refine Or.inr fun j => ?_
          by_cases h' : j = i
          · subst h'
            have := h j
            rw [hi, Finset.mem_insert] at this
            exact this.resolve_left hx
          · rw [← hj j h']; exact h j
      · intro h j
        by_cases h' : j = i
        · subst h'
          rw [hi, Finset.mem_insert]
          exact h.imp_right fun h => h j
        · rw [hj j h']
          rcases h with rfl | h
          · exact hall j h'
          · exact h j
    by_cases hz : pick s' j = a
    · rw [hz]; exact ha _
    · have h2 : choiceSet s' = insert a (agreed s) := by
        rw [choiceSet_of_nonempty (by rw [h1]; exact Finset.insert_nonempty _ _), h1]
      have h3 := pick_mem s' j
      rw [h2, Finset.mem_insert] at h3
      have h4 := h3.resolve_left hz
      have h5 := choiceSet_of_nonempty ⟨_, h4⟩
      refine (congrArg u (pick_eq (by rwa [h5]) fun y hy => ?_)).le
      rw [← hR' j]
      refine pick_spec s' j ?_
      rw [h2]
      exact Finset.mem_insert_of_mem (h5 ▸ hy)
  · refine (congrArg u (pick_congr ?_ (hR' j).symm)).le
    push Not at hall
    obtain ⟨k, hk, hka⟩ := hall
    ext x
    rw [mem_agreed, mem_agreed]
    have hxa : (∀ l, x ∈ (s l).1.1) ∨ (∀ l, x ∈ (s' l).1.1) → x ≠ a := by
      rintro (h | h) rfl
      · exact hka (h k)
      · exact hka (hj k hk ▸ h k)
    have key : x ≠ a → ∀ l, x ∈ (s l).1.1 ↔ x ∈ (s' l).1.1 := by
      intro hx l
      by_cases h' : l = i
      · subst h'
        rw [hi, Finset.mem_insert]
        exact ⟨Or.inr, fun h => h.resolve_left hx⟩
      · rw [hj l h']
    exact ⟨fun h l => (key (hxa (Or.inl h)) l).1 (h l),
      fun h l => (key (hxa (Or.inr h)) l).2 (h l)⟩

/-- To drop the worst candidate from the own acceptable candidates improves the choice of every
possible dictator. -/
theorem pick_drop_worst [DecidableEq C] {s s' : ι → CompromiseStrategy C} {i : ι} {w : C}
    (hw : IsWorstCandidate u w) (hi : (s' i).1.1 = (s i).1.1.erase w) (hR : (s' i).2 = (s i).2)
    (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) : u (pick s j) ≤ u (pick s' j) := by
  have hR' : (s' j).2 = (s j).2 := by
    by_cases h : j = i
    · rw [h, hR]
    · rw [hj j h]
  have h1 : agreed s' = (agreed s).erase w := by
    ext x
    rw [Finset.mem_erase, mem_agreed, mem_agreed]
    constructor
    · intro h
      have h2 := h i
      rw [hi, Finset.mem_erase] at h2
      refine ⟨h2.1, fun l => ?_⟩
      by_cases h' : l = i
      · rw [h']; exact h2.2
      · rw [← hj l h']; exact h l
    · rintro ⟨hx, h⟩ l
      by_cases h' : l = i
      · rw [h', hi, Finset.mem_erase]; exact ⟨hx, h i⟩
      · rw [hj l h']; exact h l
  by_cases hz : pick s j = w
  · rw [hz]; exact hw _
  by_cases hne : (agreed s).Nonempty
  · have h2 : pick s j ∈ agreed s' := by
      rw [h1, Finset.mem_erase]; exact ⟨hz, pick_mem_agreed hne j⟩
    have h3 := choiceSet_of_nonempty ⟨_, h2⟩
    refine (congrArg u (pick_eq (by rwa [h3]) fun y hy => ?_)).ge
    rw [hR']
    refine pick_spec s j ?_
    rw [choiceSet_of_nonempty hne]
    rw [h3, h1] at hy
    exact Finset.mem_of_mem_erase hy
  · refine (congrArg u (pick_congr ?_ hR'.symm)).le
    rw [h1, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.erase_empty]

include hu in
/-- To report the true ranking improves the choice of every possible dictator. -/
theorem pick_true_ranking {s s' : ι → CompromiseStrategy C} {i : ι} (hi : (s' i).1 = (s i).1)
    (hR : (s' i).2 = rankingOf u hu) (hj : ∀ j, j ≠ i → s' j = s j) (j : ι) :
    u (pick s j) ≤ u (pick s' j) := by
  have h1 : agreed s = agreed s' := by
    ext x
    rw [mem_agreed, mem_agreed]
    refine forall_congr' fun l => ?_
    by_cases h' : l = i
    · rw [h', hi]
    · rw [hj l h']
  by_cases h' : j = i
  · subst h'
    have h2 := pick_spec s' j (y := pick s j) (choiceSet_congr h1 ▸ pick_mem s j)
    rw [hR] at h2
    exact h2
  · rw [pick_congr h1 (by rw [hj j h'])]

/-- **Truthful strategies** (Börgers, p. 198) for the utility function `u`: the best candidate is
acceptable, and the ranking is the true one. -/
def IsTruthful (hu : Function.Injective u) (t : CompromiseStrategy C) : Prop :=
  bestOf u ∈ t.1.1 ∧ t.2 = rankingOf u hu

/-- The strategy does not list the worst candidate as acceptable. -/
def AvoidsWorst (u : C → ℝ) (t : CompromiseStrategy C) : Prop := worstOf u ∉ t.1.1

open Classical in
/-- Adds the best candidate to the acceptable ones. -/
noncomputable def addBest (u : C → ℝ) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  (⟨insert (bestOf u) t.1.1, Finset.insert_nonempty _ _⟩, t.2)

/-- Replaces the ranking by the true one. -/
def reportTruth (hu : Function.Injective u) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  (t.1, rankingOf u hu)

open Classical in
/-- Removes the worst candidate from the acceptable ones, if there are others. -/
noncomputable def dropWorst (u : C → ℝ) (t : CompromiseStrategy C) : CompromiseStrategy C :=
  if h : (t.1.1.erase (worstOf u)).Nonempty then (⟨_, h⟩, t.2) else t

/-- The truthful strategy without the worst candidate which corresponds to `t`. -/
noncomputable def improve (hu : Function.Injective u) (t : CompromiseStrategy C) :
    CompromiseStrategy C := reportTruth hu (dropWorst u (addBest u t))

theorem dropWorst_of_best [Nontrivial C] (hu : Function.Injective u) {t : CompromiseStrategy C}
    (h : bestOf u ∈ t.1.1) : bestOf u ∈ (dropWorst u t).1.1 ∧ worstOf u ∉ (dropWorst u t).1.1 := by
  classical
  have h1 : bestOf u ∈ t.1.1.erase (worstOf u) :=
    Finset.mem_erase.2 ⟨(worstOf_ne_bestOf hu).symm, h⟩
  have h2 : (t.1.1.erase (worstOf u)).Nonempty := ⟨_, h1⟩
  simp only [dropWorst, h2, ↓reduceDIte]
  exact ⟨h1, Finset.notMem_erase _ _⟩

theorem improve_truthful [Nontrivial C] (hu : Function.Injective u) (t : CompromiseStrategy C) :
    IsTruthful hu (improve hu t) ∧ AvoidsWorst u (improve hu t) := by
  classical
  have h := dropWorst_of_best hu (t := addBest u t) (Finset.mem_insert_self _ _)
  exact ⟨⟨h.1, rfl⟩, h.2⟩

variable [DecidableEq ι]

theorem pick_addBest_le (u : C → ℝ) (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (addBest u t)) j) := by
  classical
  refine pick_add_best (i := i) (bestOf_spec u) ?_ ?_ (fun k hk => ?_) j
  · simp only [Function.update_self, addBest]
  · simp only [Function.update_self, addBest]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]

theorem pick_dropWorst_le (u : C → ℝ) (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (dropWorst u t)) j) := by
  classical
  by_cases h : (t.1.1.erase (worstOf u)).Nonempty
  · refine pick_drop_worst (i := i) (worstOf_spec u) ?_ ?_ (fun k hk => ?_) j
    · simp only [Function.update_self, dropWorst, h, ↓reduceDIte]
    · simp only [Function.update_self, dropWorst, h, ↓reduceDIte]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  · simp only [dropWorst, h, ↓reduceDIte, le_refl]

theorem pick_reportTruth_le (s : ι → CompromiseStrategy C) (i : ι)
    (t : CompromiseStrategy C) (j : ι) : u (pick (Function.update s i t) j) ≤
      u (pick (Function.update s i (reportTruth hu t)) j) := by
  refine pick_true_ranking hu (i := i) ?_ ?_ (fun k hk => ?_) j
  · simp only [Function.update_self, reportTruth]
  · simp only [Function.update_self, reportTruth]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]

/-- Whatever the others do, every strategy can be replaced by a truthful one which does not list the
worst candidate, without a loss for any possible dictator. -/
theorem improve_le (s : ι → CompromiseStrategy C) (i : ι) (t : CompromiseStrategy C) (j : ι) :
    u (pick (Function.update s i t) j) ≤ u (pick (Function.update s i (improve hu t)) j) :=
  (pick_addBest_le u s i t j).trans <| (pick_dropWorst_le u s i _ j).trans <|
    pick_reportTruth_le hu s i _ j

/-! ## Weakly dominated strategies -/

/-- The strategy `t` of agent `i` with the utility function `u` is weakly dominated by `t'`: it is
never better, and it is worse for some strategies of the others. -/
def IsWeaklyDominatedBy (P : Lottery ι) (i : ι) (u : C → ℝ) (t t' : CompromiseStrategy C) : Prop :=
  (∀ s : ι → CompromiseStrategy C, expect ((compromise P).outcome (Function.update s i t)) u ≤
      expect ((compromise P).outcome (Function.update s i t')) u) ∧
    ∃ s : ι → CompromiseStrategy C, expect ((compromise P).outcome (Function.update s i t)) u <
      expect ((compromise P).outcome (Function.update s i t')) u

/-- Weak dominance from the choices of the dictators. -/
theorem isWeaklyDominatedBy_of_pick {P : Lottery ι} {i : ι} {t t' : CompromiseStrategy C}
    (h : ∀ s j, u (pick (Function.update s i t) j) ≤ u (pick (Function.update s i t') j))
    {s : ι → CompromiseStrategy C} {j : ι} (hj : j ∈ P.weights.support)
    (hlt : u (pick (Function.update s i t) j) < u (pick (Function.update s i t') j)) :
    IsWeaklyDominatedBy P i u t t' := by
  refine ⟨fun s => ?_, s, ?_⟩
  · rw [expect_compromise, expect_compromise]
    exact expect_mono fun j _ => h s j
  · rw [expect_compromise, expect_compromise]
    exact expect_lt (fun j _ => h s j) hj hlt

variable [Nontrivial ι]

omit [Nonempty C] in
theorem agreed_update_of_forall (i : ι) (t t₀ : CompromiseStrategy C)
    (x : C) : x ∈ agreed (Function.update (fun _ => t₀) i t) ↔ x ∈ t.1.1 ∧ x ∈ t₀.1.1 := by
  obtain ⟨k, hk⟩ := exists_ne i
  rw [mem_agreed]
  constructor
  · intro h
    have h1 := h i
    have h2 := h k
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hk] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ l
    by_cases hl : l = i
    · rw [hl, Function.update_self]; exact h1
    · rw [Function.update_of_ne hl]; exact h2

include hu in
/-- **Weakly dominated strategies, first claim** (Börgers, p. 198). A strategy in which the most
preferred candidate is not acceptable is weakly dominated by the same strategy with this candidate
added. For all weights `P`, all numbers of agents (at least two) and of candidates. -/
theorem claim_10_11_add_best (P : Lottery ι) (i : ι) {t : CompromiseStrategy C}
    (ht : bestOf u ∉ t.1.1) : IsWeaklyDominatedBy P i u t (addBest u t) := by
  classical
  obtain ⟨x, hx⟩ := t.1.2
  have hxa : x ≠ bestOf u := fun h => ht (h ▸ hx)
  have : Nontrivial C := ⟨x, _, hxa⟩
  have hlt : ∀ y, y ≠ bestOf u → u y < u (bestOf u) := fun y hy =>
    lt_of_le_of_ne (bestOf_spec u y) fun h => hy (hu h)
  have hbest : ∀ y, y ∈ (addBest u t).1.1 ↔ y = bestOf u ∨ y ∈ t.1.1 := fun y =>
    Finset.mem_insert
  -- the others accept only the best candidate of `i`, and rank him last
  let t₀ : CompromiseStrategy C := (⟨{bestOf u}, Finset.singleton_nonempty _⟩,
    rankingOf (fun y => -u y) fun _ _ h => hu (neg_injective h))
  have h1 : ¬ (agreed (Function.update (fun _ => t₀) i t)).Nonempty := by
    rintro ⟨y, hy⟩
    rw [agreed_update_of_forall] at hy
    exact ht (Finset.mem_singleton.1 hy.2 ▸ hy.1)
  have h2 : ∀ j, pick (Function.update (fun _ => t₀) i (addBest u t)) j = bestOf u := by
    intro j
    have h3 : (agreed (Function.update (fun _ => t₀) i (addBest u t))).Nonempty :=
      ⟨bestOf u, (agreed_update_of_forall _ _ _ _).2 ⟨(hbest _).2 (Or.inl rfl),
        Finset.mem_singleton_self _⟩⟩
    exact Finset.mem_singleton.1 ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h3 j)).2
  by_cases hP : ∃ j ∈ P.weights.support, j ≠ i
  · obtain ⟨j, hj, hji⟩ := hP
    refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hj
      (s := fun _ => t₀) ?_
    rw [h2]
    refine hlt _ fun h => ?_
    have h3 := pick_spec (Function.update (fun _ => t₀) i t) j (y := x)
      (by rw [choiceSet_of_empty h1]; exact Finset.mem_univ _)
    rw [Function.update_of_ne hji, h] at h3
    have h4 : -u x ≤ -u (bestOf u) := h3
    linarith [hlt x hxa]
  · push Not at hP
    obtain ⟨j, hj⟩ := P.support_weights_nonempty
    have hi : i ∈ P.weights.support := hP j hj ▸ hj
    by_cases htop : pick (Function.update (fun _ => t₀) i t) i = bestOf u
    · -- `i` ranks the best candidate first: the others accept all candidates
      let t₁ : CompromiseStrategy C := (⟨Finset.univ, Finset.univ_nonempty⟩, t.2)
      refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hi
        (s := fun _ => t₁) ?_
      have h3 : pick (Function.update (fun _ => t₁) i (addBest u t)) i = bestOf u := by
        have h4 : bestOf u ∈ agreed (Function.update (fun _ => t₁) i (addBest u t)) :=
          (agreed_update_of_forall _ _ _ _).2 ⟨(hbest _).2 (Or.inl rfl), Finset.mem_univ _⟩
        refine pick_eq (by rwa [choiceSet_of_nonempty ⟨_, h4⟩]) fun y _ => ?_
        have h5 := pick_spec (Function.update (fun _ => t₀) i t) i (y := y)
          (by rw [choiceSet_of_empty h1]; exact Finset.mem_univ _)
        rw [htop, Function.update_self] at h5
        rw [Function.update_self]
        exact h5
      rw [h3]
      refine hlt _ fun h => ht ?_
      have h4 : (agreed (Function.update (fun _ => t₁) i t)).Nonempty :=
        ⟨x, (agreed_update_of_forall _ _ _ _).2 ⟨hx, Finset.mem_univ _⟩⟩
      exact h ▸ ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h4 i)).1
    · refine isWeaklyDominatedBy_of_pick (fun s j => pick_addBest_le u s i t j) hi
        (s := fun _ => t₀) ?_
      rw [h2]
      exact hlt _ htop

/-- **Weakly dominated strategies, second claim** (Börgers, p. 198). A strategy whose ranking is not
the true preference over the acceptable candidates `Cᵢ` is weakly dominated by the strategy with the
same `Cᵢ` and the true ranking. The weight of agent `i` has to be positive; otherwise see
`claim_10_11_true_ranking_zero_weight`. -/
theorem claim_10_11_true_ranking (P : Lottery ι) {i : ι} (hi : 0 < P.weights i)
    {t : CompromiseStrategy C} {x y : C} (hx : x ∈ t.1.1) (hy : y ∈ t.1.1) (hxy : u y < u x)
    (hR : t.2.1 y x) : IsWeaklyDominatedBy P i u t (reportTruth hu t) := by
  classical
  -- the others accept `x` and `y`
  let t₀ : CompromiseStrategy C := (⟨{x, y}, Finset.insert_nonempty _ _⟩, t.2)
  have hmem : ∀ t' : CompromiseStrategy C, t'.1 = t.1 → ∀ z,
      z ∈ choiceSet (Function.update (fun _ => t₀) i t') ↔ z = x ∨ z = y := by
    intro t' ht' z
    have h1 : ∀ z, z ∈ agreed (Function.update (fun _ => t₀) i t') ↔ z = x ∨ z = y := by
      intro z
      rw [agreed_update_of_forall, ht']
      change _ ∧ z ∈ ({x, y} : Finset C) ↔ _
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine and_iff_right_of_imp ?_
      rintro (rfl | rfl) <;> assumption
    rw [choiceSet_of_nonempty ⟨x, (h1 x).2 (Or.inl rfl)⟩, h1]
  refine isWeaklyDominatedBy_of_pick (fun s j => pick_reportTruth_le hu s i t j)
    (weights_pos_iff.1 hi) (s := fun _ => t₀) ?_
  have h1 : pick (Function.update (fun _ => t₀) i t) i = y := by
    refine pick_eq ((hmem t rfl y).2 (Or.inr rfl)) fun z hz => ?_
    rw [Function.update_self]
    rcases (hmem t rfl z).1 hz with rfl | rfl
    · exact hR
    · exact (t.2.2.1 z z).elim id id
  have h2 : pick (Function.update (fun _ => t₀) i (reportTruth hu t)) i = x := by
    refine pick_eq ((hmem (reportTruth hu t) rfl x).2 (Or.inl rfl)) fun z hz => ?_
    rw [Function.update_self]
    rcases (hmem (reportTruth hu t) rfl z).1 hz with rfl | rfl
    · exact le_refl (u z)
    · exact hxy.le
  rw [h1, h2]
  exact hxy

omit [Nontrivial ι] in
/-- An agent whose weight is zero never is the dictator, so his ranking has no influence: for him
the second claim of p. 198 is false. -/
theorem claim_10_11_true_ranking_zero_weight (P : Lottery ι) {i : ι} (hi : P.weights i = 0)
    (t : CompromiseStrategy C) : ¬ IsWeaklyDominatedBy P i u t (reportTruth hu t) := by
  rintro ⟨-, s, hs⟩
  refine hs.ne ?_
  rw [expect_compromise, expect_compromise]
  refine expect_congr fun j hj => congrArg u (pick_congr ?_ ?_)
  · ext x
    rw [mem_agreed, mem_agreed]
    refine forall_congr' fun l => ?_
    by_cases hl : l = i
    · rw [hl, Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  · have hji : j ≠ i := fun h => (weights_pos_iff.2 hj).ne' (h ▸ hi)
    rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- Some truthful strategies are weakly dominated (Börgers, p. 198: not all weakly dominated
strategies are ruled out): a truthful strategy which lists the worst candidate is weakly dominated
by the strategy without him. -/
theorem claim_10_11_drop_worst [Nontrivial C] (P : Lottery ι) (i : ι) {t : CompromiseStrategy C}
    (ht : IsTruthful hu t) (hw : worstOf u ∈ t.1.1) :
    IsWeaklyDominatedBy P i u t (dropWorst u t) := by
  classical
  -- the others accept only the worst candidate, and rank him last
  let t₀ : CompromiseStrategy C := (⟨{worstOf u}, Finset.singleton_nonempty _⟩, rankingOf u hu)
  obtain ⟨j, hj⟩ := P.support_weights_nonempty
  have hdrop := dropWorst_of_best hu ht.1
  have hR : (dropWorst u t).2 = rankingOf u hu := by
    unfold dropWorst
    split_ifs <;> exact ht.2
  refine isWeaklyDominatedBy_of_pick (fun s j => pick_dropWorst_le u s i t j) hj
    (s := fun _ => t₀) ?_
  have h1 : pick (Function.update (fun _ => t₀) i t) j = worstOf u := by
    have h : (agreed (Function.update (fun _ => t₀) i t)).Nonempty :=
      ⟨_, (agreed_update_of_forall _ _ _ _).2 ⟨hw, Finset.mem_singleton_self _⟩⟩
    exact Finset.mem_singleton.1 ((agreed_update_of_forall _ _ _ _).1 (pick_mem_agreed h j)).2
  have h2 : pick (Function.update (fun _ => t₀) i (dropWorst u t)) j = bestOf u := by
    have h : ¬ (agreed (Function.update (fun _ => t₀) i (dropWorst u t))).Nonempty := by
      rintro ⟨y, hy⟩
      rw [agreed_update_of_forall] at hy
      exact hdrop.2 (Finset.mem_singleton.1 hy.2 ▸ hy.1)
    refine pick_eq (by rw [choiceSet_of_empty h]; exact Finset.mem_univ _) fun y _ => ?_
    have h3 : (Function.update (fun _ => t₀) i (dropWorst u t) j).2 = rankingOf u hu := by
      by_cases hji : j = i
      · rw [hji, Function.update_self, hR]
      · rw [Function.update_of_ne hji]
    rw [h3]
    exact bestOf_spec u y
  rw [h1, h2]
  exact lt_of_le_of_ne (bestOf_spec u _) fun h => worstOf_ne_bestOf hu (hu h)

end Borgers.RobustDesign
