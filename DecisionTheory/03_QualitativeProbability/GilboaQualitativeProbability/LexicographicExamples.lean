/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.SavageRepresentation

/-!
# Rankings with a unique almost agreeing probability that does not represent them

Gilboa, p. 160 and footnote 88. The draft says that Savage has examples of qualitative
probabilities for which exactly one probability satisfies (21) but the converse fails, that one of
them is fine but not tight, another tight but not fine, and that neither is represented by a
probability. The draft gives no construction. The examples here are our own and exist on all subsets
of every infinite set.

They compare events first by a non-atomic probability `μ` and then, for events with the same `μ`,
by a second probability `ν` (`lexRank μ ν`):

* `ν` is `μ` conditional on an event of probability one half: fine, not tight;
* `μ` and `ν` are conditional probabilities on an event and on its complement: tight, not fine;
* `ν` is concentrated on one state: neither fine nor tight.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {μ ν : Set S → ℝ}

/-! ### Conditional and point probabilities -/

/-- The conditional probability given `E`. -/
noncomputable def condProb (μ : Set S → ℝ) (E A : Set S) : ℝ := μ (A ∩ E) / μ E

open Classical in
/-- The probability concentrated on the state `s`. -/
noncomputable def pointProb (s : S) (A : Set S) : ℝ := if s ∈ A then 1 else 0

theorem condProb_isFiniteProb (h : IsFiniteProb Set.univ μ) {E : Set S} (hE : 0 < μ E) :
    IsFiniteProb Set.univ (condProb μ E) := by
  refine ⟨fun A _ => div_nonneg (h.nonneg _ (Set.mem_univ _)) hE.le, fun A _ B _ hd => ?_, ?_⟩
  · unfold condProb
    rw [Set.union_inter_distrib_right, h.add _ (Set.mem_univ _) _ (Set.mem_univ _)
      (hd.mono Set.inter_subset_left Set.inter_subset_left), add_div]
  · unfold condProb
    rw [Set.univ_inter, div_self hE.ne']

/-- Conditional probabilities of a non-atomic probability are non-atomic. -/
theorem condProb_isNonAtomic (hn : IsNonAtomic Set.univ μ) {E : Set S} (hE : 0 < μ E) :
    IsNonAtomic Set.univ (condProb μ E) := by
  intro A _ hp q hq
  have hAE : 0 < μ (A ∩ E) := by
    unfold condProb at hp
    exact (div_pos_iff_of_pos_right hE).1 hp
  obtain ⟨B, -, hB, he⟩ := hn _ (Set.mem_univ _) hAE q hq
  refine ⟨B, Set.mem_univ _, hB.trans Set.inter_subset_left, ?_⟩
  unfold condProb
  rw [Set.inter_eq_self_of_subset_left (hB.trans Set.inter_subset_right), he, mul_div_assoc]

theorem pointProb_isFiniteProb (s : S) : IsFiniteProb Set.univ (pointProb s) := by
  classical
  refine ⟨fun A _ => ?_, fun A _ B _ hd => ?_, by simp [pointProb]⟩
  · unfold pointProb
    split_ifs <;> norm_num
  · have : ¬ (s ∈ A ∧ s ∈ B) := fun hs => Set.disjoint_left.1 hd hs.1 hs.2
    unfold pointProb
    by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B <;> simp_all

/-! ### Lexicographic comparison -/

/-- Compare events by `μ`, and by `ν` if they have the same `μ`. -/
def lexRank (μ ν : Set S → ℝ) (A B : Set S) : Prop := μ B < μ A ∨ (μ A = μ B ∧ ν B ≤ ν A)

theorem not_lexRank {A B : Set S} : ¬ lexRank μ ν B A ↔ μ B < μ A ∨ (μ A = μ B ∧ ν B < ν A) := by
  unfold lexRank
  constructor
  · intro h
    push Not at h
    rcases h.1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h.2 h1⟩
  · rintro (h | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> linarith

/-- The lexicographic comparison by two finitely additive probabilities is a qualitative
probability. -/
theorem lexRank_isQualitativeProb (hμ : IsFiniteProb Set.univ μ) (hν : IsFiniteProb Set.univ ν) :
    IsQualitativeProb Set.univ (lexRank μ ν) := by
  refine ⟨fun A _ B _ => ?_, fun A _ B _ C _ => ?_, fun A _ B _ C _ hd => ?_, fun A _ => ?_, ?_⟩
  · by_contra! hn
    have h1 := not_lexRank.1 hn.1
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact hn.2 (Or.inl h1)
    · exact hn.2 (Or.inr ⟨h1, h2.le⟩)
  · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact Or.inl (h3.trans h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h4.trans h2⟩
  · have h1 : Disjoint A C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inl hx, hy⟩
    have h2 : Disjoint B C := Set.disjoint_left.2 fun x hx hy =>
      Set.eq_empty_iff_forall_notMem.1 hd x ⟨Or.inr hx, hy⟩
    unfold lexRank
    rw [hμ.add A (Set.mem_univ _) C (Set.mem_univ _) h1,
      hμ.add B (Set.mem_univ _) C (Set.mem_univ _) h2,
      hν.add A (Set.mem_univ _) C (Set.mem_univ _) h1,
      hν.add B (Set.mem_univ _) C (Set.mem_univ _) h2, add_lt_add_iff_right, add_le_add_iff_right,
      add_left_inj]
  · unfold lexRank
    rw [hμ.empty isSetAlgebra_univ, hν.empty isSetAlgebra_univ]
    rcases (hμ.nonneg A (Set.mem_univ _)).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, hν.nonneg A (Set.mem_univ _)⟩
  · have h1 : μ ∅ < μ Set.univ := by
      rw [hμ.empty isSetAlgebra_univ, hμ.univ_eq]
      exact zero_lt_one
    exact ⟨Or.inl h1, not_lexRank.2 (Or.inl h1)⟩

/-- `μ` almost agrees with the comparison, and it is the only probability that does. -/
theorem lexRank_unique_almostAgrees (hμ : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ) :
    ∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ (lexRank μ ν) p := by
  refine ⟨μ, ⟨hμ, fun A _ B _ hAB => ?_⟩, fun p hp => ?_⟩
  · rcases hAB with h1 | h1
    · exact h1.le
    · exact h1.1.ge
  · exact funext fun A => hn.eq_of_weakly_monotone isSetAlgebra_univ hμ hp.1
      (fun A hA B hB hlt => hp.2 A hA B hB (Or.inl hlt)) A (Set.mem_univ _)

/-- No probability represents the comparison if `ν` separates two events with the same `μ`. -/
theorem lexRank_not_represented (hμ : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    {A B : Set S} (h1 : μ A = μ B) (h2 : ν B < ν A) :
    ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ (lexRank μ ν) p := by
  rintro ⟨p, hp, hr⟩
  have hpμ : p = μ := funext fun A => hn.eq_of_weakly_monotone isSetAlgebra_univ hμ hp
    (fun A hA B hB hlt => (hr A hA B hB).1 (Or.inl hlt)) A (Set.mem_univ _)
  subst hpμ
  exact not_lexRank.2 (Or.inr ⟨h1, h2⟩) ((hr B (Set.mem_univ _) A (Set.mem_univ _)).2 h1.le)

/-- An event with `μ`-probability zero that is not null destroys fineness. -/
theorem lexRank_not_fine (hμ : IsFiniteProb Set.univ μ) (hν : IsFiniteProb Set.univ ν)
    {Z : Set S} (h1 : μ Z = 0) (h2 : 0 < ν Z) : ¬ IsFine (lexRank μ ν) := by
  intro hf
  have q := lexRank_isQualitativeProb hμ hν
  obtain ⟨n, P, hP, hlt⟩ := hf Z (q.strict_iff.2 (not_lexRank.2 (Or.inr
    ⟨by rw [h1, hμ.empty isSetAlgebra_univ], by rwa [hν.empty isSetAlgebra_univ]⟩)))
  have h3 := hμ.iUnion isSetAlgebra_univ P (fun _ => Set.mem_univ _) hP.disjoint
  rw [hP.iUnion_eq, hμ.univ_eq] at h3
  have h4 : ∑ i, μ (P i) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rcases (hlt i).1 with h5 | h5
    · linarith
    · linarith [h5.1]
  linarith

/-! ### The three examples -/

/-- **Fine but not tight** (Gilboa, p. 160 and footnote 88): on all subsets of every infinite set
there is a qualitative probability that is fine but not tight, with exactly one almost agreeing
probability and no representing probability. -/
theorem claim_11_7_fine_not_tight [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ IsFine r ∧ ¬ IsTight r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨E, -, -, hE⟩ := hn.exists_part hμ isSetAlgebra_univ (Set.mem_univ Set.univ)
    (t := 1 / 2) (by norm_num) (by rw [hμ.univ_eq]; norm_num)
  have hEp : 0 < μ E := by rw [hE]; norm_num
  have hν := condProb_isFiniteProb hμ hEp
  have hEc : μ E = μ Eᶜ := by
    rw [hμ.compl isSetAlgebra_univ (Set.mem_univ _), hE]
    norm_num
  have h1 : condProb μ E Eᶜ < condProb μ E E := by
    unfold condProb
    rw [Set.inter_self, Set.compl_inter_self, hμ.empty isSetAlgebra_univ, zero_div,
      div_self hEp.ne']
    exact zero_lt_one
  have q := lexRank_isQualitativeProb hμ hν
  -- an event that is not null has positive `μ`
  have hpos : ∀ G, StrictPart (lexRank μ (condProb μ E)) G ∅ → 0 < μ G := by
    intro G hG
    rcases not_lexRank.1 hG.2 with h2 | ⟨h2, h3⟩
    · rwa [hμ.empty isSetAlgebra_univ] at h2
    · rw [hμ.empty isSetAlgebra_univ] at h2
      have h4 := hμ.mono isSetAlgebra_univ (Set.mem_univ (G ∩ E)) (Set.mem_univ G)
        Set.inter_subset_left
      have h5 := hμ.nonneg (G ∩ E) (Set.mem_univ _)
      have h6 : condProb μ E G = 0 := by
        unfold condProb
        rw [le_antisymm (h4.trans h2.le) h5, zero_div]
      rw [h6, hν.empty isSetAlgebra_univ] at h3
      exact absurd h3 (lt_irrefl _)
  have hgap : ∀ A B G : Set S, μ A = μ B → StrictPart (lexRank μ (condProb μ E)) G ∅ →
      Disjoint A G → lexRank μ (condProb μ E) (A ∪ G) B := by
    intro A B G hAB hG hd
    left
    rw [hμ.add A (Set.mem_univ _) G (Set.mem_univ _) hd]
    linarith [hpos G hG]
  refine ⟨lexRank μ (condProb μ E), q, ?_, ?_, lexRank_unique_almostAgrees hμ hn,
    lexRank_not_represented hμ hn hEc h1⟩
  · intro B hB
    obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions hμ isSetAlgebra_univ (μ B) (hpos B hB)
    exact ⟨n, P, hP, fun i => q.strict_iff.2 (not_lexRank.2 (Or.inl (hs i)))⟩
  · intro ht
    have := ht E Eᶜ ⟨fun G hG hd => hgap _ _ _ hEc hG hd, fun G hG hd =>
      hgap _ _ _ hEc.symm hG hd⟩
    exact not_lexRank.2 (Or.inr ⟨hEc, h1⟩) this.2

/-- **Tight but not fine** (Gilboa, footnote 88): on all subsets of every infinite set there is a
qualitative probability that is tight but not fine, with exactly one almost agreeing probability and
no representing probability. -/
theorem claim_11_7_tight_not_fine [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ IsTight r ∧ ¬ IsFine r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨m, hm, hmn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨E, -, -, hE⟩ := hmn.exists_part hm isSetAlgebra_univ (Set.mem_univ Set.univ)
    (t := 1 / 2) (by norm_num) (by rw [hm.univ_eq]; norm_num)
  have hE1 : 0 < m E := by rw [hE]; norm_num
  have hE2 : 0 < m Eᶜ := by
    rw [hm.compl isSetAlgebra_univ (Set.mem_univ _), hE]
    norm_num
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = condProb m E := ⟨_, rfl⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = condProb m Eᶜ := ⟨_, rfl⟩
  have hμ : IsFiniteProb Set.univ μ := hμdef ▸ condProb_isFiniteProb hm hE1
  have hν : IsFiniteProb Set.univ ν := hνdef ▸ condProb_isFiniteProb hm hE2
  have hμn : IsNonAtomic Set.univ μ := hμdef ▸ condProb_isNonAtomic hmn hE1
  have hνn : IsNonAtomic Set.univ ν := hνdef ▸ condProb_isNonAtomic hmn hE2
  have hμ0 : ∀ A : Set S, μ (A ∩ Eᶜ) = 0 := fun A => by
    rw [hμdef]
    unfold condProb
    rw [Set.inter_assoc, Set.compl_inter_self, Set.inter_empty, hm.empty isSetAlgebra_univ,
      zero_div]
  have hν1 : ∀ A : Set S, ν (A ∩ Eᶜ) = ν A := fun A => by
    rw [hνdef]
    unfold condProb
    rw [Set.inter_assoc, Set.inter_self]
  have hZ1 : μ Eᶜ = 0 := by simpa using hμ0 Set.univ
  have hZ2 : ν Eᶜ = 1 := by
    have := hν1 Set.univ
    rwa [Set.univ_inter, hν.univ_eq] at this
  have q := lexRank_isQualitativeProb hμ hν
  have key : ∀ B C : Set S, (∀ G, StrictPart (lexRank μ ν) G ∅ → Disjoint C G →
      lexRank μ ν (C ∪ G) B) → lexRank μ ν C B := by
    intro B C hG
    by_contra hn
    rcases not_lexRank.1 hn with h1 | ⟨h1, h2⟩
    · obtain ⟨H, -, hH, he⟩ := hμn.exists_part hμ isSetAlgebra_univ (Set.mem_univ Cᶜ)
        (t := (μ B - μ C) / 2) (by linarith) (by
          rw [hμ.compl isSetAlgebra_univ (Set.mem_univ _)]
          linarith [hμ.le_one isSetAlgebra_univ (Set.mem_univ B),
            hμ.le_one isSetAlgebra_univ (Set.mem_univ C)])
      have hd : Disjoint C H := Set.disjoint_left.2 fun x hx hy => hH hy hx
      refine not_lexRank.2 (Or.inl ?_) (hG H (q.strict_iff.2 (not_lexRank.2 (Or.inl ?_))) hd)
      · rw [hμ.add C (Set.mem_univ _) H (Set.mem_univ _) hd]
        linarith
      · rw [hμ.empty isSetAlgebra_univ]
        linarith
    · obtain ⟨H, -, hH, he⟩ := hνn.exists_part hν isSetAlgebra_univ (Set.mem_univ Cᶜ)
        (t := (ν B - ν C) / 2) (by linarith) (by
          rw [hν.compl isSetAlgebra_univ (Set.mem_univ _)]
          linarith [hν.le_one isSetAlgebra_univ (Set.mem_univ B),
            hν.le_one isSetAlgebra_univ (Set.mem_univ C)])
      have hd : Disjoint C (H ∩ Eᶜ) := Set.disjoint_left.2 fun x hx hy => hH hy.1 hx
      refine not_lexRank.2 (Or.inr ⟨?_, ?_⟩)
        (hG (H ∩ Eᶜ) (q.strict_iff.2 (not_lexRank.2 (Or.inr ⟨?_, ?_⟩))) hd)
      · rw [hμ.add C (Set.mem_univ _) _ (Set.mem_univ _) hd, hμ0]
        linarith
      · rw [hν.add C (Set.mem_univ _) _ (Set.mem_univ _) hd, hν1]
        linarith
      · rw [hμ0, hμ.empty isSetAlgebra_univ]
      · rw [hν1, hν.empty isSetAlgebra_univ]
        linarith
  refine ⟨lexRank μ ν, q, fun B C hBC => ⟨key C B hBC.1, key B C hBC.2⟩,
    lexRank_not_fine hμ hν hZ1 (by rw [hZ2]; exact zero_lt_one),
    lexRank_unique_almostAgrees hμ hμn, lexRank_not_represented hμ hμn (A := Eᶜ) (B := ∅) ?_ ?_⟩
  · rw [hZ1, hμ.empty isSetAlgebra_univ]
  · rw [hZ2, hν.empty isSetAlgebra_univ]
    exact zero_lt_one

/-- **Neither fine nor tight**: on all subsets of every infinite set there is a qualitative
probability that is neither, again with exactly one almost agreeing probability and no representing
probability (cf. Gilboa, p. 160). -/
theorem claim_11_7_neither_fine_nor_tight [Infinite S] :
    ∃ r : Set S → Set S → Prop, IsQualitativeProb Set.univ r ∧ ¬ IsFine r ∧ ¬ IsTight r ∧
      (∃! p, IsFiniteProb Set.univ p ∧ AlmostAgrees Set.univ r p) ∧
      ¬ ∃ p, IsFiniteProb Set.univ p ∧ RepresentsEvents Set.univ r p := by
  obtain ⟨μ, hμ, hn⟩ := (exists_nonAtomic_iff_infinite (S := S)).2 inferInstance
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have hν := pointProb_isFiniteProb s
  have h0 : μ {s} = μ ∅ := by rw [hn.singleton hμ, hμ.empty isSetAlgebra_univ]
  have h1 : pointProb s ∅ < pointProb s {s} := by simp [pointProb]
  have q := lexRank_isQualitativeProb hμ hν
  refine ⟨lexRank μ (pointProb s), q,
    lexRank_not_fine hμ hν (hn.singleton hμ s) (by simp [pointProb]), fun ht => ?_,
    lexRank_unique_almostAgrees hμ hn, lexRank_not_represented hμ hn h0 h1⟩
  refine not_lexRank.2 (Or.inr ⟨h0, h1⟩) (ht {s} ∅ ⟨fun G _ _ => q.nonneg _ (Set.mem_univ _),
    fun G hG _ => ?_⟩).2
  rw [Set.empty_union]
  rcases not_lexRank.1 hG.2 with h2 | ⟨h2, h3⟩
  · exact Or.inl (h0 ▸ h2)
  · refine Or.inr ⟨h2.trans h0.symm, ?_⟩
    have hs : s ∈ G := by
      by_contra hs
      simp [pointProb, hs] at h3
    simp [pointProb, hs]

/-- Fineness and tightness are independent conditions (Gilboa, footnote 88). -/
theorem claim_11_7_fine_tight_independent :
    (∃ r : Set ℕ → Set ℕ → Prop, IsQualitativeProb Set.univ r ∧ IsFine r ∧ ¬ IsTight r) ∧
      ∃ r : Set ℕ → Set ℕ → Prop, IsQualitativeProb Set.univ r ∧ IsTight r ∧ ¬ IsFine r := by
  obtain ⟨r, h1, h2, h3, -⟩ := claim_11_7_fine_not_tight (S := ℕ)
  obtain ⟨r', h1', h2', h3', -⟩ := claim_11_7_tight_not_fine (S := ℕ)
  exact ⟨⟨r, h1, h2, h3⟩, ⟨r', h1', h2', h3'⟩⟩

end Gilboa.QualitativeProbability
