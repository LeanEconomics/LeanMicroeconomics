/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.IntegerAlternative
import GilboaQualitativeProbability.QualitativeBasics

/-!
# Finite sets of states: the exact condition, and the set of representing probabilities

Gilboa, p. 159. The book reports that Kraft, Pratt and Seidenberg (1959) have a necessary and
sufficient condition for a representing probability, without stating it, and that a representing
probability is typically not unique, since the representing probabilities are given by finitely many
inequalities.

* `claim_11_7_representability_condition`: the condition, in the form due to Scott (1964): in
  finitely many comparisons `A i ≿ B i` in which every state occurs equally often on both sides, all
  comparisons are equivalences.
* `claim_11_7_finitely_many_inequalities`: the representing probabilities, as vectors of state
  probabilities, are given by finitely many linear inequalities.
* `claim_11_7_not_unique`: with at least two states, if a relation without ties is represented by a
  probability then it is represented by more than one. So uniqueness needs an equality `μ A = μ B`
  for two different events. `claim_11_7_unique_example` has such a case.
-/

namespace Gilboa.QualitativeProbability

open CE.Foundations MeasureTheory

variable {S : Type*} {r : Set S → Set S → Prop}

/-! ### Probabilities on a finite set -/

open Classical in
/-- The set function that adds up state probabilities. -/
noncomputable def sumProb [Fintype S] (p : S → ℝ) (A : Set S) : ℝ := ∑ s, if s ∈ A then p s else 0

theorem sumProb_singleton [Fintype S] (p : S → ℝ) (s : S) : sumProb p {s} = p s := by
  classical
  unfold sumProb
  rw [Finset.sum_eq_single s]
  · simp
  · exact fun t _ hts => by simp [hts]
  · exact fun hs => (hs (Finset.mem_univ s)).elim

theorem sumProb_isFiniteProb [Fintype S] {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) :
    IsFiniteProb Set.univ (sumProb p) := by
  classical
  refine ⟨fun A _ => Finset.sum_nonneg fun s _ => ?_, fun A _ B _ hd => ?_, ?_⟩
  · split_ifs
    · exact h0 s
    · exact le_rfl
  · unfold sumProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hn : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hd h.1 h.2
    by_cases hA : s ∈ A <;> by_cases hB : s ∈ B
    · exact (hn ⟨hA, hB⟩).elim
    all_goals simp [hA, hB]
  · simpa [sumProb] using h1

/-- On a finite set a finitely additive probability adds up its state probabilities. -/
theorem IsFiniteProb.eq_sumProb [Fintype S] {μ : Set S → ℝ} (h : IsFiniteProb Set.univ μ)
    (A : Set S) : μ A = sumProb (fun s => μ {s}) A := by
  classical
  have h1 := h.biUnion isSetAlgebra_univ (Finset.univ.filter (· ∈ A)) (fun s => {s})
    (fun _ _ => Set.mem_univ _) fun i _ j _ hij => Set.disjoint_singleton.2 hij
  have h2 : (⋃ s ∈ Finset.univ.filter (· ∈ A), ({s} : Set S)) = A := by
    ext s
    simp
  rw [h2] at h1
  rw [h1, Finset.sum_filter]
  rfl

theorem IsFiniteProb.sum_singletons [Fintype S] {μ : Set S → ℝ} (h : IsFiniteProb Set.univ μ) :
    ∑ s, μ {s} = 1 := by
  have := h.eq_sumProb Set.univ
  rw [h.univ_eq] at this
  simpa [sumProb] using this.symm

/-! ### The condition of Kraft, Pratt, Seidenberg and Scott -/

/-- In every finite list of comparisons `A i ≿ B i` in which each state occurs equally often on both
sides, all comparisons are equivalences. -/
def BalancedCondition (r : Set S → Set S → Prop) : Prop :=
  ∀ (n : ℕ) (A B : Fin n → Set S),
    (∀ s, Nat.card {i // s ∈ A i} = Nat.card {i // s ∈ B i}) → (∀ i, r (A i) (B i)) →
      ∀ i, r (B i) (A i)

/-- The condition for lists with any finite set of indices. -/
theorem BalancedCondition.of_finite (h : BalancedCondition r) {J : Type*} [Finite J]
    (A B : J → Set S) (hc : ∀ s, Nat.card {j // s ∈ A j} = Nat.card {j // s ∈ B j})
    (hr : ∀ j, r (A j) (B j)) (j : J) : r (B j) (A j) := by
  let e := Finite.equivFin J
  have key : ∀ (C : J → Set S) (s : S), Nat.card {i // s ∈ C (e.symm i)} =
      Nat.card {j // s ∈ C j} := fun C s =>
    Nat.card_congr (e.symm.subtypeEquiv fun i => Iff.rfl)
  have := h (Nat.card J) (fun i => A (e.symm i)) (fun i => B (e.symm i))
    (fun s => by rw [key A s, key B s, hc s]) (fun i => hr _) (e j)
  simpa using this

theorem card_mem_eq_sum {J : Type*} [Fintype J] (A : J → Set S) (s : S)
    [∀ j, Decidable (s ∈ A j)] :
    (Nat.card {j // s ∈ A j} : ℝ) = ∑ j, if s ∈ A j then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- The condition is necessary. -/
theorem balancedCondition_of_represents [Finite S] {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ)
    (hr : RepresentsEvents Set.univ r μ) : BalancedCondition r := by
  classical
  cases nonempty_fintype S
  intro n A B hc hAB i
  have hs : ∀ C : Fin n → Set S, ∑ i, μ (C i) = ∑ s, (Nat.card {i // s ∈ C i} : ℝ) * μ {s} := by
    intro C
    rw [Finset.sum_congr rfl fun i _ => hμ.eq_sumProb (C i)]
    unfold sumProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [card_mem_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h1 : ∑ i, μ (A i) = ∑ i, μ (B i) := by
    rw [hs, hs]
    exact Finset.sum_congr rfl fun s _ => by rw [hc]
  have h2 : ∀ i ∈ Finset.univ, μ (B i) ≤ μ (A i) := fun i _ =>
    (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).1 (hAB i)
  rw [hr _ (Set.mem_univ _) _ (Set.mem_univ _)]
  exact ((Finset.sum_eq_sum_iff_of_le h2).1 h1.symm i (Finset.mem_univ i)).ge

/-- **The necessary and sufficient condition for finite `S`** (Gilboa, p. 159, crediting Kraft,
Pratt and Seidenberg; the form is Scott's): a relation on the subsets of a finite set is represented
by a probability iff it is complete, `A ≿ ∅` for all `A`, `S ≻ ∅`, and balanced lists of weak
comparisons contain only equivalences. Transitivity and Cancellation follow. -/
theorem claim_11_7_representability_condition [Finite S] :
    (∃ μ, IsFiniteProb Set.univ μ ∧ RepresentsEvents Set.univ r μ) ↔
      CompleteRel r ∧ (∀ A, r A ∅) ∧ StrictPart r Set.univ ∅ ∧ BalancedCondition r := by
  classical
  cases nonempty_fintype S
  constructor
  · rintro ⟨μ, hμ, hr⟩
    have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
    exact ⟨q.tot, fun A => q.nonneg A (Set.mem_univ _), q.nontrivial,
      balancedCondition_of_represents hμ hr⟩
  · rintro ⟨hc, h0, hS, hb⟩
    let ι := {x : Set S × Set S // r x.1 x.2}
    have : Fintype ι := Fintype.ofFinite ι
    let M : ι → S → ℚ := fun x s =>
      (if s ∈ x.1.1 then 1 else 0) - if s ∈ x.1.2 then 1 else 0
    obtain ⟨θ, hθ1, hθ2⟩ := (integer_marked ℝ M fun x => ¬ r x.1.2 x.1.1).2 (by
      rintro ⟨z, hz, x, hx, hzx⟩
      -- repeat the comparison `x` as often as its coefficient says
      let J := Σ x : ι, Fin (z x)
      have hcard : ∀ (C : ι → Set S) (s : S),
          (Nat.card {j : J // s ∈ C j.1} : ℚ) = ∑ x, (z x : ℚ) * if s ∈ C x then 1 else 0 := by
        intro C s
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
          Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hsx : s ∈ C x <;> simp [hsx]
      refine hx (hb.of_finite (fun j : J => j.1.1.1) (fun j : J => j.1.1.2) (fun s => ?_)
        (fun j => j.1.2) ⟨x, ⟨0, hzx⟩⟩)
      have h1 := hz s
      simp only [M, mul_sub, Finset.sum_sub_distrib] at h1
      have h2 := hcard (fun x => x.1.1) s
      have h3 := hcard (fun x => x.1.2) s
      have : (Nat.card {j : J // s ∈ j.1.1.1} : ℚ) = Nat.card {j : J // s ∈ j.1.1.2} := by
        rw [h2, h3]
        linarith
      exact_mod_cast this)
    have hdot : ∀ A B (h : r A B), (fun s => (M ⟨(A, B), h⟩ s : ℝ)) ⬝ᵥ θ =
        sumProb θ A - sumProb θ B := by
      intro A B h
      unfold sumProb dotProduct
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [M, hA, hB]
    have hstrict : ∀ A B, r A B → ¬ r B A → sumProb θ B < sumProb θ A := fun A B h1 h2 => by
      have := hθ2 ⟨(A, B), h1⟩ h2
      rw [hdot] at this
      linarith
    have hweak : ∀ A B, r A B → sumProb θ B ≤ sumProb θ A := fun A B h1 => by
      by_cases h2 : r B A
      · have := hθ1 ⟨(A, B), h1⟩ (not_not.2 h2)
        rw [hdot] at this
        linarith
      · exact (hstrict A B h1 h2).le
    have he : sumProb θ ∅ = 0 := by simp [sumProb]
    have hu : sumProb θ Set.univ = ∑ s, θ s := by simp [sumProb]
    have hθ0 : ∀ s, 0 ≤ θ s := fun s => by
      have := hweak {s} ∅ (h0 _)
      rw [he] at this
      simpa [sumProb] using this
    have hpos : 0 < ∑ s, θ s := by
      have := hstrict _ _ hS.1 hS.2
      rwa [he, hu] at this
    refine ⟨sumProb fun s => θ s / ∑ t, θ t, sumProb_isFiniteProb
      (fun s => div_nonneg (hθ0 s) hpos.le) (by rw [← Finset.sum_div, div_self hpos.ne']),
      fun A _ B _ => ?_⟩
    have hdiv : ∀ A, sumProb (fun s => θ s / ∑ t, θ t) A = sumProb θ A / ∑ t, θ t := by
      intro A
      unfold sumProb
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [hdiv, hdiv, div_le_div_iff_of_pos_right hpos]
    refine ⟨hweak A B, fun hle => ?_⟩
    by_contra hn
    exact absurd hle (not_le.2 (hstrict B A ((hc A B).resolve_left hn) hn))

/-! ### The set of representing probabilities -/

/-- **Finitely many inequalities** (Gilboa, p. 159): on a finite set, the vectors of state
probabilities that represent a complete relation are the solutions of a finite system: `p s ≥ 0`,
`∑ p s = 1`, a weak inequality for every pair with `A ≿ B` and a strict one for every pair with
`A ≻ B`. -/
theorem claim_11_7_finitely_many_inequalities [Fintype S] (hc : CompleteRel r) (p : S → ℝ) :
    (IsFiniteProb Set.univ (sumProb p) ∧ RepresentsEvents Set.univ r (sumProb p)) ↔
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
        (∀ x : {x : Set S × Set S // r x.1 x.2}, sumProb p x.1.2 ≤ sumProb p x.1.1) ∧
          ∀ x : {x : Set S × Set S // StrictPart r x.1 x.2},
            sumProb p x.1.2 < sumProb p x.1.1 := by
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨fun s => ?_, ?_, fun x => (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).1 x.2,
      fun x => ((representsEvents_iff fun A _ B _ => hc A B).1 hr).2 _ (Set.mem_univ _) _
        (Set.mem_univ _) x.2⟩
    · have := h.nonneg {s} (Set.mem_univ _)
      rwa [sumProb_singleton] at this
    · simpa [sumProb] using h.univ_eq
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨sumProb_isFiniteProb h0 h1, (representsEvents_iff fun A _ B _ => hc A B).2
      ⟨fun A _ B _ h => h2 ⟨(A, B), h⟩, fun A _ B _ h => h3 ⟨(A, B), h⟩⟩⟩

/-- **A representing probability is typically not unique** (Gilboa, p. 159): on a finite set with at
least two states, if a probability represents a relation without indifference between different
events, then a different probability represents it too. Equivalently, the representation can be
unique only if the probability takes the same value at two different events. -/
theorem claim_11_7_not_unique [Finite S] [Nontrivial S] {μ : Set S → ℝ}
    (hμ : IsFiniteProb Set.univ μ) (hr : RepresentsEvents Set.univ r μ)
    (ht : ∀ A B, IndiffPart r A B → A = B) :
    ∃ ν, IsFiniteProb Set.univ ν ∧ RepresentsEvents Set.univ r ν ∧ ν ≠ μ := by
  classical
  cases nonempty_fintype S
  have q := claim_11_7_conditions_necessary isSetAlgebra_univ hμ hr
  -- the smallest positive difference
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ A B, μ A < μ B → μ A + δ ≤ μ B := by
    have hfin : (Set.range fun x : {x : Set S × Set S // μ x.1 < μ x.2} =>
      μ x.1.2 - μ x.1.1).Finite := Set.finite_range _
    rcases isEmpty_or_nonempty {x : Set S × Set S // μ x.1 < μ x.2} with he | hne
    · exact ⟨1, one_pos, fun A B hAB => (he.false ⟨(A, B), hAB⟩).elim⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min fun x : {x : Set S × Set S // μ x.1 < μ x.2} =>
        μ x.1.2 - μ x.1.1
      exact ⟨μ x.1.2 - μ x.1.1, sub_pos.2 x.2, fun A B hAB => by linarith [hx ⟨(A, B), hAB⟩]⟩
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  have hs : 0 < μ {s} := by
    have h1 := hμ.nonneg {s} (Set.mem_univ _)
    refine lt_of_le_of_ne h1 fun h0 => Set.singleton_ne_empty s (ht _ _ ?_)
    have he := hμ.empty isSetAlgebra_univ
    exact ⟨(hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 (by linarith),
      (hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 (by linarith)⟩
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε > 0, ε ≤ μ {s} ∧ 2 * ε < δ :=
    ⟨min (μ {s}) (δ / 3), lt_min hs (by linarith), min_le_left _ _, by
      linarith [min_le_right (μ {s}) (δ / 3)]⟩
  -- move `ε` from `s` to `t`
  let d : Set S → ℝ := fun A => (if t ∈ A then ε else 0) - if s ∈ A then ε else 0
  have hd : ∀ A, |d A| ≤ ε := fun A => by
    simp only [d]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hν : IsFiniteProb Set.univ fun A => μ A + d A := by
    refine ⟨fun A _ => ?_, fun A _ B _ hdj => ?_, ?_⟩
    · have h0 := hμ.nonneg A (Set.mem_univ _)
      by_cases hsA : s ∈ A
      · have := hμ.mono isSetAlgebra_univ (Set.mem_univ {s}) (Set.mem_univ A)
          (Set.singleton_subset_iff.2 hsA)
        simp only [d, hsA, ite_true]
        split_ifs <;> linarith
      · simp only [d, hsA, ite_false]
        split_ifs <;> linarith
    · have h1 : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hdj h.1 h.2
      have h2 : ¬ (t ∈ A ∧ t ∈ B) := fun h => Set.disjoint_left.1 hdj h.1 h.2
      have h3 : d (A ∪ B) = d A + d B := by
        simp only [d, Set.mem_union]
        by_cases a1 : s ∈ A <;> by_cases a2 : s ∈ B <;> by_cases a3 : t ∈ A <;>
          by_cases a4 : t ∈ B <;> simp_all
      rw [h3, hμ.add A (Set.mem_univ _) B (Set.mem_univ _) hdj]
      ring
    · simp [d, hμ.univ_eq]
  refine ⟨_, hν, (representsEvents_iff q.complete).2 ?_, fun he => ?_⟩
  · have key : ∀ A B, StrictPart r A B → μ B + d B < μ A + d A := by
      intro A B hAB
      have h1 : μ B < μ A := not_le.1 fun hle =>
        hAB.2 ((hr _ (Set.mem_univ _) _ (Set.mem_univ _)).2 hle)
      have h2 := hδ B A h1
      have h3 := abs_le.1 (hd A)
      have h4 := abs_le.1 (hd B)
      linarith
    refine ⟨fun A _ B _ hAB => ?_, fun A _ B _ hAB => key A B hAB⟩
    by_cases hBA : r B A
    · rw [ht A B ⟨hAB, hBA⟩]
    · exact (key A B ⟨hAB, hBA⟩).le
  · have h1 := congrFun he {t}
    have h2 : d {t} = ε := by simp [d, hst]
    change μ {t} + d {t} = μ {t} at h1
    linarith

/-- The representing probability can be unique on a finite set, although it typically is not: two
equally likely states have only the probability with `1 / 2` for each. -/
theorem claim_11_7_unique_example :
    ∃! μ : Set (Fin 2) → ℝ, IsFiniteProb Set.univ μ ∧
      RepresentsEvents Set.univ (rankBy (sumProb fun _ : Fin 2 => 1 / 2)) μ := by
  have h0 : IsFiniteProb Set.univ (sumProb fun _ : Fin 2 => (1 / 2 : ℝ)) :=
    sumProb_isFiniteProb (fun _ => by norm_num) (by simp)
  refine ⟨_, ⟨h0, fun _ _ _ _ => Iff.rfl⟩, fun ν hν => ?_⟩
  have h1 : ν {0} = ν {1} := by
    have e : sumProb (fun _ : Fin 2 => (1 / 2 : ℝ)) {0} =
        sumProb (fun _ : Fin 2 => (1 / 2 : ℝ)) {1} := by
      rw [sumProb_singleton, sumProb_singleton]
    exact le_antisymm ((hν.2 _ (Set.mem_univ _) _ (Set.mem_univ _)).1 e.le)
      ((hν.2 _ (Set.mem_univ _) _ (Set.mem_univ _)).1 e.ge)
  have h2 := hν.1.sum_singletons
  rw [Fin.sum_univ_two] at h2
  have h3 : (fun s : Fin 2 => ν {s}) = fun _ => 1 / 2 := by
    funext s
    fin_cases s
    · change ν {0} = 1 / 2
      linarith
    · change ν {1} = 1 / 2
      linarith
  funext A
  rw [hν.1.eq_sumProb A, h3]

end Gilboa.QualitativeProbability
