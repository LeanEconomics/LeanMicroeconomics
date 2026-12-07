/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORKnowledgeEquilibrium.CommonKnowledge

/-!
# Can people agree to disagree? (O&R §5.3, pp. 75-76)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.3. A finite set `Ω` of
states, a common prior `ρ : Ω → ℝ` (nonnegative; normalisation is never needed) and
information functions `P : ι → Ω → Set Ω`.

* **Conditional probabilities and expectations** (`priorCondProb`, `priorCondExp`):
  `ρ(E | C) = ρ(E ∩ C)/ρ(C)` and `E[X | C]`, with Lean's convention `x / 0 = 0` on null sets;
  bridge `priorCondProb_coe` to OR2's `condProbFin`. The event "individual `i` assigns
  probability `η` to `E`" (`assignsProb`, `claim_5_3_d`).
* **Proposition 75.1** (Aumann's agreement theorem): for any set of individuals with
  Definition 73.2 (`agreement`), obtained from OR2's `claim_3_3_g_agreement` through the `Set`
  to `Finset` bridges; as printed for two individuals with Definition 73.1
  (`proposition_75_1`) and with Definition 73.2 (`proposition_75_1_selfEvident`). No
  positivity hypothesis on the cells is needed.
* **Claims 5.3**: the step of the proof on disjoint unions (`claim_5_3_e`,
  `claim_5_3_e_finset`), the Bayesian-game form (`claim_5_3_b`, `pmfProb_posterior_eq`) and the
  claim of OR1 §2.6.3 carried to this chapter (`claim_2_6_g_carried_i`,
  `claim_2_6_g_carried_ii`), and common knowledge of different beliefs under different priors
  (`claim_5_3_c`). Non-vacuity: `proposition_75_1_instance`, `claim_5_3_b_instance`.
* **Exercise 76.1**: posteriors can be commonly known to differ (`exercise_76_1_a`, on `Fin 4`),
  but it cannot be common knowledge that 1's posterior exceeds 2's (`exercise_76_1_b`).
* **Exercise 76.2**: the law of iterated expectations on self-evident events
  (`priorCondExp_tower`); no common knowledge that `E₁[X] > η > E₂[X]` (`exercise_76_2_a`);
  counterexamples without partitional information (`exercise_76_2_b`, P1 holds;
  `exercise_76_2_b_two`, two states).

Departures: the sentence before Proposition 75.1 ("cannot be common knowledge ... that they
assign different posterior probabilities") is false literally (`claim_5_3_b_printed_false`);
it holds for fixed values `η₁ ≠ η₂` (`claim_5_3_b`). The proof's step "for any nonempty
disjoint sets `C` and `D`" needs positive probability (for the conditional probabilities to be
defined); with the convention `x / 0 = 0` it needs no hypothesis at all (`claim_5_3_e`).
-/

namespace OR.KnowledgeEquilibrium

variable {Ω ι : Type*}

/-! ### Conditional probabilities on a finite set of states -/

/-- The conditional probability `ρ(E | C) = ρ(E ∩ C) / ρ(C)` (O&R, §5.3, p. 75) for a weight
`ρ : Ω → ℝ` on a finite set of states; it is `0` when `ρ(C) = 0`. -/
noncomputable def priorCondProb [Fintype Ω] (ρ : Ω → ℝ) (E C : Set Ω) : ℝ :=
  (∑ ω, (E ∩ C).indicator ρ ω) / ∑ ω, C.indicator ρ ω

/-- The conditional expectation `E[X | C] = (∑_{ω ∈ C} ρ(ω) X(ω)) / ρ(C)` of a lottery
(random variable) `X` (O&R, §5.3, p. 76); it is `0` when `ρ(C) = 0`. -/
noncomputable def priorCondExp [Fintype Ω] (ρ : Ω → ℝ) (X : Ω → ℝ) (C : Set Ω) : ℝ :=
  (∑ ω, C.indicator (fun ω => ρ ω * X ω) ω) / ∑ ω, C.indicator ρ ω

/-- The event "individual `i` (with information function `P`) assigns probability `η` to `E`"
(O&R, §5.3, p. 75). -/
def assignsProb [Fintype Ω] (ρ : Ω → ℝ) (P : Ω → Set Ω) (E : Set Ω) (η : ℝ) : Set Ω :=
  {ω | priorCondProb ρ E (P ω) = η}

/-- **Claim** (O&R, §5.3, p. 75). If `ρ(E | Pᵢ(ω)) = ηᵢ` then in `ω` individual `i` assigns
probability `ηᵢ` to `E`; the event "individual `i` assigns probability `ηᵢ` to `E`" is
`{ω ∈ Ω : ρ(E | Pᵢ(ω)) = ηᵢ}`. -/
theorem claim_5_3_d [Fintype Ω] (ρ : Ω → ℝ) (P : Ω → Set Ω) (E : Set Ω) (η : ℝ) (ω : Ω) :
    assignsProb ρ P E η = {ω | priorCondProb ρ E (P ω) = η} ∧
      (ω ∈ assignsProb ρ P E η ↔ priorCondProb ρ E (P ω) = η) :=
  ⟨rfl, Iff.rfl⟩

/-- The total weight `∑_{ω ∈ C} ρ(ω)` of a set of states. -/
theorem sum_indicator_eq_finset_sum [Fintype Ω] (ρ : Ω → ℝ) (C : Finset Ω) :
    ∑ ω, (C : Set Ω).indicator ρ ω = ∑ ω ∈ C, ρ ω :=
  Finset.sum_indicator_subset ρ (Finset.subset_univ C)

/-- Bridge to OR2 (`condProbFin`, p. 48): on `Finset` events and cells the conditional
probability is OR2's `condProbFin`. -/
theorem priorCondProb_coe [Fintype Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Finset Ω) :
    priorCondProb ρ E C = MixedCorrelatedEvolutionary.condProbFin ρ E C := by
  unfold priorCondProb MixedCorrelatedEvolutionary.condProbFin
  rw [← Finset.coe_inter, sum_indicator_eq_finset_sum, sum_indicator_eq_finset_sum,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- Bridge to OR2 for `Set` events and cells: `ρ(E | C)` is `condProbFin` of the `Finset`s
of their members. -/
theorem priorCondProb_eq_condProbFin [Fintype Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Set Ω)
    [DecidablePred (· ∈ E)] [DecidablePred (· ∈ C)] :
    priorCondProb ρ E C = MixedCorrelatedEvolutionary.condProbFin ρ
      (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ C)) := by
  rw [← priorCondProb_coe]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]

/-- Conditional probabilities are conditional expectations of indicator lotteries. -/
theorem priorCondProb_eq_condExp [Fintype Ω] (ρ : Ω → ℝ) (E C : Set Ω) :
    priorCondProb ρ E C = priorCondExp ρ (E.indicator 1) C := by
  unfold priorCondProb priorCondExp
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hC : ω ∈ C <;> by_cases hE : ω ∈ E <;> simp [hC, hE]

/-- The partition cells as `Finset`s (for the bridges to OR2). -/
theorem isPartitionalInfo_filter [Fintype Ω] {P : Ω → Set Ω} (hP : IsPartitional P)
    [∀ ω, DecidablePred (· ∈ P ω)] :
    MixedCorrelatedEvolutionary.IsPartitionalInfo fun ω => Finset.univ.filter (· ∈ P ω) := by
  rw [isPartitionalInfo_iff]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]
  exact hP

/-! ### Proposition 75.1 -/

/-- **Proposition 75.1** (O&R, pp. 75-76), for any set `ι` of individuals and common knowledge
in the sense of Definition 73.2: on a finite set of states with a common prior `ρ ≥ 0` and
partitional information functions, if it is common knowledge in some state `ω₀` that each
individual `i` assigns probability `ηᵢ` to the event `E`, then all the `ηᵢ` are equal. No
normalisation of `ρ` and no positivity of the cells is needed. Obtained from OR2's
`claim_3_3_g_agreement`. -/
theorem agreement [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) {P : ι → Ω → Set Ω}
    (hP : ∀ i, IsPartitional (P i)) (E : Set Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge P {ω | ∀ i, priorCondProb ρ E (P i ω) = η i} ω₀) (i j : ι) :
    η i = η j := by
  classical
  let Q : ι → Ω → Finset Ω := fun k ω => Finset.univ.filter (· ∈ P k ω)
  have hQ : (fun k ω => (Q k ω : Set Ω)) = P := by
    funext k ω
    simp only [Q, Finset.coe_filter, Finset.mem_univ, true_and, Set.ofPred_mem_eq]
  have hset : {ω | ∀ k, MixedCorrelatedEvolutionary.condProbFin ρ
      (Finset.univ.filter (· ∈ E)) (Q k ω) = η k} =
      {ω | ∀ k, priorCondProb ρ E (P k ω) = η k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Q, priorCondProb_eq_condProbFin]
  refine MixedCorrelatedEvolutionary.claim_3_3_g_agreement ρ hρ Q
    (fun k => isPartitionalInfo_filter (hP k)) (Finset.univ.filter (· ∈ E)) η ω₀ ?_ i j
  rw [isCommonKnowledgeAt_iff_words, hQ, hset]
  exact hck.words

/-- **Proposition 75.1** (O&R, pp. 75-76), as printed: `Ω` finite, individuals 1 and 2 with the
same prior and partitional information functions; if it is common knowledge between 1 and 2
(Definition 73.1) in some state `ω*` that 1 assigns probability `η₁` to `E` and 2 assigns
probability `η₂` to `E`, then `η₁ = η₂`. -/
theorem proposition_75_1 [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (η₁ η₂ : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      (assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂) ω₀) :
    η₁ = η₂ := by
  have hP : ∀ i, IsPartitional (![P₁, P₂] i) := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hset : assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂ =
      {ω | ∀ i, priorCondProb ρ E (![P₁, P₂] i ω) = ![η₁, η₂] i} := by
    ext ω
    simp [assignsProb, Fin.forall_fin_two]
  rw [proposition_74_2_general h₁ h₂, hset] at hck
  exact agreement ρ hρ hP E ![η₁, η₂] ω₀ hck 0 1

/-- **Proposition 75.1** (O&R, pp. 75-76), with common knowledge in the sense of
Definition 73.2 for the two individuals (equivalent by Proposition 74.2). -/
theorem proposition_75_1_selfEvident [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω)
    (η₁ η₂ : ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge ![P₁, P₂] (assignsProb ρ P₁ E η₁ ∩ assignsProb ρ P₂ E η₂) ω₀) :
    η₁ = η₂ :=
  proposition_75_1 ρ hρ h₁ h₂ E η₁ η₂ ω₀ ((proposition_74_2_general h₁ h₂ _ ω₀).mpr hck)

/-! ### The step of the proof on disjoint unions (claim 5.3 (e)) -/

/-- `ρ(E ∩ C) = ρ(E | C) · ρ(C)` for a nonnegative weight `ρ` (also when `ρ(C) = 0`). -/
theorem sum_inter_indicator_eq_mul [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E C : Set Ω) :
    ∑ ω, (E ∩ C).indicator ρ ω = priorCondProb ρ E C * ∑ ω, C.indicator ρ ω := by
  by_cases hd : ∑ ω, C.indicator ρ ω = 0
  · rw [hd, mul_zero]
    refine le_antisymm ?_ (Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun x _ => hρ x) ω)
    rw [← hd]
    exact Finset.sum_le_sum fun ω _ =>
      Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun x => hρ x) ω
  · exact (div_mul_cancel₀ _ hd).symm

/-- **Claim** (O&R, §5.3, p. 76, proof of Proposition 75.1). For disjoint sets `C` and `D` with
`ρ(E | C) = η` and `ρ(E | D) = η` we have `ρ(E | C ∪ D) = η`. The book asks for `C` and `D`
nonempty; what the textbook definition of `ρ(E | C)` needs is `ρ(C) > 0` and `ρ(D) > 0`. With
the convention `ρ(E | C) = 0` when `ρ(C) = 0` no hypothesis beyond disjointness is needed. -/
theorem claim_5_3_e [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E : Set Ω) {C D : Set Ω}
    (hCD : Disjoint C D) {η : ℝ} (hC : priorCondProb ρ E C = η) (hD : priorCondProb ρ E D = η) :
    priorCondProb ρ E (C ∪ D) = η := by
  have hnum : ∑ ω, (E ∩ (C ∪ D)).indicator ρ ω =
      ∑ ω, (E ∩ C).indicator ρ ω + ∑ ω, (E ∩ D).indicator ρ ω := by
    rw [Set.inter_union_distrib_left, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => congrFun (Set.indicator_union_of_disjoint
      (hCD.mono Set.inter_subset_right Set.inter_subset_right) ρ) ω
  have hden : ∑ ω, (C ∪ D).indicator ρ ω = ∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => congrFun (Set.indicator_union_of_disjoint hCD ρ) ω
  have hn := sum_inter_indicator_eq_mul hρ E (C ∪ D)
  rw [hnum, sum_inter_indicator_eq_mul hρ E C, sum_inter_indicator_eq_mul hρ E D, hC, hD] at hn
  by_cases hd : ∑ ω, (C ∪ D).indicator ρ ω = 0
  · have hC0 : ∑ ω, C.indicator ρ ω = 0 := by
      have h1 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) =>
        Set.indicator_nonneg (fun x (_ : x ∈ C) => hρ x) ω
      have h2 := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) =>
        Set.indicator_nonneg (fun x (_ : x ∈ D) => hρ x) ω
      linarith
    rw [← hC]
    unfold priorCondProb
    rw [hd, hC0, div_zero, div_zero]
  · rw [hden] at hd hn
    have : η * (∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω) =
        priorCondProb ρ E (C ∪ D) * (∑ ω, C.indicator ρ ω + ∑ ω, D.indicator ρ ω) := by
      rw [← hn]
      ring
    exact (mul_right_cancel₀ hd this).symm

/-- **Claim** (O&R, §5.3, p. 76, proof of Proposition 75.1), "by induction": for a nonempty
finite family of pairwise disjoint sets `A k` with `ρ(E | A k) = η` for every `k`, the union
`F = ⋃ₖ A k` has `ρ(E | F) = η`. -/
theorem claim_5_3_e_finset [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) (E : Set Ω)
    {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {A : κ → Set Ω}
    (hdisj : (s : Set κ).PairwiseDisjoint A) {η : ℝ}
    (hA : ∀ k ∈ s, priorCondProb ρ E (A k) = η) :
    priorCondProb ρ E (⋃ k ∈ s, A k) = η := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hA a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hdisj' : (s : Set κ).PairwiseDisjoint A :=
      hdisj.subset (by simp)
    rw [Finset.cons_eq_insert, Finset.set_biUnion_insert]
    refine claim_5_3_e hρ E ?_ (hA a (Finset.mem_cons_self a s))
      (ih hdisj' fun k hk => hA k (Finset.mem_cons_of_mem hk))
    refine Set.disjoint_iUnion₂_right.mpr fun k hk => ?_
    exact hdisj (by simp) (by simp [hk])
      (fun h => ha (h ▸ hk))

/-! ### Conditional expectations: the law of iterated expectations -/

/-- A conditional expectation is a combination of the conditional probabilities of the
states. -/
theorem priorCondExp_eq_sum [Fintype Ω] (ρ X : Ω → ℝ) (C : Set Ω) :
    priorCondExp ρ X C = ∑ v, X v * priorCondProb ρ {v} C := by
  classical
  unfold priorCondExp priorCondProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ ω, ({v} ∩ C).indicator ρ ω = C.indicator ρ v := by
    rw [Finset.sum_eq_single v (fun ω _ hω => by simp [hω]) (by simp)]
    by_cases hv : v ∈ C <;> simp [hv]
  rw [h]
  by_cases hv : v ∈ C <;> simp [hv]
  ring

/-- The law of iterated expectations for probabilities, with `Set` cells (from OR2's
`condProbFin_tower`): on an event `F` with `P(ω) ⊆ F` for all `ω ∈ F`,
`∑_{ω ∈ F} ρ(ω) ρ(E | P(ω)) = ρ(E ∩ F)`. -/
theorem priorCondProb_tower [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P : Ω → Set Ω}
    (hP : IsPartitional P) (E F : Set Ω) (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ E (P ω)) ω =
      ∑ ω, (E ∩ F).indicator ρ ω := by
  classical
  have hFc : F = ((Finset.univ.filter (· ∈ F) : Finset Ω) : Set Ω) := by simp
  have hEF : E ∩ F = ((Finset.univ.filter (· ∈ F) ∩ Finset.univ.filter (· ∈ E) :
      Finset Ω) : Set Ω) := by
    ext ω
    simp [and_comm]
  have hT := MixedCorrelatedEvolutionary.condProbFin_tower ρ hρ _ (isPartitionalInfo_filter hP)
    (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ F)) (fun ω hω ω' hω' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω hω' ⊢
      exact hF ω hω hω')
  calc ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ E (P ω)) ω
      = ∑ ω ∈ Finset.univ.filter (· ∈ F), ρ ω * priorCondProb ρ E (P ω) := by
        conv_lhs => rw [hFc]
        exact sum_indicator_eq_finset_sum _ _
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ F), ρ ω * MixedCorrelatedEvolutionary.condProbFin ρ
          (Finset.univ.filter (· ∈ E)) (Finset.univ.filter (· ∈ P ω)) :=
        Finset.sum_congr rfl fun ω _ => by rw [priorCondProb_eq_condProbFin]
    _ = ∑ ω ∈ Finset.univ.filter (· ∈ F),
          if ω ∈ Finset.univ.filter (· ∈ E) then ρ ω else 0 := hT
    _ = ∑ ω, (E ∩ F).indicator ρ ω := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, hEF, sum_indicator_eq_finset_sum]

/-- The law of iterated expectations (O&R, §5.3, Exercise 76.2), with `Set` cells: on an event
`F` with `P(ω) ⊆ F` for all `ω ∈ F` (a union of cells of the partitional `P`),
`∑_{ω ∈ F} ρ(ω) E[X | P(ω)] = ∑_{ω ∈ F} ρ(ω) X(ω)`. Obtained from `priorCondProb_tower` (hence
OR2's `condProbFin_tower`) by linearity. -/
theorem priorCondExp_tower [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P : Ω → Set Ω}
    (hP : IsPartitional P) (X : Ω → ℝ) (F : Set Ω) (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω, F.indicator (fun ω => ρ ω * priorCondExp ρ X (P ω)) ω =
      ∑ ω, F.indicator (fun ω => ρ ω * X ω) ω := by
  classical
  calc ∑ ω, F.indicator (fun ω => ρ ω * priorCondExp ρ X (P ω)) ω
      = ∑ ω, ∑ v, X v * F.indicator (fun ω => ρ ω * priorCondProb ρ {v} (P ω)) ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : ω ∈ F
        · simp only [Set.indicator_of_mem hω]
          rw [priorCondExp_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
        · simp [hω]
    _ = ∑ v, X v * ∑ ω, F.indicator (fun ω => ρ ω * priorCondProb ρ {v} (P ω)) ω := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ v, X v * ∑ ω, ({v} ∩ F).indicator ρ ω := by
        simp_rw [priorCondProb_tower hρ hP _ F hF]
    _ = ∑ v, F.indicator (fun ω => ρ ω * X ω) v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single v (fun ω _ hω => by simp [hω]) (by simp)]
        by_cases hv : v ∈ F <;> simp [hv]
        ring

/-- The core of Exercises 76.1 and 76.2 (O&R, p. 76): with a common prior and partitional
information it cannot be common knowledge (Definition 73.2) between 1 and 2 that the
conditional expectation of a lottery `X` of individual 1 strictly exceeds that of
individual 2. No positivity hypothesis is needed. -/
theorem not_commonKnowledge_condExp_lt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω)
    {P₁ P₂ : Ω → Set Ω} (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂] {ω | priorCondExp ρ X (P₂ ω) < priorCondExp ρ X (P₁ ω)} ω₀ := by
  rintro ⟨F, hF, hω₀, hFS⟩
  have hF₁ : ∀ ω ∈ F, P₁ ω ⊆ F := fun ω hω => hF 0 ω hω
  have hF₂ : ∀ ω ∈ F, P₂ ω ⊆ F := fun ω hω => hF 1 ω hω
  have ht := (priorCondExp_tower hρ h₁ X F hF₁).trans (priorCondExp_tower hρ h₂ X F hF₂).symm
  by_cases hpos : ∃ ω ∈ F, 0 < ρ ω
  · obtain ⟨ω₁, hω₁F, hω₁⟩ := hpos
    refine absurd ht (ne_of_gt (Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₁, Finset.mem_univ _, ?_⟩))
    · by_cases hω : ω ∈ F
      · simp only [Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left (hFS hω).le (hρ ω)
      · simp [hω]
    · simp only [Set.indicator_of_mem hω₁F]
      exact mul_lt_mul_of_pos_left (hFS hω₁F) hω₁
  · push Not at hpos
    have hzero : ∀ {Q : Ω → Set Ω}, (∀ ω ∈ F, Q ω ⊆ F) → priorCondExp ρ X (Q ω₀) = 0 := by
      intro Q hQ
      have hd : ∑ ω, (Q ω₀).indicator ρ ω = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        by_cases h : ω ∈ Q ω₀
        · rw [Set.indicator_of_mem h]
          exact le_antisymm (hpos ω (hQ ω₀ hω₀ h)) (hρ ω)
        · exact Set.indicator_of_notMem h ρ
      rw [priorCondExp, hd, div_zero]
    have h := hFS hω₀
    simp only [Set.mem_ofPred_eq, hzero hF₁, hzero hF₂, lt_self_iff_false] at h

/-- **Exercise 76.1** (O&R, p. 76), second part: if two individuals with partitional
information functions have the same prior, it cannot be common knowledge (Definition 73.2)
that the probability assigned to `E` by individual 1 exceeds that assigned by individual 2. -/
theorem exercise_76_1_b [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂] {ω | priorCondProb ρ E (P₂ ω) < priorCondProb ρ E (P₁ ω)} ω₀ := by
  simp_rw [priorCondProb_eq_condExp]
  exact not_commonKnowledge_condExp_lt hρ h₁ h₂ _ ω₀

/-- **Exercise 76.1** (O&R, p. 76), second part, with common knowledge as in
Definition 73.1. -/
theorem exercise_76_1_b_alt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (E : Set Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      {ω | priorCondProb ρ E (P₂ ω) < priorCondProb ρ E (P₁ ω)} ω₀ := by
  rw [proposition_74_2_general h₁ h₂]
  exact exercise_76_1_b hρ h₁ h₂ E ω₀

/-- **Exercise 76.2** (O&R, p. 76), first part (Milgrom–Stokey): if two individuals with
partitional information functions have the same prior, it cannot be common knowledge
(Definition 73.2) that individual 1 believes the expectation of a lottery `X` to exceed `η`
while individual 2 believes it to be less than `η`. -/
theorem exercise_76_2_a [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (η : ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledge ![P₁, P₂]
      {ω | η < priorCondExp ρ X (P₁ ω) ∧ priorCondExp ρ X (P₂ ω) < η} ω₀ :=
  fun h => not_commonKnowledge_condExp_lt hρ h₁ h₂ X ω₀ (h.mono fun _ hω => hω.2.trans hω.1)

/-- **Exercise 76.2** (O&R, p. 76), first part, with common knowledge as in
Definition 73.1. -/
theorem exercise_76_2_a_alt [Fintype Ω] {ρ : Ω → ℝ} (hρ : ∀ ω, 0 ≤ ρ ω) {P₁ P₂ : Ω → Set Ω}
    (h₁ : IsPartitional P₁) (h₂ : IsPartitional P₂) (X : Ω → ℝ) (η : ℝ) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAlt (knowledgeFn P₁) (knowledgeFn P₂)
      {ω | η < priorCondExp ρ X (P₁ ω) ∧ priorCondExp ρ X (P₂ ω) < η} ω₀ := by
  rw [proposition_74_2_general h₁ h₂]
  exact exercise_76_2_a hρ h₁ h₂ X η ω₀

/-! ### Exercise 76.1, first part: an example on `Fin 4` -/

/-- The signals of Exercise 76.1 (example ours), on `Ω = Fin 4` (the book-style states
`1, 2, 3, 4` are `0, 1, 2, 3`): individual 1 learns whether the state is in `{0, 1}` or
`{2, 3}`; individual 2 learns whether it is in `{0, 1, 2}` or is `3`. -/
def ex761Signal : Fin 2 → Fin 4 → Fin 2 :=
  ![![0, 0, 1, 1], ![0, 0, 0, 1]]

/-- The partitional information functions of the example: partitions `{{0, 1}, {2, 3}}` and
`{{0, 1, 2}, {3}}`. -/
def ex761Info (i : Fin 2) : Fin 4 → Set (Fin 4) :=
  infoOfSignal (ex761Signal i)

/-- The uniform prior on `Fin 4`. -/
noncomputable def ex761Prior : Fin 4 → ℝ :=
  fun _ => 1 / 4

/-- The event `E = {0, 3}` of the example. -/
def ex761Event : Set (Fin 4) :=
  {0, 3}

theorem ex761Info_partitional (i : Fin 2) : IsPartitional (ex761Info i) :=
  (isPartitional_infoOfSignal _).1

/-- In the example, individual 1 assigns probability `1/2` to `E` in every state. -/
theorem ex761_post₁ (ω : Fin 4) : priorCondProb ex761Prior ex761Event (ex761Info 0 ω) = 1 / 2 := by
  fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal,
      ex761Prior, ex761Event] <;> norm_num

/-- In the example, individual 2 assigns probability `1/3` to `E` in the states `0, 1, 2` and
probability `1` in the state `3`. -/
theorem ex761_post₂ (ω : Fin 4) : priorCondProb ex761Prior ex761Event (ex761Info 1 ω) =
    if ω = 3 then 1 else 1 / 3 := by
  fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal,
      ex761Prior, ex761Event] <;> norm_num

/-- **Exercise 76.1** (O&R, p. 76), first part: two individuals with partitional information
functions and the same (uniform) prior, for whom it is common knowledge in every state that
they assign different probabilities to the event `E`. On `Fin 4` with partitions
`{{0, 1}, {2, 3}}` and `{{0, 1, 2}, {3}}` and `E = {0, 3}`, individual 1 always assigns `1/2`
and individual 2 assigns `1/3` or `1`. Common knowledge holds in the sense of both
Definition 73.2 and Definition 73.1. -/
theorem exercise_76_1_a :
    (∀ i, IsPartitional (ex761Info i)) ∧ (∀ ω, 0 ≤ ex761Prior ω) ∧ ∑ ω, ex761Prior ω = 1 ∧
      ∀ ω, IsCommonKnowledge ![ex761Info 0, ex761Info 1]
          {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
            priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} ω ∧
        IsCommonKnowledgeAlt (knowledgeFn (ex761Info 0)) (knowledgeFn (ex761Info 1))
          {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
            priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} ω := by
  have huniv : {ω | priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
      priorCondProb ex761Prior ex761Event (ex761Info 1 ω)} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    change priorCondProb ex761Prior ex761Event (ex761Info 0 ω) ≠
      priorCondProb ex761Prior ex761Event (ex761Info 1 ω)
    rw [ex761_post₁, ex761_post₂]
    split_ifs <;> norm_num
  refine ⟨ex761Info_partitional, fun _ => by norm_num [ex761Prior], ?_, fun ω => ?_⟩
  · simp [ex761Prior]
  · rw [huniv]
    have hck := (isSelfEvident_univ ![ex761Info 0, ex761Info 1]).isCommonKnowledge
      (Set.mem_univ ω)
    exact ⟨hck, hck.alt⟩

/-! ### Exercise 76.2, second part: non-partitional counterexamples -/

/-- Individual 1's information function in the counterexample of Exercise 76.2 (ours), on
`Fin 4`: `P₁(0) = {0, 2, 3}`, `P₁(1) = {1, 2, 3}`, `P₁(2) = {2}`, `P₁(3) = {3}` (P1 holds, P2
fails). -/
def ex762Info₁ : Fin 4 → Set (Fin 4) :=
  ![{0, 2, 3}, {1, 2, 3}, {2}, {3}]

/-- Individual 2's information function in the counterexample of Exercise 76.2:
`P₂(0) = {0}`, `P₂(1) = {1}`, `P₂(2) = {0, 1, 2}`, `P₂(3) = {0, 1, 3}` (P1 holds, P2 fails). -/
def ex762Info₂ : Fin 4 → Set (Fin 4) :=
  ![{0}, {1}, {0, 1, 2}, {0, 1, 3}]

/-- The lottery `X = (0, 0, 1, 1)` of the counterexample. -/
def ex762Lottery : Fin 4 → ℝ :=
  ![0, 0, 1, 1]

/-- **Exercise 76.2** (O&R, p. 76), second part: the result depends on partitional
information. With the uniform prior on `Fin 4`, the lottery `X = (0, 0, 1, 1)`, `η = 1/2` and
the information functions `ex762Info₁`, `ex762Info₂` (both satisfy P1, neither is partitional),
individual 1's expectation of `X` is `2/3` or `1` and individual 2's is `0` or `1/3` in every
state, so it is common knowledge in every state (Definitions 73.2 and 73.1) that 1 believes
the expectation exceeds `η` while 2 believes it is less than `η`. -/
theorem exercise_76_2_b :
    InfoP1 ex762Info₁ ∧ InfoP1 ex762Info₂ ∧ ¬IsPartitional ex762Info₁ ∧
      ¬IsPartitional ex762Info₂ ∧
      ∀ ω, IsCommonKnowledge ![ex762Info₁, ex762Info₂]
          {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
            priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} ω ∧
        IsCommonKnowledgeAlt (knowledgeFn ex762Info₁) (knowledgeFn ex762Info₂)
          {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
            priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} ω := by
  have huniv : {ω | 1 / 2 < priorCondExp ex761Prior ex762Lottery (ex762Info₁ ω) ∧
      priorCondExp ex761Prior ex762Lottery (ex762Info₂ ω) < 1 / 2} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    fin_cases ω <;>
      simp [priorCondExp, Fin.sum_univ_four, ex762Info₁, ex762Info₂, ex762Lottery,
        ex761Prior] <;> norm_num
  refine ⟨fun ω => ?_, fun ω => ?_, fun h => ?_, fun h => ?_, fun ω => ?_⟩
  · fin_cases ω <;> simp [ex762Info₁]
  · fin_cases ω <;> simp [ex762Info₂]
  · have h2 := h.p2 0 2 (by simp [ex762Info₁])
    have h0 : (0 : Fin 4) ∈ ex762Info₁ 2 := by
      rw [h2]
      simp [ex762Info₁]
    simp [ex762Info₁] at h0
  · have h2 := h.p2 2 0 (by simp [ex762Info₂])
    have h1 : (1 : Fin 4) ∈ ex762Info₂ 0 := by
      rw [h2]
      simp [ex762Info₂]
    simp [ex762Info₂] at h1
  · rw [huniv]
    have hck := (isSelfEvident_univ ![ex762Info₁, ex762Info₂]).isCommonKnowledge
      (Set.mem_univ ω)
    exact ⟨hck, hck.alt⟩

/-- **Exercise 76.2** (O&R, p. 76), second part, a two-state variant in which P1 fails too:
on `Fin 2` with the uniform prior, `P₁ ≡ {0}`, `P₂ ≡ {1}` (information functions in the sense
of Definition 68.1, violating P1) and `X = (1, 0)`, individual 1's expectation is `1` and
individual 2's is `0` in every state, and this is common knowledge in every state. -/
theorem exercise_76_2_b_two :
    IsInfoFn (fun _ : Fin 2 => ({0} : Set (Fin 2))) ∧
      IsInfoFn (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
      ¬InfoP1 (fun _ : Fin 2 => ({0} : Set (Fin 2))) ∧
      ¬InfoP1 (fun _ : Fin 2 => ({1} : Set (Fin 2))) ∧
      ∀ ω, IsCommonKnowledge ![fun _ => ({0} : Set (Fin 2)), fun _ => {1}]
        {ω | 1 / 2 < priorCondExp (fun _ => 1 / 2) ![1, 0] ((fun _ => ({0} : Set (Fin 2))) ω) ∧
          priorCondExp (fun _ => 1 / 2) ![1, 0] ((fun _ => ({1} : Set (Fin 2))) ω) < 1 / 2} ω := by
  refine ⟨fun _ => Set.singleton_nonempty _, fun _ => Set.singleton_nonempty _,
    fun h => by simpa using h 1, fun h => by simpa using h 0, fun ω => ?_⟩
  refine ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, fun ω' _ => ?_⟩
  simp [priorCondExp]
  norm_num

/-! ### Bayesian games (claim 5.3 (b) and OR1's claim 2.6 (g)) -/

/-- In a Bayesian game (OR1, Definition 25.1) with finitely many states, player `i`'s posterior
probability of `E` after his signal in `ω` is the conditional probability
`pᵢ(E | Pᵢ(ω))` for the information function `Pᵢ(ω) = τᵢ⁻¹(τᵢ(ω))` of his signal. -/
theorem pmfProb_posterior_eq [Fintype Ω] {A T : ι → Type*}
    (G : StrategicGames.BayesianGame ι Ω A T) (i : ι) (ω : Ω) (E : Set Ω) :
    StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E =
      priorCondProb (fun ω => (G.prior i ω).toReal) E (infoOfSignal (G.signal i) ω) := by
  classical
  have h1 : StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E =
      ∑ x, (G.posterior i (G.signal i ω) x).toReal * E.indicator 1 x := by
    rw [StrategicGames.pmfProb, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E <;> simp [hx]
    · intro x _
      by_cases hx : x ∈ E <;> simp [hx, PMF.apply_ne_top]
  have h2 : (G.typeProb i (G.signal i ω)).toReal =
      ∑ x, (infoOfSignal (G.signal i) ω).indicator (fun ω => (G.prior i ω).toReal) x := by
    rw [StrategicGames.BayesianGame.typeProb, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : G.signal i x = G.signal i ω <;> simp [hx, infoOfSignal]
    · intro x _
      by_cases hx : G.signal i x = G.signal i ω <;>
        simp [hx, PMF.apply_ne_top]
  rw [h1, G.sum_posterior_mul, h2, priorCondProb]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : G.signal i x = G.signal i ω <;> by_cases hx : x ∈ E <;>
    simp [hs, hx, infoOfSignal]

/-- **Claim** (O&R, §5.3, p. 75), corrected reading. In a Bayesian game with finitely many
states in which the players have identical prior beliefs `p`, it cannot be common knowledge
(Definition 73.2, for the information functions `τᵢ⁻¹(τᵢ(ω))` of the signals) that the players
assign fixed, different posterior probabilities `ηᵢ ≠ ηⱼ` to the same event: such common
knowledge forces all the `ηᵢ` to be equal. -/
theorem claim_5_3_b [Finite Ω] {A T : ι → Type*} (G : StrategicGames.BayesianGame ι Ω A T)
    (p : PMF Ω) (hp : ∀ i, G.prior i = p) (E : Set Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledge (fun i => infoOfSignal (G.signal i))
      {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = η i} ω₀) (i j : ι) :
    η i = η j := by
  cases nonempty_fintype Ω
  have hset : {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = η i} =
      {ω | ∀ i, priorCondProb (fun ω => (p ω).toReal) E (infoOfSignal (G.signal i) ω) = η i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, pmfProb_posterior_eq, hp]
  rw [hset] at hck
  exact agreement _ (fun _ => ENNReal.toReal_nonneg)
    (fun k => (isPartitional_infoOfSignal (G.signal k)).1) E η ω₀ hck i j

/-- **Claim** (O&R, §2.6.3, pp. 28-29, carried from OR1 claim 2.6 (g)), first half: after two
players of a Bayesian game with a common prior receive their signals, it cannot be common
knowledge between them that player 1 believes the probability of an event `E` to be `α` and
player 2 believes it to be `β ≠ α`. -/
theorem claim_2_6_g_carried_i [Finite Ω] {A T : Fin 2 → Type*}
    (G : StrategicGames.BayesianGame (Fin 2) Ω A T) (p : PMF Ω) (hp : ∀ i, G.prior i = p)
    (E : Set Ω) {α β : ℝ} (hαβ : β ≠ α) (ω₀ : Ω) :
    ¬IsCommonKnowledge (fun i => infoOfSignal (G.signal i))
      {ω | StrategicGames.pmfProb (G.posterior 0 (G.signal 0 ω)) E = α ∧
        StrategicGames.pmfProb (G.posterior 1 (G.signal 1 ω)) E = β} ω₀ := by
  intro hck
  have hset : {ω | StrategicGames.pmfProb (G.posterior 0 (G.signal 0 ω)) E = α ∧
      StrategicGames.pmfProb (G.posterior 1 (G.signal 1 ω)) E = β} =
      {ω | ∀ i, StrategicGames.pmfProb (G.posterior i (G.signal i ω)) E = ![α, β] i} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset] at hck
  exact hαβ (claim_5_3_b G p hp E ![α, β] ω₀ hck 0 1).symm

/-- The uniform prior gives each signal value of the example of Exercise 76.1 positive
probability. -/
theorem ex761Signal_pos (i : Fin 2) (t : Fin 2) :
    0 < (PMF.uniformOfFintype (Fin 4)).toOuterMeasure (ex761Signal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    top_disjoint]
  have hex : ∃ ω, ex761Signal i ω = t := by
    fin_cases i <;> fin_cases t <;> decide
  obtain ⟨ω, hω⟩ := hex
  intro h
  have hmem : ω ∈ ex761Signal i ⁻¹' {t} := hω
  rw [h] at hmem
  exact hmem

/-- The model of Exercise 76.1 as a Bayesian game (OR1): two players, states `Fin 4`, the
uniform common prior, signals `ex761Signal`, a single action each and zero payoffs. -/
noncomputable def ex761Game :
    StrategicGames.BayesianGame (Fin 2) (Fin 4) (fun _ => Unit) (fun _ => Fin 2) :=
  StrategicGames.BayesianGame.ofExpectedPayoff ex761Signal
    (fun _ => PMF.uniformOfFintype (Fin 4)) ex761Signal_pos (fun _ _ => 0)

/-- In `ex761Game` the posterior probability of `E = {0, 3}` is the conditional probability of
Exercise 76.1 under the uniform prior. -/
theorem ex761Game_posterior (i : Fin 2) (ω : Fin 4) :
    StrategicGames.pmfProb (ex761Game.posterior i (ex761Game.signal i ω)) ex761Event =
      priorCondProb ex761Prior ex761Event (ex761Info i ω) := by
  rw [pmfProb_posterior_eq]
  congr 1
  funext x
  simp [ex761Game, StrategicGames.BayesianGame.ofExpectedPayoff, ex761Prior]

/-- **Claim** (O&R, §5.3, p. 75), as printed: "it cannot be common knowledge between the
players that they assign different posterior probabilities to the same event". Read literally
(the posteriors differ, without fixed values) it is false: in the Bayesian game `ex761Game`
with a common prior it is common knowledge in every state that the two posteriors of
`E = {0, 3}` differ (Exercise 76.1). The true statement is `claim_5_3_b`. -/
theorem claim_5_3_b_printed_false :
    (∀ i, ex761Game.prior i = PMF.uniformOfFintype (Fin 4)) ∧
      ∀ ω, IsCommonKnowledge (fun i => infoOfSignal (ex761Game.signal i))
        {ω | StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 ω)) ex761Event ≠
          StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω)) ex761Event} ω := by
  refine ⟨fun _ => rfl, fun ω => ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, ?_⟩⟩
  intro ω' _
  change StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 ω')) ex761Event ≠
    StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω')) ex761Event
  rw [ex761Game_posterior, ex761Game_posterior, ex761_post₁, ex761_post₂]
  split_ifs <;> norm_num

/-- **Claim** (O&R, §2.6.3, p. 29, carried from OR1 claim 2.6 (g)), second half: with a common
prior it is possible that player 1 believes the probability of an event to be `α`, player 2
believes it to be `β ≠ α`, and one of them is unsure about the other's belief. In `ex761Game`
in the state `3`, player 1's posterior of `E = {0, 3}` is `1/2`, player 2's is `1`, and player 1
does not know that player 2's posterior is `1` (in the state `2`, which player 1 cannot
distinguish from `3`, it is `1/3`). -/
theorem claim_2_6_g_carried_ii :
    (∀ i, ex761Game.prior i = PMF.uniformOfFintype (Fin 4)) ∧
      StrategicGames.pmfProb (ex761Game.posterior 0 (ex761Game.signal 0 3)) ex761Event = 1 / 2 ∧
      StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 3)) ex761Event = 1 ∧
      ¬ex761Game.Knows 0
        {ω | StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 ω)) ex761Event =
          1} 3 := by
  refine ⟨fun _ => rfl, ?_, ?_, fun h => ?_⟩
  · rw [ex761Game_posterior, ex761_post₁]
  · simp [ex761Game_posterior, ex761_post₂]
  · have h2 := h 2 rfl
    change StrategicGames.pmfProb (ex761Game.posterior 1 (ex761Game.signal 1 2)) ex761Event = 1
      at h2
    rw [ex761Game_posterior, ex761_post₂] at h2
    norm_num at h2

/-- Every signal value of a constant (uninformative) signal has positive probability. -/
theorem constSignal_pos (p : Fin 2 → PMF (Fin 2)) (i : Fin 2) (t : Unit) :
    0 < (p i).toOuterMeasure ((fun (_ : Fin 2) (_ : Fin 2) => ()) i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff]
  have huniv : (fun (_ : Fin 2) (_ : Fin 2) => ()) i ⁻¹' {t} = Set.univ := by
    ext ω
    simp
  rw [huniv, Set.disjoint_univ]
  exact (PMF.support_nonempty _).ne_empty

/-- A Bayesian game with different priors (claim 5.3 (c)): two players, states `Fin 2`, no
information (constant signals), player 1's prior uniform, player 2's prior the point mass on
the state `0`; a single action each and zero payoffs. -/
noncomputable def diffPriorGame :
    StrategicGames.BayesianGame (Fin 2) (Fin 2) (fun _ => Unit) (fun _ => Unit) :=
  StrategicGames.BayesianGame.ofExpectedPayoff (fun _ _ => ())
    ![PMF.uniformOfFintype (Fin 2), PMF.pure 0]
    (constSignal_pos ![PMF.uniformOfFintype (Fin 2), PMF.pure 0]) (fun _ _ => 0)

/-- **Claim** (O&R, §5.3, p. 75), instance: to model a situation in which differences in
beliefs are common knowledge one must assume different priors (by `claim_5_3_b`), and with
different priors this can happen: in `diffPriorGame` it is common knowledge in every state that
player 1 assigns probability `1/2` and player 2 probability `1` to the event `{0}`. -/
theorem claim_5_3_c :
    diffPriorGame.prior 0 ≠ diffPriorGame.prior 1 ∧
      ∀ ω, IsCommonKnowledge (fun i => infoOfSignal (diffPriorGame.signal i))
        {ω | StrategicGames.pmfProb (diffPriorGame.posterior 0 (diffPriorGame.signal 0 ω))
            {0} = 1 / 2 ∧
          StrategicGames.pmfProb (diffPriorGame.posterior 1 (diffPriorGame.signal 1 ω))
            {0} = 1} ω := by
  refine ⟨fun h => ?_, fun ω => ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, ?_⟩⟩
  · have h1 := congrArg (fun q : PMF (Fin 2) => q 1) h
    simp [diffPriorGame, StrategicGames.BayesianGame.ofExpectedPayoff] at h1
  · intro ω' _
    simp only [Set.mem_ofPred_eq, pmfProb_posterior_eq]
    simp [priorCondProb, diffPriorGame, StrategicGames.BayesianGame.ofExpectedPayoff,
      Fin.sum_univ_two]

/-! ### Non-vacuity of the hypotheses of Proposition 75.1 and claim 5.3 (b) -/

/-- In the model of Exercise 76.1 both individuals assign probability `1` to the sure event in
every state. -/
theorem ex761_post_univ (i : Fin 2) (ω : Fin 4) :
    priorCondProb ex761Prior Set.univ (ex761Info i ω) = 1 := by
  fin_cases i <;> fin_cases ω <;>
    simp [priorCondProb, Fin.sum_univ_four, ex761Info, ex761Signal, ex761Prior] <;> norm_num

/-- **Proposition 75.1** (O&R, p. 75), non-vacuity: in the model of Exercise 76.1 (partitional
information, uniform common prior) it is common knowledge (Definition 73.1) in every state that
individual 1 assigns probability `1` and individual 2 assigns probability `1` to the sure
event; Proposition 75.1 then gives `1 = 1`. -/
theorem proposition_75_1_instance (ω : Fin 4) :
    IsCommonKnowledgeAlt (knowledgeFn (ex761Info 0)) (knowledgeFn (ex761Info 1))
      (assignsProb ex761Prior (ex761Info 0) Set.univ 1 ∩
        assignsProb ex761Prior (ex761Info 1) Set.univ 1) ω := by
  have huniv : assignsProb ex761Prior (ex761Info 0) Set.univ 1 ∩
      assignsProb ex761Prior (ex761Info 1) Set.univ 1 = Set.univ :=
    Set.eq_univ_of_forall fun ω' => ⟨ex761_post_univ 0 ω', ex761_post_univ 1 ω'⟩
  rw [huniv]
  exact ((isSelfEvident_univ ![ex761Info 0, ex761Info 1]).isCommonKnowledge
    (Set.mem_univ ω)).alt

/-- **Claim** (O&R, §5.3, p. 75), non-vacuity of `claim_5_3_b`: in `ex761Game` (common uniform
prior) it is common knowledge in every state that both players assign posterior probability
`1` to the sure event. -/
theorem claim_5_3_b_instance (ω : Fin 4) :
    IsCommonKnowledge (fun i => infoOfSignal (ex761Game.signal i))
      {ω | ∀ i, StrategicGames.pmfProb (ex761Game.posterior i (ex761Game.signal i ω)) Set.univ =
        (fun _ => (1 : ℝ)) i} ω := by
  refine ⟨Set.univ, isSelfEvident_univ _, Set.mem_univ ω, fun ω' _ i => ?_⟩
  rw [pmfProb_posterior_eq, ← ex761_post_univ i ω']
  congr 1
  funext x
  simp [ex761Game, StrategicGames.BayesianGame.ofExpectedPayoff, ex761Prior]

end OR.KnowledgeEquilibrium
