/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaSavage.SavageTheorem

/-!
# Why P7 is needed

Gilboa, Section 11.3.9, p. 150: Savage has an example in which P1-P6 hold, there are infinitely many
outcomes, and no expected utility formula represents the relation. The book only cites it.
`claim_11_3_P7_needed` constructs such an example on every infinite set of states and every infinite
set of outcomes, with a bounded utility.

An `EventEval μ u J` is a way to evaluate an act on an event, `J f A`, that is additive in the event
and agrees with `u x * μ A` for constant acts. The relation `J g S ≤ J f S` then satisfies P1-P6 and
is expected utility on acts with finitely many values. The integral is one such evaluation; the
example is the sum `∑ u x * μ (f = x)`, which loses the probability that a finitely additive `μ`
does not assign to any single outcome.
-/

namespace Gilboa.Savage

open Gilboa.QualitativeProbability CE.Foundations

variable {S X : Type*} {μ : Set S → ℝ} {u : X → ℝ} {J : (S → X) → Set S → ℝ}

/-- An evaluation of acts on events that is additive in the event, given by `u x * μ A` for constant
acts, zero on events of probability zero, and small on the cells of suitable partitions. -/
structure EventEval (μ : Set S → ℝ) (u : X → ℝ) (J : (S → X) → Set S → ℝ) : Prop where
  congr : ∀ f g A, (∀ s ∈ A, f s = g s) → J f A = J g A
  add : ∀ f A B, Disjoint A B → J f (A ∪ B) = J f A + J f B
  const : ∀ x A, J (constAct S x) A = u x * μ A
  zero : ∀ f A, μ A = 0 → J f A = 0
  small : ∀ f g k, ∀ ε > 0, ∃ (n : ℕ) (P : Fin n → Set S), IsEventPartition P ∧
    ∀ i, |J f (P i)| < ε ∧ |J g (P i)| < ε ∧ |J k (P i)| < ε

/-- The relation of an evaluation. -/
def evalPref (J : (S → X) → Set S → ℝ) (f g : S → X) : Prop := J g Set.univ ≤ J f Set.univ

namespace EventEval

theorem compl (E : EventEval μ u J) (f : S → X) (A : Set S) : J f Aᶜ + J f A = J f Set.univ := by
  rw [← E.add _ _ _ disjoint_compl_left, Set.compl_union_self]

theorem splice_eq (E : EventEval μ u J) (f g : S → X) (A : Set S) :
    J (splice f g A) Set.univ = J f Aᶜ + J g A := by
  rw [← E.compl _ A, E.congr (splice f g A) f Aᶜ fun s hs => splice_notMem _ _ hs,
    E.congr (splice f g A) g A fun s hs => splice_mem _ _ hs]

theorem univ_const (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x : X) :
    J (constAct S x) Set.univ = u x := by rw [E.const, h.univ_eq, mul_one]

theorem bet_eq (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x y : X) (A : Set S) :
    J (bet x y A) Set.univ = u y + (u x - u y) * μ A := by
  unfold bet
  rw [E.splice_eq, E.const, E.const, prob_compl h]
  ring

theorem const_strict (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (x y : X) :
    StrictPart (evalPref J) (constAct S x) (constAct S y) ↔ u y < u x := by
  unfold StrictPart evalPref
  rw [E.univ_const h, E.univ_const h, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The relation of an evaluation satisfies P1-P6 if the utility is not constant. -/
theorem axioms (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) (hc : ∃ x y, u x ≠ u y) :
    AxiomP1 (evalPref J) ∧ AxiomP2 (evalPref J) ∧ AxiomP3 (evalPref J) ∧ AxiomP4 (evalPref J) ∧
      AxiomP5 (evalPref J) ∧ AxiomP6 (evalPref J) := by
  refine ⟨⟨fun f g => le_total _ _, fun f g k h1 h2 => le_trans h2 h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g k k' A
    unfold evalPref
    rw [E.splice_eq, E.splice_eq, E.splice_eq, E.splice_eq, add_le_add_iff_right,
      add_le_add_iff_right]
  · intro f A hA x y
    have hp : 0 < μ A := by
      refine (prob_nonneg h A).lt_of_ne fun h0 => hA fun f g => ?_
      have : ∀ f g, CondPref (evalPref J) A f g := by
        intro f g k
        unfold evalPref
        rw [E.splice_eq, E.splice_eq, E.zero f A h0.symm, E.zero g A h0.symm]
      exact ⟨this f g, this g f⟩
    unfold evalPref
    rw [E.univ_const h, E.univ_const h, E.splice_eq, E.splice_eq, E.const, E.const,
      add_le_add_iff_left, mul_le_mul_iff_left₀ hp]
  · have key : ∀ (A B : Set S) (x y : X),
        StrictPart (evalPref J) (constAct S x) (constAct S y) →
          (evalPref J (bet x y A) (bet x y B) ↔ μ B ≤ μ A) := by
      intro A B x y hxy
      unfold evalPref
      rw [E.bet_eq h, E.bet_eq h, add_le_add_iff_left,
        mul_le_mul_iff_right₀ (sub_pos.2 ((E.const_strict h x y).1 hxy))]
    exact fun A B x y z w hxy hzw => (key A B x y hxy).trans (key A B z w hzw).symm
  · obtain ⟨x, y, hxy⟩ := hc
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    exacts [⟨_, _, (E.const_strict h y x).2 hlt⟩, ⟨_, _, (E.const_strict h x y).2 hlt⟩]
  · intro f g k hfg
    have hlt : J g Set.univ < J f Set.univ := not_le.1 hfg.2
    obtain ⟨n, P, hP, hs⟩ := E.small f g k ((J f Set.univ - J g Set.univ) / 2) (by linarith)
    refine ⟨n, P, hP, fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs i
    rw [abs_lt] at h1 h2 h3
    have e1 := E.compl f (P i)
    have e2 := E.compl g (P i)
    have key : ∀ a b : S → X, J b Set.univ < J a Set.univ → StrictPart (evalPref J) a b :=
      fun a b hab => ⟨hab.le, not_le.2 hab⟩
    refine ⟨key _ _ ?_, key _ _ ?_⟩
    · rw [E.splice_eq]
      linarith [h1.1, h1.2, h3.1, h3.2]
    · rw [E.splice_eq]
      linarith [h2.1, h2.2, h3.1, h3.2]

/-- On acts with finitely many values the relation is expected utility. -/
theorem simpleRep (E : EventEval μ u J) (h : IsFiniteProb Set.univ μ) :
    SimpleRep μ u (evalPref J) := by
  classical
  have key : ∀ f : S → X, (Set.range f).Finite →
      J f Set.univ = faIntegral μ fun s => u (f s) := by
    intro f hf
    have h1 : ∀ F : Finset X, J f (f ⁻¹' F) = ∑ x ∈ F, u x * μ (f ⁻¹' {x}) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.coe_empty, Set.preimage_empty, Finset.sum_empty]
        exact E.zero f ∅ (prob_empty h)
      | insert a F ha ih =>
        have e : f ⁻¹' (insert a F : Finset X) = f ⁻¹' {a} ∪ f ⁻¹' F := by
          ext s
          simp
        rw [e, E.add, ih, Finset.sum_insert ha,
          E.congr f (constAct S a) (f ⁻¹' {a}) fun s hs => hs, E.const]
        refine Set.disjoint_left.2 fun s hs ht => ha ?_
        have h1 : f s = a := hs
        exact Finset.mem_coe.1 (h1 ▸ ht)
    have h2 := h1 hf.toFinset
    rw [show f ⁻¹' (hf.toFinset : Set X) = Set.univ from
      Set.eq_univ_of_forall fun s => by simp] at h2
    rw [h2, faIntegral_eq_simpleInt h ((hf.image u).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨f s, ⟨s, rfl⟩, rfl⟩)), simpleInt_comp h f u hf.toFinset fun s => by simp]
  intro f g hf hg
  unfold evalPref
  rw [key f hf, key g hg]

end EventEval

/-- An infinite set of states has a non-atomic probability and, if the set of outcomes is infinite
too, an act that takes every single value with probability zero. -/
theorem exists_diffuse_act [Infinite S] [Infinite X] : ∃ (μ : Set S → ℝ) (f : S → X),
    IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧ ∀ x, μ (f ⁻¹' {x}) = 0 := by
  classical
  let i := Infinite.natEmbedding S
  let j := Infinite.natEmbedding X
  obtain ⟨h, hn⟩ := exists_nonAtomic_of_injective density_isFiniteProb density_isNonAtomic
    i.injective
  refine ⟨_, fun s => j (Function.invFun i s), h, hn, fun x => density_finite ?_⟩
  have e : i ⁻¹' ((fun s => j (Function.invFun i s)) ⁻¹' {x}) = {n | j n = x} := by
    ext n
    simp [Function.leftInverse_invFun i.injective n]
  rw [e]
  exact Set.Subsingleton.finite fun a ha b hb => j.injective (ha.trans hb.symm)

/-- The probabilities of the single values, within an event, have sum at most that of the event. -/
theorem sum_values_le (h : IsFiniteProb Set.univ μ) (f : S → X) (A : Set S) (F : Finset X) :
    ∑ x ∈ F, μ (f ⁻¹' {x} ∩ A) ≤ μ A := by
  rw [← h.biUnion isSetAlgebra_univ F (fun x => f ⁻¹' {x} ∩ A) (fun _ _ => trivial)
    fun x _ y _ hxy => Set.disjoint_left.2 fun s hs ht => hxy (hs.1.symm.trans ht.1)]
  exact prob_mono h (Set.iUnion₂_subset fun x _ => Set.inter_subset_right)

/-- The evaluation that adds up the utilities of the single values. -/
noncomputable def pointEval (μ : Set S → ℝ) (u : X → ℝ) (f : S → X) (A : Set S) : ℝ :=
  ∑' x, u x * μ (f ⁻¹' {x} ∩ A)

theorem pointEval_eventEval (h : IsFiniteProb Set.univ μ) (hn : IsNonAtomic Set.univ μ)
    (hb : IsBoundedFn u) : EventEval μ u (pointEval μ u) := by
  classical
  obtain ⟨C, hC⟩ := hb
  have hsum : ∀ (f : S → X) A, Summable fun x => μ (f ⁻¹' {x} ∩ A) := fun f A =>
    summable_of_sum_le (fun x => prob_nonneg h _) (sum_values_le h f A)
  have hle : ∀ (f : S → X) A x, ‖u x * μ (f ⁻¹' {x} ∩ A)‖ ≤ |C| * μ (f ⁻¹' {x} ∩ A) := by
    intro f A x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg h _)]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (prob_nonneg h _)
  have hs : ∀ (f : S → X) A, Summable fun x => u x * μ (f ⁻¹' {x} ∩ A) := fun f A =>
    Summable.of_norm_bounded ((hsum f A).mul_left |C|) (hle f A)
  have hbd : ∀ (f : S → X) A, |pointEval μ u f A| ≤ |C| * μ A := by
    intro f A
    have h1 := tsum_of_norm_bounded ((hsum f A).mul_left |C|).hasSum (hle f A)
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((hsum f A).tsum_le_of_sum_le (sum_values_le h f A)) (abs_nonneg C))
  refine ⟨fun f g A hfg => ?_, fun f A B hd => ?_, fun x A => ?_, fun f A hA => ?_,
    fun f g k ε hε => ?_⟩
  · unfold pointEval
    refine tsum_congr fun x => ?_
    have e : f ⁻¹' {x} ∩ A = g ⁻¹' {x} ∩ A := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).symm.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hfg s h2).trans h1, h2⟩
    rw [e]
  · unfold pointEval
    rw [← (hs f A).tsum_add (hs f B)]
    refine tsum_congr fun x => ?_
    rw [Set.inter_union_distrib_left, prob_add h (hd.mono Set.inter_subset_right
      Set.inter_subset_right), mul_add]
  · unfold pointEval
    rw [tsum_eq_single x]
    · congr 2
      ext s
      simp [constAct]
    · intro y hy
      have e : constAct S x ⁻¹' {y} ∩ A = ∅ := by
        ext s
        simp [constAct, hy.symm]
      rw [e, prob_empty h, mul_zero]
  · have := hbd f A
    rw [hA, mul_zero] at this
    exact abs_nonpos_iff.1 this
  · obtain ⟨n, P, -, hP, hs⟩ := hn.smallPartitions h isSetAlgebra_univ (ε / (|C| + 1))
      (by positivity)
    have key : ∀ (f : S → X) i, |pointEval μ u f (P i)| < ε := by
      intro f i
      have h1 := (lt_div_iff₀ (by positivity)).1 (hs i)
      have h2 := prob_nonneg h (P i)
      nlinarith [hbd f (P i)]
    exact ⟨n, P, hP, fun i => ⟨key f i, key g i, key k i⟩⟩

/-- **P7 cannot be dropped** (Gilboa, p. 150, after Savage): on every infinite set of states and
every infinite set of outcomes there is a relation that satisfies P1-P6, but no finitely additive
probability and utility represent it by expected utility. On acts with finitely many values it is
expected utility with a bounded utility. -/
theorem claim_11_3_P7_needed [Infinite S] [Infinite X] : ∃ r : (S → X) → (S → X) → Prop,
    (AxiomP1 r ∧ AxiomP2 r ∧ AxiomP3 r ∧ AxiomP4 r ∧ AxiomP5 r ∧ AxiomP6 r) ∧ ¬ AxiomP7 r ∧
      (∃ (μ : Set S → ℝ) (u : X → ℝ), IsFiniteProb Set.univ μ ∧ IsNonAtomic Set.univ μ ∧
        IsBoundedFn u ∧ SimpleRep μ u r) ∧
      ¬ ∃ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν ∧ RepresentsEU ν v r := by
  classical
  obtain ⟨μ, f, h, hn, hf⟩ := exists_diffuse_act (S := S) (X := X)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let u : X → ℝ := fun z => if z = x then 2 else 1
  have hu : ∀ z, 1 ≤ u z ∧ u z ≤ 2 := by
    intro z
    by_cases hz : z = x <;> norm_num [u, hz]
  have hb : IsBoundedFn u := ⟨2, fun z => abs_le.2 ⟨by linarith [(hu z).1], (hu z).2⟩⟩
  have hc : ∃ x y, u x ≠ u y := ⟨x, y, by norm_num [u, hxy.symm]⟩
  have E := pointEval_eventEval h hn hb
  have hax := E.axioms h hc
  have hrep := E.simpleRep h
  have hno : ¬ ∃ (ν : Set S → ℝ) (v : X → ℝ), IsFiniteProb Set.univ ν ∧
      RepresentsEU ν v (evalPref (pointEval μ u)) := by
    rintro ⟨ν, v, hν, hr⟩
    obtain ⟨rfl, a, ha, b, hv⟩ := simpleRep_unique hrep h hn hc hr.simple hν
    -- the act `f` has the value zero in this evaluation, below every outcome
    have h0 : pointEval ν u f Set.univ = 0 := by
      unfold pointEval
      simp [hf]
    have h1 : ¬ evalPref (pointEval ν u) f (constAct S y) := by
      unfold evalPref
      rw [E.univ_const h, h0]
      linarith [(hu y).1]
    refine h1 ((hr _ _).2 ?_)
    have e1 : faIntegral ν (fun s => v (constAct S y s)) = v y := faIntegral_const h (v y)
    simp only [hv] at e1 ⊢
    rw [e1, faIntegral_affine h (bounded_act hb f)]
    have h2 := faIntegral_mono h (bounded_const 1) (bounded_act hb f) fun s => (hu (f s)).1
    rw [faIntegral_const h] at h2
    have h3 : u y = 1 := by simp [u, hxy.symm]
    rw [h3]
    nlinarith
  refine ⟨evalPref (pointEval μ u), hax, fun h7 => hno ?_, ⟨μ, u, h, hn, hb, hrep⟩, hno⟩
  obtain ⟨ν, v, hν, -, -, -, hr⟩ := theorem_6.1
    ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1, hax.2.2.2.2.2, h7⟩
  exact ⟨ν, v, hν, hr⟩

end Gilboa.Savage
