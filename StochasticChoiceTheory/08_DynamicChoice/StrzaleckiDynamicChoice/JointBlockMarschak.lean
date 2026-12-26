/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.SmallSets
import StrzaleckiDynamicChoice.HistoryAxioms
import StrzaleckiDynamicChoice.JointRevealed

/-!
# The joint Block-Marschak axiom

Strzalecki, *Stochastic Choice Theory*, Section 7.2 (pp. 102-103), for finite sets `X₁`, `X₂`: the
version of Axiom 7.6 with Block-Marschak polynomials in both periods.

* It is necessary, also for state-dependent utility (`claim_7_2_joint_blockMarschak`), and it
  implies Joint Supermodularity.
* With Marginality it is sufficient if in one of the two periods the stochastic choice function has
  a unique distribution over strict preferences (`claim_7_2_unique_marginal`), in particular if
  `|X₁| ≤ 3` or `|X₂| ≤ 3` (`claim_7_2_three_or_three`). The book cites these results from Chambers,
  Masatlioglu and Turansick; the proof is our own.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility
open CE.StochasticChoice (StrictUtility)

universe u v

/-! ### Möbius sums -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A Möbius sum at `A` uses only the values at `B ⊇ A`. -/
theorem moebiusSum_congr {F G : Finset X → ℝ} {A : Finset X} (h : ∀ B, A ⊆ B → F B = G B) :
    moebiusSum F A = moebiusSum G A :=
  Finset.sum_congr rfl fun B hB => by rw [h B (Finset.mem_filter.1 hB).2]

/-- Möbius sums of finite sums. -/
theorem moebiusSum_finsetSum {J : Type*} (s : Finset J) (F : J → Finset X → ℝ) (A : Finset X) :
    moebiusSum (fun B => ∑ j ∈ s, F j B) A = ∑ j ∈ s, moebiusSum (F j) A := by
  simp only [moebiusSum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Möbius sums of differences. -/
theorem moebiusSum_sub (F G : Finset X → ℝ) (A : Finset X) :
    moebiusSum (fun B => F B - G B) A = moebiusSum F A - moebiusSum G A := by
  simp only [moebiusSum, mul_sub, Finset.sum_sub_distrib]

/-- Two Möbius sums commute. -/
theorem moebiusSum_comm {Y : Type*} [Fintype Y] [DecidableEq Y] (F : Finset X → Finset Y → ℝ)
    (A : Finset X) (C : Finset Y) :
    moebiusSum (fun B => moebiusSum (F B) C) A =
      moebiusSum (fun D => moebiusSum (fun B => F B D) A) C := by
  simp only [moebiusSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun B _ => by ring

/-- For a random set `L`: the Möbius sum of `P(E, B ⊆ L)` is `P(E, L = A)`. -/
theorem moebiusSum_real {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {L : Ω → Finset X} (hL : ∀ B, MeasurableSet {ω | L ω = B}) {E : Set Ω} (hE : MeasurableSet E)
    (A : Finset X) :
    moebiusSum (fun B => Q.real (E ∩ {ω | B ⊆ L ω})) A = Q.real (E ∩ {ω | L ω = A}) := by
  refine ((claim_2_3_moebius (fun B => Q.real (E ∩ {ω | L ω = B}))
    (fun B => Q.real (E ∩ {ω | B ⊆ L ω}))).1 (fun C => ?_) A).symm
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext ω
    simp
  · intro B _ D _ hBD
    exact Set.disjoint_left.2 fun ω h1 h2 => hBD (h1.2.symm.trans h2.2)
  · exact fun B _ => hE.inter (hL B)

/-- The set of alternatives that are not better than `x`. -/
noncomputable def worseSet {Ω : Type*} (U : Ω → X → ℝ) (x : X) (ω : Ω) : Finset X :=
  Finset.univ.filter fun z => U ω z ≤ U ω x

omit [DecidableEq X] in
/-- `N(x, B)` is the event that no element of `B` is better than `x`. -/
theorem argmaxEvent_eq_worseSet {Ω : Type*} (U : Ω → X → ℝ) (B : Finset X) (x : X) :
    argmaxEvent U B x = {ω | B ⊆ worseSet U x ω} := by
  ext ω
  simp [argmaxEvent, worseSet, Finset.subset_iff]

omit [DecidableEq X] in
/-- The random set `worseSet U x` is measurable. -/
theorem measurableSet_worseSet {Ω : Type*} [MeasurableSpace Ω] {U : Ω → X → ℝ} (hU : Measurable U)
    (x : X) (B : Finset X) : MeasurableSet {ω | worseSet U x ω = B} := by
  have h : {ω | worseSet U x ω = B} = ⋂ z, {ω | U ω z ≤ U ω x ↔ z ∈ B} := by
    ext ω
    simp [worseSet, Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun z => ?_
  have h1 : MeasurableSet {ω | U ω z ≤ U ω x} :=
    measurableSet_le (measurable_pi_iff.1 hU z) (measurable_pi_iff.1 hU x)
  by_cases hz : z ∈ B
  · simpa [hz] using h1
  · have h2 : {ω | U ω z ≤ U ω x ↔ z ∈ B} = {ω | U ω z ≤ U ω x}ᶜ := by
      ext ω
      simp [hz]
    rw [h2]
    exact h1.compl

/-! ### Weights on strict preferences -/

omit [Fintype X] [DecidableEq X] in
/-- Nonnegative numbers `R A x`, `x ∈ A`, with the same sum `m` on all menus are zero or a multiple
of a stochastic choice function. -/
theorem exists_scf_scale [Finite X] [Nonempty X] {R : Finset X → X → ℝ} {m : ℝ}
    (h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x) (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m) :
    (∀ A, ∀ x ∈ A, R A x = 0) ∨ 0 < m ∧ ∃ ρ : SCF X, ∀ A, ∀ x ∈ A, R A x = m * ρ.P A x := by
  have := Fintype.ofFinite X
  have hm : 0 ≤ m := by
    rw [← hs Finset.univ Finset.univ_nonempty]
    exact Finset.sum_nonneg fun x hx => h0 _ x hx
  rcases hm.eq_or_lt with rfl | hm
  · exact Or.inl fun A x hx => (Finset.sum_eq_zero_iff_of_nonneg fun y hy => h0 A y hy).1
      (hs A ⟨x, hx⟩) x hx
  · refine Or.inr ⟨hm, SCF.mk' (fun A x => R A x / m) (fun A x hx => div_nonneg (h0 A x hx) hm.le)
      (fun A hA => ?_), fun A x hx => ?_⟩
    · rw [← Finset.sum_div, hs A hA, div_self hm.ne']
    · rw [SCF.mk'_apply hx, mul_div_cancel₀ _ hm.ne']

/-- Block-Marschak polynomials of a multiple of a stochastic choice function. -/
theorem bmPolynomial_scale {R : Finset X → X → ℝ} {m : ℝ} {ρ : SCF X}
    (h : ∀ A, ∀ x ∈ A, R A x = m * ρ.P A x) {A : Finset X} {x : X} (hx : x ∈ A) :
    bmPolynomial R x A = m * bmPolynomial ρ.P x A := by
  rw [bmPolynomial, bmPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [h B x ((Finset.mem_filter.1 hB).2 hx)]
  ring

/-- **Falmagne's theorem without normalization**: numbers with the same sum on all menus and
nonnegative Block-Marschak polynomials are given by nonnegative weights on strict preferences. -/
theorem exists_weights_of_bm {R : Finset X → X → ℝ} {m : ℝ}
    (hs : ∀ A : Finset X, A.Nonempty → ∑ x ∈ A, R A x = m)
    (hb : ∀ A, ∀ x ∈ A, 0 ≤ bmPolynomial R x A) : ∃ ν : StrictUtility X → ℝ, (∀ o, 0 ≤ ν o) ∧
      ∀ A, ∀ x ∈ A, R A x = ∑ o ∈ bestEvent A x, ν o := by
  have h0 : ∀ A, ∀ x ∈ A, 0 ≤ R A x := by
    intro A x hx
    rw [← sum_moebiusSum (fun B => R B x) A]
    exact Finset.sum_nonneg fun B hB => hb B x ((Finset.mem_filter.1 hB).2 hx)
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun _ => le_rfl, fun _ x _ => hX.elim x⟩
  · rcases exists_scf_scale h0 hs with h | ⟨hm, ρ, h⟩
    · exact ⟨0, fun _ => le_rfl, fun A x hx => by simp [h A x hx]⟩
    · have hρ : BlockMarschakAxiom ρ := fun A x hx => by
        have h1 := hb A x hx
        rw [bmPolynomial_scale h hx] at h1
        exact nonneg_of_mul_nonneg_right h1 hm
      obtain ⟨ν, hν⟩ := (hasPreferenceRep_iff_hasRU ρ).2 ((blockMarschakAxiom_iff_hasRU ρ).1 hρ)
      refine ⟨fun o => m * ν o, fun o => mul_nonneg hm.le (hν.1.1 o), fun A x hx => ?_⟩
      rw [h A x hx, PreferenceRep.eq_sum_bestEvent hν hx, Finset.mul_sum]

/-- In a singleton menu every preference chooses the only alternative. -/
theorem bestEvent_singleton (x : X) : bestEvent {x} x = Finset.univ := by
  ext o
  simp [mem_bestEvent]

/-- **If the distribution over preferences is unique, then so are its parts**: two families of
nonnegative weights with the same choice probabilities agree if one of them is dominated by a
multiple of the unique distribution `μ`. -/
theorem weights_eq_of_unique [Nonempty X] {μ : StrictUtility X → ℝ} {ρ : SCF X}
    (h : PreferenceRep μ ρ) (hu : ∀ ν, PreferenceRep ν ρ → ν = μ) {E F : StrictUtility X → ℝ}
    (hF : ∀ o, 0 ≤ F o) {K : ℝ} (hK : 0 < K) (hE : ∀ o, E o ≤ K * μ o)
    (hEF : ∀ A, ∀ x ∈ A, ∑ o ∈ bestEvent A x, E o = ∑ o ∈ bestEvent A x, F o) : E = F := by
  have hsum : ∀ A, ∀ x ∈ A, ∑ o ∈ bestEvent A x, (μ o - E o / K + F o / K) =
      ∑ o ∈ bestEvent A x, μ o := by
    intro A x hx
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hEF A x hx]
    ring
  have h1 : (fun o => μ o - E o / K + F o / K) = μ := by
    refine hu _ ⟨⟨fun o => ?_, ?_⟩, fun A _ x hx => ?_⟩
    · have h2 : E o / K ≤ μ o := (div_le_iff₀' hK).2 (hE o)
      have h3 := div_nonneg (hF o) hK.le
      linarith
    · obtain ⟨x⟩ := ‹Nonempty X›
      have h2 := hsum {x} x (Finset.mem_singleton_self x)
      rw [bestEvent_singleton] at h2
      exact h2.trans h.1.2
    · exact (PreferenceRep.eq_sum_bestEvent h hx).trans (hsum A x hx).symm
  funext o
  have h2 : μ o - E o / K + F o / K = μ o := congrFun h1 o
  have h3 : E o / K = F o / K := by linarith
  exact (div_left_inj' hK.ne').1 h3

/-! ### The joint Block-Marschak axiom -/

variable {X₁ : Type u} {X₂ : Type v} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- **The joint Block-Marschak polynomial** (Strzalecki, p. 102)
`q(x₁, x₂; A₁, A₂) = ∑_{B₁ ⊇ A₁} ∑_{B₂ ⊇ A₂} (-1)^{|B₁ \ A₁| + |B₂ \ A₂|} ρ(x₁, x₂; B₁, B₂)`: the
polynomial of Axiom 2.8 in both periods. -/
def jointBM (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : ℝ :=
  bmPolynomial (fun B₁ y₁ => bmPolynomial (fun B₂ y₂ => p B₁ B₂ y₁ y₂) x₂ A₂) x₁ A₁

/-- The joint polynomial as one double sum. -/
theorem jointBM_eq (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : jointBM p x₁ x₂ A₁ A₂ = ∑ B₁ with A₁ ⊆ B₁, ∑ B₂ with A₂ ⊆ B₂,
      (-1) ^ ((B₁ \ A₁).card + (B₂ \ A₂).card) * p B₁ B₂ x₁ x₂ := by
  refine Finset.sum_congr rfl fun B₁ _ => ?_
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun B₂ _ => ?_)
  rw [pow_add, mul_assoc]

/-- **The dynamic Block-Marschak axiom** (Strzalecki, p. 102): `q(x₁, x₂; A₁, A₂) ≥ 0` for all
`x₁ ∈ A₁`, `x₂ ∈ A₂`. -/
def JointBlockMarschak (ρ : JointSCF X₁ X₂) : Prop :=
  ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, 0 ≤ jointBM ρ.P x₁ x₂ A₁ A₂

/-- The joint Block-Marschak axiom is symmetric in the two periods. -/
theorem JointBlockMarschak.swap {ρ : JointSCF X₁ X₂} (h : JointBlockMarschak ρ) :
    JointBlockMarschak ρ.swap := fun A₂ A₁ x₂ hx₂ x₁ hx₁ =>
  (h A₁ A₂ x₁ hx₁ x₂ hx₂).trans_eq (moebiusSum_comm (fun B₁ B₂ => ρ.P B₁ B₂ x₁ x₂) A₁ A₂)

/-- Summing the joint polynomials over the menus `B₂ ⊇ A₂` gives the polynomials in period 1. -/
theorem sum_jointBM (p : Finset X₁ → Finset X₂ → X₁ → X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) (A₁ : Finset X₁)
    (A₂ : Finset X₂) : ∑ B₂ with A₂ ⊆ B₂, jointBM p x₁ x₂ A₁ B₂ =
      bmPolynomial (fun B₁ y₁ => p B₁ A₂ y₁ x₂) x₁ A₁ := by
  have h := moebiusSum_finsetSum (Finset.univ.filter fun B₂ => A₂ ⊆ B₂)
    (fun B₂ B₁ => moebiusSum (fun C₂ => p B₁ C₂ x₁ x₂) B₂) A₁
  exact h.symm.trans (moebiusSum_congr fun B₁ _ => sum_moebiusSum (fun C₂ => p B₁ C₂ x₁ x₂) A₂)

/-- **The joint polynomials under state-dependent utility** are the probabilities that exactly the
elements of `A₁` are not better than `x₁` in period 1, and exactly the elements of `A₂` are not
better than `x₂` in period 2 after the choice `x₁`. -/
theorem SDRURep.jointBM_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ : Ω → X₁ → ℝ}
    {U₂ : Ω → X₁ → X₂ → ℝ} {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) {A₁ : Finset X₁}
    {A₂ : Finset X₂} {x₁ : X₁} {x₂ : X₂} (hx₁ : x₁ ∈ A₁) (hx₂ : x₂ ∈ A₂) :
    jointBM ρ.P x₁ x₂ A₁ A₂ = P.real ({ω | worseSet U₁ x₁ ω = A₁} ∩
      {ω | worseSet (fun ω => U₂ ω x₁) x₂ ω = A₂}) := by
  obtain ⟨hP, h₁, h₂, h⟩ := h
  have e1 : ∀ B₁, A₁ ⊆ B₁ → moebiusSum (fun B₂ => ρ.P B₁ B₂ x₁ x₂) A₂ =
      P.real ({ω | worseSet (fun ω => U₂ ω x₁) x₂ ω = A₂} ∩ {ω | B₁ ⊆ worseSet U₁ x₁ ω}) := by
    intro B₁ hB₁
    rw [Set.inter_comm, ← argmaxEvent_eq_worseSet, ← moebiusSum_real
      (measurableSet_worseSet (h₂ x₁) x₂) (measurableSet_argmaxEvent h₁ B₁ x₁)]
    refine moebiusSum_congr fun B₂ hB₂ => ?_
    rw [h B₁ B₂ x₁ (hB₁ hx₁) x₂ (hB₂ hx₂), ← argmaxEvent_eq_worseSet]
  rw [Set.inter_comm, ← moebiusSum_real (measurableSet_worseSet h₁ x₁)
    (measurableSet_worseSet (h₂ x₁) x₂ A₂)]
  exact moebiusSum_congr e1

/-- **The dynamic Block-Marschak axiom is necessary** (Strzalecki, p. 102), even for state-dependent
utility. -/
theorem claim_7_2_joint_blockMarschak {ρ : JointSCF X₁ X₂} (h : HasSDRU ρ) :
    JointBlockMarschak ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  intro A₁ A₂ x₁ hx₁ x₂ hx₂
  rw [h.jointBM_eq hx₁ hx₂]
  exact measureReal_nonneg

/-- **The dynamic Block-Marschak axiom is a strengthening of Joint Supermodularity** (Strzalecki,
p. 102). -/
theorem claim_7_2_blockMarschak_supermodular {ρ : JointSCF X₁ X₂} (h : JointBlockMarschak ρ) :
    JointSupermodularity ρ := by
  intro A₁ B₁ h₁ A₂ B₂ h₂ x₁ hx₁ x₂ hx₂
  let q : Finset X₂ → Finset X₁ → ℝ := fun C₂ C₁ => jointBM ρ.P x₁ x₂ C₁ C₂
  have hp : ∀ C₁ C₂, ρ.P C₁ C₂ x₁ x₂ = ∑ D₁ with C₁ ⊆ D₁, ∑ D₂ with C₂ ⊆ D₂, q D₂ D₁ := by
    intro C₁ C₂
    simp only [q, sum_jointBM]
    exact (sum_moebiusSum (fun D₁ => ρ.P D₁ C₂ x₁ x₂) C₁).symm
  have hsub : ∀ D₁, A₁ ⊆ D₁ → ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁ ≤ ∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ := by
    intro D₁ hD₁
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun D₂ hD₂ => ?_) fun D₂ hD₂ _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₂ ⊢
      exact h₂.trans hD₂
    · exact h D₁ D₂ x₁ (hD₁ hx₁) x₂ ((Finset.mem_filter.1 hD₂).2 hx₂)
  have h3 : ∑ D₁ with B₁ ⊆ D₁, (∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ - ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁) ≤
      ∑ D₁ with A₁ ⊆ D₁, (∑ D₂ with A₂ ⊆ D₂, q D₂ D₁ - ∑ D₂ with B₂ ⊆ D₂, q D₂ D₁) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun D₁ hD₁ => ?_) fun D₁ hD₁ _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ ⊢
      exact h₁.trans hD₁
    · exact sub_nonneg.2 (hsub D₁ (Finset.mem_filter.1 hD₁).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hp, ← hp, ← hp, ← hp] at h3
  linarith

/-- Sums over `bestEvent` with the numbers `p_≽(x, A)`. -/
theorem sum_bestEvent_eq (f : StrictUtility X → ℝ) (A : Finset X) (x : X) :
    ∑ o ∈ bestEvent A x, f o = ∑ o, f o * choiceIndicator o A x := by
  rw [bestEvent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : ∀ y ∈ A, o y ≤ o x
  · rw [choiceIndicator_eq_one h, ite_eq_left h, mul_one]
  · rw [choiceIndicator_eq_zero h, ite_eq_right h, mul_zero]

/-- **If one period has a unique distribution over preferences, then Marginality and the dynamic
Block-Marschak axiom characterize dynamic random utility** (Strzalecki, p. 103; Chambers,
Masatlioglu and Turansick, Theorem 3); here period 1. By Marginality it does
not matter for which menu of period 2 the choice probabilities of period 1 are taken. -/
theorem claim_7_2_unique_marginal {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hb : JointBlockMarschak ρ) (C : Menu X₂) (hu : ∀ μ ν : StrictUtility X₁ → ℝ,
      PreferenceRep μ (ρ.fst C) → PreferenceRep ν (ρ.fst C) → μ = ν) : HasDRU ρ := by
  refine (hasDRU_iff_jointPreferenceRep ρ).2 ?_
  have : Nonempty (StrictUtility X₁) := CE.StochasticChoice.strictUtility_nonempty
  have : Nonempty (StrictUtility X₂) := CE.StochasticChoice.strictUtility_nonempty
  rcases isEmpty_or_nonempty X₁ with hX | hX
  · refine ⟨fun _ => (Fintype.card (StrictUtility X₁ × StrictUtility X₂) : ℝ)⁻¹,
      fun _ => by positivity, ?_, fun _ _ _ x => hX.elim x⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hsum2 : ∀ A₂, ∀ x₂ ∈ A₂, ∃ m : ℝ, ∀ A₁ : Finset X₁, A₁.Nonempty →
      ∑ x₁ ∈ A₁, ρ.P A₁ A₂ x₁ x₂ = m := fun A₂ x₂ hx₂ =>
    ⟨_, fun A₁ hA₁ => hm.2 A₂ x₂ hx₂ ⟨A₁, hA₁⟩ ⟨_, Finset.univ_nonempty⟩⟩
  -- weights for a fixed choice in period 2
  have hν : ∀ (A₂ : Finset X₂) (x₂ : X₂), ∃ ν : StrictUtility X₁ → ℝ, x₂ ∈ A₂ → (∀ o, 0 ≤ ν o) ∧
      ∀ A₁, ∀ x₁ ∈ A₁, ρ.P A₁ A₂ x₁ x₂ = ∑ o ∈ bestEvent A₁ x₁, ν o := by
    intro A₂ x₂
    by_cases hx₂ : x₂ ∈ A₂
    · obtain ⟨m, hs⟩ := hsum2 A₂ x₂ hx₂
      obtain ⟨ν, h⟩ := exists_weights_of_bm (R := fun A₁ x₁ => ρ.P A₁ A₂ x₁ x₂) hs
        fun A₁ x₁ hx₁ => by
          rw [← sum_jointBM]
          exact Finset.sum_nonneg fun B₂ hB₂ =>
            hb A₁ B₂ x₁ hx₁ x₂ ((Finset.mem_filter.1 hB₂).2 hx₂)
      exact ⟨ν, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx₂⟩
  choose ν hν using hν
  -- weights for the Block-Marschak polynomials in period 2
  have hτ : ∀ (A₂ : Finset X₂) (x₂ : X₂), ∃ τ : StrictUtility X₁ → ℝ, x₂ ∈ A₂ → (∀ o, 0 ≤ τ o) ∧
      ∀ A₁, ∀ x₁ ∈ A₁, moebiusSum (fun B₂ => ρ.P A₁ B₂ x₁ x₂) A₂ =
        ∑ o ∈ bestEvent A₁ x₁, τ o := by
    intro A₂ x₂
    by_cases hx₂ : x₂ ∈ A₂
    · obtain ⟨τ, h⟩ := exists_weights_of_bm
        (R := fun A₁ x₁ => moebiusSum (fun B₂ => ρ.P A₁ B₂ x₁ x₂) A₂)
        (m := moebiusSum (fun B₂ => ∑ x₁, ρ.P Finset.univ B₂ x₁ x₂) A₂)
        (fun A₁ hA₁ => by
          rw [← moebiusSum_finsetSum]
          exact moebiusSum_congr fun B₂ hB₂ =>
            hm.2 B₂ x₂ (hB₂ hx₂) ⟨A₁, hA₁⟩ ⟨_, Finset.univ_nonempty⟩)
        fun A₁ x₁ hx₁ => hb A₁ A₂ x₁ hx₁ x₂ hx₂
      exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx₂⟩
  choose τ hτ using hτ
  -- the distribution in period 1
  have hrep : ∀ A₂ : Menu X₂, PreferenceRep (fun o => ∑ x₂ ∈ A₂.1, ν A₂.1 x₂ o) (ρ.fst C) := by
    intro A₂
    have h1 : ∀ A₁, ∀ x₁ ∈ A₁, (ρ.fst C).P A₁ x₁ =
        ∑ o ∈ bestEvent A₁ x₁, ∑ x₂ ∈ A₂.1, ν A₂.1 x₂ o := by
      intro A₁ x₁ hx₁
      rw [Finset.sum_comm]
      exact (hm.1 A₁ x₁ hx₁ C A₂).trans
        (Finset.sum_congr rfl fun x₂ hx₂ => (hν A₂.1 x₂ hx₂).2 A₁ x₁ hx₁)
    refine ⟨⟨fun o => Finset.sum_nonneg fun x₂ hx₂ => (hν A₂.1 x₂ hx₂).1 o, ?_⟩,
      fun A₁ _ x₁ hx₁ => h1 A₁ x₁ hx₁⟩
    obtain ⟨x⟩ := hX
    have h2 := h1 {x} x (Finset.mem_singleton_self x)
    rw [bestEvent_singleton, SCF.singleton] at h2
    exact h2.symm
  let μ : StrictUtility X₁ → ℝ := fun o => ∑ x₂ ∈ C.1, ν C.1 x₂ o
  have hμ : PreferenceRep μ (ρ.fst C) := hrep C
  have hμA : ∀ A₂ : Finset X₂, A₂.Nonempty → ∀ o, ∑ x₂ ∈ A₂, ν A₂ x₂ o = μ o := fun A₂ hA₂ o =>
    congrFun (hu _ _ (hrep ⟨A₂, hA₂⟩) hμ) o
  have hle : ∀ A₂, ∀ x₂ ∈ A₂, ∀ o, ν A₂ x₂ o ≤ μ o := fun A₂ x₂ hx₂ o => by
    rw [← hμA A₂ ⟨x₂, hx₂⟩ o]
    exact Finset.single_le_sum (f := fun y => ν A₂ y o) (fun y hy => (hν A₂ y hy).1 o) hx₂
  -- by uniqueness the polynomials of the weights are the weights of the polynomials
  have hmo : ∀ A₂, ∀ x₂ ∈ A₂, ∀ o, moebiusSum (fun B₂ => ν B₂ x₂ o) A₂ = τ A₂ x₂ o := by
    intro A₂ x₂ hx₂
    let S : Finset (Finset X₂) := Finset.univ.filter fun B₂ => A₂ ⊆ B₂
    have hS : ∀ B₂ ∈ S, x₂ ∈ B₂ := fun B₂ hB₂ => (Finset.mem_filter.1 hB₂).2 hx₂
    let E : StrictUtility X₁ → ℝ := fun o =>
      ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 1 else 0) * ν B₂ x₂ o
    let F : StrictUtility X₁ → ℝ := fun o =>
      ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 0 else 1) * ν B₂ x₂ o
    have hEF : ∀ g : Finset X₂ → ℝ, moebiusSum g A₂ =
        ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 1 else 0) * g B₂ -
          ∑ B₂ ∈ S, (if Even (B₂ \ A₂).card then 0 else 1) * g B₂ := by
      intro g
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B₂ _ => ?_
      by_cases hp : Even (B₂ \ A₂).card
      · simp [hp, hp.neg_one_pow]
      · simp [hp, (Nat.not_even_iff_odd.1 hp).neg_one_pow]
    have h1 : E = fun o => F o + τ A₂ x₂ o := by
      refine weights_eq_of_unique hμ (fun ν' h => hu _ _ h hμ) (K := S.card + 1) (fun o => ?_)
        (by positivity) (fun o => ?_) fun A₁ x₁ hx₁ => ?_
      · refine add_nonneg (Finset.sum_nonneg fun B₂ hB₂ =>
          mul_nonneg ?_ ((hν B₂ x₂ (hS B₂ hB₂)).1 o))
          ((hτ A₂ x₂ hx₂).1 o)
        split_ifs <;> norm_num
      · have h2 : E o ≤ ∑ B₂ ∈ S, μ o := by
          refine Finset.sum_le_sum fun B₂ hB₂ => ?_
          have h3 := hle B₂ x₂ (hS B₂ hB₂) o
          have h4 := (hν B₂ x₂ (hS B₂ hB₂)).1 o
          split_ifs <;> linarith
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have h5 := hμ.1.1 o
        linarith
      · have h2 : ∀ c : Finset X₂ → ℝ, ∑ o ∈ bestEvent A₁ x₁, ∑ B₂ ∈ S, c B₂ * ν B₂ x₂ o =
            ∑ B₂ ∈ S, c B₂ * ρ.P A₁ B₂ x₁ x₂ := by
          intro c
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B₂ hB₂ => ?_
          rw [← Finset.mul_sum, (hν B₂ x₂ (hS B₂ hB₂)).2 A₁ x₁ hx₁]
        rw [Finset.sum_add_distrib, ← (hτ A₂ x₂ hx₂).2 A₁ x₁ hx₁, hEF]
        simp only [E, F, h2]
        ring
    intro o
    rw [hEF]
    have h2 : E o = F o + τ A₂ x₂ o := congrFun h1 o
    simp only [E, F] at h2
    linarith
  -- the conditional distribution in period 2
  have hκ : ∀ o₁, ∃ κ : StrictUtility X₂ → ℝ, (∀ o₂, 0 ≤ κ o₂) ∧
      ∀ A₂, ∀ x₂ ∈ A₂, ν A₂ x₂ o₁ = ∑ o₂ ∈ bestEvent A₂ x₂, κ o₂ := fun o₁ =>
    exists_weights_of_bm (R := fun A₂ x₂ => ν A₂ x₂ o₁) (fun A₂ hA₂ => hμA A₂ hA₂ o₁)
      fun A₂ x₂ hx₂ => ((hτ A₂ x₂ hx₂).1 o₁).trans_eq (hmo A₂ x₂ hx₂ o₁).symm
  choose κ hκ0 hκ using hκ
  have hfin : ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
      ∑ o : StrictUtility X₁ × StrictUtility X₂, κ o.1 o.2 *
        (choiceIndicator o.1 A₁ x₁ * choiceIndicator o.2 A₂ x₂) := by
    intro A₁ A₂ x₁ hx₁ x₂ hx₂
    rw [(hν A₂ x₂ hx₂).2 A₁ x₁ hx₁, sum_bestEvent_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [hκ o₁ A₂ x₂ hx₂, sum_bestEvent_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o₂ _ => by ring
  refine ⟨fun o => κ o.1 o.2, fun o => hκ0 _ _, ?_, fun A₁ A₂ _ => hfin A₁ A₂⟩
  obtain ⟨x⟩ := hX
  obtain ⟨⟨y, hy⟩, -⟩ : C.1.Nonempty ∧ True := ⟨C.2, trivial⟩
  have h1 := hfin {x} {y} x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y)
  have h2 := ρ.sum_eq_one {x} {y} (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h2
  rw [← h2, h1]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [choiceIndicator_eq_one (by simp), choiceIndicator_eq_one (by simp), mul_one, mul_one]

/-- The same characterization, if period 2 has a unique distribution over preferences
(Strzalecki, p. 103). -/
theorem claim_7_2_unique_marginal_second {ρ : JointSCF X₁ X₂} (hm : Marginality ρ)
    (hb : JointBlockMarschak ρ) (C : Menu X₁) (hu : ∀ μ ν : StrictUtility X₂ → ℝ,
      PreferenceRep μ (ρ.snd C) → PreferenceRep ν (ρ.snd C) → μ = ν) : HasDRU ρ :=
  hasDRU_swap.1 (claim_7_2_unique_marginal hm.swap hb.swap C hu)

omit [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] in
/-- Dynamic random utility holds trivially if period 2 has no alternatives. -/
theorem hasDRU_of_isEmpty [IsEmpty X₂] (ρ : JointSCF X₁ X₂) : HasDRU ρ :=
  DRURep.hasDRU (P := Measure.dirac ()) (U₁ := fun _ _ => 0) (U₂ := fun _ _ => 0)
    ⟨inferInstance, measurable_const, measurable_const, fun _ _ _ _ x => isEmptyElim x⟩

/-- **If `|X₁| ≤ 3` or `|X₂| ≤ 3`, then Marginality and the dynamic Block-Marschak axiom
characterize dynamic random utility** (Strzalecki, p. 102; Chambers, Masatlioglu and Turansick). -/
theorem claim_7_2_three_or_three (hX : Fintype.card X₁ ≤ 3 ∨ Fintype.card X₂ ≤ 3)
    (ρ : JointSCF X₁ X₂) : HasDRU ρ ↔ Marginality ρ ∧ JointBlockMarschak ρ := by
  refine ⟨fun h => ⟨claim_7_2_marginality h, claim_7_2_joint_blockMarschak h.hasSDRU⟩,
    fun ⟨hm, hb⟩ => ?_⟩
  rcases isEmpty_or_nonempty X₂ with h2 | ⟨⟨x₂⟩⟩
  · exact hasDRU_of_isEmpty ρ
  rcases isEmpty_or_nonempty X₁ with h1 | ⟨⟨x₁⟩⟩
  · exact hasDRU_swap.1 (hasDRU_of_isEmpty ρ.swap)
  rcases hX with hX | hX
  · exact claim_7_2_unique_marginal hm hb ⟨{x₂}, Finset.singleton_nonempty x₂⟩
      fun _ _ => proposition_2_13 hX
  · exact claim_7_2_unique_marginal_second hm hb ⟨{x₁}, Finset.singleton_nonempty x₁⟩
      fun _ _ => proposition_2_13 hX

end Strzalecki.DynamicChoice
